#ifndef GLASGOW_CONSTRAINT_SOLVER_GUARD_GCS_CONSTRAINTS_BIN_PACKING_BIN_PACKING_HH
#define GLASGOW_CONSTRAINT_SOLVER_GUARD_GCS_CONSTRAINTS_BIN_PACKING_BIN_PACKING_HH

#include <gcs/consistency.hh>
#include <gcs/constraint.hh>
#include <gcs/innards/state.hh>
#include <gcs/integer.hh>
#include <gcs/proof_strategy.hh>
#include <gcs/variable_id.hh>

#include <memory>
#include <optional>
#include <string>
#include <variant>
#include <vector>

namespace gcs
{
    /**
     * \brief The consistency levels BinPacking supports: per-bin generalised
     * arc consistency (the stronger default — the Stage 2 bounds pass followed
     * by the Stage 3 partial-load DAG sweep), or bounds consistency (the
     * cheaper Stage 2 pass alone). Joint GAC is NP-hard, so consistency::GAC
     * here means per-bin GAC, and it stops short of committing an item to a
     * bin (#1346). With constant capacities Stage 2 already is per-bin GAC, so
     * there the two levels are the same (#1349). The choice selects propagation strength only and
     * never changes the OPB encoding.
     *
     * \ingroup Consistency
     */
    using BinPackingConsistency = std::variant<consistency::GAC, consistency::BC>;

    /**
     * \brief The proof-logging strategies BinPacking supports for its Stage 3
     * sweep: proof_strategy::PerCall (the default — reified per-node state
     * flags at Top, and each piece of chain scaffolding an inference needs
     * derived at Top the first time it is needed) or proof_strategy::Upfront
     * (derive the full forward/backward chain scaffolding at Top at the
     * start). Both reach the same fixpoint; PerCall's proofs are smaller and
     * verify faster on the in-tree benchmarks. No effect under consistency::BC
     * or with constant capacities (no Stage 3 sweep); otherwise, with proof logging off it still picks the Stage 3
     * code path, which can differ greatly in cost.
     *
     * \ingroup ProofStrategy
     */
    using BinPackingProofStrategy = std::variant<proof_strategy::PerCall, proof_strategy::Upfront>;

    namespace bin_packing
    {
        /**
         * \brief Do no cross-bin reasoning: every inference comes from one bin's
         * own capacity or load, as Stages 2 and 3 draw them.
         *
         * \ingroup Constraints
         */
        struct NoCardinality final
        {
        };

        /**
         * \brief Add the Stage 4 cross-bin cardinality pass: a Martello-Toth
         * L2-style counting bound over every bin at once, in the family Shaw
         * (CP 2004) §4 describes, plus the shaving loop that turns it into item
         * prunes.
         *
         * Strictly more pruning than the per-bin passes alone --- it sees the
         * joint infeasibilities a single bin's DAG cannot --- at the cost of one
         * `O(thresholds x items x bins)` sweep per propagation. See
         * `dev_docs/bin-packing.md`.
         *
         * \ingroup Constraints
         */
        struct Shaw final
        {
        };
    }

    /**
     * \brief The cross-bin reasoning BinPacking supports:
     * bin_packing::NoCardinality (the default: per-bin reasoning only) or
     * bin_packing::Shaw (also run the Stage 4 cardinality pass). The choice
     * selects propagation strength only, and never changes the OPB encoding.
     *
     * \ingroup Constraints
     */
    using BinPackingCardinality = std::variant<bin_packing::NoCardinality, bin_packing::Shaw>;

    /**
     * \brief Bin packing constraint: each item is assigned to exactly one bin
     * (via `items[i]`), and each bin's total assigned size matches its load
     * variable (or stays within its constant capacity).
     *
     * Two forms are provided, corresponding to FlatZinc's
     * `fzn_bin_packing_load` and `fzn_bin_packing_capa` respectively:
     *
     * - <em>Variable loads:</em> `loads[b]` is constrained to equal
     *   `sum_i { sizes[i] : items[i] == b }`. The bin index range is
     *   implicitly `0..loads.size() - 1` and items[i] must lie within that
     *   range. (A single constant capacity reduces to this form by passing
     *   load variables with domain `0..capacity`.)
     *
     * - <em>Constant capacities:</em> `sum_i { sizes[i] : items[i] == b }`
     *   must not exceed `capacities[b]`. The bin range is
     *   `0..capacities.size() - 1`.
     *
     * Item sizes must be non-negative. By default the propagator runs the
     * per-bin Stage 2 bounds pass, which is all that per-bin GAC needs with
     * constant capacities, followed with variable loads by a Stage 3 partial-load DAG
     * sweep that achieves *per-bin* GAC on the items' bin values and the
     * loads, short of committing an item to a bin (#1346); joint GAC is
     * NP-hard for BinPacking, so we settle for per-bin. Pass
     * `consistency::BC` to with_consistency() to skip the DAG and use
     * the bounds pass alone — cheaper, recommended when the per-bin
     * capacity is much larger than the number of items. See
     * `dev_docs/bin-packing.md`.
     *
     * The Stage 3 DAG sweep supports two proof-emission strategies,
     * selected by with_proof_strategy():
     *
     * - proof_strategy::PerCall (the default): only the reified per-node
     *   state flags are defined at `ProofLevel::Top` at the start. The
     *   per-call sweep derives the rest at Top the first time an inference
     *   needs it --- a reachable node's forward chains and its split into
     *   its successors, and a reachable terminal's load --- and each
     *   inference is then RUP, with a terminal that falls in a hole of the
     *   load's domain ruled out under the reason first. This wins on both
     *   proof size and VeriPB verify time on the `bin_packing_bench`
     *   instances, so it is the default.
     * - proof_strategy::Upfront: an off-by-default opt-in that additionally
     *   derives the full forward/backward chain scaffolding (per-coord
     *   and joint chains, phantom closures, statically-dead-node lines)
     *   once at `ProofLevel::Top`. It produces larger, slower-to-verify
     *   proofs with no measured benefit on the in-tree benchmarks; kept
     *   for robustness and A/B measurement. See `dev_docs/bin-packing.md`
     *   for the measured rationale.
     *
     * All of that reasoning is per bin. `with_cardinality_reasoning()`
     * additionally enables the Stage 4 cross-bin cardinality pass
     * (bin_packing::Shaw), which is where the joint infeasibilities no
     * single bin can see get caught.
     *
     * \ingroup Constraints
     */
    class BinPacking : public Constraint
    {
    private:
        struct DagBridge;

        std::vector<IntegerVariableID> _items;
        std::vector<Integer> _sizes;
        std::vector<IntegerVariableID> _loads;
        std::vector<Integer> _capacities;
        const bool _have_loads;
        bool _bounds_only = false;
        bool _upfront_proof = false;
        bool _cardinality = false;

        std::shared_ptr<DagBridge> _bridge;
        std::optional<innards::ConstraintStateHandle> _dead_cache_idx;

        /// Whether the per-bin DAG sweep has anything to add to the bounds pass.
        [[nodiscard]] auto runs_stage3() const -> bool;

        virtual auto prepare(innards::Propagators &, innards::State &, innards::ProofModel * const) -> bool override;
        virtual auto define_proof_model(innards::ProofModel &, const innards::State &) -> void override;
        virtual auto install_propagators(innards::Propagators &) -> void override;

    public:
        /**
         * \brief Variable-load form: `loads[b]` equals the sum of sizes of
         * items assigned to bin `b`. Items must take values in
         * `0..loads.size() - 1`.
         */
        explicit BinPacking(std::vector<IntegerVariableID> items, std::vector<Integer> sizes, std::vector<IntegerVariableID> loads);

        /**
         * \brief Constant-capacity form: the sum of sizes of items assigned
         * to bin `b` must not exceed `capacities[b]`. Items must take values
         * in `0..capacities.size() - 1`.
         */
        explicit BinPacking(std::vector<IntegerVariableID> items, std::vector<Integer> sizes, std::vector<Integer> capacities);

        /// Select the consistency level: consistency::GAC (per-bin GAC short of
        /// committing items, #1346; the default) or consistency::BC (the cheaper
        /// bounds pass alone). The choice selects propagation strength only and
        /// never changes the OPB encoding.
        auto with_consistency(BinPackingConsistency level) -> BinPacking &;

        /// Select the Stage 3 proof-logging strategy: proof_strategy::PerCall
        /// (the default) or proof_strategy::Upfront. It never changes the
        /// fixpoint or the solutions found, though it picks the Stage 3 code path
        /// even with proof logging off; it has no effect under consistency::BC or
        /// with constant capacities.
        auto with_proof_strategy(BinPackingProofStrategy strategy) -> BinPacking &;

        /// Select the cross-bin reasoning: bin_packing::NoCardinality (the
        /// default) or bin_packing::Shaw (also run the Stage 4 cardinality
        /// pass). The choice selects propagation strength only and never
        /// changes the OPB encoding.
        auto with_cardinality_reasoning(BinPackingCardinality cardinality) -> BinPacking &;

        virtual auto clone() const -> std::unique_ptr<Constraint> override;
        [[nodiscard]] virtual auto s_expr(const innards::ProofModel * const) const -> innards::SExpr override;
        [[nodiscard]] virtual auto constraint_type() const -> std::string override;
    };
}

#endif
