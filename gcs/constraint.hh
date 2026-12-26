#ifndef GLASGOW_CONSTRAINT_SOLVER_GUARD_GCS_CONSTRAINT_HH
#define GLASGOW_CONSTRAINT_SOLVER_GUARD_GCS_CONSTRAINT_HH

#include <gcs/constraint_id.hh>
#include <gcs/innards/proofs/proof_model-fwd.hh>
#include <gcs/innards/propagators-fwd.hh>
#include <gcs/innards/s_expr-fwd.hh>
#include <gcs/innards/state-fwd.hh>
#include <gcs/lifetime.hh>

#include <functional>
#include <memory>
#include <string>
#include <variant>
#include <version>

namespace gcs
{
    /**
     * \defgroup Constraints Constraints
     */

    /**
     * \brief Subclasses of Constraint give a high level way of defining
     * constraints. See \ref Constraints for a list of available constraints.
     *
     * A Constraint subclass instance should only be used by passing it to
     * Problem::post(), and it can only be used in this way once: an instance
     * may modify, move, or destroy its arguments upon use.  Internally, Problem
     * will call Constraint::install(), which in turn defines zero or more
     * propagators that do the actual work.
     *
     * \ingroup Core
     */
    class [[nodiscard]] Constraint
    {
    protected:
        ConstraintID _constraint_id;
        Constraint() : _constraint_id(CurrentlyUnnamedConstraint{}) {};
        explicit Constraint(ConstraintID constraint_id) : _constraint_id(std::move(constraint_id)) {};
        /**
         * \brief Write this constraint's OPB definition, and nothing else.
         *
         * The State is the *declared* domains: install runs before search, and
         * nothing at install time narrows an existing domain (Propagators::define_bound
         * takes a const State and installs a RUP initialiser rather than trimming).
         * So an encoding whose shape depends on the domains -- bit widths, a row per
         * value, a flag per tuple -- can read them directly here, instead of having
         * prepare() snapshot them into members first.
         *
         * It is const because this phase must only describe the constraint, never
         * allocate: variables and constraint state belong to prepare().
         */
        virtual auto define_proof_model(innards::ProofModel &, const innards::State &) -> void {};
        virtual auto install_propagators(innards::Propagators &) -> void {};
        /**
         * \brief Everything that has to happen before the constraint can be described
         * and propagated: argument validation, reading the initial domains, allocating
         * auxiliary variables and backtrackable constraint state, and installing child
         * constraints.
         *
         * This is the only phase holding all three of the propagators, the mutable
         * State and the model at once, so it is the only one that can allocate or
         * install a child.
         *
         * Return false to say that the other two phases must not run. That covers both
         * "there is nothing to do" -- the constraint is trivially satisfied, or a
         * contradiction initialiser has already been installed -- and "this constraint
         * has delegated itself to a child, which has been installed in full".
         *
         * When allocating constraint state, allocate it only for a branch that can
         * actually be reached. State saves a slot onto its trail the first time a
         * propagator reaches it in each search node, so a slot nothing reaches no
         * longer costs anything per node, as it did when every slot was copied at every
         * node; it is still a slot with no purpose.
         */
        virtual auto prepare(innards::Propagators &, innards::State &, innards::ProofModel * const) -> bool
        {
            return true;
        };

    public:
        virtual ~Constraint() = 0;

        /**
         * \brief The constraint's identity --- `_1`, `_2`, or a caller-given
         * name --- as set by Problem::post() / Problem::post_named(). This is the
         * identity, not the type (e.g. `abs`); see ConstraintID.
         */
        [[nodiscard]] auto constraint_id() const GCS_LIFETIME_BOUND -> const ConstraintID &
        {
            return _constraint_id;
        }

        /**
         * \brief Set the constraint's identity. Called internally by Problem when
         * the constraint is posted (and when its install-time clone is made), so
         * its proof labels match the name written to the `.scp`.
         */
        auto set_constraint_id(ConstraintID constraint_id) -> void
        {
            _constraint_id = std::move(constraint_id);
        }

        /**
         * \brief The constraint's type, as the stem of the s_expr() term's head:
         * the `.scp` keyword without any reification suffix (e.g. `abs`,
         * `lin_less_equal`, `array_min`). Unlike s_expr(), this is total and
         * cheap --- it needs no ProofModel and must not throw --- so it is
         * usable for the OPB block header comment even on instances whose full
         * term the `.scp` grammar cannot express.
         */
        [[nodiscard]] virtual auto constraint_type() const -> std::string = 0;
        /**
         * Called internally to install the constraint, by running its three
         * phases in order: prepare(), then define_proof_model() if proofs are
         * being logged, then install_propagators(). A Constraint is expected to
         * define zero or more propagators, and to provide a description of its
         * meaning for proof logging; it does so by overriding those phases, not
         * this. This is a destructive operation which can only be called once,
         * and after calling it neither install() nor clone() may be called on
         * this instance.
         */
        auto install(innards::Propagators &, innards::State &, innards::ProofModel * const) && -> void;

        /**
         * Create a copy of the constraint. To be used internally.
         */
        [[nodiscard]] virtual auto clone() const -> std::unique_ptr<Constraint> = 0;

        /**
         * Return the constraint's `.scp` entry as an s-expression term: the
         * list `(name op args...)`. This is the preferred representation --
         * routing the writer through it (see innards::write_scp) means the
         * stringification happens once, centrally, and the structured term can
         * be compared against a parsed `.scp` line directly.
         *
         * Every constraint overrides this. (It used to be derivable from a legacy
         * string form, s_exprify(); that bridge has been removed now that all
         * constraints build the structured term directly.)
         *
         * A form with no keyword of its own is written as the constraint it
         * enforces where there is one --- the negated reification kinds of the
         * comparison and linear families are written as the mirrored inequality
         * --- and may throw only where there is genuinely nothing the grammar
         * can express. innards::write_scp renders the whole file before opening
         * it, so a throw leaves no `.scp` behind rather than a truncated one.
         */
        [[nodiscard]] virtual auto s_expr(const innards::ProofModel * const) const -> innards::SExpr = 0;
    };
}

// Lets ConstraintID be used as a key in unordered containers (the weighting
// state map). Equality on the variant is structural; hashing its string form
// agrees with that.
template <>
struct std::hash<gcs::ConstraintID>
{
    [[nodiscard]] auto operator()(const gcs::ConstraintID & constraint_id) const -> std::size_t
    {
        return std::hash<std::string>{}(gcs::as_string(constraint_id));
    }
};

#endif
