#ifndef GLASGOW_CONSTRAINT_SOLVER_GUARD_GCS_INNARDS_INFERENCE_TRACKER_HH
#define GLASGOW_CONSTRAINT_SOLVER_GUARD_GCS_INNARDS_INFERENCE_TRACKER_HH

#include <gcs/innards/assertion_hints.hh>
#include <gcs/innards/inference_tracker-fwd.hh>
#include <gcs/innards/justification.hh>
#include <gcs/innards/proofs/infer_explicitly.hh>
#include <gcs/innards/proofs/proof_logger.hh>
#include <gcs/innards/propagators-fwd.hh>
#include <gcs/innards/state.hh>

#include <concepts>
#include <deque>
#include <optional>
#include <utility>

#include <util/generator.hh>
#include <util/overloaded.hh>

namespace gcs::innards
{
    class TrackedPropagationFailed
    {
    };

    // A reason with its materialisation timing pinned by snapshot_reason: for
    // the Lazy kinds, a pointer to the still-declarative reason (materialised
    // against the post-inference state each time it is asked for, exactly as
    // before); for everything else, the literals themselves, snapshotted
    // pre-inference. track/track_explicit consume this directly, so the eager
    // literals reach the logger without being wrapped back up in an
    // ExplicitReason and re-materialised (a copy) per inference.
    struct SnapshottedReason
    {
        const Reason * materialise_later = nullptr;
        ReasonLiterals literals{};
        // The declarative reason this was snapshotted from, still in its
        // pre-materialisation form. Only the contradiction path reads it, to
        // stash the reason for the conflict observers -- and they want it
        // whether or not proofs are on, so it is recorded on every snapshot
        // path, including the two that produce no literals at all.
        const Reason * original = nullptr;

        // The literals to log, against `state` as it is now; `scratch` backs
        // the lazy case, so a multi-literal inference materialises per
        // literal, as the old re-entrant path did.
        [[nodiscard]] auto materialised(const State & state, ReasonLiterals & scratch) const -> const ReasonLiterals &
        {
            if (! materialise_later)
                return literals;
            scratch = materialise(*materialise_later, state);
            return scratch;
        }
    };

    template <typename Actual_>
    class InferenceTrackerBase
    {
    protected:
        State & _state;
        std::deque<std::pair<SimpleIntegerVariableID, Inference>> _inferences;
        bool _did_anything_since_last_call_by_propagation_queue, _made_progress_since_last_check;
        // Set when an inference yields a contradiction on the non-throwing
        // (infer_*_or_stop) path. The throwing infer* methods unwind instead, so
        // this is the signal the propagate loop checks for propagators that opt
        // into the no-throw failure path. Fresh per propagate() call (the tracker
        // is rebuilt each call), so it needs no separate reset.
        bool _contradicted = false;

        // The reason handed to the contradiction that ended this tracker's life,
        // stashed at the raising site so it is reachable at the propagate() catch
        // (a conflict observer may want to know which variables were implicated).
        // Like _contradicted, fresh per propagate() call (the tracker is rebuilt),
        // so it needs no reset; the Reason it holds may itself be NoReason if the
        // caller supplied none.
        std::optional<Reason> _last_contradiction_reason;

        // do_throw is forwarded to track_impl: true (the default) keeps the throwing
        // failure path the legacy infer* methods rely on; false is the non-throwing
        // infer_*_or_stop path, which sets _contradicted and returns instead.
        auto track(ProofLogger * const logger, const Inference inf, const Literal & lit, const Justification & just, const SnapshottedReason & reason,
            const std::optional<AssertionAnnotation> & assertion_hints = std::nullopt, bool do_throw = true) -> void
        {
            if (inf == Inference::Contradiction)
                _last_contradiction_reason = reason.original ? *reason.original : Reason{};
            return static_cast<Actual_ *>(this)->track_impl(logger, inf, lit, just, reason, assertion_hints, do_throw);
        }

        // Pin a reason's materialisation *timing* so it can be carried across the
        // domain change in track() and materialised by the logger-side tracker
        // afterwards, while staying byte-identical to the old eager call sites:
        //   - proofs off (logger == nullptr): never materialise. The reason is
        //     ignored by the simple tracker, so building its literals would be
        //     the wasted eager-build-then-discard this rework removes (G1).
        //   - the *_reason() factories (Generic / BothBounds / Explicit): these
        //     used to be built eagerly at the call site, against the pre-inference
        //     state. Snapshot them now, before _state.infer(), into an
        //     ExplicitReason that later re-materialises to the same literals
        //     regardless of state.
        //   - the Lazy variants: these used to be evaluated by the logger, after
        //     the inference. Carry the declarative reason unchanged so it
        //     materialises against the (post-inference) state later.
        [[nodiscard]] static auto snapshot_reason(ProofLogger * const logger, const Reason & reason, State & state) -> SnapshottedReason
        {
            // The proofs-off (non-materialising) tracker never *logs* the reason, so
            // this collapses to just recording the handle there: no domain walk, and
            // the literals the snapshot would have built are never materialised. The
            // handle itself is still wanted, because a contradiction hands it to the
            // conflict observers (dom/wdeg), which run with proofs off.
            if constexpr (! Actual_::materialises_reasons)
                return SnapshottedReason{.original = &reason};
            else {
                if (! logger)
                    return SnapshottedReason{.original = &reason};

                return reason.visit(overloaded{
                    [&](const NoReason &) -> SnapshottedReason { return SnapshottedReason{.original = &reason}; }, //
                    [&](const LazyReasonOver &) -> SnapshottedReason {
                        return SnapshottedReason{.materialise_later = &reason, .original = &reason};
                    }, //
                    [&](const NarrowableLazyReasonOver &) -> SnapshottedReason {
                        return SnapshottedReason{.materialise_later = &reason, .original = &reason};
                    }, //
                    [&](const auto &) -> SnapshottedReason {
                        return SnapshottedReason{.literals = materialise(reason, state), .original = &reason};
                    } //
                });
            }
        }

        // The bookkeeping for a firing (non-NoChange, non-Contradiction) inference:
        // record the affected variable for later replay and mark that propagation
        // did something. Shared by the explicit path (track_explicit) and the variant
        // track_impl bodies below.
        auto record_firing_inference(const Inference inf, const Literal & lit) -> void
        {
            overloaded{
                [&](const TrueLiteral &) {},  //
                [&](const FalseLiteral &) {}, //
                [&](const IntegerVariableCondition & cond) {
                    overloaded{
                        [&](const ConstantIntegerVariableID &) {},                                                       //
                        [&](const SimpleIntegerVariableID & var) { _inferences.emplace_back(var, inf); },                //
                        [&](const ViewOfIntegerVariableID & var) { _inferences.emplace_back(var.actual_variable, inf); } //
                    }
                        .visit(cond.var);
                } //
            }
                .visit(lit);

            _did_anything_since_last_call_by_propagation_queue = true;
            _made_progress_since_last_check = true;
        }

        // The JustifyExplicitly counterpart of track_impl. Lives in the base class
        // because it needs no per-tracker behaviour: the emit/hint are consumed (built
        // into proof steps or an assertion) only when there is a logger, so the
        // Simple, proofs-off tracker never touches them (pay-for-use) and the same
        // body serves both trackers. Dispatch is compile-time overload resolution
        // inside infer_explicitly; no std::function is involved.
        // do_throw distinguishes the two failure paths: the throwing infer*
        // methods leave it true (a contradiction unwinds via TrackedPropagationFailed);
        // the non-throwing infer_*_or_stop methods pass false, so a contradiction sets
        // _contradicted and returns normally, and the propagate loop detects it.
        template <typename Emit_, typename Hint_>
        auto track_explicit(ProofLogger * const logger, const Inference inf, const Literal & lit, const JustifyExplicitly<Emit_, Hint_> & why,
            const SnapshottedReason & reason, const std::optional<AssertionAnnotation> & fallback, bool do_throw = true) -> void
        {
            track_justified(logger, inf, lit, reason, do_throw,
                [&](ProofLogger & l, const ReasonLiterals & r) { infer_explicitly(l, lit, why.emit, why.then_rup, r, why.hint, fallback); });
        }

        // The JustifyUsingCases counterpart: the same bookkeeping, with the one
        // `cases` line as the justification (see infer_by_cases).
        template <typename Hint_, typename CaseVariable_>
        auto track_cases(ProofLogger * const logger, const Inference inf, const Literal & lit, const JustifyUsingCases<Hint_, CaseVariable_> & why,
            const SnapshottedReason & reason, const std::optional<AssertionAnnotation> & fallback, bool do_throw = true) -> void
        {
            track_justified(logger, inf, lit, reason, do_throw,
                [&](ProofLogger & l, const ReasonLiterals & r) { infer_by_cases(l, lit, why.case_variables, r, why.hint, fallback); });
        }

        // What track_explicit and track_cases share: \c justify writes the proof
        // for the inference, and runs only when there is a logger and the
        // tracker materialises reasons, so the proofs-off tracker never builds
        // what it would need.
        template <typename Justify_>
        auto track_justified(ProofLogger * const logger, const Inference inf, const Literal & lit, const SnapshottedReason & reason, bool do_throw,
            const Justify_ & justify) -> void
        {
            switch (inf) {
            case Inference::NoChange: break;

            case Inference::InteriorValuesChanged:
            case Inference::BoundsChanged:
            case Inference::Instantiated:
                if constexpr (Actual_::materialises_reasons)
                    if (logger) {
                        ReasonLiterals scratch;
                        justify(*logger, reason.materialised(_state, scratch));
                    }
                record_firing_inference(inf, lit);
                break;

            [[unlikely]] case Inference::Contradiction:
                _last_contradiction_reason = reason.original ? *reason.original : Reason{};
                if constexpr (Actual_::materialises_reasons)
                    if (logger) {
                        ReasonLiterals scratch;
                        justify(*logger, reason.materialised(_state, scratch));
                    }
                _did_anything_since_last_call_by_propagation_queue = true;
                _made_progress_since_last_check = true;
                _contradicted = true;
                if (do_throw)
                    throw TrackedPropagationFailed{};
                break;
            }
        }

    public:
        explicit InferenceTrackerBase(State & s) :
            _state(s), _did_anything_since_last_call_by_propagation_queue(false), _made_progress_since_last_check(false)
        {
        }

        InferenceTrackerBase(const InferenceTrackerBase &) = delete;

        auto operator=(const InferenceTrackerBase &) -> InferenceTrackerBase & = delete;

        // Whether a Reason handed to the infer* methods will actually be read.
        // Today only the proof-materialising tracker consumes reasons; conflict-
        // directed search (variable weighting / nogood learning) will also want
        // them, and crucially without a logger -- so this is deliberately keyed on
        // the tracker's needs, not on whether proofs are being logged. A propagator
        // whose reason is expensive to assemble (a ConcatReason allocation, a long
        // extra-literal walk) should guard that assembly on this query, so it
        // optimises away whenever nothing will read it.
        [[nodiscard]] auto want_reasons() const -> bool
        {
            return Actual_::materialises_reasons;
        }

        // Whether an inference on the non-throwing infer_*_or_stop path has hit a
        // contradiction this propagate() call. The propagate loop checks this after
        // a propagator returns (for propagators that opt out of throwing on failure).
        [[nodiscard]] auto contradicted() const -> bool
        {
            return _contradicted;
        }

        // The reason of the contradiction that ended this propagate() call, if one
        // was raised. Read at the propagate() catch site to attribute the conflict
        // to the variables the reason implicates; nullopt when nothing contradicted.
        [[nodiscard]] auto last_contradiction_reason() const -> const std::optional<Reason> &
        {
            return _last_contradiction_reason;
        }

        auto infer(ProofLogger * const logger, const Literal & lit, const Justification & why, const Reason & reason,
            const std::optional<AssertionAnnotation> & assertion_hints = std::nullopt) -> void
        {
            auto snapshotted = snapshot_reason(logger, reason, _state);
            track(logger, _state.infer(lit), lit, why, snapshotted, assertion_hints);
        }

        // Justify an inference with explicit proof steps (JustifyExplicitly): the
        // pay-for-use, std::function-free explicit-steps path. The fallback
        // annotation is used in assertion mode only when the justification carries no
        // hint of its own. There is an overload for each plain infer entry point
        // (general literal, the typed condition/bound helpers, and contradiction);
        // each just routes to track_explicit instead of track.
        template <typename Emit_, typename Hint_>
        auto infer(ProofLogger * const logger, const Literal & lit, const JustifyExplicitly<Emit_, Hint_> & why, const Reason & reason,
            const std::optional<AssertionAnnotation> & fallback = std::nullopt) -> void
        {
            auto snapshotted = snapshot_reason(logger, reason, _state);
            track_explicit(logger, _state.infer(lit), lit, why, snapshotted, fallback);
        }

        // Visit a variant of justifications and dispatch each alternative to its
        // matching infer overload. This is how the reified dispatcher's verdict —
        // which carries a per-constraint variant of justification shapes (plain
        // Justification alternatives and/or typed JustifyExplicitly) — is applied:
        // the dispatcher just forwards the verdict's justification here, so the
        // visit lives in infer() rather than at the call site. (The non-template
        // const Justification & overload is preferred for a Justification argument,
        // so the variant overload only catches the per-constraint variants.)
        template <typename... Alts_>
        auto infer(ProofLogger * const logger, const Literal & lit, const std::variant<Alts_...> & why, const Reason & reason,
            const std::optional<AssertionAnnotation> & fallback = std::nullopt) -> void
        {
            std::visit([&](const auto & alt) { infer(logger, lit, alt, reason, fallback); }, why);
        }

        template <IntegerVariableIDLike VarType_, typename Emit_, typename Hint_>
        auto infer(ProofLogger * const logger, const VariableConditionFrom<VarType_> & lit, const JustifyExplicitly<Emit_, Hint_> & why,
            const Reason & reason, const std::optional<AssertionAnnotation> & fallback = std::nullopt) -> void
        {
            auto snapshotted = snapshot_reason(logger, reason, _state);
            track_explicit(logger, _state.infer(lit), lit, why, snapshotted, fallback);
        }

        template <typename Emit_, typename Hint_>
        [[noreturn]] auto contradiction(ProofLogger * const logger, const JustifyExplicitly<Emit_, Hint_> & why, const Reason & reason,
            const std::optional<AssertionAnnotation> & fallback = std::nullopt) -> void
        {
            _last_contradiction_reason = reason;
            if constexpr (Actual_::materialises_reasons)
                if (logger)
                    infer_explicitly(*logger, FalseLiteral{}, why.emit, why.then_rup, materialise(reason, _state), why.hint, fallback);
            throw TrackedPropagationFailed{};
        }

        template <IntegerVariableIDLike VarType_, typename Emit_, typename Hint_>
        auto infer_equal(ProofLogger * const logger, const VarType_ & var, Integer value, const JustifyExplicitly<Emit_, Hint_> & why,
            const Reason & reason, const std::optional<AssertionAnnotation> & fallback = std::nullopt) -> void
        {
            auto snapshotted = snapshot_reason(logger, reason, _state);
            track_explicit(logger, _state.infer_equal(var, value), var == value, why, snapshotted, fallback);
        }

        template <IntegerVariableIDLike VarType_, typename Emit_, typename Hint_>
        auto infer_not_equal(ProofLogger * const logger, const VarType_ & var, Integer value, const JustifyExplicitly<Emit_, Hint_> & why,
            const Reason & reason, const std::optional<AssertionAnnotation> & fallback = std::nullopt) -> void
        {
            auto snapshotted = snapshot_reason(logger, reason, _state);
            track_explicit(logger, _state.infer_not_equal(var, value), var != value, why, snapshotted, fallback);
        }

        // A JustifyUsingCases inference is concluded by one `cases` line at the
        // current level (infer_by_cases), like a JustifyUsingRUP, so these mirror
        // the JustifyExplicitly overloads above but go through track_cases.
        template <typename Hint_, typename CaseVariable_>
        auto infer(ProofLogger * const logger, const Literal & lit, const JustifyUsingCases<Hint_, CaseVariable_> & why, const Reason & reason,
            const std::optional<AssertionAnnotation> & fallback = std::nullopt) -> void
        {
            auto snapshotted = snapshot_reason(logger, reason, _state);
            track_cases(logger, _state.infer(lit), lit, why, snapshotted, fallback);
        }

        template <IntegerVariableIDLike VarType_, typename Hint_, typename CaseVariable_>
        auto infer_not_equal(ProofLogger * const logger, const VarType_ & var, Integer value, const JustifyUsingCases<Hint_, CaseVariable_> & why,
            const Reason & reason, const std::optional<AssertionAnnotation> & fallback = std::nullopt) -> void
        {
            auto snapshotted = snapshot_reason(logger, reason, _state);
            track_cases(logger, _state.infer_not_equal(var, value), var != value, why, snapshotted, fallback);
        }

        template <IntegerVariableIDLike VarType_, typename Hint_, typename CaseVariable_>
        auto infer_not_in_range(ProofLogger * const logger, const VarType_ & var, Integer lo, Integer hi,
            const JustifyUsingCases<Hint_, CaseVariable_> & why, const Reason & reason,
            const std::optional<AssertionAnnotation> & fallback = std::nullopt) -> void
        {
            if (lo > hi)
                return;
            auto snapshotted = snapshot_reason(logger, reason, _state);
            track_cases(logger, _state.infer_not_in_range(var, lo, hi), not_in_range(var, lo, hi), why, snapshotted, fallback);
        }

        template <typename Hint_, typename CaseVariable_>
        [[noreturn]] auto contradiction(ProofLogger * const logger, const JustifyUsingCases<Hint_, CaseVariable_> & why, const Reason & reason,
            const std::optional<AssertionAnnotation> & fallback = std::nullopt) -> void
        {
            _last_contradiction_reason = reason;
            if constexpr (Actual_::materialises_reasons)
                if (logger)
                    infer_by_cases(*logger, FalseLiteral{}, why.case_variables, materialise(reason, _state), why.hint, fallback);
            throw TrackedPropagationFailed{};
        }

        // A JustifyUsingRUP carrying a typed hint is a RUP inference (no explicit
        // steps) that wants a typed assertion hint. Each overload below turns the
        // hint into an annotation (only when something will be asserted — Off mode
        // builds nothing, so it stays byte-identical to a bare RUP) and delegates to
        // the plain JustifyUsingRUP{} path. No explicit-steps machinery is involved.
        template <typename Hint_>
        [[nodiscard]] auto rup_hint_annotation(ProofLogger * const logger, const Hint_ & hint, const std::optional<AssertionAnnotation> & fallback)
            -> std::optional<AssertionAnnotation>
        {
            if (logger && logger->get_assertion_level() != AssertionLevel::Off)
                return hint_annotation(*logger, hint, fallback);
            return fallback;
        }

        template <typename Hint_>
            requires(! std::same_as<Hint_, NoHint>)
        auto infer(ProofLogger * const logger, const Literal & lit, const JustifyUsingRUP<Hint_> & why, const Reason & reason,
            const std::optional<AssertionAnnotation> & fallback = std::nullopt) -> void
        {
            infer(logger, lit, JustifyUsingRUP{}, reason, rup_hint_annotation(logger, why.hint, fallback));
        }

        template <IntegerVariableIDLike VarType_, typename Hint_>
            requires(! std::same_as<Hint_, NoHint>)
        auto infer_equal(ProofLogger * const logger, const VarType_ & var, Integer value, const JustifyUsingRUP<Hint_> & why, const Reason & reason,
            const std::optional<AssertionAnnotation> & fallback = std::nullopt) -> void
        {
            infer_equal(logger, var, value, JustifyUsingRUP{}, reason, rup_hint_annotation(logger, why.hint, fallback));
        }

        template <IntegerVariableIDLike VarType_, typename Hint_>
            requires(! std::same_as<Hint_, NoHint>)
        auto infer_not_equal(ProofLogger * const logger, const VarType_ & var, Integer value, const JustifyUsingRUP<Hint_> & why,
            const Reason & reason, const std::optional<AssertionAnnotation> & fallback = std::nullopt) -> void
        {
            infer_not_equal(logger, var, value, JustifyUsingRUP{}, reason, rup_hint_annotation(logger, why.hint, fallback));
        }

        template <IntegerVariableIDLike VarType_, typename Hint_>
            requires(! std::same_as<Hint_, NoHint>)
        auto infer_less_than(ProofLogger * const logger, const VarType_ & var, Integer value, const JustifyUsingRUP<Hint_> & why,
            const Reason & reason, const std::optional<AssertionAnnotation> & fallback = std::nullopt) -> void
        {
            infer_less_than(logger, var, value, JustifyUsingRUP{}, reason, rup_hint_annotation(logger, why.hint, fallback));
        }

        template <IntegerVariableIDLike VarType_, typename Hint_>
            requires(! std::same_as<Hint_, NoHint>)
        auto infer_greater_than_or_equal(ProofLogger * const logger, const VarType_ & var, Integer value, const JustifyUsingRUP<Hint_> & why,
            const Reason & reason, const std::optional<AssertionAnnotation> & fallback = std::nullopt) -> void
        {
            infer_greater_than_or_equal(logger, var, value, JustifyUsingRUP{}, reason, rup_hint_annotation(logger, why.hint, fallback));
        }

        template <typename Hint_>
            requires(! std::same_as<Hint_, NoHint>)
        auto infer_all(ProofLogger * const logger, const std::vector<Literal> & lits, const JustifyUsingRUP<Hint_> & why, const Reason & reason,
            const std::optional<AssertionAnnotation> & fallback = std::nullopt) -> void
        {
            infer_all(logger, lits, JustifyUsingRUP{}, reason, rup_hint_annotation(logger, why.hint, fallback));
        }

        template <typename Hint_>
            requires(! std::same_as<Hint_, NoHint>)
        [[noreturn]] auto contradiction(ProofLogger * const logger, const JustifyUsingRUP<Hint_> & why, const Reason & reason,
            const std::optional<AssertionAnnotation> & fallback = std::nullopt) -> void
        {
            contradiction(logger, JustifyUsingRUP{}, reason, rup_hint_annotation(logger, why.hint, fallback));
        }

        template <typename Hint_>
            requires(! std::same_as<Hint_, NoHint>)
        [[nodiscard]] auto contradiction_or_stop(ProofLogger * const logger, const JustifyUsingRUP<Hint_> & why, const Reason & reason,
            const std::optional<AssertionAnnotation> & fallback = std::nullopt) -> PropagatorState
        {
            return contradiction_or_stop(logger, JustifyUsingRUP{}, reason, rup_hint_annotation(logger, why.hint, fallback));
        }

        template <IntegerVariableIDLike VarType_, typename Hint_>
            requires(! std::same_as<Hint_, NoHint>)
        auto infer_not_in_range(ProofLogger * const logger, const VarType_ & var, Integer lo, Integer hi, const JustifyUsingRUP<Hint_> & why,
            const Reason & reason, const std::optional<AssertionAnnotation> & fallback = std::nullopt) -> void
        {
            infer_not_in_range(logger, var, lo, hi, JustifyUsingRUP{}, reason, rup_hint_annotation(logger, why.hint, fallback));
        }

        template <IntegerVariableIDLike VarType_, typename Emit_, typename Hint_>
        auto infer_less_than(ProofLogger * const logger, const VarType_ & var, Integer value, const JustifyExplicitly<Emit_, Hint_> & why,
            const Reason & reason, const std::optional<AssertionAnnotation> & fallback = std::nullopt) -> void
        {
            auto snapshotted = snapshot_reason(logger, reason, _state);
            track_explicit(logger, _state.infer_less_than(var, value), var < value, why, snapshotted, fallback);
        }

        template <IntegerVariableIDLike VarType_, typename Emit_, typename Hint_>
        auto infer_greater_than_or_equal(ProofLogger * const logger, const VarType_ & var, Integer value, const JustifyExplicitly<Emit_, Hint_> & why,
            const Reason & reason, const std::optional<AssertionAnnotation> & fallback = std::nullopt) -> void
        {
            auto snapshotted = snapshot_reason(logger, reason, _state);
            track_explicit(logger, _state.infer_greater_than_or_equal(var, value), var >= value, why, snapshotted, fallback);
        }

        // Non-throwing counterparts of the JustifyExplicitly infer_not_equal /
        // infer_less_than / infer_greater_than_or_equal: on contradiction they set
        // _contradicted and return false instead of throwing, so the caller bails
        // up its own control flow. [[nodiscard]] makes ignoring the verdict a
        // compile error -- the caller must stop (it cannot safely keep reading
        // state after a failure).
        template <IntegerVariableIDLike VarType_, typename Emit_, typename Hint_>
        [[nodiscard]] auto infer_not_equal_or_stop(ProofLogger * const logger, const VarType_ & var, Integer value,
            const JustifyExplicitly<Emit_, Hint_> & why, const Reason & reason, const std::optional<AssertionAnnotation> & fallback = std::nullopt)
            -> bool
        {
            if (_contradicted) [[unlikely]]
                return false;
            auto snapshotted = snapshot_reason(logger, reason, _state);
            track_explicit(logger, _state.infer_not_equal(var, value), var != value, why, snapshotted, fallback, false);
            return ! _contradicted;
        }

        template <IntegerVariableIDLike VarType_, typename Emit_, typename Hint_>
        [[nodiscard]] auto infer_less_than_or_stop(ProofLogger * const logger, const VarType_ & var, Integer value,
            const JustifyExplicitly<Emit_, Hint_> & why, const Reason & reason, const std::optional<AssertionAnnotation> & fallback = std::nullopt)
            -> bool
        {
            if (_contradicted) [[unlikely]]
                return false;
            auto snapshotted = snapshot_reason(logger, reason, _state);
            track_explicit(logger, _state.infer_less_than(var, value), var < value, why, snapshotted, fallback, false);
            return ! _contradicted;
        }

        template <IntegerVariableIDLike VarType_, typename Emit_, typename Hint_>
        [[nodiscard]] auto infer_greater_than_or_equal_or_stop(ProofLogger * const logger, const VarType_ & var, Integer value,
            const JustifyExplicitly<Emit_, Hint_> & why, const Reason & reason, const std::optional<AssertionAnnotation> & fallback = std::nullopt)
            -> bool
        {
            if (_contradicted) [[unlikely]]
                return false;
            auto snapshotted = snapshot_reason(logger, reason, _state);
            track_explicit(logger, _state.infer_greater_than_or_equal(var, value), var >= value, why, snapshotted, fallback, false);
            return ! _contradicted;
        }

        // Bound-returning counterparts of the two _or_stop methods above: identical
        // except that, having narrowed the bound, they return where it landed rather
        // than a bool, saving the caller a State::bounds() re-read to observe a snap.
        // nullopt == contradicted (the caller must stop), exactly as a false bool did.
        // The resulting bound is read back through State::upper_bound / lower_bound, so
        // it is the updated bound of the side just tightened (upper for less_than,
        // lower for greater_than_or_equal), in var's own frame even when var is a view
        // -- those accessors already map a negating view back, swapping which
        // underlying bound is read, so a view stays invisible to the caller.
        template <IntegerVariableIDLike VarType_, typename Emit_, typename Hint_>
        [[nodiscard]] auto infer_less_than_or_stop_with_updated_bound(ProofLogger * const logger, const VarType_ & var, Integer value,
            const JustifyExplicitly<Emit_, Hint_> & why, const Reason & reason, const std::optional<AssertionAnnotation> & fallback = std::nullopt)
            -> std::optional<Integer>
        {
            if (_contradicted) [[unlikely]]
                return std::nullopt;
            auto snapshotted = snapshot_reason(logger, reason, _state);
            track_explicit(logger, _state.infer_less_than(var, value), var < value, why, snapshotted, fallback, false);
            if (_contradicted) [[unlikely]]
                return std::nullopt;
            return _state.upper_bound(var);
        }

        template <IntegerVariableIDLike VarType_, typename Emit_, typename Hint_>
        [[nodiscard]] auto infer_greater_than_or_equal_or_stop_with_updated_bound(ProofLogger * const logger, const VarType_ & var, Integer value,
            const JustifyExplicitly<Emit_, Hint_> & why, const Reason & reason, const std::optional<AssertionAnnotation> & fallback = std::nullopt)
            -> std::optional<Integer>
        {
            if (_contradicted) [[unlikely]]
                return std::nullopt;
            auto snapshotted = snapshot_reason(logger, reason, _state);
            track_explicit(logger, _state.infer_greater_than_or_equal(var, value), var >= value, why, snapshotted, fallback, false);
            if (_contradicted) [[unlikely]]
                return std::nullopt;
            return _state.lower_bound(var);
        }

        // Non-throwing counterparts on the JustifyUsingRUP path (used by the
        // reified-equals and comparison enforce passes). On contradiction they set
        // _contradicted and return false instead of throwing; [[nodiscard]] forces
        // the caller to bail.
        template <IntegerVariableIDLike VarType_, typename Hint_>
            requires(! std::same_as<Hint_, NoHint>)
        [[nodiscard]] auto infer_not_equal_or_stop(ProofLogger * const logger, const VarType_ & var, Integer value,
            const JustifyUsingRUP<Hint_> & why, const Reason & reason, const std::optional<AssertionAnnotation> & fallback = std::nullopt) -> bool
        {
            if (_contradicted) [[unlikely]]
                return false;
            auto annotation = rup_hint_annotation(logger, why.hint, fallback);
            auto snapshotted = snapshot_reason(logger, reason, _state);
            track(logger, _state.infer_not_equal(var, value), var != value, JustifyUsingRUP{}, snapshotted, annotation, false);
            return ! _contradicted;
        }

        template <IntegerVariableIDLike VarType_, typename Hint_>
            requires(! std::same_as<Hint_, NoHint>)
        [[nodiscard]] auto infer_less_than_or_stop(ProofLogger * const logger, const VarType_ & var, Integer value,
            const JustifyUsingRUP<Hint_> & why, const Reason & reason, const std::optional<AssertionAnnotation> & fallback = std::nullopt) -> bool
        {
            if (_contradicted) [[unlikely]]
                return false;
            auto annotation = rup_hint_annotation(logger, why.hint, fallback);
            auto snapshotted = snapshot_reason(logger, reason, _state);
            track(logger, _state.infer_less_than(var, value), var < value, JustifyUsingRUP{}, snapshotted, annotation, false);
            return ! _contradicted;
        }

        template <IntegerVariableIDLike VarType_, typename Hint_>
            requires(! std::same_as<Hint_, NoHint>)
        [[nodiscard]] auto infer_greater_than_or_equal_or_stop(ProofLogger * const logger, const VarType_ & var, Integer value,
            const JustifyUsingRUP<Hint_> & why, const Reason & reason, const std::optional<AssertionAnnotation> & fallback = std::nullopt) -> bool
        {
            if (_contradicted) [[unlikely]]
                return false;
            auto annotation = rup_hint_annotation(logger, why.hint, fallback);
            auto snapshotted = snapshot_reason(logger, reason, _state);
            track(logger, _state.infer_greater_than_or_equal(var, value), var >= value, JustifyUsingRUP{}, snapshotted, annotation, false);
            return ! _contradicted;
        }

        template <IntegerVariableIDLike VarType_, typename Emit_, typename Hint_>
        auto infer_not_in_range(ProofLogger * const logger, const VarType_ & var, Integer lo, Integer hi, const JustifyExplicitly<Emit_, Hint_> & why,
            const Reason & reason, const std::optional<AssertionAnnotation> & fallback = std::nullopt) -> void
        {
            if (lo > hi)
                return;
            auto snapshotted = snapshot_reason(logger, reason, _state);
            track_explicit(logger, _state.infer_not_in_range(var, lo, hi), not_in_range(var, lo, hi), why, snapshotted, fallback);
        }

        [[noreturn]] auto contradiction(ProofLogger * const logger, const Justification & why, const Reason & reason,
            const std::optional<AssertionAnnotation> & assertion_hints = std::nullopt) -> void
        {
            _last_contradiction_reason = reason;
            // No domain change happens here, so the reason materialises against
            // the current state directly (the eager/lazy timing distinction only
            // matters when there is an inference to straddle).
            if constexpr (Actual_::materialises_reasons)
                if (logger)
                    logger->infer(FalseLiteral{}, why, materialise(reason, _state), assertion_hints);
            throw TrackedPropagationFailed{};
        }

        /**
         * \brief Non-throwing counterpart of contradiction(), for the propagators
         * that fail often enough for the unwind to be their dominant cost.
         *
         * Everything up to the failure signal is identical --- the reason is
         * stashed for the conflict observers, the justification is logged --- but
         * instead of unwinding with TrackedPropagationFailed this sets the same
         * _contradicted flag the infer_*_or_stop family sets and hands back the
         * PropagatorState for the caller to return immediately:
         *
         *     return inference.contradiction_or_stop(logger, JustifyUsingRUP{hint}, reason);
         *
         * The propagation loop tests tracker.contradicted() as soon as the
         * propagator returns and does everything the catch clause does (the
         * counters, the conflict observers), so the two paths differ only in
         * mechanism. The returned state is not otherwise used --- a contradicted
         * run's PropagatorState is never examined --- so the value is
         * DisableUntilBacktrack only because that is the honest thing to say.
         *
         * [[nodiscard]] because a caller that drops it carries on reading and
         * inferring against a contradicted state. See issue #820 for what this is
         * worth: a throw and unwind is ~1.6 us, against ~15 ns for a propagator
         * wake, so it is only worth converting a propagator that contradicts in
         * bulk. The JustifyExplicitly overload below is the same for an explicit
         * justification.
         */
        [[nodiscard]] auto contradiction_or_stop(ProofLogger * const logger, const Justification & why, const Reason & reason,
            const std::optional<AssertionAnnotation> & assertion_hints = std::nullopt) -> PropagatorState
        {
            _last_contradiction_reason = reason;
            if constexpr (Actual_::materialises_reasons)
                if (logger)
                    logger->infer(FalseLiteral{}, why, materialise(reason, _state), assertion_hints);
            _contradicted = true;
            return PropagatorState::DisableUntilBacktrack;
        }

        template <typename Emit_, typename Hint_>
        [[nodiscard]] auto contradiction_or_stop(ProofLogger * const logger, const JustifyExplicitly<Emit_, Hint_> & why, const Reason & reason,
            const std::optional<AssertionAnnotation> & fallback = std::nullopt) -> PropagatorState
        {
            _last_contradiction_reason = reason;
            if constexpr (Actual_::materialises_reasons)
                if (logger)
                    infer_explicitly(*logger, FalseLiteral{}, why.emit, why.then_rup, materialise(reason, _state), why.hint, fallback);
            _contradicted = true;
            return PropagatorState::DisableUntilBacktrack;
        }

        template <IntegerVariableIDLike VarType_>
        auto infer(ProofLogger * const logger, const VariableConditionFrom<VarType_> & lit, const Justification & why, const Reason & reason,
            const std::optional<AssertionAnnotation> & assertion_hints = std::nullopt) -> void
        {
            auto snapshotted = snapshot_reason(logger, reason, _state);
            track(logger, _state.infer(lit), lit, why, snapshotted, assertion_hints);
        }

        template <IntegerVariableIDLike VarType_>
        auto infer_equal(ProofLogger * const logger, const VarType_ & var, Integer value, const Justification & why, const Reason & reason,
            const std::optional<AssertionAnnotation> & assertion_hints = std::nullopt) -> void
        {
            auto snapshotted = snapshot_reason(logger, reason, _state);
            track(logger, _state.infer_equal(var, value), var == value, why, snapshotted, assertion_hints);
        }

        template <IntegerVariableIDLike VarType_>
        auto infer_not_equal(ProofLogger * const logger, const VarType_ & var, Integer value, const Justification & why, const Reason & reason,
            const std::optional<AssertionAnnotation> & assertion_hints = std::nullopt) -> void
        {
            auto snapshotted = snapshot_reason(logger, reason, _state);
            track(logger, _state.infer_not_equal(var, value), var != value, why, snapshotted, assertion_hints);
        }

        template <IntegerVariableIDLike VarType_>
        auto infer_less_than(ProofLogger * const logger, const VarType_ & var, Integer value, const Justification & why, const Reason & reason,
            const std::optional<AssertionAnnotation> & assertion_hints = std::nullopt) -> void
        {
            auto snapshotted = snapshot_reason(logger, reason, _state);
            track(logger, _state.infer_less_than(var, value), var < value, why, snapshotted, assertion_hints);
        }

        template <IntegerVariableIDLike VarType_>
        auto infer_greater_than_or_equal(ProofLogger * const logger, const VarType_ & var, Integer value, const Justification & why,
            const Reason & reason, const std::optional<AssertionAnnotation> & assertion_hints = std::nullopt) -> void
        {
            auto snapshotted = snapshot_reason(logger, reason, _state);
            track(logger, _state.infer_greater_than_or_equal(var, value), var >= value, why, snapshotted, assertion_hints);
        }

        template <IntegerVariableIDLike VarType_>
        auto infer_not_in_range(ProofLogger * const logger, const VarType_ & var, Integer lo, Integer hi, const Justification & why,
            const Reason & reason, const std::optional<AssertionAnnotation> & assertion_hints = std::nullopt) -> void
        {
            // The conclusion is the ordinary range condition; the state update
            // batches the whole removal into one erase_range pass.
            if (lo > hi)
                return;
            auto snapshotted = snapshot_reason(logger, reason, _state);
            track(logger, _state.infer_not_in_range(var, lo, hi), not_in_range(var, lo, hi), why, snapshotted, assertion_hints);
        }

        auto infer_all(ProofLogger * const logger, const std::vector<Literal> & lits, const Justification & why, const Reason & reason,
            const std::optional<AssertionAnnotation> & assertion_hints = std::nullopt) -> void
        {
            // The plain justifications (RUP / assert / none) carry no shared
            // scaffolding to batch, so infer each literal in turn. The
            // explicit-steps batching (enter one temporary level, emit the
            // scaffolding once, RUP each inference under it) lives on the
            // JustifyExplicitly infer_all overload below.
            auto snapshotted = snapshot_reason(logger, reason, _state);
            for (const auto & lit : lits)
                track(logger, _state.infer(lit), lit, why, snapshotted, assertion_hints);
        }

        // The JustifyExplicitly counterpart of infer_all. A JustifyExplicitly handed
        // to infer_all is *one* justification for the whole batch, not one repeated
        // per literal: the emit callable is never told which literal it is
        // justifying, so it cannot behave per-literal even if it wanted to, and
        // re-running it would only re-emit the same lines. So whenever proofs are on
        // and nothing is being asserted, the steps are emitted exactly once, under a
        // single temporary level, and then each literal is applied. What a literal
        // needs after the steps is what ThenRUP says:
        //
        //   - ThenRUP::Yes: the steps are shared scaffolding, so each literal is
        //     RUPped under the reason, inside the temporary bracket the scaffolding
        //     lives in;
        //   - ThenRUP::No: the steps conclude the inference themselves, which for a
        //     batch means they must derive *every* literal in it, at
        //     ProofLevel::Current so the conclusions outlive the bracket. Nothing
        //     further is logged per literal, so the scaffolding can be forgotten
        //     before the domain updates are applied -- which also means a
        //     contradiction unwinding out of one of them cannot strand the level.
        //
        // Either way the reason is materialised once, before any of the inferences:
        // an eager reason is a pre-inference snapshot regardless, but a lazy one is
        // pinned here rather than re-evaluated against each intermediate state.
        //
        // In assertion mode there is nothing to batch -- no steps are emitted, and
        // every literal must carry its own assertion and hint -- so that falls
        // through to the per-literal path below, as does the proofs-off tracker.
        template <typename Emit_, typename Hint_>
        auto infer_all(ProofLogger * const logger, const std::vector<Literal> & lits, const JustifyExplicitly<Emit_, Hint_> & why,
            const Reason & reason, const std::optional<AssertionAnnotation> & fallback = std::nullopt) -> void
        {
            if constexpr (Actual_::materialises_reasons) {
                if (logger && logger->get_assertion_level() == AssertionLevel::Off) {
                    auto any_will_fire = false;
                    for (const auto & lit : lits)
                        if (! _state.literal_is_entailed(lit)) {
                            any_will_fire = true;
                            break;
                        }
                    if (! any_will_fire)
                        return;

                    // One list of hints cannot serve a batch: each literal's RUP
                    // needs its own (its own atom's definition, at least).
                    static_assert(! emit_returns_rup_hints<Emit_>, "infer_all cannot use an emit that returns hints for one closing RUP");
                    auto snapshotted = snapshot_reason(logger, reason, _state);
                    ReasonLiterals scratch;
                    auto t = logger->temporary_proof_level();
                    emit_explicit_steps(*logger, why.emit, snapshotted.materialised(_state, scratch));
                    if (why.then_rup == ThenRUP::Yes) {
                        // One of these inferences can wipe a domain, and a
                        // contradiction unwinds out of track() -- so the forget has to
                        // happen on the way out as well. The temporary level is this
                        // function's to close: whoever catches TrackedPropagationFailed
                        // is several frames up with no idea a level was opened here,
                        // and the backtrack that follows forgets the *search* level,
                        // which is one shallower than this one. Stranding it is not
                        // unsound -- nothing references the scaffolding once the steps
                        // are emitted, and the lines are swept by whichever forget of
                        // this level comes next -- but "the code that opens a temporary
                        // level closes it" is the invariant the emit-then-forget
                        // pattern rests on, and the single-literal path
                        // (infer_explicitly) has always closed before it throws.
                        try {
                            // These need the steps, which are not in the constraint's group.
                            ProofLogger::ReasoningForConstraint unhinted{logger, nullptr};
                            for (const auto & lit : lits)
                                track(logger, _state.infer(lit), lit, JustifyUsingRUP{}, snapshotted);
                        }
                        catch (const TrackedPropagationFailed &) {
                            logger->forget_proof_level(t);
                            throw;
                        }
                        logger->forget_proof_level(t);
                    }
                    else {
                        logger->forget_proof_level(t);
                        for (const auto & lit : lits)
                            track(logger, _state.infer(lit), lit, NoJustificationNeeded{}, snapshotted);
                    }
                    return;
                }
            }

            auto snapshotted = snapshot_reason(logger, reason, _state);
            for (const auto & lit : lits)
                track_explicit(logger, _state.infer(lit), lit, why, snapshotted, fallback);
        }

        // Yields this round's inferences in the order they were made (oldest first). The
        // propagation queue replays them to wake the next round's propagators, so this order
        // is the order in which a variable's changes re-trigger its propagators: oldest-first
        // keeps that requeue properly FIFO (matching the FIFO drain), rather than the reverse
        // (newest-first) order, which made the requeue effectively LIFO within a round.
        auto each_inference() const -> std::generator<std::pair<SimpleIntegerVariableID, Inference>>
        {
            return [](const auto & inferences) -> std::generator<std::pair<SimpleIntegerVariableID, Inference>> {
                for (const auto & [var, inf] : inferences)
                    co_yield std::pair{var, inf};
            }(_inferences);
        }

        // How many firing inferences have been recorded since the last reset().
        // Unlike the destructive progress-flag reads below, this is a
        // non-destructive read: the propagation queue brackets each propagator
        // run with it to attribute the run's (contiguous) inference range back
        // to that propagator, and nested helpers use it for change detection
        // without stealing anyone else's flag (see propagate_linear).
        [[nodiscard]] auto count_inferences() const -> std::size_t
        {
            return _inferences.size();
        }

        auto reset() -> void
        {
            _inferences.clear();
            _made_progress_since_last_check = false;
            _did_anything_since_last_call_by_propagation_queue = false;
        }

        auto did_anything_since_last_call_by_propagation_queue() -> bool
        {
            return std::exchange(_did_anything_since_last_call_by_propagation_queue, false);
        }

        // Has this propagator inferred anything (or hit a contradiction) since
        // its current run began, or since it last asked? A destructive read:
        // asking clears the flag, so consecutive checks partition the run into
        // windows. The propagation queue clears the flag before every run (via
        // begin_propagator_run), so the first check never reports another
        // propagator's leftovers -- everything the flag says is the caller's
        // own work. There is only one flag per run, though: a helper that
        // consumes it steals the edge from a check loop further up the same
        // call stack, so a helper that may run under someone else's loop must
        // bracket with count_inferences() instead (see propagate_linear).
        [[nodiscard]] auto made_progress_since_last_check() -> bool
        {
            return std::exchange(_made_progress_since_last_check, false);
        }

        // Called by the propagation queue before each propagator run (including
        // an idempotence-recheck re-run), so made_progress_since_last_check()
        // starts every run with a clean window.
        auto begin_propagator_run() -> void
        {
            _made_progress_since_last_check = false;
        }
    };

    class SimpleInferenceTracker : public InferenceTrackerBase<SimpleInferenceTracker>
    {
    public:
        using InferenceTrackerBase::InferenceTrackerBase;

        // Proofs-off tracker: it never materialises a reason, so the base infer()
        // path skips snapshot_reason and every proof-only block compiles out.
        static constexpr bool materialises_reasons = false;

        auto track_impl(ProofLogger * const, const Inference inf, const Literal & lit, const Justification &, const SnapshottedReason &,
            const std::optional<AssertionAnnotation> &, bool do_throw = true) -> void
        {
            switch (inf) {
            case Inference::NoChange: break;

            case Inference::InteriorValuesChanged:
            case Inference::BoundsChanged:
            case Inference::Instantiated:
                overloaded{
                    [&](const TrueLiteral &) {},  //
                    [&](const FalseLiteral &) {}, //
                    [&](const IntegerVariableCondition & cond) {
                        overloaded{
                            [&](const ConstantIntegerVariableID &) {},                                                       //
                            [&](const SimpleIntegerVariableID & var) { _inferences.emplace_back(var, inf); },                //
                            [&](const ViewOfIntegerVariableID & var) { _inferences.emplace_back(var.actual_variable, inf); } //
                        }
                            .visit(cond.var);
                    } //
                }
                    .visit(lit);

                _did_anything_since_last_call_by_propagation_queue = true;
                _made_progress_since_last_check = true;
                break;

            [[unlikely]] case Inference::Contradiction:
                _did_anything_since_last_call_by_propagation_queue = true;
                _made_progress_since_last_check = true;
                _contradicted = true;
                if (do_throw)
                    throw TrackedPropagationFailed{};
                break;
            }
        }
    };

    class EagerProofLoggingInferenceTracker : public InferenceTrackerBase<EagerProofLoggingInferenceTracker>
    {
    public:
        using InferenceTrackerBase::InferenceTrackerBase;

        static constexpr bool materialises_reasons = true;

        auto track_impl(ProofLogger * const logger, const Inference inf, const Literal & lit, const Justification & just,
            const SnapshottedReason & reason, const std::optional<AssertionAnnotation> & assertion_hints = std::nullopt, bool do_throw = true) -> void
        {
            switch (inf) {
            case Inference::NoChange: break;

            case Inference::InteriorValuesChanged:
            case Inference::BoundsChanged:
            case Inference::Instantiated:
                if (logger) {
                    // The snapshot pinned the timing: eager kinds carry literals
                    // taken pre-inference, Lazy kinds stay declarative and
                    // materialise here against the now-current state.
                    ReasonLiterals scratch;
                    logger->infer(lit, just, reason.materialised(_state, scratch), assertion_hints);
                }

                overloaded{
                    [&](const TrueLiteral &) {},  //
                    [&](const FalseLiteral &) {}, //
                    [&](const IntegerVariableCondition & cond) {
                        overloaded{
                            [&](const ConstantIntegerVariableID &) {},                                                       //
                            [&](const SimpleIntegerVariableID & var) { _inferences.emplace_back(var, inf); },                //
                            [&](const ViewOfIntegerVariableID & var) { _inferences.emplace_back(var.actual_variable, inf); } //
                        }
                            .visit(cond.var);
                    } //
                }
                    .visit(lit);

                _did_anything_since_last_call_by_propagation_queue = true;
                _made_progress_since_last_check = true;
                break;

            [[unlikely]] case Inference::Contradiction:
                if (logger) {
                    ReasonLiterals scratch;
                    logger->infer(lit, just, reason.materialised(_state, scratch), assertion_hints);
                }
                _did_anything_since_last_call_by_propagation_queue = true;
                _made_progress_since_last_check = true;
                _contradicted = true;
                if (do_throw)
                    throw TrackedPropagationFailed{};
                break;
            }
        }
    };
}

#endif
