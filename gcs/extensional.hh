#ifndef GLASGOW_CONSTRAINT_SOLVER_GUARD_GCS_EXTENSIONAL_HH
#define GLASGOW_CONSTRAINT_SOLVER_GUARD_GCS_EXTENSIONAL_HH

#include <gcs/array_param.hh>
#include <gcs/integer.hh>

#include <memory>
#include <variant>
#include <vector>

namespace gcs
{
    /**
     * \defgroup Extensional Extensional constraints
     */

    /**
     * \brief Simple tuples that are just Integers.
     *
     * \sa gcs::innards::propagate_extensional()
     * \sa gcs::WildcardTuples
     * \sa gcs::Table
     * \ingroup Extensional
     */
    using SimpleTuples = std::vector<std::vector<Integer>>;

    /**
     * \brief SimpleTuples but shared data (must be immutable).
     * \sa gcs::innards::propagate_extensional()
     * \sa gcs::WildcardTuples
     * \sa gcs::Table
     * \ingroup Extensional
     */
    using SharedSimpleTuples = std::shared_ptr<const SimpleTuples>;

    /**
     * \brief Wildcard for innards::ExtensionalData.
     *
     * \sa IntegerOrWildcard
     * \sa WildcardTuples
     * \sa ExtensionalData
     * \sa gcs::Table
     * \ingroup Extensional
     */
    struct Wildcard
    {
    };

    /**
     * \brief A tuple entry which is either an Integer or a wildcard.
     *
     * \sa Wildcard
     * \sa WildcardTuples
     * \sa ExtensionalData
     * \sa gcs::Table
     * \ingroup Extensional
     */
    using IntegerOrWildcard = std::variant<Integer, Wildcard>;

    /**
     * \brief Tuples that can contain wildcards.
     *
     * \sa gcs::innards::propagate_extensional()
     * \sa gcs::SimpleTuples
     * \sa gcs::Table
     * \ingroup Extensional
     */
    using WildcardTuples = std::vector<std::vector<IntegerOrWildcard>>;

    /**
     * \brief SimpleTuples but shared data (must be immutable).
     * \sa gcs::innards::propagate_extensional()
     * \sa gcs::WildcardTuples
     * \sa gcs::Table
     * \ingroup Extensional
     */
    using SharedWildcardTuples = std::shared_ptr<const WildcardTuples>;

    /**
     * \brief Tuples for extensional constraints.
     *
     * \sa ExtensionalData
     * \sa gcs::innards::propagate_extensional()
     * \sa gcs::Table
     * \ingroup Extensional
     */
    using ExtensionalTuples = std::variant<ArrayParam<SimpleTuples>, ArrayParam<WildcardTuples>>;

    /**
     * \brief Tags for the algorithms gcs::Table can propagate with.
     *
     * \ingroup Extensional
     */
    namespace table
    {
        /**
         * \brief Run table::CompactTable from the call where building its masks
         * costs no more than the work table::LiveSet may have had to do so far,
         * and table::LiveSet until then. For most tables that is the first call.
         * A table too small to gain from masks stays with table::LiveSet
         * throughout.
         *
         * The default.
         *
         * \ingroup Extensional
         */
        struct Auto final
        {
        };

        /**
         * \brief Keep the still-selectable tuples in a sparse set, and re-test
         * each of them against the current domains on every wake. Costs what is
         * live.
         *
         * \ingroup Extensional
         */
        struct LiveSet final
        {
        };

        /**
         * \brief Keep them in a bitset with a support mask per (position, value),
         * and take out the tuples that used a value as it goes. Costs what
         * changed, which on a large table is far less -- but it builds and holds
         * the masks, so a table that is woken only a handful of times pays for
         * something it never uses.
         *
         * Forced from the first call whatever the table looks like, where
         * table::Auto weighs the cost first: this is the setting to benchmark
         * Auto against, not the one to ship.
         *
         * \ingroup Extensional
         */
        struct CompactTable final
        {
        };
    }

    /**
     * \brief The propagation algorithms supported by gcs::Table: table::Auto (the
     * default), table::LiveSet or table::CompactTable. Requesting anything else is
     * a compile-time error, and the choice never changes the constraint's meaning,
     * its search tree, or its proof -- all three make exactly the same inferences
     * in the same order.
     *
     * \ingroup Extensional
     */
    using TableAlgorithm = std::variant<table::Auto, table::LiveSet, table::CompactTable>;
}

#endif
