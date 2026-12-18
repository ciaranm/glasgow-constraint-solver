// Resource-constrained project scheduling (RCPSP) example for the Glasgow
// Constraint Solver.
//
// A project is a set of tasks, each with a duration and a demand on each of a
// number of renewable resources, together with precedences saying that one task
// must finish before another starts. Some of the tasks also need a single
// machine that can only do one thing at a time. The goal is to schedule every
// task so that no resource is ever oversubscribed, and the makespan -- the time
// at which the last task finishes -- is as small as possible.
//
// The model is the textbook one: an integer start-time variable per task, one
// Cumulative per renewable resource, one Disjunctive over the tasks that need
// the machine, and a LinearGreaterThanEqual per precedence. The shape follows
// the MiniZinc Challenge 2024 aircraft-disassembly model, which posts two
// cumulative and one disjunctive over a start-time array; this example is a
// self-contained random-instance version of that shape rather than a port of it.
//
// Three variants:
//
//   * by default, minimise the makespan, which under --prove produces a BOUNDS
//     proof;
//   * with --deadline N, ask instead whether any schedule finishes by time N,
//     which under --prove produces an UNSATISFIABLE proof when it does not;
//   * with --all, enumerate every feasible schedule instead of optimising.
//
// The machine is a control pair: --machine picks between the Disjunctive
// global (the default), the same relation as a Cumulative of capacity one, and
// the textbook pairwise-reified decomposition. All three say exactly the same
// thing about the schedule, so they differ only in propagation strength and in
// the shape of the proof.
//
// Instances are generated from --size and --seed, so no data file is needed;
// see rcpsp_instance.hh. Scale up with --size (more tasks), --max-duration
// (longer time horizon, so larger start-time domains) and --resources.
//
// Inferred resources, and the makespan bound they carry
// -----------------------------------------------------
//
// --infer-disjunctive and --infer-cumulative run the two presolvers that read
// implied resources off the posted ones: cliques of tasks no single resource
// can hold pairwise, and cover inequalities lifted to non-unit heights. Each
// posts a derived Cumulative, adding nothing to the model.
//
// What such a constraint is worth is energy, and energy is a bound on the
// makespan: its tasks need a fixed number of resource-units out of something
// that supplies so many per time step. --infer-makespan-bound, on by default,
// has that bound *derived* rather than only reported, by naming the makespan
// variable to the presolvers. It is only a bound if the model says every task
// finishes by it, so the derivation sums the model's own
// `start + duration <= makespan` rows --- which exist under --variant=decomposed
// and --variant=presolved and not under --variant=global, where the whole
// temporal network is one propagator instead.
//
// --mutate-makespan-bound claims one more than the energy supports, which VeriPB
// must refuse. See dev_docs/certified-makespan-bounds.md.
//
// RCPSP/max
// ---------
//
// With --max-lag-density, the generator also lays *maximum* time lags on the
// precedence network: S_j - S_i <= L(i, j) + slack, where L is the longest path
// the precedences already force between the pair. A maximum lag is a backward
// arc of negative weight, so the network of lags acquires cycles, and a
// near-tight cycle is infeasible-or-nearly-so in a way per-constraint bounds
// propagation can only find by crawling. That is RCPSP/max, and it is the
// family a global difference-logic propagator is expected to win on;
// --infeasible closes a negative cycle of weight -1 outright.
//
// --file reads a real single-mode RCPSP/max instance in ProGen/max .sch format
// (the UBO, CD and SM sets), whose arcs are all generalised lags.
//
// Every time lag is a difference constraint, S_i - S_j <= -d, and so is each
// "the makespan is at least this task's end" bound. model_edges() below builds
// all of them as one list, in posting order, so that a later --variant flag can
// hand exactly that list to one global propagator instead.
//
// Maximum lags are off by default, and the generator's maximum-lag stage draws
// no random numbers at all when they are: this example is part of the proof
// benchmark set (issues #632, #633), so every pre-existing --size/--seed
// instance, its horizon, and its posting order all have to stay put.
//
// The horizon is the makespan of a greedy serial schedule, which is a feasible
// schedule and so a valid upper bound on the optimum. Together with the
// precedence-only earliest start times and tails, that gives each start
// variable an initial domain that is a genuine relaxation of the problem, which
// is what keeps the proof's time-indexed encoding of Cumulative to a sensible
// size. The greedy schedule is checked from scratch by is_feasible() before its
// makespan is used, so a bug in the heuristic cannot quietly cut off the
// optimum.
//
// With maximum lags that check is what does the work: the greedy schedule does
// not know about them, so one that violates a lag is rejected and the horizon
// falls back to rcpsp::default_horizon. That fallback is a proven bound only
// when there are no maximum lags --- RCPSP/max feasibility is NP-hard, so there
// is no cheap valid horizon, and --horizon is there to set one by hand.

#include <gcs/constraints/comparison.hh>
#include <gcs/constraints/cumulative.hh>
#include <gcs/constraints/difference.hh>
#include <gcs/constraints/disjunctive.hh>
#include <gcs/constraints/element.hh>
#include <gcs/constraints/equals.hh>
#include <gcs/constraints/linear.hh>
#include <gcs/presolvers/cumulative_strengthening/cumulative_strengthening.hh>
#include <gcs/presolvers/difference_logic.hh>
#include <gcs/presolvers/inferred_cumulative/inferred_cumulative.hh>
#include <gcs/presolvers/inferred_disjunctive/inferred_disjunctive.hh>
#include <gcs/problem.hh>
#include <gcs/search_heuristics.hh>
#include <gcs/solve.hh>

#include <examples/benchmark_cli.hh>
#include <examples/rcpsp/rcpsp_instance.hh>

#include <algorithm>
#include <cstddef>
#include <cstdlib>
#include <exception>
#include <iostream>
#include <map>
#include <memory>
#include <optional>
#include <string>
#include <utility>
#include <vector>

#include <cxxopts.hpp>

#include <version>

#if defined(__cpp_lib_print) && defined(__cpp_lib_format)
#include <print>
#else
#include <fmt/core.h>
#include <fmt/ostream.h>
#include <fmt/ranges.h>
#endif

using namespace gcs;

using std::cerr;
using std::cout;
using std::make_optional;
using std::map;
using std::max;
using std::min;
using std::nullopt;
using std::optional;
using std::pair;
using std::string;
using std::to_string;
using std::vector;

#if defined(__cpp_lib_print) && defined(__cpp_lib_format)
using std::print;
using std::println;
#else
using fmt::print;
using fmt::println;
#endif

namespace
{
    // Build the variable ordering named by --branch, over the start variables
    // followed by the makespan.
    auto variable_order_from_string(const string & spec, const vector<IntegerVariableID> & vars) -> optional<BranchVariableHeuristic>
    {
        if (spec == "in-order")
            return variable_order::in_order(vars);
        if (spec == "dom-then-deg")
            return variable_order::dom_then_deg(vars);
        if (spec == "dom-wdeg")
            return variable_order::dom_wdeg(vars);
        if (spec.starts_with("dom-wdeg:")) {
            auto scheme = bench::scheme_from_string(spec.substr(spec.find(':') + 1));
            if (! scheme)
                return nullopt;
            return variable_order::dom_wdeg(vars, *scheme);
        }
        return nullopt;
    }

    // Build the value ordering named by --value-order. Splitting is the
    // interesting one for scheduling: a start-time domain over a long horizon
    // is bisected rather than enumerated.
    auto value_order_from_string(const string & spec) -> optional<BranchValueGenerator>
    {
        if (spec == "smallest")
            return value_order::smallest_first();
        if (spec == "split")
            return value_order::split_smallest_first();
        return nullopt;
    }

    auto print_instance(const rcpsp::Instance & inst) -> void
    {
        vector<char> needs_machine(inst.n_tasks, 0);
        for (auto & i : inst.machine_tasks)
            needs_machine[i] = 1;

        println("tasks:");
        for (int i = 0; i < inst.n_tasks; ++i) {
            print("  task {}: duration {}", i, inst.durations[i]);
            for (std::size_t r = 0; r < inst.capacities.size(); ++r)
                print(" resource{}={}", r, inst.demands[r][i]);
            println("{}", needs_machine[i] ? " machine" : "");
        }
        print("capacities:");
        for (auto & c : inst.capacities)
            print(" {}", c);
        println("");
        print("precedences:");
        for (const auto & [i, j] : inst.precedences)
            print(" {}->{}", i, j);
        println("");
        if (! inst.lags.empty()) {
            print("lags:");
            for (const auto & l : inst.lags)
                print(" {}->{}[{}]", l.from, l.to, l.d);
            println("");
        }
        print("machine tasks:");
        for (auto & i : inst.machine_tasks)
            print(" {}", i);
        println("");
    }

    // One difference constraint, s_from + d <= s_to, over the model's variables
    // rather than over task indices, so that the makespan bounds are the same
    // kind of thing as the time lags.
    struct ModelEdge
    {
        IntegerVariableID from;
        IntegerVariableID to;
        Integer d;

        // Set only for the pairwise machine decomposition under
        // --machine=difference, where each disjunct holds only under its
        // ordering Boolean. The temporal network's edges are unconditional.
        std::optional<IntegerVariableCondition> cond = nullopt;
    };

    // How the temporal network reaches the solver. All three say exactly the
    // same thing, over the same edges in the same order.
    enum struct Variant
    {
        Decomposed, ///< One two-term LinearGreaterThanEqual per edge.
        Presolved,  ///< As Decomposed, plus the DifferenceLogic presolver, which lifts them back.
        Global      ///< The whole network as one DifferenceConstraints.
    };

    auto variant_from_string(const string & spec) -> optional<Variant>
    {
        if (spec == "decomposed")
            return Variant::Decomposed;
        if (spec == "presolved")
            return Variant::Presolved;
        if (spec == "global")
            return Variant::Global;
        return nullopt;
    }

    // Every difference constraint in the model, in one list and in posting
    // order: the plain precedences, then any generalised lags, then the
    // makespan bounds. Building the list separately from posting it is what
    // lets a later --variant hand the identical edge set, in the identical
    // order, to a single global propagator instead of to one linear each.
    [[nodiscard]] auto model_edges(const rcpsp::Instance & inst, const vector<IntegerVariableID> & starts, IntegerVariableID makespan)
        -> vector<ModelEdge>
    {
        vector<ModelEdge> edges;
        edges.reserve(inst.precedences.size() + inst.lags.size() + starts.size());

        // A precedence is finish-to-start: task i must be over before j starts.
        for (const auto & [i, j] : inst.precedences)
            edges.push_back(ModelEdge{starts[static_cast<std::size_t>(i)], starts[static_cast<std::size_t>(j)], inst.durations[i]});

        for (const auto & l : inst.lags)
            edges.push_back(ModelEdge{starts[static_cast<std::size_t>(l.from)], starts[static_cast<std::size_t>(l.to)], l.d});

        // The makespan is at least where each task ends.
        for (std::size_t i = 0; i < starts.size(); ++i)
            edges.push_back(ModelEdge{starts[i], makespan, inst.durations[i]});

        return edges;
    }
}

auto main(int argc, char * argv[]) -> int
{
    cxxopts::Options options("RCPSP");
    cxxopts::ParseResult options_vars;

    try {
        options.add_options("Program")                                            //
            ("help", "Display help information")                                  //
            ("prove", "Create a proof")                                           //
            ("proof-files-basename", "Basename for the .opb and .pbp files",      //
                cxxopts::value<string>()->default_value("rcpsp"))                 //
            ("stats", "Print full solve statistics")                              //
            ("timeout", "Abort the solve after this many seconds (0 = no limit)", //
                cxxopts::value<double>()->default_value("0"))                     //
            ("node-limit",
                "Stop the search once it has taken this many branches, failed ones included (0 = no limit). Unlike --timeout this is "
                "deterministic: the same limit explores the same tree on every machine, with or without --prove",
                cxxopts::value<unsigned long long>()->default_value("0")) //
            ;

        options.add_options("Instance")                                                                      //
            ("size", "Number of tasks", cxxopts::value<int>()->default_value("8"))                           //
            ("seed", "Seed for instance generation", cxxopts::value<unsigned>()->default_value("0"))         //
            ("resources", "Number of renewable resources, each posted as a Cumulative",                      //
                cxxopts::value<int>()->default_value("2"))                                                   //
            ("capacity", "Capacity of each renewable resource", cxxopts::value<int>()->default_value("5"))   //
            ("max-duration", "Longest task duration; also scales the time horizon",                          //
                cxxopts::value<int>()->default_value("4"))                                                   //
            ("max-demand", "Largest demand a task can place on a resource, zero meaning it does not use it", //
                cxxopts::value<int>()->default_value("3"))                                                   //
            ("density",
                "Probability of a precedence between two tasks close together in the topological "       //
                "order",                                                                                 //
                cxxopts::value<double>()->default_value("0.3"))                                          //
            ("machine-fraction", "Probability that a task also needs the unary machine",                 //
                cxxopts::value<double>()->default_value("0.35"))                                         //
            ("print-instance", "Print the generated instance before solving")                            //
            ("infer-disjunctive",                                                                        //
                "Run the InferredDisjunctive presolver, which looks for cliques of tasks that no "       //
                "single resource can hold pairwise and posts each as a derived capacity-one Cumulative", //
                cxxopts::value<bool>()->default_value("false"))                                          //
            ("infer-disjunctive-candidates",                                                             //
                "Cap how many candidate pairs the clique search grows (Sidorov's N_cover)",              //
                cxxopts::value<std::size_t>()->default_value("100"))                                     //
            ("infer-disjunctive-posted",                                                                 //
                "Cap how many cliques are posted (Sidorov's N_out)",                                     //
                cxxopts::value<std::size_t>()->default_value("5"))                                       //
            ("infer-disjunctive-min-clique-size",                                                        //
                "Smallest clique worth posting; two makes every conflicting pair a candidate, which "    //
                "is what Sidorov's binary covers are",                                                   //
                cxxopts::value<std::size_t>()->default_value("3"))                                       //
            ("cumulative-strengthening",
                "Run the CumulativeStrengthening presolver, which derives a Cumulative of lower "
                "capacity from each posted one whose capacity is not a reachable sum of heights, "
                "certified by subset-sum strengthening (dev_docs/cumulative-strengthening.md)",
                cxxopts::value<bool>()->default_value("false"))                                          //
            ("infer-cumulative",                                                                         //
                "Run the InferredCumulative presolver, which lifts cover inequalities over the "         //
                "resources' capacity rows into implied Cumulatives with non-unit heights",               //
                cxxopts::value<bool>()->default_value("false"))                                          //
            ("infer-cumulative-covers",                                                                  //
                "Cap how many covers are grown and lifted (Sidorov's N_cover)",                          //
                cxxopts::value<std::size_t>()->default_value("100"))                                     //
            ("infer-cumulative-posted",                                                                  //
                "Cap how many lifted cuts are posted (Sidorov's N_out)",                                 //
                cxxopts::value<std::size_t>()->default_value("5"))                                       //
            ("infer-cumulative-lifting-calls",                                                           //
                "Cap how many lifting subproblems are solved (Sidorov's N_calls)",                       //
                cxxopts::value<std::size_t>()->default_value("20000"))                                   //
            ("cumulative-elastic-overload",                                                              //
                "Cap what the overload check's window supplies at each time point by what the tasks "    //
                "there could take, rather than charging it capacity x width in bulk (TTHE-OC)",          //
                cxxopts::value<bool>()->default_value("false"))                                          //
            ("cumulative-knapsack-overload",                                                             //
                "Cap the same per-time-point supply by the largest total those heights can actually "    //
                "reach (KAOC). Implies --cumulative-elastic-overload, which it dominates",               //
                cxxopts::value<bool>()->default_value("false"))                                          //
            ("cumulative-edge-finding",                                                                  //
                "Run edge-finding on every posted Cumulative, alongside time-tabling and the overload "  //
                "check. Certified, but off by default: the sweep that finds the firings is cubic",       //
                cxxopts::value<bool>()->default_value("false"))                                          //
            ("cumulative-time-table-edge-finding",                                                       //
                "Strengthen edge-finding with the mandatory-part load of the tasks the window does not " //
                "contain (TTEF). Certified. Implies --cumulative-edge-finding",                          //
                cxxopts::value<bool>()->default_value("false"))                                          //
            ("cumulative-energetic-edge-finding",                                                        //
                "Strengthen edge-finding with every task's guaranteed energy inside the window, rather " //
                "than only the contained tasks' whole energy (subsumes TTEF). Implies "                  //
                "--cumulative-edge-finding. Certified, and unlike TTEF it needs no pins: every "         //
                "contribution is a guarded window-energy row (#755)",                                    //
                cxxopts::value<bool>()->default_value("false"))                                          //
            ("cumulative-not-first-not-last",                                                            //
                "Run not-first / not-last on every posted Cumulative, alongside edge-finding. Implies "  //
                "--cumulative-edge-finding",                                                             //
                cxxopts::value<bool>()->default_value("false"))                                          //
            ("cumulative-not-first-not-last-published",                                                  //
                "Run the published not-first / not-last detection instead of the window-energy one, "    //
                "to price the difference (#746). Certified by contiguity rather than by that lemma. "    //
                "Implies --cumulative-not-first-not-last, which it replaces",                            //
                cxxopts::value<bool>()->default_value("false"))                                          //
            ("mutate-makespan-bound",                                                                    //
                "Claim a makespan one larger than the inferred constraints' energy supports. For "       //
                "validating the bound only: VeriPB must reject the resulting proof, and a run that "     //
                "verifies is a finding about the honest derivation",                                     //
                cxxopts::value<bool>()->default_value("false"))                                          //
            ("infer-makespan-bound",                                                                     //
                "Have the inferring presolvers derive a lower bound on the makespan from each "          //
                "constraint they post, rather than only reporting one. Needs the model's "               //
                "`start + duration <= makespan` rows, so --variant=global does not have them",           //
                cxxopts::value<bool>()->default_value("true"))                                           //
            ("file",                                                                                     //
                "Read a single-mode RCPSP/max instance from PATH, in ProGen/max .sch format (the "       //
                "UBO, CD and SM sets), instead of generating one",                                       //
                cxxopts::value<string>())                                                                //
            ("dzn",                                                                                      //
                "Read a plain RCPSP instance from PATH, in the MiniZinc data format that goes with "     //
                "rcpsp.mzn (the Pack, Pack_d, PSPLib, la_x, ksd15_d and bl sets), instead of "           //
                "generating one",                                                                        //
                cxxopts::value<string>())                                                                //
            ("jss",                                                                                      //
                "Read a job-shop instance from PATH, in the standard OR-Library layout (the ft, la, "    //
                "abz, orb, swv and ta sets): a jobs-and-machines line, then one line per job of "        //
                "machine/duration pairs in processing order. Every machine is a resource of capacity "   //
                "one, so this is the instance family --unary=disjunctive actually posts a Disjunctive "  //
                "for; no RCPSP collection has a unary resource at all",                                  //
                cxxopts::value<string>())                                                                //
            ("mm",                                                                                       //
                "Read a multi-mode RCPSP instance from PATH, in the PSPLIB .mm format (the j10, j12, "   //
                "j14, j16, j18, j20 and j30 multi-mode sets). Each activity picks a mode, and the mode " //
                "fixes both its duration and its demands, so this is the only instance family where "    //
                "Cumulative is handed variable lengths and heights rather than constants (#748, #749)",  //
                cxxopts::value<string>())                                                                //
            ("fjs",
                "Read a flexible job-shop instance from PATH, in the normalised layout of the "
                "SchedulingLab/fjsp-instances collection (Brandimarte, Hurink, Barnes, Dauzere-Peres, "
                "Kacem, Fattahi, Behnke-Geiger), as a multi-mode instance whose modes are the machines "
                "each operation may run on. With --modes optional and --unary disjunctive this is one "
                "optional Disjunctive per machine",
                cxxopts::value<string>()) //
            ("max-lag-density",
                "Probability that a pair joined by a precedence path also gets a maximum time " //
                "lag, which is what turns this into an RCPSP/max instance. Zero, the default, " //
                "draws no random numbers at all, so every instance generated without it is "    //
                "unchanged",                                                                    //
                cxxopts::value<double>()->default_value("0"))                                   //
            ("max-lag-span", "A maximum time lag spans at most this many tasks",                //
                cxxopts::value<int>()->default_value("6"))                                      //
            ("max-lag-slack",
                "A generated maximum lag allows the longest path plus this much, so it closes a " //
                "cycle of exactly this weight: 0 is tight, small is near-tight",                  //
                cxxopts::value<long long>()->default_value("2"))                                  //
            ("infeasible",
                "Tighten one generated maximum lag one unit past its longest path, closing a "    //
                "negative cycle of weight -1. The instance is then unsatisfiable, but no single " //
                "constraint is violated by the initial domains")                                  //
            ;

        options.add_options("Model")                                                                //
            ("deadline", "Solve the decision variant: is there a schedule finishing by this time?", //
                cxxopts::value<long long>())                                                        //
            ("machine",
                "How to post the unary machine resource: disjunctive (the Disjunctive global, the "   //
                "default), cumulative (a Cumulative of capacity one), pairwise (reified non-overlap " //
                "clauses), or difference (the same pairwise decomposition written as conditional "    //
                "difference constraints, which is what puts the machine into the difference "         //
                "network that --variant handles)",                                                    //
                cxxopts::value<string>()->default_value("disjunctive"))                               //
            ("branch",
                "Branching variable order: in-order (default), dom-then-deg, or dom-wdeg[:VARIANT]" //
                " (VARIANT = classic / ia / ca / id / cd / ca.cd / chs)",                           //
                cxxopts::value<string>()->default_value("in-order"))                                //
            ("value-order",
                "Branching value order: smallest (default) or split, which bisects a start " //
                "time's domain rather than enumerating it",                                  //
                cxxopts::value<string>()->default_value("smallest"))                         //
            ("zero-durations",
                "What to do with a single-mode task of duration zero: drop (the default) leaves it off every "
                "resource, which changes nothing for a Cumulative; keep posts it on the resources it demands, "
                "where a (strict) Disjunctive forbids it from sitting strictly inside another task. Keep is "
                "the only way an instance reaches Disjunctive's zero-length handling",
                cxxopts::value<string>()->default_value("drop")) //
            ("modes",
                "How a multi-mode instance's renewable resources see the choice of mode: element (the "
                "default), one task per activity whose duration and demand are element-linked to its "
                "mode, or optional, one optional task per activity and mode, with constant duration "
                "and demand, present exactly when that mode is chosen. Optional respects --unary, so "
                "a capacity-one resource can become an optional Disjunctive",
                cxxopts::value<string>()->default_value("element")) //
            ("unary",
                "How to post a renewable resource whose capacity is one: cumulative (the "     //
                "default, so every resource is handled the same way and a variant comparison " //
                "is not confounded by which resources happen to be unary) or disjunctive",     //
                cxxopts::value<string>()->default_value("cumulative"))                         //
            ("disjunctive-edge-finding",
                "Give every posted Disjunctive edge-finding, both directions: a task with one end " //
                "inside a window its contained tasks already fill is pushed out of it. Off by "     //
                "default because the sweep is cubic, so a solve that never fires it still pays "    //
                "for it (#751, and #742 for the same trade on the cumulative side)")                //
            ("disjunctive-edge-finding-lb-only",
                "Restrict edge-finding to the direction that raises a lower bound, and "      //
                "--disjunctive-edge-finding-ub-only to the one that lowers an upper bound. "  //
                "Measuring one half of a symmetric rule tells you almost nothing --- on the " //
                "cumulative side the two came out at 2.2% and 51% --- so both halves are "    //
                "separately switchable and the table has a row for each")                     //
            ("disjunctive-edge-finding-ub-only",
                "See --disjunctive-edge-finding-lb-only") //
            ("disjunctive-not-first-not-last",
                "Give every posted Disjunctive not-first / not-last, both directions: a task that " //
                "spans a window its contained tasks already fill cannot start before all of them "  //
                "have ended, nor end after all of them have started. Shares edge-finding's sweep, " //
                "so this turns that sweep on whether or not --disjunctive-edge-finding is given "   //
                "(#752)")                                                                           //
            ("disjunctive-not-first-only",
                "Restrict not-first / not-last to the half that raises a lower bound, and " //
                "--disjunctive-not-last-only to the half that lowers an upper bound")       //
            ("disjunctive-not-last-only",
                "See --disjunctive-not-first-only") //
            ("disjunctive-not-first-not-last-published",
                "Detect not-first / not-last by the published unary condition rather than by the " //
                "guarded window-energy one: the published rule argues over a narrower window "     //
                "whose left edge the negated conclusion derives, and asks about every set of "     //
                "tasks that can fire it rather than only the sweep's windows (#1247, #1249). "     //
                "Implies --disjunctive-not-first-not-last. Certified over that derived window, "   //
                "by the same mechanism --disjunctive-detectable-precedences-set uses. Off by "     //
                "default only because --disjunctive-not-first-not-last is. On generated unary "    //
                "RCPSP the two detections close the same 64 of 69 instances in 60 s, the "         //
                "published one in 0.98x the summed recursions")                                    //
            ("disjunctive-detectable-precedences-set",
                "Push a detectable precedence to the set's earliest completion time rather than " //
                "to the latest single predecessor's earliest end, and the mirror --- Vilim's "    //
                "rule rather than the pairwise one. Worth 0.386x the median recursions on its "   //
                "own, and better on 23 of 36 on top of edge-finding, as measured before #1275 "   //
                "fixed its fixed-task skip (#1243). Certified over a window "                     //
                "the negated conclusion derives; off by default because those windows share "     //
                "nothing with the energetic sweep's, which has not been measured (#754)")         //
            ("disjunctive-overload",
                "Give every posted Disjunctive the overload check, off by default because its "   //
                "certificate is expensive enough that whether it pays is what #730 is measuring") //
            ("disjunctive-overload-certificate",
                "How to certify an overload: time-indexed (re-encode time in the proof), "     //
                "sorting-network (sort the window's tasks in the proof), or cheaper (the "     //
                "default, which picks per firing from the window's shape). Both run over the " //
                "one unchanged encoding, so this selects a proof strategy and not a model",    //
                cxxopts::value<string>()->default_value("cheaper"))                            //
            ("disjunctive-overload-crossover",
                "Where cheaper switches: emit the sorting network once the window's span "                      //
                "exceeds this many times the number of tasks in it. Set this to seven alongside "               //
                "--disjunctive-overload-derive-at-most-ones-again: without that amortisation the "              //
                "two certificates cross far earlier, and the pair of settings belongs together",                //
                cxxopts::value<std::size_t>()->default_value(to_string(DisjunctiveRules{}.overload_crossover))) //
            ("disjunctive-overload-derive-at-most-ones-again",
                "Derive the time-indexed certificate's per-time at-most-ones per firing rather " //
                "than keeping them and citing them again. Here so that what keeping them buys "  //
                "can be measured rather than believed")                                          //
            ("disjunctive-overload-temporary",
                "Introduce the overload certificate's activity flags per firing and let backtracking " //
                "delete them, rather than once at the proof's top level. Slower and larger, and here " //
                "so that #730's measurement can be repeated rather than believed")                     //
            ("disjunctive-overload-max-window",
                "Have the overload check decline a conflict whose smallest window holds more "  //
                "than this many tasks, its certificate being cubic in that. Zero, the default," //
                " takes every conflict",                                                        //
                cxxopts::value<std::size_t>()->default_value("0"))                              //
            ("horizon",
                "Override the planning horizon (0, the default, computes it from the " //
                "instance). A value below the optimum cuts off solutions",             //
                cxxopts::value<long long>()->default_value("0"))                       //
            ("all",
                "Enumerate every feasible schedule instead of minimising the makespan, posting " //
                "no objective")                                                                  //
            ("variant",
                "How to post the temporal network --- the precedences, the time lags and the "     //
                "makespan bounds, which are all difference constraints. decomposed (the default) " //
                "posts one two-term LinearGreaterThanEqual per edge; global posts the whole "      //
                "network as one DifferenceConstraints; presolved posts it decomposed and lets "    //
                "the DifferenceLogic presolver lift it back",                                      //
                cxxopts::value<string>()->default_value("decomposed"))                             //
            ("simplify",
                "Run the difference-logic root simplification stage (Johnson's all-pairs shortest " //
                "paths, then redundant-edge removal, condition fixing and node removal). On by "    //
                "default; --simplify=off turns it off. Ignored under --variant=decomposed, which "  //
                "has no difference propagator to simplify for",                                     //
                cxxopts::value<string>()->default_value("on"))                                      //
            ("incremental",
                "Propagate the difference system incrementally (a maintained potential function "  //
                "and Dijkstra on reduced costs) rather than re-running Bellman-Ford from scratch " //
                "on every wake. On by default; --incremental=off selects the from-scratch "        //
                "version, which must reach the identical fixpoint and so must search identically", //
                cxxopts::value<string>()->default_value("on"))                                     //
            ;

        options_vars = options.parse(argc, argv);
    }
    catch (const cxxopts::exceptions::exception & e) {
        println(cerr, "Error: {}", e.what());
        println(cerr, "Try {} --help", argv[0]);
        return EXIT_FAILURE;
    }

    if (options_vars.contains("help")) {
        println("Usage: {} [options]", argv[0]);
        println("");
        println("Schedule a random project of tasks with durations, resource demands and");
        println("precedences, minimising the makespan. With --deadline, instead decide whether");
        println("any schedule finishes by the given time.");
        println("");
        cout << options.help() << std::endl;
        return EXIT_SUCCESS;
    }

    rcpsp::Instance instance;
    try {
        auto named = (options_vars.contains("file") ? 1 : 0) + (options_vars.contains("dzn") ? 1 : 0) + (options_vars.contains("jss") ? 1 : 0) +
            (options_vars.contains("mm") ? 1 : 0) + (options_vars.contains("fjs") ? 1 : 0);
        if (named > 1)
            throw std::runtime_error{"--file, --dzn, --jss, --mm and --fjs each name an instance; give only one"};
        if (options_vars.contains("file"))
            instance = rcpsp::read_file(options_vars["file"].as<string>());
        else if (options_vars.contains("dzn"))
            instance = rcpsp::read_dzn_file(options_vars["dzn"].as<string>());
        else if (options_vars.contains("jss"))
            instance = rcpsp::read_jss_file(options_vars["jss"].as<string>());
        else if (options_vars.contains("mm"))
            instance = rcpsp::read_mm_file(options_vars["mm"].as<string>());
        else if (options_vars.contains("fjs"))
            instance = rcpsp::read_fjs_file(options_vars["fjs"].as<string>());
        else {
            rcpsp::GeneratorOptions gen_opts;
            gen_opts.n_tasks = options_vars["size"].as<int>();
            gen_opts.seed = options_vars["seed"].as<unsigned>();
            gen_opts.n_resources = options_vars["resources"].as<int>();
            gen_opts.capacity = options_vars["capacity"].as<int>();
            gen_opts.max_duration = options_vars["max-duration"].as<int>();
            gen_opts.max_demand = options_vars["max-demand"].as<int>();
            gen_opts.precedence_density = options_vars["density"].as<double>();
            gen_opts.machine_fraction = options_vars["machine-fraction"].as<double>();
            gen_opts.max_lag_density = options_vars["max-lag-density"].as<double>();
            gen_opts.max_lag_span = options_vars["max-lag-span"].as<int>();
            gen_opts.max_lag_slack = options_vars["max-lag-slack"].as<long long>();
            gen_opts.infeasible = options_vars.contains("infeasible");
            instance = rcpsp::generate(gen_opts);
        }
    }
    catch (const std::exception & e) {
        println(cerr, "Error building instance: {}", e.what());
        return EXIT_FAILURE;
    }

    for (std::size_t r = 0; r < instance.capacities.size(); ++r)
        for (int i = 0; i < instance.n_tasks; ++i)
            if (instance.demands[r][i] > instance.capacities[r]) {
                println(cerr, "Error: task {} demands more of resource {} than its capacity.", i, r);
                return EXIT_FAILURE;
            }

    if (options_vars.contains("print-instance"))
        print_instance(instance);

    // A greedy serial schedule gives a feasible solution, so its makespan is an
    // upper bound on the optimum, and the critical path gives a lower bound.
    // Only trust the greedy schedule if an independent check agrees it really
    // is feasible; otherwise fall back to the standard planning horizon.
    //
    // serial_schedule() knows about precedences, resources and the machine, but
    // not about generalised lags, so on an RCPSP/max instance its schedule may
    // well violate a maximum lag. is_feasible() does check the lags, so that
    // case lands in the fallback rather than silently cutting off the optimum.
    // Note the fallback is only a *proven* upper bound when there are no maximum
    // lags: RCPSP/max feasibility is NP-hard, and there is no cheap valid
    // horizon. See rcpsp::default_horizon.
    //
    // A multi-mode instance takes neither route. serial_schedule() would have to
    // pick a mode per activity before it could place anything, and whether *any*
    // mode selection fits the non-renewable budgets is itself NP-hard --- so a
    // greedy that ignored the budgets would not have produced a schedule, and
    // one that respected them could not be trusted to have found the shortest it
    // could. Running every activity in its longest mode, one after another, is
    // feasible for the precedences and the renewable resources whatever the
    // modes turn out to be, and needs no such search. See multi_mode_horizon().
    long long greedy_makespan = 0;
    if (rcpsp::is_multi_mode(instance))
        greedy_makespan = rcpsp::multi_mode_horizon(instance);
    else {
        auto greedy = rcpsp::serial_schedule(instance);
        greedy_makespan = rcpsp::makespan_of(instance, greedy);
        if (! rcpsp::is_feasible(instance, greedy)) {
            if (! rcpsp::has_maximum_lags(instance))
                println(cerr, "Warning: the greedy schedule did not check out, falling back to a serial horizon.");
            greedy_makespan = rcpsp::default_horizon(instance);
        }
    }

    auto critical_path = rcpsp::critical_path_length(instance);

    auto horizon_override = options_vars["horizon"].as<long long>();
    if (horizon_override < 0) {
        println(cerr, "Error: --horizon must be non-negative.");
        return EXIT_FAILURE;
    }
    if (horizon_override > 0)
        greedy_makespan = horizon_override;

    // In the decision variant the horizon comes down to the deadline, but never
    // below the critical path, so that no start variable ends up with an empty
    // domain. A deadline below the critical path is then enforced by an
    // explicit bound on the makespan instead, and the solver refutes it.
    auto deadline = options_vars.contains("deadline") ? optional<long long>{options_vars["deadline"].as<long long>()} : nullopt;
    auto horizon = deadline ? max(critical_path, min(*deadline, greedy_makespan)) : greedy_makespan;

    auto est = rcpsp::earliest_starts(instance);
    auto tail = rcpsp::tails(instance);

    Problem problem;

    vector<IntegerVariableID> starts;
    for (int i = 0; i < instance.n_tasks; ++i) {
        auto latest = horizon - instance.durations[i].raw_value - tail[i];
        starts.push_back(problem.create_integer_variable(Integer{est[i]}, Integer{latest}, "start" + to_string(i)));
    }

    auto makespan = problem.create_integer_variable(0_i, Integer{horizon}, "makespan");

    // Multi-mode: an activity picks one of several modes, and the mode fixes
    // both how long it runs and how much of each resource it takes while it
    // does. So a duration and a demand are *decisions* here, tied to the mode
    // by an element constraint, and what Cumulative is handed is a vector of
    // variables rather than one of constants --- which is the case #748 and
    // #749 taught it to reason about, and the one no single-mode instance can
    // reach.
    //
    // Where the mode makes no difference to a figure, the constant goes in
    // directly: an element over an array of equal values is the same constraint
    // and a bigger encoding, and the dummy source and sink have one mode at all.
    vector<IntegerVariableID> mode_vars, duration_vars;
    vector<vector<IntegerVariableID>> demand_vars, nonrenewable_vars;
    if (rcpsp::is_multi_mode(instance)) {
        auto link = [&](const vector<Integer> & vals, IntegerVariableID mode, const string & name) -> IntegerVariableID {
            if (all_of(vals.begin(), vals.end(), [&](const Integer & v) { return v == vals.front(); }))
                return constant_variable(vals.front());
            auto [lo, hi] = minmax_element(vals.begin(), vals.end());
            auto var = problem.create_integer_variable(*lo, *hi, name);
            problem.post(ElementConstantArray{var, mode, vals});
            return var;
        };

        demand_vars.assign(instance.capacities.size(), {});
        nonrenewable_vars.assign(instance.nonrenewable_capacities.size(), {});
        for (int i = 0; i < instance.n_tasks; ++i) {
            const auto & modes = instance.modes[static_cast<std::size_t>(i)];
            auto mode = modes.size() == 1
                ? constant_variable(0_i)
                : problem.create_integer_variable(0_i, Integer{static_cast<long long>(modes.size()) - 1}, "mode" + to_string(i));
            mode_vars.push_back(mode);

            vector<Integer> vals;
            vals.reserve(modes.size());
            for (const auto & m : modes)
                vals.push_back(m.duration);
            duration_vars.push_back(link(vals, mode, "duration" + to_string(i)));

            for (std::size_t r = 0; r < instance.capacities.size(); ++r) {
                vals.clear();
                for (const auto & m : modes)
                    vals.push_back(m.demands[r]);
                demand_vars[r].push_back(link(vals, mode, "demand" + to_string(r) + "_" + to_string(i)));
            }

            for (std::size_t k = 0; k < instance.nonrenewable_capacities.size(); ++k) {
                vals.clear();
                for (const auto & m : modes)
                    vals.push_back(m.nonrenewable[k]);
                nonrenewable_vars[k].push_back(link(vals, mode, "nonrenewable" + to_string(k) + "_" + to_string(i)));
            }
        }

        // A non-renewable resource is a budget drawn on once by each activity
        // and spent over the whole project, not a rate held at each time point,
        // so it is one linear inequality rather than a Cumulative. It is also
        // the only thing stopping the mode choice decomposing into "give every
        // activity its shortest mode", which is why an instance without one is
        // a plain RCPSP with extra steps.
        //
        // A fixed draw comes off the budget rather than into the sum: a
        // constant term in a linear is just a smaller right-hand side.
        for (std::size_t k = 0; k < instance.nonrenewable_capacities.size(); ++k) {
            WeightedSum consumption;
            auto budget = instance.nonrenewable_capacities[k];
            for (const auto & v : nonrenewable_vars[k]) {
                if (is_constant_variable(v))
                    budget -= constant_value_of(v);
                else
                    consumption += 1_i * v;
            }

            if (budget < 0_i) {
                println(cerr, "Error: the activities with no choice of mode already exceed non-renewable resource {}.", k);
                return EXIT_FAILURE;
            }
            if (! consumption.terms.empty())
                problem.post(LinearLessThanEqual{consumption, budget});
        }
    }

    auto unary_variant = options_vars["unary"].as<string>();
    if (unary_variant != "cumulative" && unary_variant != "disjunctive") {
        println(cerr, "Error: unknown --unary value '{}'. Supported: cumulative, disjunctive.", unary_variant);
        return EXIT_FAILURE;
    }
    auto zero_durations = options_vars["zero-durations"].as<string>();
    if (zero_durations != "drop" && zero_durations != "keep") {
        println(cerr, "Error: unknown --zero-durations value '{}'. Supported: drop, keep.", zero_durations);
        return EXIT_FAILURE;
    }
    auto keep_zero_durations = zero_durations == "keep";

    auto modes_variant = options_vars["modes"].as<string>();
    if (modes_variant != "element" && modes_variant != "optional") {
        println(cerr, "Error: unknown --modes value '{}'. Supported: element, optional.", modes_variant);
        return EXIT_FAILURE;
    }

    // Rejected rather than ignored. Disjunctive carries no demands, so it can
    // only stand in for a capacity-one resource over the tasks that use it ---
    // and with a variable demand, whether a task uses one is itself a decision.
    // Accepting the flag and posting a Cumulative anyway would be a silent
    // no-op, which is the shape of thing that passes every check. Under
    // --modes optional that decision is a presence instead, which is exactly
    // what an optional Disjunctive takes.
    if (unary_variant == "disjunctive" && rcpsp::is_multi_mode(instance) && modes_variant != "optional") {
        println(cerr, "Error: --unary disjunctive needs --modes optional on a multi-mode instance: a mode decides whether a");
        println(cerr, "       task uses a resource, and Disjunctive has no demands to make that conditional on, only presences.");
        return EXIT_FAILURE;
    }

    auto variant_name = options_vars["variant"].as<string>();
    auto variant = variant_from_string(variant_name);
    if (! variant) {
        println(cerr, "Error: unknown --variant value '{}'. Supported: decomposed, presolved, global.", variant_name);
        return EXIT_FAILURE;
    }

    auto simplify_name = options_vars["simplify"].as<string>();
    if (simplify_name != "on" && simplify_name != "off") {
        println(cerr, "Error: --simplify must be on or off, not '{}'.", simplify_name);
        return EXIT_FAILURE;
    }
    auto simplify = (simplify_name == "on");
    auto simplification = std::make_shared<DifferenceSimplificationStats>();

    auto incremental_name = options_vars["incremental"].as<string>();
    if (incremental_name != "on" && incremental_name != "off") {
        println(cerr, "Error: --incremental must be on or off, not '{}'.", incremental_name);
        return EXIT_FAILURE;
    }
    auto incremental = (incremental_name == "on");

    // The temporal network. --variant decides how it reaches the solver, over
    // the identical edge list in the identical order, so a comparison between
    // the three is between the handling and nothing else.
    // For a multi-mode instance a precedence is *not* a difference constraint:
    // its weight is the predecessor's duration, and that is a decision. So each
    // one becomes a three-term linear `s_j - s_i - d_i >= 0` instead, and the
    // same for the makespan bound --- getting this wrong is not a modelling
    // preference but a wrong answer, since an edge weighted by the shortest
    // mode lets a successor start while its predecessor is still running.
    //
    // Where the mode makes no difference to a duration it *is* a difference
    // constraint, and goes into the same edge list every --variant handles;
    // the dummy source and sink are always in that case. So --variant still
    // selects how the difference part of the network is posted, over however
    // much of it stays difference-shaped.
    vector<ModelEdge> edges;
    vector<WeightedSum> variable_precedences;
    if (rcpsp::is_multi_mode(instance)) {
        auto duration_of = [&](int i) { return duration_vars[static_cast<std::size_t>(i)]; };
        for (const auto & [i, j] : instance.precedences) {
            auto d = duration_of(i);
            if (is_constant_variable(d))
                edges.push_back(ModelEdge{starts[static_cast<std::size_t>(i)], starts[static_cast<std::size_t>(j)], constant_value_of(d)});
            else
                variable_precedences.push_back(
                    WeightedSum{} + 1_i * starts[static_cast<std::size_t>(j)] + -1_i * starts[static_cast<std::size_t>(i)] + -1_i * d);
        }
        for (int i = 0; i < instance.n_tasks; ++i) {
            auto d = duration_of(i);
            if (is_constant_variable(d))
                edges.push_back(ModelEdge{starts[static_cast<std::size_t>(i)], makespan, constant_value_of(d)});
            else
                variable_precedences.push_back(WeightedSum{} + 1_i * makespan + -1_i * starts[static_cast<std::size_t>(i)] + -1_i * d);
        }
    }
    else
        edges = model_edges(instance, starts, makespan);
    auto presolver_stats = std::make_shared<DifferenceLogicStats>();

    // --machine=difference puts the machine into that same network, as the
    // pairwise disjunctive decomposition written in conditional edges: one
    // Boolean per pair, and the two disjuncts as edges holding under it and
    // under its negation. It has to be built before the network is posted so
    // that both end up in the *same* DifferenceConstraints under
    // --variant=global --- a cycle that closes only through an ordering
    // decision spans both halves, and two separate propagators would never see
    // it. Nothing here runs in any other --machine mode, so no other path
    // creates a variable or posts a row it did not create or post before.
    vector<IntegerVariableID> machine_starts;
    vector<Integer> machine_durations;
    for (auto & i : instance.machine_tasks) {
        machine_starts.push_back(starts[i]);
        machine_durations.push_back(instance.durations[i]);
    }

    auto machine_variant = options_vars["machine"].as<string>();
    if (machine_variant != "disjunctive" && machine_variant != "cumulative" && machine_variant != "pairwise" && machine_variant != "difference") {
        println(cerr, "Error: unknown --machine value '{}'. Supported: disjunctive, cumulative, pairwise, difference.", machine_variant);
        return EXIT_FAILURE;
    }

    auto cumulative_rules = CumulativeRules{};
    cumulative_rules.time_table_edge_finding = options_vars["cumulative-time-table-edge-finding"].as<bool>();
    cumulative_rules.energetic_edge_finding = options_vars["cumulative-energetic-edge-finding"].as<bool>();
    cumulative_rules.not_first_not_last_published = options_vars["cumulative-not-first-not-last-published"].as<bool>();
    cumulative_rules.not_first_not_last = options_vars["cumulative-not-first-not-last"].as<bool>() || cumulative_rules.not_first_not_last_published;
    cumulative_rules.edge_finding = options_vars["cumulative-edge-finding"].as<bool>() || cumulative_rules.time_table_edge_finding ||
        cumulative_rules.energetic_edge_finding || cumulative_rules.not_first_not_last;
    cumulative_rules.knapsack_overload = options_vars["cumulative-knapsack-overload"].as<bool>();
    cumulative_rules.elastic_overload = options_vars["cumulative-elastic-overload"].as<bool>() || cumulative_rules.knapsack_overload;

    vector<IntegerVariableID> machine_order_vars;
    if (machine_variant == "difference" && machine_starts.size() >= 2)
        for (std::size_t a = 0; a < machine_starts.size(); ++a)
            for (auto b = a + 1; b < machine_starts.size(); ++b) {
                auto first = problem.create_integer_variable(0_i, 1_i, "machine_before" + to_string(a) + "_" + to_string(b));
                machine_order_vars.push_back(first);
                edges.push_back(ModelEdge{machine_starts[a], machine_starts[b], machine_durations[a], first == 1_i});
                edges.push_back(ModelEdge{machine_starts[b], machine_starts[a], machine_durations[b], first == 0_i});
            }

    switch (*variant) {
        using enum Variant;
    case Presolved:
    case Decomposed:
        // One two-term linear per edge, spelled GreaterThanEqual with the head
        // first, which is the direction a precedence reads in and the spelling
        // every one of these has been posted in since this example landed.
        // Changing it would give the same constraint a different WeightedSum
        // term order, and so a different OPB row, for no reason.
        //
        // A LessThanEqual over an offset view would say the same thing, and the
        // presolver lifts either --- both emit the same @c[<id>] row --- so the
        // spelling here is a byte-identity choice and not a citability one.
        // examples/difference_chain --donor is where the two are measured
        // against each other.
        for (const auto & e : edges) {
            auto sum = WeightedSum{} + 1_i * e.to + -1_i * e.from;
            if (e.cond)
                problem.post(LinearGreaterThanEqualIf{sum, e.d, *e.cond});
            else
                problem.post(LinearGreaterThanEqual{sum, e.d});
        }
        if (*variant == Presolved)
            problem.add_presolver(DifferenceLogic{presolver_stats}
                    .simplifying_at_root(simplify)
                    .reporting_simplification_to(simplification)
                    .incrementally(incremental));
        break;

    case Global:
        // The whole network as one propagator. A ModelEdge is s_from + d <= s_to,
        // and a DifferenceEdge is x - y <= d, so the weight flips sign.
        {
            vector<DifferenceEdge> difference_edges;
            difference_edges.reserve(edges.size());
            for (const auto & e : edges)
                difference_edges.push_back(DifferenceEdge{e.from, e.to, -e.d, e.cond});
            problem.post(DifferenceConstraints{difference_edges}
                    .simplifying_at_root(simplify)
                    .reporting_simplification_to(simplification)
                    .incrementally(incremental));
        }
        break;
    }

    // The precedences and makespan bounds whose weight is a decision, which no
    // --variant can take: they are not difference constraints. Posted after the
    // switch above so that the difference part of the network keeps the posting
    // order it has always had.
    for (const auto & sum : variable_precedences)
        problem.post(LinearGreaterThanEqual{sum, 0_i});

    // A .sch instance's dummy source is pinned at time zero: the file's arc
    // weights are all relative to it.
    if (instance.source_task)
        problem.post(LinearLessThanEqual{WeightedSum{} + 1_i * starts[static_cast<std::size_t>(*instance.source_task)], 0_i});

    // Off unless asked for: the overload check has no certificate, so this is a
    // measurement switch rather than a model choice. See #730.
    DisjunctiveRules disjunctive_rules;
    disjunctive_rules.edge_finding = options_vars["disjunctive-edge-finding"].as<bool>();
    if (options_vars["disjunctive-edge-finding-lb-only"].as<bool>()) {
        disjunctive_rules.edge_finding = true;
        disjunctive_rules.edge_finding_ub = false;
    }
    if (options_vars["disjunctive-edge-finding-ub-only"].as<bool>()) {
        disjunctive_rules.edge_finding = true;
        disjunctive_rules.edge_finding_lb = false;
    }
    disjunctive_rules.not_first_not_last = options_vars["disjunctive-not-first-not-last"].as<bool>();
    if (options_vars["disjunctive-not-first-only"].as<bool>()) {
        disjunctive_rules.not_first_not_last = true;
        disjunctive_rules.not_last = false;
    }
    if (options_vars["disjunctive-not-last-only"].as<bool>()) {
        disjunctive_rules.not_first_not_last = true;
        disjunctive_rules.not_first = false;
    }
    if (options_vars["disjunctive-not-first-not-last-published"].as<bool>()) {
        disjunctive_rules.not_first_not_last = true;
        disjunctive_rules.not_first_not_last_published = true;
    }
    disjunctive_rules.detectable_precedences_set = options_vars["disjunctive-detectable-precedences-set"].as<bool>();
    disjunctive_rules.overload = options_vars["disjunctive-overload"].as<bool>();
    disjunctive_rules.overload_max_window = options_vars["disjunctive-overload-max-window"].as<std::size_t>();
    if (options_vars["disjunctive-overload-temporary"].as<bool>())
        disjunctive_rules.overload_vocabulary_at = gcs::innards::ProofLevel::Temporary;
    disjunctive_rules.overload_cache_bridge = ! options_vars["disjunctive-overload-derive-at-most-ones-again"].as<bool>();
    disjunctive_rules.overload_crossover = options_vars["disjunctive-overload-crossover"].as<std::size_t>();
    {
        auto which = options_vars["disjunctive-overload-certificate"].as<string>();
        if (which == "time-indexed")
            disjunctive_rules.overload_certificate = DisjunctiveOverloadCertificate::TimeIndexed;
        else if (which == "sorting-network")
            disjunctive_rules.overload_certificate = DisjunctiveOverloadCertificate::SortingNetwork;
        else if (which == "cheaper")
            disjunctive_rules.overload_certificate = DisjunctiveOverloadCertificate::Cheaper;
        else {
            println(cerr, "unknown --disjunctive-overload-certificate {}", which);
            return EXIT_FAILURE;
        }
    }

    // presence_of(i, m) is the {0, 1} variable saying activity i runs in its
    // mode m, for --modes optional: created on first use and shared by every
    // resource, so that each optional task of one (activity, mode) pair has
    // the same presence. An activity with one mode is always present.
    map<pair<int, std::size_t>, IntegerVariableID> presences;
    auto presence_of = [&](int i, std::size_t m) -> IntegerVariableID {
        if (instance.modes[static_cast<std::size_t>(i)].size() == 1)
            return constant_variable(1_i);
        auto [it, inserted] = presences.try_emplace(pair{i, m}, constant_variable(0_i));
        if (inserted) {
            it->second = problem.create_integer_variable(0_i, 1_i, "present" + to_string(i) + "_" + to_string(m));
            problem.post(EqualsIff{mode_vars[static_cast<std::size_t>(i)], constant_variable(Integer{static_cast<long long>(m)}), it->second == 1_i});
        }
        return it->second;
    };

    for (std::size_t r = 0; r < instance.capacities.size(); ++r) {
        // Multi-mode: the durations and demands are variables, so this resource
        // gets the element-linked ones rather than the instance's numbers. A
        // task is left out when *no* mode has it both running and using this
        // resource --- the same "it can never occupy this" test as the
        // single-mode case below, which now has to hold across every mode
        // instead of for the one.
        // Under --modes optional, each (activity, mode) that runs for some time
        // and uses this resource is its own task, with that mode's constant
        // duration and demand, present exactly when the mode is chosen. The
        // element-linked durations still carry the precedences and the
        // makespan; only the resources see the modes this way.
        if (rcpsp::is_multi_mode(instance) && modes_variant == "optional") {
            vector<IntegerVariableID> task_starts, task_durations, task_demands, task_presences;
            for (int i = 0; i < instance.n_tasks; ++i) {
                const auto & modes = instance.modes[static_cast<std::size_t>(i)];
                for (std::size_t m = 0; m < modes.size(); ++m)
                    if (modes[m].duration > 0_i && modes[m].demands[r] > 0_i) {
                        task_starts.push_back(starts[i]);
                        task_durations.push_back(constant_variable(modes[m].duration));
                        task_demands.push_back(constant_variable(modes[m].demands[r]));
                        task_presences.push_back(presence_of(i, m));
                    }
            }
            if (task_starts.empty())
                continue;
            if (unary_variant == "disjunctive" && instance.capacities[r] == 1_i) {
                if (task_starts.size() >= 2)
                    problem.post(Disjunctive{task_starts, task_durations, task_presences}.with_rules(disjunctive_rules));
            }
            else
                problem.post(
                    Cumulative{task_starts, task_durations, task_demands, task_presences, constant_variable(instance.capacities[r])}.with_rules(
                        cumulative_rules));
            continue;
        }

        if (rcpsp::is_multi_mode(instance)) {
            vector<IntegerVariableID> task_starts, task_durations, task_demands;
            for (int i = 0; i < instance.n_tasks; ++i) {
                const auto & modes = instance.modes[static_cast<std::size_t>(i)];
                if (any_of(modes.begin(), modes.end(), [&](const rcpsp::Mode & m) { return m.duration > 0_i && m.demands[r] > 0_i; })) {
                    task_starts.push_back(starts[i]);
                    task_durations.push_back(duration_vars[static_cast<std::size_t>(i)]);
                    task_demands.push_back(demand_vars[r][static_cast<std::size_t>(i)]);
                }
            }
            if (! task_starts.empty())
                problem.post(
                    Cumulative{task_starts, task_durations, task_demands, constant_variable(instance.capacities[r])}.with_rules(cumulative_rules));
            continue;
        }

        // A task that runs for no time never occupies a resource, so leaving it
        // out changes nothing for a Cumulative but keeps the propagator and the
        // proof smaller. Every generated duration is at least one, so nothing is
        // ever dropped there and the Cumulative posted below is exactly the one
        // this example has always posted; a .sch instance's dummy source and
        // sink do drop out. --zero-durations keep posts them anyway, which for
        // a strict Disjunctive is a real constraint: an instantaneous task may
        // not sit strictly inside another.
        vector<IntegerVariableID> task_starts;
        vector<Integer> task_durations, task_demands;
        for (int i = 0; i < instance.n_tasks; ++i)
            if (instance.durations[i] > 0_i || (keep_zero_durations && instance.demands[r][i] > 0_i)) {
                task_starts.push_back(starts[i]);
                task_durations.push_back(instance.durations[i]);
                task_demands.push_back(instance.demands[r][i]);
            }
        if (task_starts.empty())
            continue;

        if (unary_variant == "disjunctive" && instance.capacities[r] == 1_i) {
            // Disjunctive carries no demands, so unlike Cumulative it cannot be
            // handed a task that does not use this resource: a zero-demand task
            // left in would be wrongly forbidden from overlapping.
            vector<IntegerVariableID> users;
            vector<Integer> user_durations;
            for (std::size_t i = 0; i < task_starts.size(); ++i)
                if (task_demands[i] > 0_i) {
                    users.push_back(task_starts[i]);
                    user_durations.push_back(task_durations[i]);
                }
            if (users.size() >= 2)
                problem.post(Disjunctive{users, user_durations}.with_rules(disjunctive_rules));
        }
        else
            problem.post(Cumulative{task_starts, task_durations, task_demands, instance.capacities[r]}.with_rules(cumulative_rules));
    }

    // The four ways of saying that the machine does one thing at a time. Every
    // duration here is at least one, so the strict / non-strict distinction
    // does not arise, and the Cumulative form is exactly the Disjunctive one.
    // The difference form was posted above, with the temporal network, because
    // it has to share a propagator with it.
    if (machine_variant != "difference" && machine_starts.size() >= 2) {
        if (machine_variant == "disjunctive")
            problem.post(Disjunctive{machine_starts, machine_durations}.with_rules(disjunctive_rules));
        else if (machine_variant == "cumulative")
            problem.post(Cumulative{machine_starts, machine_durations, vector<Integer>(machine_starts.size(), 1_i), 1_i});
        else
            for (std::size_t a = 0; a < machine_starts.size(); ++a)
                for (auto b = a + 1; b < machine_starts.size(); ++b) {
                    auto first = problem.create_integer_variable(0_i, 1_i, "machine_before" + to_string(a) + "_" + to_string(b));
                    problem.post(LinearGreaterThanEqualIf{
                        WeightedSum{} + 1_i * machine_starts[b] + -1_i * machine_starts[a], machine_durations[a], first == 1_i});
                    problem.post(LinearGreaterThanEqualIf{
                        WeightedSum{} + 1_i * machine_starts[a] + -1_i * machine_starts[b], machine_durations[b], first == 0_i});
                }
    }

    // Added after every Cumulative above, because what it has to work with is
    // the set of posted resources: it looks for pairs of tasks that some
    // resource cannot hold together, and grows those into cliques.
    //
    // Naming the makespan is what turns each posted constraint's capacity bound
    // from a number the presolver reports into one the proof contains: the
    // model's `start + duration <= makespan` rows confine the tasks to a
    // window, and the constraint's energy then says how wide that window has to
    // be. Those rows exist under --variant=decomposed and --variant=presolved;
    // --variant=global puts the whole temporal network into one propagator
    // instead, so there is no per-task row to sum and the bound falls back to
    // whatever the tasks' own domains give.
    auto infer_makespan_bound = options_vars["infer-makespan-bound"].as<bool>();
    auto mutate_makespan_bound = options_vars["mutate-makespan-bound"].as<bool>();

    auto disjunctive_stats = std::make_shared<InferredDisjunctiveStats>();
    auto infer_disjunctive = options_vars["infer-disjunctive"].as<bool>();
    if (infer_disjunctive) {
        auto presolver = InferredDisjunctive{disjunctive_stats}
                             .with_budgets(options_vars["infer-disjunctive-candidates"].as<std::size_t>(),
                                 options_vars["infer-disjunctive-posted"].as<std::size_t>())
                             .with_minimum_clique_size(options_vars["infer-disjunctive-min-clique-size"].as<std::size_t>());
        if (infer_makespan_bound)
            presolver.with_makespan(makespan);
        if (mutate_makespan_bound)
            presolver.with_proof_mutation(gcs::innards::inferred_disjunctive_mutation::ClaimHigherMakespanBound{});
        problem.add_presolver(presolver);
    }

    auto strengthening_stats = std::make_shared<CumulativeStrengtheningStats>();
    auto cumulative_strengthening = options_vars["cumulative-strengthening"].as<bool>();
    if (cumulative_strengthening)
        problem.add_presolver(CumulativeStrengthening{strengthening_stats});

    auto cumulative_stats = std::make_shared<InferredCumulativeStats>();
    auto infer_cumulative = options_vars["infer-cumulative"].as<bool>();
    if (infer_cumulative) {
        auto presolver =
            InferredCumulative{cumulative_stats}
                .with_budgets(options_vars["infer-cumulative-covers"].as<std::size_t>(), options_vars["infer-cumulative-posted"].as<std::size_t>())
                .with_lifting_call_budget(options_vars["infer-cumulative-lifting-calls"].as<std::size_t>());
        if (infer_makespan_bound)
            presolver.with_makespan(makespan);
        if (mutate_makespan_bound)
            presolver.with_proof_mutation(gcs::innards::inferred_cumulative_mutation::ClaimHigherMakespanBound{});
        problem.add_presolver(presolver);
    }

    auto all = options_vars.contains("all");

    // A deadline that the horizon already enforces needs nothing more; one
    // below the critical path does, because the horizon could not be brought
    // down that far without emptying a start variable's domain.
    if (deadline && *deadline < horizon)
        problem.post(LessThanEqual{makespan, constant_variable(Integer{*deadline})});

    // --all enumerates every schedule, so it posts no objective at all.
    if (! all && ! deadline)
        problem.minimise(makespan);

    // Under --machine=difference the ordering Booleans have to be branched on,
    // and first. DifferenceConstraints makes no inference about an edge's
    // condition at all --- that is the paper's IncImp, deliberately not
    // implemented (see dev_docs/difference-logic.md) --- so an edge whose
    // Boolean is unfixed simply does not constrain, and leaving them out of the
    // branch list would let the solver report a schedule that runs two machine
    // tasks at once. The reified linear forms do infer their condition, which is
    // why --machine=pairwise is sound without them; relying on that here would
    // be relying on the very thing this variant is meant to exercise.
    // Which mode each activity runs in is half the decision on a multi-mode
    // instance, and it comes first: fixing the modes leaves a plain RCPSP
    // behind, where fixing the starts first would leave the solver reporting a
    // "solution" in which the durations were still a range. The element
    // constraints then determine every duration and demand from the mode, so
    // those need no branching of their own --- and if one ever failed to,
    // reading the solution would throw rather than print a schedule that is not
    // one.
    auto branch_vars = machine_order_vars;
    for (const auto & v : mode_vars)
        if (! is_constant_variable(v))
            branch_vars.push_back(v);
    branch_vars.insert(branch_vars.end(), starts.begin(), starts.end());
    branch_vars.push_back(makespan);

    auto var_order = variable_order_from_string(options_vars["branch"].as<string>(), branch_vars);
    if (! var_order) {
        println(cerr, "Error: unknown --branch value '{}'.", options_vars["branch"].as<string>());
        return EXIT_FAILURE;
    }
    auto val_order = value_order_from_string(options_vars["value-order"].as<string>());
    if (! val_order) {
        println(cerr, "Error: unknown --value-order value '{}'.", options_vars["value-order"].as<string>());
        return EXIT_FAILURE;
    }

    optional<Integer> best_makespan;
    vector<Integer> best_starts, best_modes, best_durations;
    bool proven = false;

    bench::LimitedSolveCounts limit_counts;
    auto stats = bench::solve_with_limits(options_vars["timeout"].as<double>(), options_vars["node-limit"].as<unsigned long long>(), problem,
        SolveCallbacks{.solution = [&](const CurrentState & s) -> bool {
                           best_makespan = s(makespan);
                           best_starts.clear();
                           for (auto & v : starts)
                               best_starts.push_back(s(v));
                           // A multi-mode schedule is not checkable from its
                           // start times alone: which mode each activity ran in
                           // is half the decision, and is what fixes its
                           // duration and its demands.
                           best_modes.clear();
                           best_durations.clear();
                           for (auto & v : mode_vars)
                               best_modes.push_back(s(v));
                           for (auto & v : duration_vars)
                               best_durations.push_back(s(v));
                           // Optimising or enumerating, so keep going and let
                           // the solver prove this is the best (or that there
                           // are no more); deciding, so the first schedule that
                           // meets the deadline is the whole answer.
                           return all || ! deadline.has_value();
                       },
            .branch = branch_with(*var_order, *val_order),
            .completed = [&]() { proven = true; }},
        options_vars.contains("prove") ? make_optional<ProofOptions>(options_vars["proof-files-basename"].as<string>()) : nullopt, &limit_counts);

    string status;
    if (! best_makespan)
        status = proven ? "infeasible" : "timeout-nosolution";
    else if (all)
        status = proven ? "satisfiable-complete" : "timeout";
    else if (deadline)
        status = "satisfiable";
    else
        status = proven ? "optimal" : "timeout";

    auto max_lags = std::count_if(instance.lags.begin(), instance.lags.end(), [](const rcpsp::Lag & l) { return l.d < 0_i; });

    println("instance: {}", instance.description);
    println("precedences: {}", instance.precedences.size());
    println("lags: {}", instance.lags.size());
    println("max lags: {}", max_lags);
    println("machine tasks: {}", instance.machine_tasks.size());
    println("machine posted as: {}", machine_variant);
    println("unary posted as: {}", unary_variant);
    println("variant: {}", variant_name);
    println("zero durations: {}", zero_durations);
    if (rcpsp::is_multi_mode(instance))
        println("modes posted as: {}", modes_variant);
    if (*variant == Variant::Presolved) {
        println("presolver_edges_lifted: {}", presolver_stats->edges_lifted);
        println("presolver_nodes: {}", presolver_stats->nodes);
    }
    if (infer_disjunctive) {
        println("inferred_disjunctive_conflicting_pairs: {}", disjunctive_stats->conflicting_pairs);
        println("inferred_disjunctive_cross_donor_pairs: {}", disjunctive_stats->cross_donor_pairs);
        println("inferred_disjunctive_cliques_found: {}", disjunctive_stats->cliques_found);
        println("inferred_disjunctive_cliques_posted: {}", disjunctive_stats->cliques_posted);
        println("inferred_disjunctive_clique_members_posted: {}", disjunctive_stats->clique_members_posted);
        // Sidorov's L: a makespan lower bound that needs no search to believe.
        println("inferred_disjunctive_capacity_bound: {}", disjunctive_stats->largest_capacity_bound.raw_value);
        // What of that L the proof actually contains.
        println("inferred_disjunctive_certified_bound: {}", disjunctive_stats->certified_makespan_bound.raw_value);
    }
    if (cumulative_strengthening) {
        println("cumulative_strengthening_donors_seen: {}", strengthening_stats->donors_seen);
        println("cumulative_strengthening_donors_strengthened: {}", strengthening_stats->donors_strengthened);
        println("cumulative_strengthening_capacity_units_removed: {}", strengthening_stats->capacity_units_removed.raw_value);
        println("cumulative_strengthening_converted_heights: {}", strengthening_stats->converted_heights);
    }
    if (infer_cumulative) {
        println("inferred_cumulative_tasks: {}", cumulative_stats->tasks);
        println("inferred_cumulative_covers_considered: {}", cumulative_stats->covers_considered);
        println("inferred_cumulative_lifting_subproblems: {}", cumulative_stats->lifting_subproblems);
        println("inferred_cumulative_cuts_found: {}", cumulative_stats->cuts_found);
        println("inferred_cumulative_cuts_uncertifiable: {}", cumulative_stats->cuts_uncertifiable);
        println("inferred_cumulative_cuts_posted: {}", cumulative_stats->cuts_posted);
        println("inferred_cumulative_non_unit_cuts_posted: {}", cumulative_stats->non_unit_cuts_posted);
        println("inferred_cumulative_capacity_bound: {}", cumulative_stats->largest_capacity_bound.raw_value);
        println("inferred_cumulative_certified_bound: {}", cumulative_stats->certified_makespan_bound.raw_value);
    }
    if (*variant != Variant::Decomposed) {
        println("simplify: {}", simplify_name);
        println("incremental: {}", incremental_name);
        println("simplify_ran: {}", simplification->ran ? "yes" : "no");
        println("simplify_redundant_edges_removed: {}", simplification->redundant_edges_removed);
        println("simplify_conditions_fixed: {}", simplification->conditions_fixed);
        println("simplify_isolated_nodes_removed: {}", simplification->isolated_nodes_removed);
    }
    println("critical path: {}", critical_path);
    println("horizon: {}", horizon);
    println("all: {}", all ? "yes" : "no");
    println("status: {}", status);
    if (best_makespan) {
        println("makespan: {}", *best_makespan);
        print("schedule:");
        for (auto & v : best_starts)
            print(" {}", v);
        println("");
        if (rcpsp::is_multi_mode(instance)) {
            // One-based, as the .mm file numbers them, so that a line here can
            // be read against the file it came from without arithmetic.
            print("modes:");
            for (auto & v : best_modes)
                print(" {}", v + 1_i);
            println("");
            print("durations:");
            for (auto & v : best_durations)
                print(" {}", v);
            println("");
        }
    }
    println("solutions: {}", stats.solutions);
    println("recursions: {}", stats.recursions);
    println("branches: {}", limit_counts.branches);
    println("node limit reached: {}", limit_counts.node_limit_reached ? "yes" : "no");
    println("propagations: {}", stats.propagations);
    println("wall_time_s: {:.6f}", static_cast<double>(stats.solve_time.count()) / 1.0e6);

    if (options_vars.contains("stats"))
        print("{}", stats);

    return EXIT_SUCCESS;
}
