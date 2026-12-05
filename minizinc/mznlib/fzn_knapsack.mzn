predicate glasgow_knapsack(array[int] of int: w, array[int] of int: p,
    array[int] of var int: x, var int: W, var int: P);

% The standard library's decomposition constrains the items and both totals to
% be non-negative. Knapsack instead refuses any of them whose declared domain
% reaches below zero (#1337), so hand it each one declared from 0, as
% fzn_cumulative.mzn does its capacity and for the same reason: a bare
% x[i] >= 0 leaves the variable MiniZinc introduces for an expression such as
% c - 1 declared below zero. A plain variable is aliased, not copied, so this
% only tightens its domain. The wrapper already asserts non-negative weights
% and profits.
%
% A total's upper bound is the most its items can sum to, which is exact, and
% which matters for a total with no bound at all, such as a `var int` profit to
% maximise: FlatZinc has no half-open domain, so `var 0..infinity` would come
% out as a separate constraint, and Knapsack would still see a negative lower
% bound. A total that is declared tighter keeps its own bound, since it is
% aliased.
function int: glasgow_knapsack_total_ub(array[int] of int: c, array[int] of var int: x) =
    if forall(i in index_set(x))(ub(x[i]) < infinity)
    then sum(i in index_set(x))(c[i] * max(0, ub(x[i])))
    else infinity
    endif;

predicate fzn_knapsack(array[int] of int: w, array[int] of int: p,
    array[int] of var int: x, var int: W, var int: P) =
    let {
        array[int] of var int: xs =
            [let { var 0..max(0, ub(x[i])): y = x[i] } in y | i in index_set(x)];
        var 0..glasgow_knapsack_total_ub(w, x): tw = W;
        var 0..glasgow_knapsack_total_ub(p, x): tp = P;
    } in glasgow_knapsack(w, p, xs, tw, tp);
