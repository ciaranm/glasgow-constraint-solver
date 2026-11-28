include "globals.mzn";

% Reified, half-reified and negated regular. fzn_regular_reif.mzn turns each
% into a plain glasgow_regular over an augmented automaton, where MiniZinc 2.9
% refuses a reified regular for every solver, and from 2.10 the standard
% library's own augmented automaton forbids a value outside the alphabet 1..S
% instead of making the control false, for any solver with its own regular.
% So the reference is the checked-in reif.expected, which is what Gecode on the
% standard library's decompositions (-G std) finds on 2.10 and 2.11.

% Ends in 2, over a sequence indexed from 0 whose domain reaches past 1..2 on
% both sides, including 3 and 4, which the augmented automaton uses for its own
% markers.
array[0..1] of var 0..4: x;
var bool: r1;
constraint r1 <-> regular(x, 2, 2, [| 1, 2 | 1, 2 |], 1, {2});

% Only 2s, from start state 2, with the fail state in the table, half-reified,
% over a repeated variable and a constant.
var -1..2: y;
var bool: r2;
constraint r2 -> regular([y, 2, y], 2, 2, [| 1, 0 | 1, 2 |], 2, {2});

% Negated, over a constant outside the alphabet, so never accepted.
var 1..2: z;
var bool: r3;
constraint r3 <-> not regular([z, 0], 2, 2, [| 1, 2 | 1, 2 |], 1, {2});

% Empty sequences, accepted exactly when the start state is final.
array[1..0] of var 1..2: e;
var bool: r4;
var bool: r5;
constraint r4 <-> regular(e, 2, 2, [| 1, 2 | 1, 2 |], 1, {1});
constraint r5 <-> regular(e, 2, 2, [| 1, 2 | 1, 2 |], 1, {2});

solve satisfy;
output ["ENUMSOL: \(x) \(r1) \(y) \(r2) \(z) \(r3) \(r4) \(r5)"];
