include "globals.mzn";

% Empty arrays under reification, half-reification and negation, for int and
% Boolean increasing, int strictly_increasing, and Boolean decreasing, which
% the standard library sends to increasing over the reversed array (#1186). An
% empty array is increasing, so each reified call makes its control true. The standard library's reified
% decompositions take the minimum of the empty index set and make every such
% model unsatisfiable, so the references are wrong for every solver and every
% MiniZinc version, and fzn_*increasing_*_reif.mzn decide these themselves.
array[1..0] of var 1..3: e;
array[1..0] of var bool: eb;
var bool: r1;
var bool: r2;
var bool: r3;
var bool: r4;
var bool: r5;
var bool: r6;
var bool: r7;
constraint r1 <-> increasing(e);
constraint r2 <-> strictly_increasing(e);
constraint r3 <-> increasing(eb);
constraint r4 -> increasing(e);
constraint r5 <-> not strictly_increasing(e);
constraint r6 <-> decreasing(eb);
constraint r7 -> decreasing(eb);

solve satisfy;
output ["ENUMSOL: \(r1) \(r2) \(r3) \(r4) \(r5) \(r6) \(r7)"];
