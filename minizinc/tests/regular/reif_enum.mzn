include "globals.mzn";

% A reified regular over an enum, whose transition table covers only part of
% the enum: a sequence holding C or D is not accepted, so it makes r false. D
% is the value fzn_regular_reif.mzn's augmented automaton uses as a marker. Native
% Gecode and Chuffed on MiniZinc 2.10 and later forbid C and D instead, for the
% reason reif.mzn gives, and 2.9 refuses this for every other solver, so the
% reference is reif_enum.expected, which is what -G std finds on 2.10 and 2.11.
enum V = {A, B, C, D};
enum Q = {S0, S1};
array[1..2] of var V: x;
var bool: r;
array[Q, A..B] of opt Q: d = [| S0, S1 | S0, S1 |];
constraint r <-> regular(x, d, S0, {S1});

solve satisfy;
output ["ENUMSOL: \(x) \(r)"];
