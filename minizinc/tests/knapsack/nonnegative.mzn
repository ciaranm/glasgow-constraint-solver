include "globals.mzn";

% Items and totals whose declared domains reach below zero, which the standard
% library constrains to be non-negative and Knapsack refuses (#1337), so the
% redefinition declares each from 0. Several shapes, so --fzn-count insists
% that each reached the builtin:
% - plain items declared from -1, and fixed totals;
% - an expression item (x[2] - 1), a total declared from -3, and an expression
%   total (c - 1), each of which MiniZinc introduces a variable for;
% - `var int` totals, with no bound at all, which FlatZinc cannot declare from
%   0, and items bounded above only by a constraint.
array[1..2] of var -1..1: a;
constraint knapsack([2, 3], [1, 1], a, 3, 1);

array[1..3] of var -2..2: x;
var -3..8: W;
var -1..6: c;
constraint knapsack([2, 1, 3], [1, 2, 0], [x[1], x[2] - 1, x[3]], W, c - 1);

array[1..2] of var int: y;
constraint y[1] <= 2 /\ y[2] <= 1;
var int: V;
var int: P;
constraint knapsack([2, 3], [1, 4], y, V, P);

solve satisfy;

output ["ENUMSOL: \(a) \(x) \(W) \(c) \(y) \(V) \(P)"];
