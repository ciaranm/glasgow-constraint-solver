include "table.mzn";

% Tables over no variables, int and Boolean, which hold exactly when the table
% has a row, since then the empty tuple is in it. The table reaches the solver
% flattened row by row, so the number of rows is lost by then, and the
% redefinitions decide these themselves. The standard library's decomposition
% takes the minimum of an empty index set and makes them false, as does native
% Gecode from MiniZinc 2.10; 2.9.7's Gecode gets them right. One ordinary table
% beside them keeps the solution set from being trivial.
array[1..0] of var 1..3: e;
array[1..0] of var bool: eb;
array[1..2] of var 1..3: x;
constraint table(e, array2d(1..2, 1..0, []));
constraint table(eb, array2d(1..1, 1..0, []));
constraint table(x, [| 1, 2 | 2, 3 | 3, 3 |]);

solve satisfy;
output ["ENUMSOL: \(x)"];
