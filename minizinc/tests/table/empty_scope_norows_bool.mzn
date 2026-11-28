include "table.mzn";

% A Boolean table over no variables with no rows, which nothing satisfies: the empty
% tuple is not in an empty table. empty_scope.mzn has the tables with rows.
% Native Gecode on MiniZinc 2.9.7 finds both values of y.
array[1..0] of var bool: e;
var 1..2: y;
constraint table(e, array2d(1..0, 1..0, []));

solve satisfy;
output ["ENUMSOL: \(y)"];
