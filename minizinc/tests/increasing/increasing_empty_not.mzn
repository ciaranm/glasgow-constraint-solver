include "globals.mzn";

% An empty array is increasing, so its negation has no solution. The standard
% library's reified decomposition makes `not increasing([])` hold instead.
array[1..0] of var 1..3: e;
var 1..2: y;
constraint not increasing(e);

solve satisfy;
output ["ENUMSOL: \(y)"];
