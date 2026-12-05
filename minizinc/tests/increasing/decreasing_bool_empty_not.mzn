include "globals.mzn";

% An empty Boolean array is decreasing, so its negation has no solution. The
% standard library sends a Boolean decreasing to increasing over the reversed
% array, whose reified decomposition used to make this satisfiable, with a
% proof that verified (#1186); native Gecode still finds both values of y.
array[1..0] of var bool: e;
var 1..2: y;
constraint not decreasing(e);

solve satisfy;
output ["ENUMSOL: \(y)"];
