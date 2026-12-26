include "globals.mzn";

% An MDD over no variables. Its root, node 1, sits on the true node's level
% but is not the true node, node 0, so no path reaches it and nothing is
% accepted. MDD needs a layer for the root, so fzn_mdd.mzn decides this itself.
array[1..0] of var 1..2: x;
var 1..2: y;
constraint mdd(x, 1, [1], 0, [], [], []);

solve satisfy;
output ["ENUMSOL: \(y)"];
