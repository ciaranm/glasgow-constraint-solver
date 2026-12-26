include "globals.mzn";

% dsteiner, and so dtree, over no nodes, through the N-and-E spelling:
% unsatisfiable, since the root has to be a selected node. The builtin refuses
% an empty node set, so the redefinition has to say false itself (#1305), and
% the flattener reports it before any solver runs. The standard library's
% dsteiner goes through dtree, which has its own redefinition file, and so its
% own guard.
array[1..0] of int: f = [];
array[1..0] of int: t = [];
array[1..0] of var bool: ns;
array[1..0] of var bool: es;
var 1..3: r;

constraint dsteiner(0, 0, f, t, [], r, ns, es, 0);

solve satisfy;

output ["ENUMSOL: \(r)"];
