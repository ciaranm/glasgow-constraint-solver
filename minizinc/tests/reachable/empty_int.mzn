include "globals.mzn";

% reachable over no nodes, through the N-and-E spelling: unsatisfiable, since
% the root has to be a selected node. The builtin refuses an empty node set, so
% the redefinition has to say false itself (#1305), and the flattener reports it
% before any solver runs.
array[1..0] of int: f = [];
array[1..0] of int: t = [];
array[1..0] of var bool: ns;
array[1..0] of var bool: es;
var 1..3: r;

constraint reachable(0, 0, f, t, r, ns, es);

solve satisfy;

output ["ENUMSOL: \(r)"];
