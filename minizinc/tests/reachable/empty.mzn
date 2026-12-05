include "globals.mzn";

% reachable over no nodes is unsatisfiable, because the root has to be a
% selected node. This is the enum spelling; the redefinition says false for an
% empty node set, so the flattener reports it and no solver runs. A guard of
% `then true` copied from circuit or subgraph would turn it into a wrong
% solution (#1305). empty_int.mzn is the N-and-E spelling.
array[1..0] of int: f = [];
array[1..0] of int: t = [];
array[1..0] of var bool: ns;
array[1..0] of var bool: es;
var 1..3: r;

constraint reachable(f, t, r, ns, es);

solve satisfy;

output ["ENUMSOL: \(r)"];
