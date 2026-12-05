include "fzn_reachable_enum.mzn";

% The int-indexed spelling, whose nodes are 1..N and edges 1..E; the shared
% definition and the reason for it are in fzn_reachable_enum.mzn.
%
% With no nodes there is no root to select, so it is false (#1305). The
% builtin would refuse the empty node set instead. Not `true`: that is #1303's
% polarity, for dag and subgraph, which have no root.
predicate fzn_reachable(int: N, int: E, array[int] of int: from, array[int] of int: to,
    var int: r, array[int] of var bool: ns, array[int] of var bool: es) =
    if N = 0 then false
    else
        glasgow_reachable([from[e] - 1 | e in 1..E], [to[e] - 1 | e in 1..E], r - 1,
                          [ns[n] | n in 1..N], [es[e] | e in 1..E])
    endif;
