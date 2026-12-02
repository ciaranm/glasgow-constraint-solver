predicate glasgow_dreachable(array[int] of int: from, array[int] of int: to, var int: r,
    array[int] of var bool: ns, array[int] of var bool: es);

% As fzn_reachable_enum.mzn, but each edge may only be followed from from[e] to
% to[e].
%
% With no nodes there is no root to select, so it is false (#1305), and the
% guard keeps the min below from an empty set. Not `true`, which is right for
% dag and subgraph (#1303), whose empty graph has nothing to select.
predicate fzn_dreachable(array[int] of int: from, array[int] of int: to, var int: r,
    array[int] of var bool: ns, array[int] of var bool: es) =
    if length(ns) = 0 then false
    else
        let { int: offset = min(index_set(ns)) } in
        glasgow_dreachable([from[e] - offset | e in index_set(from)],
                           [to[e] - offset | e in index_set(to)],
                           r - offset,
                           [ns[n] | n in index_set(ns)],
                           [es[e] | e in index_set(es)])
    endif;
