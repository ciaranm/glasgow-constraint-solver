predicate glasgow_dtree(array[int] of int: from, array[int] of int: to, var int: r,
    array[int] of var bool: ns, array[int] of var bool: es);

% As fzn_tree_enum.mzn, but each edge may only be followed from its from to its
% to, so the selected subgraph is an arborescence rooted at r.
%
% With no nodes there is no root to select, so it is false (#1305), and the
% guard keeps the min below from an empty set. Not `true`, which is right for
% dag and subgraph (#1303), whose empty graph has nothing to select.
predicate fzn_dtree(array[int] of int: from, array[int] of int: to, var int: r,
    array[int] of var bool: ns, array[int] of var bool: es) =
    if length(ns) = 0 then false
    else
        let { int: offset = min(index_set(ns)) } in
        glasgow_dtree([from[e] - offset | e in index_set(from)],
                      [to[e] - offset | e in index_set(to)],
                      r - offset,
                      [ns[n] | n in index_set(ns)],
                      [es[e] | e in index_set(es)])
    endif;
