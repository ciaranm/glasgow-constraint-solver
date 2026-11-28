predicate glasgow_mdd(array[int] of var int: x,
                      int: N,
                      array[int] of int: level,
                      int: E,
                      array[int] of int: from,
                      array[int] of set of int: label,
                      array[int] of int: to);

% Over no variables the root, node 1, would have to be the true node, node 0,
% so nothing is accepted, which is the standard library's reading too. MDD needs
% a layer for the root, so decide it here.
predicate fzn_mdd(array [int] of var int: x,
                  int: N,
                  array [int] of int: level,
                  int: E,
                  array [int] of int: from,
                  array [int] of set of int: label,
                  array [int] of int: to) =
    if length(x) = 0 then false
    else glasgow_mdd(x, N, level, E, from, label, to)
    endif;
