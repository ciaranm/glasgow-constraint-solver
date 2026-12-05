% The standard library's decomposition, but deciding an empty array first. Its
% generator takes the minimum of x's index set, which is undefined on an empty
% array, so `r <-> strictly_increasing([])` would be unsatisfiable rather than
% make r true. redefinitions.mzn decides the same case for decreasing.
predicate fzn_strictly_increasing_int_reif(array[int] of var int: x, var bool: b) =
    if length(x) = 0 then b
    else b <-> forall(i in index_set(x) diff {min(index_set(x))}) (x[i - 1] < x[i])
    endif;
