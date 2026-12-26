include "sort_fn.mzn";

% The standard library's reified sort is `b <-> sort(x) = y`, and sort(x) is
% indexed like x, so when x and y have different index sets, which sort itself
% allows, the comparison is an index set mismatch and MiniZinc refuses to
% flatten the model, for every solver. Compare positions instead. sort(x) posts
% sort at the root, which is safe since it is total, and that reaches
% glasgow_sort as before. The sort function takes the bounds of x, which an
% empty array does not have, so that case is decided here: two empty arrays
% (sort asserts equal lengths) are always sorted.
predicate fzn_sort_reif(array[int] of var int: x, array[int] of var int: y, var bool: b) =
    if length(x) = 0 then b
    else let { array[int] of var int: s = sort(x) } in b <-> array1d(s) = array1d(y)
    endif;
