predicate glasgow_table_bool(array[int] of var bool: x, array[int] of bool: t);

% A table over no variables is decided here, as in fzn_table_int.mzn.
predicate fzn_table_bool(array[int] of var bool: x, array[int, int] of bool: t) =
    if length(x) = 0 then card(index_set_1of2(t)) > 0
    else glasgow_table_bool(x, array1d(t))
    endif;
