predicate glasgow_table_int(array[int] of var int: x, array[int] of int: t);

% The table reaches the solver flattened row by row, so a table over no
% variables arrives as an empty array whichever number of rows it had. Decide
% it here instead: the empty tuple is in the table exactly when the table has a
% row. (The standard library's decomposition takes the minimum of x's index
% set, which is undefined here, so it makes every such table false.)
predicate fzn_table_int(array[int] of var int: x, array[int, int] of int: t) =
    if length(x) = 0 then card(index_set_1of2(t)) > 0
    else glasgow_table_int(x, array1d(t))
    endif;
