predicate glasgow_cumulative(array[int] of var int: s,
    array[int] of var int: d, array[int] of var int: r, var int: b);

% The standard library's decomposition constrains the capacity to be
% non-negative whenever there is a task, and leaves it alone when there is
% none. Cumulative instead refuses a capacity whose declared domain reaches
% below zero, so hand it a capacity declared from 0, and post nothing for an
% empty task list. A bare b >= 0 is not enough: when b is an expression such as
% c - 1, MiniZinc applies the bound to c and leaves the variable it introduces
% for b declared below zero. The wrapper already asserts non-negative durations
% and heights.
predicate fzn_cumulative(array[int] of var int: s,
    array[int] of var int: d, array[int] of var int: r,
    var int: b) =
    if length(s) = 0 then true
    else let { var 0..max(0, ub(b)): cap = b } in glasgow_cumulative(s, d, r, cap)
    endif;
