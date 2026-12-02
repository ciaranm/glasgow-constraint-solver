include "globals.mzn";

% Reified and negated sort over arrays with different index sets, which sort
% itself allows. The standard library's fzn_sort_reif compares sort(x), indexed
% like x, with y, so every solver fails to flatten these, Glasgow included
% until it had its own fzn_sort_reif. Hence the checked-in answer, which is
% every assignment, with r true exactly when y is x sorted, and z anything but
% [0, 1]. Also a reified sort of two empty arrays, which holds.
array[0..1] of var 0..1: x;
array[1..2] of var 0..1: y;
var bool: r;
constraint r <-> sort(x, y);

array[5..6] of var 0..1: z;
constraint not sort([1, 0], z);

array[1..0] of var 0..1: ex;
array[3..2] of var 0..1: ey;
var bool: e;
constraint e <-> sort(ex, ey);

solve satisfy;

output ["ENUMSOL: \(x) \(y) \(r) \(z) \(e)"];
