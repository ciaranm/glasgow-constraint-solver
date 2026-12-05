include "globals.mzn";

% Items whose declared domains reach outside the bins, and loads declared below
% zero, which the standard library constrains away and BinPacking refuses
% (#1347), so the redefinitions declare each item over the bins and each load
% from 0. Several shapes, so --fzn-count insists that each reached its builtin:
% - items over 1..5 for bins 1..3;
% - loads declared from -3;
% - items with holes, and expression items, whose introduced variables
%   MiniZinc would leave declared outside the bins;
% - `var int` loads, which FlatZinc cannot declare from 0, and an expression
%   load (q - 1).
array[1..3] of var 1..5: wide;
constraint bin_packing_capa([3, 3, 3], wide, [1, 2, 3]);

array[1..2] of var 1..2: nb;
array[1..2] of var -3..5: nl;
constraint bin_packing_load(nl, nb, [2, 3]);

array[1..3] of var {0, 2, 4, 7}: hb;
array[2..3] of var int: vl;
var -2..6: q;
constraint bin_packing_load([vl[2], vl[3], q - 1], [hb[1], hb[2] + 1, hb[3] - 2], [1, 2, 1]);

solve satisfy;

output ["ENUMSOL: \(wide) \(nb) \(nl) \(hb) \(vl) \(q)"];
