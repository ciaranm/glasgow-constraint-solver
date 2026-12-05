include "globals.mzn";

% Optional items over bins that do not start at 0. The standard library's
% fzn_bin_packing*_opt add a dummy bin and pass `b default dummy_bin`, which
% MiniZinc declares from 0, below the first bin, so BinPacking refused every
% one of these (#1347) until the redefinitions declared the items over the
% bins. One shape for each of bin_packing_capa, bin_packing_load (with loads
% declared from -1) and bin_packing.
array[1..3] of var opt 1..2: cb;
constraint bin_packing_capa([3, 2], cb, [2, 2, 1]);

array[1..3] of var opt 1..3: lb;
array[1..3] of var -1..4: ll;
constraint bin_packing_load(ll, lb, [3, 1, 1]);

array[1..2] of var opt 2..3: pb;
constraint bin_packing(2, pb, [2, 1]);

solve satisfy;

output ["ENUMSOL: \(cb) \(lb) \(ll) \(pb)"];
