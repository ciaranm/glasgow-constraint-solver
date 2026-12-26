predicate glasgow_bin_packing_capa(array[int] of int: c,
    array[int] of var int: bin, array[int] of int: w, int: offset);

% gcs's BinPacking numbers bins 0..num_bins-1, so the bin variables have to be
% shifted by min(index_set(c)). The offset is passed and gcs applies it as a
% view, rather than being applied here.
%
% Applying it here -- `[bin[i] - lb | i in index_set(bin)]` -- is what this used
% to do, and it is a worse idea than it looks. The comprehension introduces a
% fresh FlatZinc variable per item, declared over the full range before its
% defining int_lin_eq has propagated, and gcs's LinearEquality is bounds
% consistent by default. So a hole punched in either copy crossed to the other
% only as a bound: BinPacking prunes by removing individual bins from an item's
% domain, and a search annotation names the model's own array, so both the
% pruning and the brancher's view of the domain sizes were lost in the shift.
%
% A view keeps the domain, because a view is the same variable, and n variables
% and n linear constraints never get written into the FlatZinc at all.
%
% Keep the min inside the call, guarded: with an empty capacity array the min
% would be a min-of-empty-set error, and no bins is satisfiable exactly when
% there are no items to place.
%
% The standard library's decomposition constrains every item to lie in
% index_set(c), and BinPacking refuses an item whose declared domain does not
% (#1347). That includes every optional item over bins that do not start at 0,
% since the standard fzn_bin_packing*_opt pass `b default dummy_bin`, which
% MiniZinc declares from 0. So hand it each item declared over the bins, as
% fzn_cumulative.mzn does its capacity: a plain variable is aliased, which only
% tightens its domain and keeps its holes, and an expression gets a variable
% declared over the bins rather than one MiniZinc leaves declared wider.
predicate fzn_bin_packing_capa(array[int] of int: c,
    array[int] of var int: bin, array[int] of int: w) =
    if length(c) = 0 then length(bin) = 0
    else
        let {
            int: lo = min(index_set(c));
            int: hi = max(index_set(c));
        } in glasgow_bin_packing_capa(c,
            [let { var lo..hi: b = bin[i] } in b | i in index_set(bin)], w, lo)
    endif;
