predicate glasgow_bin_packing_load(array[int] of var int: load,
    array[int] of var int: bin, array[int] of int: w, int: offset);

% As fzn_bin_packing_capa.mzn, which carries the reasoning: the offset is
% passed and applied as a view rather than shifting bin in a comprehension,
% which would lose every hole the propagator punches.
%
% The load array needs no such care. `[load[b] | b in index_set(load)]` was
% already free -- with no arithmetic in the comprehension the flattener reuses
% the same variables rather than introducing new ones -- but it is dropped here
% too, since passing load directly says so rather than relying on it.
%
% Each item is declared over the bins, as in fzn_bin_packing_capa.mzn and for
% the same reason (#1347). BinPacking also refuses a load declared below 0,
% where the standard library's equation simply makes it non-negative, so each
% load is declared from 0 the same way, and up to sum(w), which is exact,
% since a load is a sum of weights, which the wrapper asserts are non-negative.
% The upper bound matters for a load with none at all, such as a `var int`:
% FlatZinc has no half-open domain, so `var 0..infinity` would come out as a
% separate constraint, and BinPacking would still see a negative lower bound.
predicate fzn_bin_packing_load(array[int] of var int: load,
    array[int] of var int: bin, array[int] of int: w) =
    if length(load) = 0 then length(bin) = 0
    else
        let {
            int: lo = min(index_set(load));
            int: hi = max(index_set(load));
        } in glasgow_bin_packing_load(
            [let { var 0..sum(w): l = load[b] } in l | b in index_set(load)],
            [let { var lo..hi: b = bin[i] } in b | i in index_set(bin)], w, lo)
    endif;
