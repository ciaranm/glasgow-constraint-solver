include "fzn_regular.mzn";

% Reified regular, as a plain glasgow_regular over an augmented automaton, so
% that the reification still reaches Regular. MiniZinc 2.9 refuses a reified
% regular outright, and from 2.10 the standard library builds an augmented
% automaton like this one for any solver with its own fzn_regular, but that one
% forbids a value outside the alphabet 1..S instead of making b false, since
% the native regular has no transition for it.
%
% The automaton reads x and then one marker symbol saying whether b holds, and
% has a single accepting state, so it accepts exactly when the marker is right:
%   symbols 1..S   the original ones; S+1 = OUT stands for any value outside
%                  1..S; S+2 = NO and S+3 = YES are the markers for b false and
%                  b true;
%   states 1..Q    the original ones; Q+1 = ACC is the only accepting state, and
%                  Q+2 = DEAD is a live, rejecting sink, which a missing
%                  transition or OUT leads to, so that a rejected sequence can
%                  still reach ACC with NO.
% A variable whose domain lies inside 1..S is passed through as it is, as in
% fzn_regular.mzn. Only one that can leave the alphabet gets a stand-in, equal
% to it inside 1..S and to OUT outside.
predicate fzn_regular_reif(array[int] of var int: x, int: Q, int: S,
    array[int, int] of int: d, int: q0, set of int: F, var bool: b) =
    let {
        int: OUT = S + 1;
        int: NO = S + 2;
        int: YES = S + 3;
        int: ACC = Q + 1;
        int: DEAD = Q + 2;
        array[1..Q + 2, 1..S + 3] of int: dd = array2d(1..Q + 2, 1..S + 3, [
            if q <= Q then
                if c <= S then (if d[q, c] = 0 then DEAD else d[q, c] endif)
                elseif c = OUT then DEAD
                elseif c = NO then (if q in F then 0 else ACC endif)
                else (if q in F then ACC else 0 endif)
                endif
            elseif q = DEAD then
                (if c <= OUT then DEAD elseif c = NO then ACC else 0 endif)
            else
                0
            endif
            | q in 1..Q + 2, c in 1..S + 3]);
        array[int] of var int: y = [
            if dom(x[i]) subset 1..S then x[i]
            else let {
                var 1..OUT: z;
                constraint (z = OUT) <-> not (x[i] in 1..S);
                constraint z = OUT \/ z = x[i];
            } in z
            endif
            | i in index_set(x)];
    } in glasgow_regular(y ++ [NO + bool2int(b)], Q + 2, S + 3, array1d(dd), q0, {ACC});
