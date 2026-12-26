include "globals.mzn";

% Capacities whose domains reach below zero. The standard library constrains a
% capacity to be non-negative whenever there is a task, present or not, and
% leaves it alone when there are none; Cumulative refuses a capacity that can
% be negative, so the redefinitions have to say so first. Each call has a
% variable height, so the wrapper keeps it.
var 0..1: s1;
var 0..1: s2;
var 1..2: h;
var -1..2: c;

% A plain capacity variable, and an expression over it.
constraint cumulative([s1, s2], [1, 1], [h, 1], c);
constraint cumulative([s1], [1], [h], c - 1);

% Optional tasks, which leave the capacity non-negative even when every task
% is absent, with a capacity that is an expression.
var opt 0..1: o;
var -2..1: co;
constraint cumulative([o], [1], [h], co + 1);

% No tasks: the wrapper drops an empty cumulative, so only a direct call
% reaches the redefinition, and the capacity is left alone.
var -1..0: ce;
constraint fzn_cumulative([], [], [], ce);

solve satisfy;

output ["ENUMSOL: \(s1) \(s2) \(h) \(c) \(o) \(co) \(ce)"];
