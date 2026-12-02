# tree and dtree ride one reachability encoding plus counting rules rather than the
# stdlib's distance labelling, and steiner rides those in turn through the
# stdlib's own wrapper. Each guard names the builtin that must appear in the
# flattened model, because without one the test would pass vacuously against
# the decomposition.
gcs_minizinc_test(minizinc-tree basic.mzn true true OPTIONS --fzn-pattern glasgow_tree)

gcs_minizinc_test(minizinc-dtree dtree.mzn true true OPTIONS --fzn-pattern glasgow_dtree)

gcs_minizinc_test(minizinc-steiner steiner_tree.mzn false true OPTIONS --fzn-pattern glasgow_tree)

# More of the shapes a front end can misread (#1006): the redefinitions shift
# the endpoints and the root by min(index_set(ns)), or by 1 for the N-and-E
# spelling. Several shapes to a model, so --fzn-count guards each, and
# --fzn-pattern checks that a variable the model equates really does reach the
# builtin twice. --reference-std adds the standard library's decomposition.
gcs_minizinc_test(minizinc-tree-shapes shapes.mzn true true
    OPTIONS --fzn-count 4 glasgow_tree --reference-std
        --fzn-pattern "glasgow_tree\".*\"(X_INTRODUCED_[0-9]+_)\", \"\\1\"")

gcs_minizinc_test(minizinc-tree-dtree-shapes dtree_shapes.mzn true true
    OPTIONS --fzn-count 3 glasgow_dtree --reference-std
        --fzn-pattern "glasgow_dtree\".*\"(X_INTRODUCED_[0-9]+_)\", \"\\1\"")

# No nodes: unsatisfiable, and the redefinitions say so, so the flattener
# reports it before any solver runs and there is no proof to check. One shape
# to a model, since an unsatisfiable model hides every guard but the first. The
# enum spelling took the min of the empty index set before it had a guard, and
# the N-and-E spelling handed the builtin an empty node set, which it refuses
# (#1305); a `then true` copied from dag or subgraph would be a wrong answer.
gcs_minizinc_test(minizinc-tree-empty empty.mzn true false OPTIONS --unsatisfiable)

gcs_minizinc_test(minizinc-tree-dtree-empty dtree_empty.mzn true false OPTIONS --unsatisfiable)

gcs_minizinc_test(minizinc-tree-empty-int empty_int.mzn true false
    OPTIONS --unsatisfiable --reference-std)

# Through dsteiner, which the standard library builds on dtree.
gcs_minizinc_test(minizinc-tree-dtree-empty-int dtree_empty_int.mzn true false
    OPTIONS --unsatisfiable --reference-std)
