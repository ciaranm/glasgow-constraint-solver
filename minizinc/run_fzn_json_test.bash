#!/bin/bash

# Runs fzn-glasgow directly on a hand-written JSON FlatZinc file, rather than
# going through MiniZinc. This is for exercising frontend paths that MiniZinc's
# flattener folds away before they reach the solver (e.g. set_in over an empty
# set, which MiniZinc rewrites to `false`), so they cannot be reached from a
# .mzn model.
#
# Usage: run_fzn_json_test.bash <fzn-glasgow> <input.fzn> <testname>
# Reads   <input.fzn>                    (JSON FlatZinc input)
# against <input>.expected beside it     (sorted solver output)
# and names its scratch files in the working directory after <testname>.

set -euo pipefail

# shellcheck source-path=SCRIPTDIR
# shellcheck source=../proof_file_disposal.bash
. "$(dirname "$0")/../proof_file_disposal.bash"

fznglasgow=$1
infile=$2
testname=$3

export PATH="$HOME/.cargo/bin:$PATH"

expected=${infile%.fzn}.expected

"$fznglasgow" -a "$infile" | tee "$testname.fzn.out" || exit 1

# Sort the output so the comparison is independent of solution enumeration
# order; VeriPB below independently certifies the result is complete. Strip CR
# from both sides: on Windows the solver's stdout is CRLF (cout is in text mode)
# and git may check the LF-committed .expected out as CRLF too, as in
# xcsp/run_xcsp_test.bash.
tr -d '\r' < "$testname.fzn.out" | sort > "$testname.fzn.sols"
if ! diff -u <(tr -d '\r' < "$expected" | sort) "$testname.fzn.sols" ; then
    echo "found unexpected solver output"
    exit 2
fi

# --force-checked-deletion: a failed core deletion check is only a warning by
# default -- VeriPB downgrades to unchecked deletion, drops its
# equi-enumerable / equi-optimal guarantees and still prints `s VERIFIED`.
# The solver deletes `solx` and `soli` constraints, which are exactly the
# deletions that check applies to, so ask for the strict behaviour.
# See dev_docs/solution-clause-deletion.md.
if veripb --help >/dev/null 2>&1 ; then
    "$fznglasgow" -a --prove --proof-files-basename "$testname" "$infile" || exit 3
    if ! veripb --force-checked-deletion "$testname.opb" "$testname.pbp" ; then
        echo "Rerunning last 100 lines of proof verification in trace mode..."
        echo '$ ' veripb --trace "$(readlink -f "$testname.opb")" "$(readlink -f "$testname.pbp")"
        # the trace rerun fails again by construction; we still want exit 4
        veripb --trace "$testname.opb" "$testname.pbp" 2>&1 | tail -n100 || true
        exit 4
    fi

    # Verification passed, so dispose of the proof unless asked to preserve it;
    # the failure path above exits first, leaving a failing proof to inspect.
    dispose_proof "$testname"
fi

exit 0
