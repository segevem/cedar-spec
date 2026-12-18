# shellcheck shell=bash
# kill_stale.sh - ON THE INSTANCE (after env.sh): stop the processes of an earlier post-processing
# attempt (run_experiment.sh, coverage_analyze.py, feature_hist, cedar-drt-coverage, falsify_masks.py,
# corpus_cut.py, `analyze`). Matches on the CHECKED command line (/proc/PID/cmdline), never kills the
# SSM agent or itself. Always check `ps` afterwards: a child may have been re-parented.
kill_stale
ps -eo pid,etime,args | grep -E 'run_experiment|coverage_analyze|feature_hist|cedar-drt-coverage|falsify_masks|corpus_cut|experiment analyze' | grep -v grep | cut -c1-160 || true
echo "kill_stale done"
