#!/usr/bin/env bash
# recover_postprocess.sh - redo the post-processing of a collect instance whose corpora are in S3 but
# whose coverage/feature/plot step failed or was killed (it needs only the instance, not a new run).
#
# Usage: recover_postprocess.sh <step> <instance-id>
#   step = coverage   restore scripts (optional), static credentials, then run_experiment.sh
#                     PHASES=collect in reuse mode: cut, coverage replay + gate, features, manifests,
#                     levels, plots, upload. Does NOT run the k-path analysis (see analysis_bg.sh).
#          analysis   the same as analysis_bg.sh
#          plot       re-run only the CI table and plots from the results on the instance, upload
#          kill       stop leftovers of an earlier attempt (checked command lines only)
# Inputs (environment):
#   INSTANCE_ID  (or 2nd argument)   the collect instance
#   START=1      start the instance if it is stopped (it keeps its built state: no rebuild)
#   SRC_PREFIX   needed with RESTORE_SCRIPTS=1  the package that holds the sources
#   RESTORE_SCRIPTS=1  re-extract experiment_scripts/ from the tarball first (fixes a missing corpus_cut.py,
#                      or a script that was patched in place and broken)
#   CORPUS_CUT_S3 s3://.../corpus_cut.py  fallback when the tarball lacks it
#   FALSIFY (0)  1 runs mask falsification inside the pipeline (hours, serial S3 reads: see README, PITFALLS)
#   COV_JOBS (32) FEATURE_JOBS (12)  parallel replays / feature_hist reps (fewer processes, fewer credential storms)
#   KILL_STALE=1  stop leftovers of an earlier attempt before starting
#   AWS_PROFILE, REGION, CONFIRM (1 to send; otherwise the payload is only described)
# Output: the remote log is /var/log/cedar-recover.log; results are uploaded to the run's results prefix.
#   The command returns as soon as the job is started in the background.
set -euo pipefail
source "$(dirname "${BASH_SOURCE[0]}")/../lib/common.sh"
source "$RB_SCRIPTS_DIR/lib/remote_step.sh"
help_if_asked "${1:-}"

[[ $# -ge 1 ]] || { help_if_asked --help; exit 2; }
STEP="$1"; ID="${2:-${INSTANCE_ID:-}}"
[[ -n "$ID" ]] || die "give the instance id (2nd argument or INSTANCE_ID)"
case "$STEP" in
  coverage) REMOTE=coverage_pipeline ;;
  analysis) REMOTE=kpath_analysis ;;
  plot)     REMOTE=replot ;;
  kill)     REMOTE=kill_stale ;;
  *) die "step must be coverage|analysis|plot|kill" ;;
esac
run_step "$REMOTE" "$ID"
