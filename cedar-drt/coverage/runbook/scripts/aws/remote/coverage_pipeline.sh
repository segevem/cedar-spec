# shellcheck shell=bash
# coverage_pipeline.sh - ON THE INSTANCE (after env.sh): redo the whole post-processing of a collect
# whose corpora are already in S3, WITHOUT the k-path analysis and (by default) without falsification.
#
# This is `run_experiment.sh PHASES=collect REUSE_CORPUS_S3ROOT=<this run's S3ROOT>`: it re-runs the
# cut (corpus_cut.py), the coverage replay with its integrity gate, feature_hist, the manifests, the
# stacked levels, and the plots, reading the corpora from S3. By design the reuse mode SKIPS the k-path
# analysis (hours, 100s of GB of S3 reads): run analysis_bg.sh for it, in parallel.
#
# Steps: (1) optionally restore experiment_scripts/ from the source tarball (RESTORE_SCRIPTS=1: also
# fixes a tarball that lacked corpus_cut.py or a script clobbered by a bad in-place patch);
# (2) static credentials; (3) run in the background with nohup, log in /var/log/cedar-recover.log;
# (4) upload the results to s3://$BUCKET/$RESULTS_PREFIX/ (no .profraw) and the log.
# Poll with: ssm_run.sh -c 'tail -n 20 /var/log/cedar-recover.log' <id>   ("recovery complete" = done)
RECLOG=/var/log/cedar-recover.log
if [[ "${RESTORE_SCRIPTS:-0}" == "1" ]]; then
  mkdir -p /tmp/rx && cd /tmp/rx && aws s3 cp "s3://$BUCKET/$SRC_PREFIX/src.tgz" src.tgz --quiet \
    && tar xzf src.tgz --wildcards '*/cedar-drt/coverage/experiment_scripts/*' \
    && cp -a cedar-spec/cedar-drt/coverage/experiment_scripts/. "$ES/" && echo "experiment_scripts restored from s3://$BUCKET/$SRC_PREFIX/src.tgz"
  cd "$COV"
fi
if [[ ! -f "$ES/corpus_cut.py" ]]; then
  [[ -n "${CORPUS_CUT_S3:-}" ]] || { echo "ERROR: $ES/corpus_cut.py is missing; set RESTORE_SCRIPTS=1 (tarball has it) or CORPUS_CUT_S3=s3://.../corpus_cut.py"; exit 1; }
  aws s3 cp "$CORPUS_CUT_S3" "$ES/corpus_cut.py"
fi
wc -l "$ES/run_experiment.sh"
static_creds
export REUSE_CORPUS_S3ROOT="$S3ROOT" REUSE_RESULTS_PREFIX="$RESULTS_PREFIX" KEEP_OUT=1 PHASES=collect
export COV_JOBS="${COV_JOBS:-32}" FEATURE_JOBS="${FEATURE_JOBS:-12}" FALSIFY="${FALSIFY:-0}"
nohup bash -c '
  bash experiment_scripts/run_experiment.sh
  echo "--- upload results to S3 ---"
  aws s3 cp --recursive "$OUT" "s3://$BUCKET/$RESULTS_PREFIX/" --exclude "*.profraw" --quiet || true
  aws s3 cp '"$RECLOG"' "s3://$BUCKET/$RESULTS_PREFIX/recover.log" || true
  echo "===== recovery complete ====="
' > "$RECLOG" 2>&1 &
echo "started pid $! (log $RECLOG; COV_JOBS=$COV_JOBS FEATURE_JOBS=$FEATURE_JOBS FALSIFY=$FALSIFY)"
