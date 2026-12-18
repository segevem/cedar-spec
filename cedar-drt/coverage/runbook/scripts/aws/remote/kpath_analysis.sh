# shellcheck shell=bash
# kpath_analysis.sh - ON THE INSTANCE (after env.sh): the k-path / unique-input analysis of every arm,
# ONE PROCESS PER ARM IN PARALLEL, in the background, independent of the coverage pipeline.
#
# Why separate: run_experiment.sh runs `analyze` inside the collect only for a fresh collect; in reuse
# mode it is skipped. Guided corpora are huge (hundreds of thousands of inputs per rep, 15 reps, about
# 640 GB of S3 reads for a 6-arm validation run) and the analysis takes hours: run it next to the
# coverage replay, and keep S3 traffic off the NAT with the S3 gateway endpoint (net_up.sh).
# It writes <arm>/analyze/rep_NN.json and <arm>/analyze/summary.json under $OUT; a log per arm in
# $OUT/<arm>/analyze.log. When all arms finished: re-plot (recover_postprocess.sh plot) and upload.
# ARMS (space-separated) restricts it; the default is every arm of /opt/exp/approaches.txt.
[[ -x "$EXP_BIN" ]] || { echo "ERROR: experiment binary not found under $COV/target/release"; exit 1; }
static_creds
ARMS="${ARMS:-$(awk '$1!~/^#/ && NF{print $1}' "$APPROACHES_FILE" | tr '\n' ' ')}"
for a in $ARMS; do
  mkdir -p "$OUT/$a"
  # Start the unpatched-cut analysis exactly as run_experiment.sh does (--use-cut: only the inputs the cut kept).
  nohup "$EXP_BIN" analyze --format proto --use-cut --reps "$REPS" \
        --s3-bucket "$BUCKET" --s3-prefix "$S3ROOT/$a" --output-dir "$OUT/$a" > "$OUT/$a/analyze.log" 2>&1 &
  echo "analyze $a pid $!"
done
echo "progress: ls $OUT/<arm>/analyze/rep_*.json | wc -l  (REPS=$REPS per arm); done when $OUT/<arm>/analyze/summary.json exists"
