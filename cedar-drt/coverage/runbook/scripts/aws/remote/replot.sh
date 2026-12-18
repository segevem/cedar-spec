# shellcheck shell=bash
# replot.sh - ON THE INSTANCE (after env.sh): regenerate the CI table and every plot from the results
# that are in $OUT (PHASES=plot never wipes or recomputes anything), then upload them. Use it after the
# k-path analysis finished (the 3-path / unique-input plots need analyze/summary.json) or after changing a plot script.
# Uploads everything except the corpora-sized directories (collect/, features tags, coverage/).
static_creds
export PHASES=plot
bash "$ES/run_experiment.sh" 2>&1 | tail -n 25 | cut -c1-200
aws s3 cp --recursive "$OUT" "s3://$BUCKET/$RESULTS_PREFIX/" --exclude "*.profraw" --exclude "*/collect/*" \
   --exclude "*/features/*.tags.bin" --exclude "*/coverage/*" --quiet 2>&1 | tail -n 2
echo plotted-and-uploaded
