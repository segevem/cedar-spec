#!/usr/bin/env bash
# analysis_bg.sh - start the k-path / unique-input analysis of every arm on a collect instance, ONE
# BACKGROUND PROCESS PER ARM, in parallel with (and independent of) the coverage pipeline.
# The analysis of big guided corpora reads hundreds of GB from S3 and takes hours; run it as soon as the
# collect has finished, make sure the instance's subnet has the S3 gateway endpoint (net_up.sh), and
# re-plot afterwards (recover_postprocess.sh plot <id>).
#
# Usage: analysis_bg.sh <instance-id>
# Inputs (environment): ARMS="arm1 arm2" (default: all arms of the run), START=1, KILL_STALE=1,
#   AWS_PROFILE, REGION, CONFIRM=1 to send (otherwise only the payload is described).
# Output: on the instance, <results>/<arm>/analyze/rep_NN.json, analyze/summary.json and analyze.log.
#   Progress: ssm_run.sh -c 'for d in /opt/exp/cedar-spec/cedar-drt/coverage/exp_ci_results/*/analyze; do echo $d $(ls $d | wc -l); done' <id>
set -euo pipefail
source "$(dirname "${BASH_SOURCE[0]}")/../lib/common.sh"
source "$RB_SCRIPTS_DIR/lib/remote_step.sh"
help_if_asked "${1:-}"
ID="${1:-${INSTANCE_ID:-}}"
[[ -n "$ID" ]] || { help_if_asked --help; exit 2; }
run_step kpath_analysis "$ID"
