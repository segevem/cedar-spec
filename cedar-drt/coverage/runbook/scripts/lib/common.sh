# shellcheck shell=bash
# Shared helpers for the runbook scripts. Source it: `source "$(dirname "$0")/../lib/common.sh"`.
#
# Conventions (see README.md, "Environment variables"):
#   * Every script that WRITES to AWS (creates, launches, stops, deletes, sends a command to an
#     instance, uploads) prints its plan and does nothing unless CONFIRM=1.
#   * Nothing here hardcodes an account, bucket, subnet, instance or user: all of it comes from
#     environment variables (BUCKET, AWS_PROFILE, REGION, SUBNET_ID, ...).
#   * Ids of the resources a script creates are written to $RUNBOOK_STATE (default
#     ~/.local/state/cedar-runbook) so that the matching teardown script finds them.

set -euo pipefail

RB_LIB_DIR="$(cd "$(dirname "${BASH_SOURCE[0]}")" && pwd)"
RB_SCRIPTS_DIR="$(cd "$RB_LIB_DIR/.." && pwd)"
RB_ROOT="$(cd "$RB_SCRIPTS_DIR/.." && pwd)"                    # .../cedar-drt/coverage/runbook
COVERAGE_DIR="${COVERAGE_DIR:-$(cd "$RB_ROOT/.." && pwd)}"      # .../cedar-drt/coverage
EXP_SCRIPTS="${EXP_SCRIPTS:-$COVERAGE_DIR/experiment_scripts}"
AWS_SCRIPTS="${AWS_SCRIPTS:-$EXP_SCRIPTS/aws}"
REPO_ROOT="${REPO_ROOT:-$(cd "$COVERAGE_DIR/../.." && pwd)}"    # the cedar-spec checkout

# `aws` with no profile is the default credential chain (env vars, instance role, SSO, ...). The
# experiment scripts default AWS_PROFILE to `default`; always hand them an explicit value anyway.
export AWS_PROFILE="${AWS_PROFILE:-default}"
export REGION="${REGION:-us-east-1}"
export AWS_DEFAULT_REGION="$REGION"
RUNBOOK_STATE="${RUNBOOK_STATE:-${XDG_STATE_HOME:-$HOME/.local/state}/cedar-runbook}"
CONFIRM="${CONFIRM:-0}"

die()  { echo "ERROR: $*" >&2; exit 1; }
warn() { echo "WARNING: $*" >&2; }
log()  { echo "[$(date -u +%H:%M:%S)] $*" >&2; }

# need VAR...: every named variable must be set and non-empty.
need() {
  local v
  for v in "$@"; do
    [[ -n "${!v:-}" ]] || die "$v is required (see README.md, section 'Environment variables')"
  done
}

# usage_exit "<usage text>": print it and exit 2 when -h/--help is the first argument.
help_if_asked() {
  case "${1:-}" in -h|--help) sed -n '2,/^set -euo/p' "${BASH_SOURCE[1]}" | sed '$d' | sed 's/^# \{0,1\}//'; exit 0;; esac
}

# awsx ...: the aws CLI with the profile and region of this run.
awsx() { aws --profile "$AWS_PROFILE" --region "$REGION" "$@"; }

# is_confirmed: true iff CONFIRM=1.
is_confirmed() { [[ "$CONFIRM" == "1" ]]; }

# plan_notice: the last line of a dry run.
plan_notice() {
  is_confirmed || echo "DRY RUN: nothing was changed. Re-run with CONFIRM=1 to do it." >&2
}

# call PLACEHOLDER aws-args...: with CONFIRM=1 run `aws <args>` and print its stdout; otherwise print
# the command (stderr) and print PLACEHOLDER (stdout), so that a script can be dry-run end to end.
call() {
  local ph="$1"; shift
  if is_confirmed; then
    awsx "$@"
  else
    { printf 'DRY-RUN: aws'; printf ' %q' "$@"; echo; } >&2
    echo "$ph"
  fi
}

# state_file NAME: path of a state file (creates the directory).
state_file() { mkdir -p "$RUNBOOK_STATE"; echo "$RUNBOOK_STATE/$1"; }

# Target aliases: val -> validation-drt, symcc -> symcc-term-never-errors.
resolve_target() {
  case "${1:-}" in
    val|validation|validation-drt) echo validation-drt ;;
    symcc|symcc-term-never-errors) echo symcc-term-never-errors ;;
    "") die "TARGET is required (val or symcc)" ;;
    *) echo "$1" ;;
  esac
}
# Short name used in S3 roots: validation-drt -> val, symcc-... -> symcc.
target_short() {
  case "$1" in validation-drt) echo val ;; symcc-term-never-errors) echo symcc ;; *) echo "$1" ;; esac
}
default_approaches() {
  case "$1" in
    validation-drt) echo "$AWS_SCRIPTS/approaches.validation-derived-vs-hw.txt" ;;
    symcc-term-never-errors) echo "$AWS_SCRIPTS/approaches.symcc-derived-vs-hw.txt" ;;
    *) echo "" ;;
  esac
}

# find_exp_bin: the uninstrumented experiment binary (probe + collect + analyze) in a cargo target dir.
find_exp_bin() {
  local d="${1:-$COVERAGE_DIR/target/release}" f
  for f in "$d"/*experiment; do [[ -x "$f" && -f "$f" ]] && { echo "$f"; return 0; }; done
  return 1
}

# ensure_lean_env: the Rust crates that link the Lean library need LEAN_LIB_DIR / LD_LIBRARY_PATH
# (cedar-drt/set_env_vars.sh). Source it when the caller has not.
ensure_lean_env() {
  if [[ -z "${LEAN_LIB_DIR:-}" ]]; then
    # shellcheck disable=SC1091
    source "$REPO_ROOT/cedar-drt/set_env_vars.sh" > /dev/null || die "lean not found: put the Lean toolchain's bin directory on PATH (see README, Prerequisites)"
  fi
}
