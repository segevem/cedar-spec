# Sample saved violations (test fixtures for the DRT triage scripts)

A saved finding is four files (`<dir>/viol_p<pid>_<k>.*` from a fuzz target; `viol_<k>.*` in an unguided collect;
`known_p<pid>_<k>.*` for the first 20 inputs that the action-spelling filter explained):

| file | content |
|---|---|
| `.json` | `{pid, violation_number, elapsed_ms, target, message}`; `message` is the full comparison report (Rust response, Lean response) |
| `.schema.bin`, `.policies.bin` | the input as protobuf (a schema and the policy set): what `triage` and `repro_val1` read |
| `.replay.bin` | the raw bytes the guided generator was fed (not needed by the triage tools) |

* `symcc/viol_0000.*`: a SymCC never-errors disagreement from the hybrid arm (Lean's assertion set is `false`, Rust's is a
  nontrivial term). `triage_symcc.sh sample_violations/symcc` prints both term sets for every request environment.
* `validation/viol_0000.*`: a validation disagreement saved by an older harness build, before the action-spelling filter.
  `classify_violations.sh sample_violations/validation` classifies it as `known_action_spelling`: Lean accepts, Rust
  rejects, and Rust accepts the policies once `action` is replaced by its action literal.
