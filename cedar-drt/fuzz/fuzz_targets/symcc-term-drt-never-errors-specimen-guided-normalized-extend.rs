/*
 * Copyright Cedar Contributors
 *
 * Licensed under the Apache License, Version 2.0 (the "License");
 * you may not use this file except in compliance with the License.
 * You may obtain a copy of the License at
 *
 *      https://www.apache.org/licenses/LICENSE-2.0
 *
 * Unless required by applicable law or agreed to in writing, software
 * distributed under the License is distributed on an "AS IS" BASIS,
 * WITHOUT WARRANTIES OR CONDITIONS OF ANY KIND, either express or implied.
 * See the License for the specific language governing permissions and
 * limitations under the License.
 */

#![no_main]
use cedar_drt_inner::{fuzz_target, guided_log, symcc, validation_drt};
use cedar_lean_ffi::CedarLeanFfi;
use libfuzzer_sys::{fuzz_mutator, fuzzer_mutate};

// `symcc-term-drt-never-errors-specimen-guided-normalized` with the input extended past its end by a
// fixed pseudo-random stream (flags 2) instead of zeros, as `validation-drt-specimen-normalized-extend`
// does for validation: a draw past the end is a full-size choice, so a mutation can grow the input's result. Every input that
// compiled is logged for the coverage experiment (see `guided_log`).
fuzz_target!(|data: &[u8]| {
    static INIT: std::sync::Once = std::sync::Once::new();
    INIT.call_once(guided_log::install_stats_at_exit);
    cedar_drt::logger::initialize_log();
    validation_drt::count("input");
    let (size, budget, count) = validation_drt::SPECIMEN_BYTES_PARAMS;
    let generated = CedarLeanFfi::new()
        .generate_schema_policies_from_bytes_t(data, size, budget, count, 2)
        .expect("the derived generators failed");
    symcc::fuzz_never_errors_generated(generated);
});

// Mutate an input's canonical form: only the draws that lead to its result (flags 2), so that
// a mutation does not land on bytes that a failed branch read.
fuzz_mutator!(|data: &mut [u8], size: usize, max_size: usize, _seed: u32| {
    let (s, b, c) = validation_drt::SPECIMEN_BYTES_PARAMS;
    if let Ok(canon) = CedarLeanFfi::new().normalize_from_bytes(&data[..size], s, b, c, 2) {
        let n = canon.len().min(max_size);
        data[..n].copy_from_slice(&canon[..n]);
        return fuzzer_mutate(data, n, max_size);
    }
    fuzzer_mutate(data, size, max_size)
});
