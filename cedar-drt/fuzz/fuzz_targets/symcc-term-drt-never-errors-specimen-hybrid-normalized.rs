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
use cedar_drt_inner::{fuzz_target, guided_log, hybrid, symcc};
use cedar_lean_ffi::CedarLeanFfi;
use libfuzzer_sys::{fuzz_mutator, fuzzer_mutate};

// `symcc-term-drt-never-errors-specimen-guided-normalized`, started from a RANDOM phase: the first
// `HYBRID_K1` attempts (default 20000) are random byte strings through the same body, and their
// canonical forms are the seed corpus that libFuzzer then loads and mutates (see `hybrid`). The
// attempt count is one count over both phases.
fuzz_target!(init: hybrid::init(symcc::fuzz_never_errors_specimen_bytes, hybrid::normalize), |data: &[u8]| {
    guided_log::begin_exec(data.len());
    symcc::fuzz_never_errors_specimen_bytes(data);
});

// Mutate an input's canonical form: only the draws that lead to its result (flags 0), so that
// a mutation does not land on bytes that a failed branch read.
fuzz_mutator!(|data: &mut [u8], size: usize, max_size: usize, _seed: u32| {
    let (s, b, c) = cedar_drt_inner::validation_drt::SPECIMEN_BYTES_PARAMS;
    if let Ok(canon) = CedarLeanFfi::new().normalize_from_bytes(&data[..size], s, b, c, 0) {
        let n = canon.len().min(max_size);
        data[..n].copy_from_slice(&canon[..n]);
        return fuzzer_mutate(data, n, max_size);
    }
    fuzzer_mutate(data, size, max_size)
});
