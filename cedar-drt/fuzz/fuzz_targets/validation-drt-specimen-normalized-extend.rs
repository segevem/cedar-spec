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

use cedar_drt_inner::{fuzz_target, validation_drt};
use cedar_lean_ffi::CedarLeanFfi;
use libfuzzer_sys::{fuzz_mutator, fuzzer_mutate};

// Validation on the derived generators' schemas and valid policies, their draws read from the
// fuzzer's input (canonical form, extended past its end).
fuzz_target!(|data: &[u8]| validation_drt::fuzz_target_specimen_bytes_with(data, Some(2)));

// Mutate an input's canonical form: only the draws that lead to its result (flags 2), so that
// a mutation does not land on bytes a failed branch read.
fuzz_mutator!(|data: &mut [u8], size: usize, max_size: usize, _seed: u32| {
    let (s, b, c) = validation_drt::SPECIMEN_BYTES_PARAMS;
    if let Ok(canon) = CedarLeanFfi::new().normalize_from_bytes(&data[..size], s, b, c, 2) {
        let n = canon.len().min(max_size);
        data[..n].copy_from_slice(&canon[..n]);
        return fuzzer_mutate(data, n, max_size);
    }
    fuzzer_mutate(data, size, max_size)
});
