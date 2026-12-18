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

// `symcc-term-drt-never-errors` on a schema and policies valid for it from the derived generators,
// their draws read from the fuzzer's input (Basalt's `FuzzGen`), so that coverage guides them.
// Every input that compiled is logged for the coverage experiment (see `guided_log`).
fuzz_target!(|data: &[u8]| {
    static INIT: std::sync::Once = std::sync::Once::new();
    INIT.call_once(guided_log::install_stats_at_exit);
    cedar_drt::logger::initialize_log();
    validation_drt::count("input");
    let (size, budget, count) = validation_drt::SPECIMEN_BYTES_PARAMS;
    let generated = CedarLeanFfi::new()
        .generate_schema_policies_from_bytes(data, size, budget, count)
        .expect("the derived generators failed");
    symcc::fuzz_never_errors_generated(generated);
});
