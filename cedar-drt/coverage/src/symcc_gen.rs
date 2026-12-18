//! The handwritten generator of the SymCC fuzz targets, driven by a seed instead of by coverage.

use arbitrary::{Arbitrary, Unstructured};
use cedar_drt_inner::symcc::SinglePolicyFuzzTargetInput;
use rand::{RngCore, SeedableRng, rngs::SmallRng};

use crate::{ValidationGenerator, ValidationInput};

/// The input generator of `symcc-term-drt-never-errors` (and of the well-typed target), fed with a
/// random byte buffer from `seed` instead of the bytes libFuzzer chooses. It is the unguided twin of
/// the guided handwritten arm: the same schemas and policies, with the same limits (at most 32
/// request environments), only without coverage feedback. One input is a schema and ONE static
/// policy, like an input of the guided target.
pub struct SymccArbitraryGenerator {
    /// Length of the random buffer of one attempt (the guided arms' `-max_len`, `MAX_LEN`).
    pub buffer_size: usize,
}

impl ValidationGenerator for SymccArbitraryGenerator {
    fn name(&self) -> &str {
        "symcc-arbitrary"
    }

    fn generate(&self, seed: u64) -> Option<ValidationInput> {
        let mut rng = SmallRng::seed_from_u64(seed);
        let mut buf = vec![0u8; self.buffer_size];
        rng.fill_bytes(&mut buf);
        let mut u = Unstructured::new(&buf);
        let input = SinglePolicyFuzzTargetInput::<32>::arbitrary(&mut u).ok()?;
        let (schema, policies) = input.into_inputs_as_pset().ok()?;
        Some(ValidationInput { schema, policies, raw_bytes: Some(buf), provenance: None })
    }
}
