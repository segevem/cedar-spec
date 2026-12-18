//! The generator on the derived (Specimen/Basalt) generators, for the coverage experiment.

use crate::timeout_ffi::TimeoutFfi;
use crate::{GenProvenance, ValidationGenerator, ValidationInput};
use cedar_policy::{PolicySet, Schema};

/// The strategy name (`--strategy`) that selects the derived generators.
pub const DERIVED_STRATEGY: &str = "derived";

/// What one call of the derived generators makes: a schema, and policies valid for it.
struct Batch {
    schema: Schema,
    /// Each policy in a policy set of its own, as the DRT targets take them.
    policysets: Vec<PolicySet>,
    /// The seed the batch came from.
    seed: u64,
    /// The next policy set to give out.
    next: usize,
}

/// A generator on the generators that Specimen derives from the relational specification.
///
/// One call of the derived generators (`generate_schema_policies`) draws a schema and up to `count`
/// policies valid for it, all from one seed. This generator calls it with consecutive seeds, from
/// `start_seed`, and hands out one (schema, one policy) input at a time, so that an input is the
/// same unit as the handwritten fuzz targets' inputs. The Lean side scrambles the seed, so that
/// consecutive seeds give unrelated streams, and a rep needs only its own `start_seed`.
///
/// `size`, `budget` and `count` are the generators' parameters: the size of the generated terms and
/// schema, the most request environments the schema may have, and the number of policies per
/// schema. The guided targets use fixed ones (`SPECIMEN_BYTES_PARAMS` in the fuzz crate), which are
/// the defaults here, so that the unguided and guided arms generate alike.
pub struct DerivedGenerator {
    ffi: TimeoutFfi,
    size: u32,
    budget: u32,
    count: u32,
    cache: std::cell::RefCell<Cache>,
}

#[derive(Default)]
struct Cache {
    batch: Option<Batch>,
    /// The seed of the next call.
    next_seed: u64,
    /// Calls that produced no usable batch (no schema found, timeout, or no decodable policy).
    empty_calls: u64,
}

impl DerivedGenerator {
    /// A generator at `size`, from `start_seed`. The request-environment budget and the policies
    /// per schema come from `CEDAR_DERIVED_BUDGET` and `CEDAR_DERIVED_COUNT` (defaults 8 and 4).
    pub fn new(size: u32, start_seed: u64) -> Self {
        let env = |k: &str, d: u32| {
            std::env::var(k).ok().and_then(|s| s.parse().ok()).unwrap_or(d)
        };
        Self {
            ffi: TimeoutFfi::new(),
            size,
            budget: env("CEDAR_DERIVED_BUDGET", 8),
            count: env("CEDAR_DERIVED_COUNT", 4),
            cache: std::cell::RefCell::new(Cache { next_seed: start_seed, ..Cache::default() }),
        }
    }

    /// Draw the next batch; `false` if the call gave nothing (the seed is spent).
    fn refill(&self, cache: &mut Cache) -> bool {
        let seed = cache.next_seed;
        cache.next_seed = seed.wrapping_add(1);
        let Some(generated) = self.ffi.generate_schema_policies(seed, self.size, self.budget, self.count)
        else {
            cache.empty_calls += 1;
            return false;
        };
        let policysets: Vec<PolicySet> =
            generated.policies.into_iter().filter(|p| !p.is_empty()).collect();
        if policysets.is_empty() {
            cache.empty_calls += 1;
            return false;
        }
        cache.batch = Some(Batch { schema: generated.schema, policysets, seed, next: 0 });
        true
    }
}

impl ValidationGenerator for DerivedGenerator {
    fn name(&self) -> &str {
        "lean-schema-typeof"
    }

    /// The next input. The `seed` argument is ignored (the generator walks its own seeds from
    /// `start_seed`); `None` means this call of the generators gave nothing.
    fn generate(&self, _seed: u64) -> Option<ValidationInput> {
        let mut cache = self.cache.borrow_mut();
        let exhausted = cache.batch.as_ref().map_or(true, |b| b.next >= b.policysets.len());
        if exhausted && !self.refill(&mut cache) {
            return None;
        }
        let batch = cache.batch.as_mut()?;
        let index = batch.next;
        batch.next += 1;
        Some(ValidationInput {
            schema: batch.schema.clone(),
            policies: batch.policysets[index].clone(),
            raw_bytes: None,
            provenance: Some(GenProvenance {
                base_seed: batch.seed,
                index,
                size: self.size,
                schema_size: self.size,
                strategy: DERIVED_STRATEGY.to_string(),
            }),
        })
    }
}
