//! PQ-WOV T001 research prototype (NOT production code; see prototype/README.md).
//!
//! Module ↔ spec ↔ Lean map:
//! * `ring`, `rlwe`   — §4.1–4.4  ↔ PQWOV/Phase.lean, PQWOV/Rounding.lean
//! * `params`         — §3, SetupValid C1–C5 ↔ hypotheses `hgap`, `hLimb` of T-ARC
//! * `ballot`, `board`— §4.2–4.3, S1/S4 ↔ PQWOV/Semantics.lean, `cred_injOn`
//! * `circuit`        — §4.5 DecCirc ↔ PQWOV/Circuit.lean, `decCirc_correct`
//! * `gates`          — §4.6 Π_DMPC-LCG (semi-honest) ↔ L-SMUDGE
//! * `pipeline`       — end-to-end Setup → Tally → Release → PublicVerify
pub mod ballot;
pub mod ballot_full;
pub mod cs;
pub mod keyproof;
pub mod node;
pub mod ole;
pub mod dgauss;
pub mod mole;
pub mod sealed_board;
pub mod field;
pub mod ntt;
pub mod rlwe_p;
pub mod board;
pub mod circuit;
pub mod gates;
pub mod ligero;
pub mod pa;
pub mod poseidon2;
pub mod params;
pub mod pipeline;
pub mod ring;
pub mod rlwe;
