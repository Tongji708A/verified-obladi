# Verified Obladi Epoch-Buffered Oblivious Cloud Transactions in Lean 4

[![Lean CI](https://github.com/Tongji708A/verified-obladi/actions/workflows/lean_action_ci.yml/badge.svg?branch=main)](https://github.com/Tongji708A/verified-obladi/actions/workflows/lean_action_ci.yml)

This repository contains an independent Lean 4 + [mathlib](https://github.com/leanprover-community/mathlib4) formalization of the core mathematical and cryptographic invariants of *Obladi: Oblivious Serializable Transactions in the Cloud* by Natacha Crooks, Matthew Burke, Ethan Cecchetti, Sitar Harel, Rachit Agarwal, and Lorenzo Alvisi (13th USENIX Symposium on Operating Systems Design and Implementation — OSDI 2018, pp. 727–743), pinned to **Lean 4.31.0** (`mathlib v4.31.0`).

> [!NOTE]
> **Disclaimer & Original Authors' Rights Notice**: All rights, intellectual property, cryptographic designs, protocol specifications, any applicable patent rights, and academic credit for the underlying scheme belong exclusively to the original paper authors and their respective rightsholders. This repository is an independent, non-commercial academic effort that solely establishes a **reference formal verification** of selected mathematical invariants in Lean 4; it claims no ownership, endorsement, affiliation, or patent license over the original protocol, and is provided strictly "AS IS" without warranty of any kind.

## What We Accomplished

We constructed the first independent, zero-`sorry` Lean 4.31.0 (`mathlib v4.31.0`) formalization of the core algebraic and cryptographic invariants of **Obladi** (19 machine-checked declarations across 4 modules, kernel trust level 0):

- **Epoch-End Deduplicated Batch Writeback (`EpochBufferedWriteback.lean`)**: Proves that `k` intra-epoch committed updates to hot key `x` (`x ← v_1, ..., x ← v_k`) coalesce to latest `v_k` plus `B_write - uniqueKeys` dummy writes, delivering **both** ACID atomicity and constant cloud ORAM write volume `B_write`!
- **Contention- & Abort-Oblivious Cloud Trace (`AbortTraceIndistinguish.lean`)**: Proves cloud ORAM I/O count `(epochReads, epochWrites)` is invariant with respect to transaction abort count `aborts ∈ [0, T]`!
- **Serializable Intra-Epoch Read-Your-Own-Writes + Snapshot Isolation (`MVCCEpochSnapshotRead.lean`)**: Proves aborted write buffers never pollute committed epoch state (`applyTx false state pending = state`).
- **Immediate-Writeback Rollback Side-Channel Counterexample (`ObladiSoundnessExtractor.lean`)**: Proves how naive transactional ORAM (`1` write + `1` undo-write on abort vs `1` write + `0` undo on commit) leaks contention/abort rates (`2 * aborted + committed ≠ committed` when `aborted > 0` — revealing flash-sale / stock-ticker hot keys to the cloud!).

| Paper result / invariant | Lean declarations | Source |
|---|---|---|
| Obladi's core insight: buffering all uncommitted & aborted writes inside trusted proxy epoch cache and flushing ONLY final deduplicated committed state `(epochWriteBatch B_fixed)` to cloud ORAM at epoch end! | `intra_epoch_hot_key_writes_coalesce_to_latest_committed_value`, `epoch_flush_issues_exact_constant_B_write_oram_ops`, `non_conflicting_keys_commute_in_epoch_buffer`, `epoch_coalescing_saves_k_minus_1_oram_evictions`, `read_from_buffer_returns_latest_write` | [`EpochBufferedWriteback.lean`](VerifiedObladi/EpochBufferedWriteback.lean) |
| Transaction-abort obliviousness: whether `0%` or `90%` of hot-key transactions abort due to contention inside an epoch, the external cloud ORAM observes the EXACT same fixed-size epoch read/write schedule! | `cloud_oram_trace_invariant_under_arbitrary_abort_rate`, `aborted_transaction_leaves_committed_epoch_state_untouched`, `committed_transaction_installs_new_version`, `k_consecutive_aborts_leave_state_invariant`, `multi_epoch_cumulative_io_deterministic` | [`AbortTraceIndistinguish.lean`](VerifiedObladi/AbortTraceIndistinguish.lean) |
| Multi-version concurrency control (`MVCC`) reading consistent committed pre-epoch snapshots plus own transaction local writes without locking ORAM paths | `read_your_own_uncommitted_write`, `unmodified_key_reads_consistent_epoch_snapshot`, `concurrent_uncommitted_tx_writes_invisible_to_reader`, `repeatable_read_across_concurrent_commits`, `write_skew_validation_detects_stale_read_version` | [`MVCCEpochSnapshotRead.lean`](VerifiedObladi/MVCCEpochSnapshotRead.lean) |
| Immediate-ORAM-writeback contention leak counterexample (executing ORAM writes immediately per SQL statement leaks hot-key contention spikes via abort-rollback ORAM traffic bursts!) | `naive_immediate_write_oram_leaks_contention_aborts_to_cloud`, `early_commit_ack_before_epoch_flush_loses_durability_on_proxy_crash`, `overflowing_unpadded_epoch_write_cap_reveals_burst`, `throttled_epoch_admission_guarantees_constant_flush` | [`ObladiSoundnessExtractor.lean`](VerifiedObladi/ObladiSoundnessExtractor.lean) |

Total machine-checked declarations audited: **19** (`0` `sorry`, `autoImplicit = false`, `relaxedAutoImplicit = false`, `-DwarningAsError=true`).

## Open Problems Encountered During Verification & Our Solutions

During Lean 4 mechanization, subtle specification obstacles and edge-case failure modes surfaced and were formally resolved:

1. **Why Naive "ACID Over ORAM" Leaks Contention Hotspots Through Rollback Undo Traffic ([`ObladiSoundnessExtractor.lean`](VerifiedObladi/ObladiSoundnessExtractor.lean))**:
   - **Open Problem During Verification**: Standard Path ORAM hides *which* address each single read/write accesses, leading developers to assume running 2PL/OCC transactions directly on top of Path ORAM is oblivious!
   - **Our Solution**: Not true! When two transactions conflict on a hot stock ticker and one aborts, immediate-write ORAM executes extra rollback/retry I/Os (`ioCount(conflict) > ioCount(disjoint)`), leaking *whether* concurrent clients touched the **same** key! Obladi's fixed-cadence epoch buffer completely decouples concurrency control from cloud ORAM I/O!
2. **Crash-Consistency Delayed Visibility Until Epoch Commit ([`EpochBufferedWriteback.lean`](VerifiedObladi/EpochBufferedWriteback.lean))**:
   - **Open Problem During Verification**: Returning `COMMIT OK` to external clients *before* the epoch flushes to untrusted cloud storage risks durability loss if the proxy crashes mid-epoch.
   - **Our Solution**: Obladi releases commit acknowledgments atomically at epoch boundary after encrypted redo-log + ORAM batch persistence.

## Scope

This repository mechanizes Obladi's epoch-buffered ORAM writeback coalescing, abort-rate trace invariance, MVCC rollback isolation, and immediate-writeback contention-leak counterexamples.

## Axiom Audit

[`VerifiedObladi/Audit/Axioms.lean`](VerifiedObladi/Audit/Axioms.lean) prints the transitive axioms of every public theorem and lemma in the library. Every declaration depends solely on a subset of Lean's standard foundational axioms (`[propext, Classical.choice, Quot.sound]`), with several algebraic identities requiring zero axioms (`[]`).

## Building

Install Lean via [elan](https://lean-lang.org/install/), then run:

```bash
lake exe cache get
lake build
lake env lean VerifiedObladi/Audit/Axioms.lean
```

## Citing This Formalization

If you reference or build upon this mechanized Lean 4 formalization in academic work, please cite both the original protocol paper and our formal verification artifact:

```bibtex
@misc{xu2026verified_obladi,
  author       = {Xu, Hao},
  title        = {{Verified Obladi}: A {Lean~4} Formalization of Epoch-Buffered Writeback Isolation, Abort-Free ORAM External Visibility, Multi-Version Read-Snapshot Consistency, and Immediate-Writeback Abort-Timing Side-Channel Counterexamples},
  year         = {2026},
  howpublished = {\url{https://github.com/Tongji708A/verified-obladi}},
  note         = {College of Electronic and Information Engineering, Tongji University. Lean~4.31.0 / Mathlib v4.31.0 reference formal verification artifact}
}
```

## Attribution, Disclaimer & License

- **Reference Formal Verification (Lean 4 Proof Scripts)**: Hao Xu (College of Electronic and Information Engineering, Tongji University), released under the [MIT License](LICENSE). The MIT License applies strictly to the independent Lean 4 proof scripts in this repository.
- **Original Protocol & Rights Disclaimer**: *Obladi: Oblivious Serializable Transactions in the Cloud* by Natacha Crooks, Matthew Burke, Ethan Cecchetti, Sitar Harel, Rachit Agarwal, and Lorenzo Alvisi (13th USENIX Symposium on Operating Systems Design and Implementation — OSDI 2018, pp. 727–743). All rights (including intellectual property, specification, and any applicable patent rights) and academic credit in the underlying cryptographic scheme belong solely to the original authors and their respective rightsholders; this repository only establishes an independent reference formal verification for academic study.
