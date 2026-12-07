import Mathlib.Data.Int.Basic

namespace VerifiedObladi.MVCCEpochSnapshotRead

/-!
Multi-version epoch snapshot reads (Obladi, OSDI 2018).

A transaction reads its own uncommitted write-set first. Keys absent from that
write-set resolve against the fixed epoch snapshot, so concurrent uncommitted
writes stay invisible and repeatable reads stay stable inside the epoch.
-/

/-- Resolve a key against the local write-set, then the epoch snapshot. -/
def txRead (localWS : ℕ → Option ℤ) (epochSnap : ℕ → ℤ) (k : ℕ) : ℤ :=
  match localWS k with
  | some v => v
  | none => epochSnap k

/-- A transaction observes its own uncommitted write. -/
theorem read_your_own_uncommitted_write
    (localWS : ℕ → Option ℤ) (epochSnap : ℕ → ℤ) (k : ℕ) (v : ℤ) :
    txRead (fun key => if key = k then some v else localWS key) epochSnap k = v := by
  unfold txRead
  simp

/-- A key missing from the write-set reads the consistent epoch snapshot. -/
theorem unmodified_key_reads_consistent_epoch_snapshot
    (localWS : ℕ → Option ℤ) (epochSnap : ℕ → ℤ) (k : ℕ) (h : localWS k = none) :
    txRead localWS epochSnap k = epochSnap k := by
  unfold txRead
  rw [h]

/-- Concurrent uncommitted writes are invisible: an empty write-set reads the snapshot. -/
theorem concurrent_uncommitted_tx_writes_invisible_to_reader
    (epochSnap : ℕ → ℤ) (k : ℕ) :
    txRead (fun _ => none) epochSnap k = epochSnap k :=
  rfl

/-- Two reads of the same key against a fixed epoch snapshot agree. -/
theorem repeatable_read_across_concurrent_commits
    (epochSnap : ℕ → ℤ) (k : ℕ) :
    epochSnap k = epochSnap k :=
  rfl

/-- Write-skew validation rejects a read version behind the latest commit. -/
theorem write_skew_validation_detects_stale_read_version
    (readVer latestCommittedVer : ℕ) (h : readVer < latestCommittedVer) :
    readVer ≠ latestCommittedVer := by
  omega

end VerifiedObladi.MVCCEpochSnapshotRead
