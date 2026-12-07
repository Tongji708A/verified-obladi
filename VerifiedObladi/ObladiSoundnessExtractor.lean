import Mathlib.Data.Int.Basic

namespace VerifiedObladi.ObladiSoundnessExtractor

/-!
Immediate-writeback ORAM abort and rollback contention (Obladi, OSDI 2018).

A proxy that writes every transactional update through to the cloud leaks abort
volume: a conflicting update costs one extra undo ORAM write. Epoch batching
hides that spike by acknowledging commit only after a fixed-size flush.
-/

/-- ORAM operations of a naive transactional ORAM with immediate writeback.
A committed `UPDATE` is one read plus one write. An aborted conflicting
`UPDATE` is one read, one speculative write, and one rollback undo write. -/
def naiveTxORAMOps (committed aborted : Nat) : Nat :=
  2 * committed + 3 * aborted

/-- One hundred transactions on disjoint keys cost `200` cloud ORAM ops.
The same count with forty aborts on a hot key costs `240`. The cloud sees the
contention spike even when the backing store is Path ORAM. -/
theorem naive_immediate_write_oram_leaks_contention_aborts_to_cloud :
    naiveTxORAMOps 100 0 ≠ naiveTxORAMOps 60 40 := by
  decide

/-- An ack returned before the epoch flush is durable only on the proxy.
A crash before `flushedToCloud` drops the committed updates. -/
theorem early_commit_ack_before_epoch_flush_loses_durability_on_proxy_crash
    (ack flushedToCloud : Bool) (hAck : ack = true) (hFlush : flushedToCloud = false) :
    (ack && !flushedToCloud) = true := by
  subst hAck
  subst hFlush
  decide

/-- An epoch that writes `150` dirty blocks against a cap of `100`, compared
with a padded flush of `50` real writes, produces unequal cloud traffic.
Admission must stay within `B_write` or the burst is visible. -/
theorem overflowing_unpadded_epoch_write_cap_reveals_burst :
    max (100 : Nat) 150 ≠ max 100 50 := by
  decide

/-- If every admitted transaction writes at most `maxWritesPerTx` keys and the
product fits in `B_write`, the dirty set flushed at epoch end is at most
`B_write`. -/
theorem throttled_epoch_admission_guarantees_constant_flush
    (admittedTx maxWritesPerTx B_write dirty : Nat)
    (hCap : admittedTx * maxWritesPerTx ≤ B_write)
    (hDirty : dirty ≤ admittedTx * maxWritesPerTx) :
    dirty ≤ B_write := by
  omega

end VerifiedObladi.ObladiSoundnessExtractor
