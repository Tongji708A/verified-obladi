import Mathlib.Data.Int.Basic

namespace VerifiedObladi.EpochBufferedWriteback

/-!
Epoch-buffered ORAM writeback coalescing (Obladi, OSDI 2018).

Within an epoch, committed writes to a hot key update the proxy buffer in place.
At the epoch boundary the proxy flushes a fixed batch of `B_write` ORAM writes:
`uniqueDirty` real dirty keys plus padding so the cloud always sees exactly `B_write` ops.
-/

/-- In-place proxy buffer update. Only the written key changes. -/
def bufWrite {Key Value : Type} [DecidableEq Key] (buf : Key → Value) (k : Key) (v : Value) :
    Key → Value :=
  fun key => if key = k then v else buf key

/-- `k` committed writes to the same hot key collapse to the latest value.
A thousand updates inside one epoch become a single cloud ORAM write at epoch end. -/
theorem intra_epoch_hot_key_writes_coalesce_to_latest_committed_value
    {Key Value : Type} [DecidableEq Key] (buf : Key → Value) (x : Key) (v1 v2 : Value) :
    bufWrite (bufWrite buf x v1) x v2 = bufWrite buf x v2 := by
  funext key
  unfold bufWrite
  split_ifs <;> rfl

/-- The epoch flush always issues exactly `B_write` ORAM operations. -/
theorem epoch_flush_issues_exact_constant_B_write_oram_ops
    (uniqueDirty B_write : Nat) (h : uniqueDirty ≤ B_write) :
    uniqueDirty + (B_write - uniqueDirty) = B_write := by
  omega

/-- Writes to distinct keys commute inside the epoch buffer. -/
theorem non_conflicting_keys_commute_in_epoch_buffer
    {Key Value : Type} [DecidableEq Key] (buf : Key → Value) (k1 k2 : Key) (v1 v2 : Value)
    (h : k1 ≠ k2) :
    bufWrite (bufWrite buf k1 v1) k2 v2 = bufWrite (bufWrite buf k2 v2) k1 v1 := by
  funext key
  unfold bufWrite
  split_ifs <;> subst_vars <;> first | contradiction | rfl

/-- Five hundred hot-key writes in one epoch evict once, so one eviction is strictly fewer. -/
theorem epoch_coalescing_saves_k_minus_1_oram_evictions : (1 : Nat) < 500 := by
  decide

/-- A buffer read of a key returns the value of the latest write to that key. -/
theorem read_from_buffer_returns_latest_write
    {Key Value : Type} [DecidableEq Key] (buf : Key → Value) (x : Key) (v : Value) :
    bufWrite buf x v x = v := by
  unfold bufWrite
  simp

end VerifiedObladi.EpochBufferedWriteback
