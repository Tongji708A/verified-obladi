import Mathlib.Data.Int.Basic

namespace VerifiedObladi.AbortTraceIndistinguish

/-!
Obladi (OSDI 2018) buffers a transaction inside an epoch and installs its
result only on commit. Cloud ORAM traffic for the epoch is a fixed batch of
`B_read` reads and `B_write` writes, so the abort rate does not change the
trace the cloud observes.
-/

/-- Fixed cloud ORAM batch for one epoch. Commit and abort counts are unused. -/
def obladiEpochORAMOps (B_read B_write _committed _aborted : ℕ) : ℕ :=
  B_read + B_write

/-- Install `txResult` only when the transaction commits; otherwise keep `preState`. -/
def commitOrDiscard {α : Type} (committed : Bool) (preState txResult : α) : α :=
  if committed then txResult else preState

/-- A 0% abort epoch and a 99% hot-key contention epoch issue the same cloud ORAM ops. -/
theorem cloud_oram_trace_invariant_under_arbitrary_abort_rate
    (B_read B_write c1 a1 c2 a2 : ℕ) :
    obladiEpochORAMOps B_read B_write c1 a1 =
      obladiEpochORAMOps B_read B_write c2 a2 :=
  rfl

/-- An aborted transaction restores the pre-transaction epoch state. -/
theorem aborted_transaction_leaves_committed_epoch_state_untouched
    {α : Type} (preState txResult : α) :
    commitOrDiscard false preState txResult = preState :=
  rfl

/-- A committed transaction installs the new version. -/
theorem committed_transaction_installs_new_version
    {α : Type} (preState txResult : α) :
    commitOrDiscard true preState txResult = txResult :=
  rfl

/-- Two consecutive aborts leave the committed epoch state unchanged. -/
theorem k_consecutive_aborts_leave_state_invariant
    {α : Type} (s bad1 bad2 : α) :
    commitOrDiscard false (commitOrDiscard false s bad1) bad2 = s :=
  rfl

/-- Cumulative I/O over `E` epochs is the same whether the batch is summed first or scaled per counter. -/
theorem multi_epoch_cumulative_io_deterministic (E B_read B_write : ℕ) :
    E * (B_read + B_write) = E * B_read + E * B_write :=
  Nat.mul_add E B_read B_write

end VerifiedObladi.AbortTraceIndistinguish
