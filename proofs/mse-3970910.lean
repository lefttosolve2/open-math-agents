import OMAStatements.S_mse_3970910
import Mathlib

theorem OMA.solution : type_of% @OMA.S_mse_3970910.main := by
  intro R _ A B h k hk
  obtain ⟨m, rfl⟩ : ∃ m, k = m + 1 := ⟨k - 1, by omega⟩
  clear hk
  rw [Nat.add_sub_cancel]
  induction m with
  | zero => simp [h]
  | succ m ih =>
    have e : A ^ (m + 1 + 1) * B - B * A ^ (m + 1 + 1) =
        A * (A ^ (m + 1) * B - B * A ^ (m + 1)) + (A * B - B * A) * A ^ (m + 1) := by
      rw [pow_succ' A (m + 1)]
      noncomm_ring
    rw [e, ih, h, ← nsmul_eq_mul, ← nsmul_eq_mul, mul_smul_comm, ← pow_succ', one_mul,
      succ_nsmul (A ^ (m + 1)) (m + 1)]
