import OMAStatements.S_mse_1622601
import Mathlib

theorem OMA.solution : type_of% @OMA.S_mse_1622601.main := by
  intro n hn a b ha hab
  have hb : 0 < b := ha.trans hab
  have key : ∀ i ∈ Finset.range n, b ^ (n - 1 - i) * a ^ i ≤ b ^ (n - 1) := fun i hi => by
    have hi' := Finset.mem_range.mp hi
    calc b ^ (n - 1 - i) * a ^ i ≤ b ^ (n - 1 - i) * b ^ i :=
          mul_le_mul_of_nonneg_left (pow_le_pow_left₀ ha.le hab.le i) (pow_nonneg hb.le _)
      _ = b ^ (n - 1) := by rw [← pow_add]; congr 1; omega
  have hlt : ∃ i ∈ Finset.range n, b ^ (n - 1 - i) * a ^ i < b ^ (n - 1) := by
    refine ⟨1, Finset.mem_range.mpr (by omega), ?_⟩
    calc b ^ (n - 1 - 1) * a ^ 1 < b ^ (n - 1 - 1) * b ^ 1 :=
          mul_lt_mul_of_pos_left (by simpa using hab) (pow_pos hb _)
      _ = b ^ (n - 1) := by rw [← pow_add]; congr 1; omega
  have := Finset.sum_lt_sum key hlt
  rw [Finset.sum_const, Finset.card_range, nsmul_eq_mul] at this
  exact this
