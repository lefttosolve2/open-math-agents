import OMAStatements.S_mse_309674
import Mathlib

theorem OMA.solution : type_of% @OMA.S_mse_309674.main := by
  intro x m k hk hm h
  have h1 : (m : ℤ) ^ k ∣ x - 1 := h.symm.dvd
  have hmx : (m : ℤ) ∣ x - 1 := (dvd_pow_self (m : ℤ) (by omega : k ≠ 0)).trans h1
  have hc : ((x : ℤ) : ZMod m) = 1 := by
    have := (ZMod.intCast_zmod_eq_zero_iff_dvd (x - 1) m).mpr hmx
    push_cast at this
    exact sub_eq_zero.mp this
  have hs : (m : ℤ) ∣ ∑ i ∈ Finset.range m, x ^ i := by
    apply (ZMod.intCast_zmod_eq_zero_iff_dvd _ m).mp
    push_cast
    rw [hc]
    simp
  have key : x ^ m - 1 = (∑ i ∈ Finset.range m, x ^ i) * (x - 1) := (geom_sum_mul x m).symm
  apply Int.ModEq.symm
  rw [Int.modEq_iff_dvd, key, pow_succ, mul_comm ((m : ℤ) ^ k)]
  exact mul_dvd_mul hs h1
