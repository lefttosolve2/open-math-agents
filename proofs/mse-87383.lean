import OMAStatements.S_mse_87383
import Mathlib

theorem OMA.solution : type_of% @OMA.S_mse_87383.main := by
  intro a b k n h
  have hd : ((k : ℤ) * n) ∣ a - b := Int.ModEq.dvd h.symm
  have hk : (k : ℤ) ∣ a - b := dvd_trans (dvd_mul_right _ _) hd
  have hab : (a : ZMod k) = (b : ZMod k) := ((ZMod.intCast_eq_intCast_iff_dvd_sub b a k).mpr hk).symm
  have hS : (k : ℤ) ∣ ∑ i ∈ Finset.range k, a ^ i * b ^ (k - 1 - i) := by
    have h0 : ((0 : ℤ) : ZMod k) = ((∑ i ∈ Finset.range k, a ^ i * b ^ (k - 1 - i) : ℤ) : ZMod k) := by
      push_cast
      rw [hab]
      have hc : ∀ i ∈ Finset.range k, (b : ZMod k) ^ i * (b : ZMod k) ^ (k - 1 - i) = (b : ZMod k) ^ (k - 1) := by
        intro i hi
        rw [← pow_add]
        congr 1
        have := Finset.mem_range.mp hi
        omega
      rw [Finset.sum_congr rfl hc, Finset.sum_const, Finset.card_range, nsmul_eq_mul, ZMod.natCast_self, zero_mul]
    have := (ZMod.intCast_eq_intCast_iff_dvd_sub 0 _ k).mp h0
    simpa using this
  apply Int.ModEq.symm
  rw [Int.modEq_iff_dvd, ← geom_sum₂_mul]
  have := mul_dvd_mul hS hd
  rwa [show (k : ℤ) ^ 2 * n = k * (k * n) by ring]
