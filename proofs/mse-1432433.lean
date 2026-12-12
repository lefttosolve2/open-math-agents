import OMAStatements.S_mse_1432433
import Mathlib

theorem OMA.solution : type_of% @OMA.S_mse_1432433.main := by
  intro p hp
  rcases hp.eq_two_or_odd' with rfl | hodd
  · rw [show (∑ i ∈ Finset.range 2, i) = 1 by simp [Finset.sum_range_succ]]
    exact Nat.modEq_one
  · haveI := Fact.mk hp
    have hp3 : 3 ≤ p := by
      have := hp.two_le
      rcases hodd with ⟨k, rfl⟩
      omega
    have hdvd2 : 2 ∣ p - 1 := by
      rcases hodd with ⟨k, rfl⟩
      exact ⟨k, by omega⟩
    have hS : (∑ i ∈ Finset.range p, i) = p * ((p - 1) / 2) := by
      rw [Finset.sum_range_id, Nat.mul_div_assoc p hdvd2]
    rw [hS]
    have h1 : Nat.factorial (p - 1) ≡ p - 1 [MOD p] := by
      rw [← ZMod.natCast_eq_natCast_iff, ZMod.wilsons_lemma, Nat.cast_sub hp.one_le, ZMod.natCast_self, Nat.cast_one] <;> ring
    have hm : (p - 1) / 2 ∣ p - 1 := Nat.div_dvd_of_dvd hdvd2
    have h2 : Nat.factorial (p - 1) ≡ p - 1 [MOD (p - 1) / 2] := by
      have a1 : (p - 1) / 2 ∣ Nat.factorial (p - 1) := hm.trans (Nat.dvd_factorial (by omega) le_rfl)
      exact (Nat.modEq_zero_iff_dvd.mpr a1).trans (Nat.modEq_zero_iff_dvd.mpr hm).symm
    have hcop : Nat.Coprime p ((p - 1) / 2) :=
      (Nat.Prime.coprime_iff_not_dvd hp).mpr (Nat.not_dvd_of_pos_of_lt (by omega) (by omega))
    exact (Nat.modEq_and_modEq_iff_modEq_mul hcop).mp ⟨h1, h2⟩
