import OMAReductions.R_Erdos1052_erdos_1052_R4_H1_R4_H2_R3_H1_R2_H1_R1
import Mathlib.NumberTheory.LegendreSymbol.QuadraticReciprocity

theorem OMA.solution :
    OMA.R_Erdos1052_erdos_1052_R4_H1_R4_H2_R3_H1_R2_H1_R1.H1 := by
  intro q r e hq hq3 hpf hdvd
  set k := (q + 1).factorization 2
  have hk : q + 1 = 2 ^ k := by
    have hp := Nat.prod_primeFactors_pow_factorization (Nat.succ_ne_zero q)
    rcases Finset.subset_singleton_iff.mp hpf with h | h
    · simp [h] at hp; have := hq.two_le; omega
    · simpa [h] using hp
  have hk3 : 3 ≤ k := by
    by_contra hlt; have : k ≤ 2 := by omega
    have := hq.two_le; interval_cases k <;> omega
  have hkodd : Odd k := by
    by_contra ho
    obtain ⟨m, hm⟩ := Nat.not_odd_iff_even.mp ho
    have h2m : 4 ≤ 2 ^ m := (by decide : 4 = 2 ^ 2) ▸ Nat.pow_le_pow_right (by decide : 0 < 2) (show 2 ≤ m by omega)
    have hfac : (2 ^ m - 1) * (2 ^ m + 1) = q := by
      have hsq : q + 1 = 2 ^ m * 2 ^ m := by rw [hk, hm, pow_add]
      zify [show 1 ≤ 2 ^ m by omega] at hsq ⊢; linarith
    rcases hq.eq_one_or_self_of_dvd (2 ^ m - 1) ⟨2 ^ m + 1, hfac.symm⟩ with h | h
    · omega
    · nlinarith [show 1 ≤ 2 ^ m - 1 by omega]
  have : Fact q.Prime := ⟨hq⟩
  have hno : ¬ IsSquare (-1 : ZMod q) := by
    rw [ZMod.exists_sq_eq_neg_one_iff]
    obtain ⟨t, ht⟩ := pow_dvd_pow 2 (show 2 ≤ k by omega); omega
  have hre : (r : ZMod q) ^ e = -1 :=
    eq_neg_of_add_eq_zero_right <| by simpa using (ZMod.natCast_eq_zero_iff _ _).mpr hdvd
  constructor
  · rintro rfl
    obtain ⟨m, hm⟩ := hkodd
    have h2k : (2 : ZMod q) ^ k = 1 := by
      have := congrArg (Nat.cast : ℕ → ZMod q) hk; simpa using this.symm
    refine hno ⟨((2 : ZMod q) ^ (m + 1)) ^ e, ?_⟩
    rw [← sq, ← pow_mul, mul_comm e, pow_mul, show ((2 : ZMod q) ^ (m + 1)) ^ 2 = 2 by
      calc _ = (2 : ZMod q) ^ k * 2 := by rw [hm]; ring
        _ = 2 := by rw [h2k, one_mul]]
    simpa using hre.symm
  · by_contra ho
    obtain ⟨t, ht⟩ := Nat.not_odd_iff_even.mp ho
    exact hno ⟨(r : ZMod q) ^ t, by rw [← pow_add, ← ht, hre]⟩
