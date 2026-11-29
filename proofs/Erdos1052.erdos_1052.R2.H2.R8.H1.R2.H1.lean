import OMAReductions.R_Erdos1052_erdos_1052_R2_H2_R8_H1_R2

/-!
# Proof of Erdos1052.erdos_1052.R2.H2.R8.H1.R2.H1

If a prime `p ≡ 7 (mod 8)` divides `2 ^ a + 1`, then `2` is a square in `ZMod p`
by the second supplement to quadratic reciprocity (`ZMod.exists_sq_eq_two_iff`),
so `-1 = 2 ^ a` is also a square in `ZMod p`. By the first supplement
(`ZMod.exists_sq_eq_neg_one_iff`), this forces `p % 4 ≠ 3`, contradicting `p % 8 = 7`.
-/

theorem OMA.solution : OMA.R_Erdos1052_erdos_1052_R2_H2_R8_H1_R2.H1 := by
  intro a p hp hdvd hmod
  have : Fact p.Prime := ⟨hp⟩
  have hp2 : p ≠ 2 := by omega
  obtain ⟨x, hx⟩ : IsSquare (2 : ZMod p) :=
    (ZMod.exists_sq_eq_two_iff hp2).mpr (Or.inr hmod)
  have hpow : (2 : ZMod p) ^ a = -1 := by
    have h0 : ((2 ^ a + 1 : ℕ) : ZMod p) = 0 :=
      (ZMod.natCast_eq_zero_iff (2 ^ a + 1) p).mpr hdvd
    push_cast at h0
    exact eq_neg_of_add_eq_zero_left h0
  have hneg1 : IsSquare (-1 : ZMod p) := by
    refine ⟨x ^ a, ?_⟩
    calc
      -1 = (2 : ZMod p) ^ a := hpow.symm
      _ = (x * x) ^ a := by rw [← hx]
      _ = x ^ a * x ^ a := by rw [mul_pow]
  have h4 : p % 4 ≠ 3 := ZMod.exists_sq_eq_neg_one_iff.mp hneg1
  omega
