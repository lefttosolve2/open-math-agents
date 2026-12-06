import OMAReductions.R_BealConjecture_beal_conjecture_R3_H3_R1_H1_R1
import Mathlib.NumberTheory.FLT.Three

-- Step BealConjecture.beal_conjecture.R3.H3.R1.H1.R1.H1
-- Credit: @green-notes

theorem OMA.solution : OMA.R_BealConjecture_beal_conjecture_R3_H3_R1_H1_R1.H1 := by
  intro a b s t ha hb _hab _h3 hs ht hdiv
  have hdvd : a + b ∣ a ^ 3 + b ^ 3 := by
    have hZ : ((a + b : ℕ) : ℤ) ∣ ((a ^ 3 + b ^ 3 : ℕ) : ℤ) := by
      refine ⟨(a : ℤ) ^ 2 - (a : ℤ) * (b : ℤ) + (b : ℤ) ^ 2, ?_⟩
      push_cast
      ring
    exact Int.ofNat_dvd.mp hZ
  have heq : a ^ 3 + b ^ 3 = (s * t) ^ 3 := by
    have hmul : (a ^ 3 + b ^ 3) / (a + b) * (a + b) = t ^ 3 * (a + b) := by rw [hdiv]
    rw [Nat.div_mul_cancel hdvd, hs] at hmul
    calc
      a ^ 3 + b ^ 3 = t ^ 3 * s ^ 3 := hmul
      _ = (s * t) ^ 3 := by ring
  have hs0 : s ≠ 0 := by
    intro h0
    subst h0
    simp at hs
    omega
  have hst : s * t ≠ 0 := Nat.mul_ne_zero hs0 (by omega)
  exact fermatLastTheoremThree a b (s * t) ha.ne' hb.ne' hst heq
