import OMAReductions.R_BealConjecture_beal_conjecture_R3_H3_R1_H1_R1
import Mathlib.NumberTheory.FLT.Three

/-! The diagonal cubic case follows from Fermat's Last Theorem for exponent three. -/

theorem OMA.solution : OMA.R_BealConjecture_beal_conjecture_R3_H3_R1_H1_R1.H1 := by
  intro a b s t ha hb _ _ hsum ht hquot
  have hdvd : a + b ∣ a ^ 3 + b ^ 3 :=
    Odd.nat_add_dvd_pow_add_pow a b (show Odd 3 from ⟨1, rfl⟩)
  have hcube : a ^ 3 + b ^ 3 = (s * t) ^ 3 := by
    calc
      a ^ 3 + b ^ 3 = ((a ^ 3 + b ^ 3) / (a + b)) * (a + b) :=
        (Nat.div_mul_cancel hdvd).symm
      _ = (s * t) ^ 3 := by rw [hquot, hsum, mul_pow, mul_comm (t ^ 3)]
  have hs : s ≠ 0 := by
    intro hz
    have hzero : a + b = 0 := by simpa [hz] using hsum
    omega
  have ht0 : t ≠ 0 := by omega
  exact fermatLastTheoremThree a b (s * t) ha.ne' hb.ne' (mul_ne_zero hs ht0) hcube
