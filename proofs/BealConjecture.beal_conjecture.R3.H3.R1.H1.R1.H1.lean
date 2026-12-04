import OMAReductions.R_BealConjecture_beal_conjecture_R3_H3_R1_H1_R1
import Mathlib.NumberTheory.FLT.Three

theorem OMA.solution : OMA.R_BealConjecture_beal_conjecture_R3_H3_R1_H1_R1.H1 := by
  intro a b s t ha hb _ _ hs ht h
  have hodd : Odd 3 := ⟨1, by norm_num⟩
  have hdvd : a + b ∣ a ^ 3 + b ^ 3 := hodd.nat_add_dvd_pow_add_pow a b
  have key : a ^ 3 + b ^ 3 = (s * t) ^ 3 := by
    calc a ^ 3 + b ^ 3 = (a + b) * ((a ^ 3 + b ^ 3) / (a + b)) :=
          (Nat.mul_div_cancel' hdvd).symm
      _ = s ^ 3 * t ^ 3 := by rw [h, hs]
      _ = (s * t) ^ 3 := (mul_pow s t 3).symm
  have hs0 : s ≠ 0 := by
    rintro rfl
    rw [zero_pow (by norm_num)] at hs
    omega
  have ht0 : t ≠ 0 := by omega
  exact (fermatLastTheoremThree : FermatLastTheoremWith ℕ 3) a b (s * t) ha.ne' hb.ne'
    (mul_ne_zero hs0 ht0) key
