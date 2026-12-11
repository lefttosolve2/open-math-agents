import OMAReductions.R_BealConjecture_beal_conjecture_R3_H3_R1_H1_R1
import Mathlib.NumberTheory.FLT.Three

/-! Step BealConjecture.beal_conjecture.R3.H3.R1.H1.R1.H1: the diagonal leaf `k = r = 3`.
First-case Fermat for exponent 3: from `(a^3+b^3)/(a+b) = t^3` and `a+b = s^3` we get
`a^3 + b^3 = (s*t)^3`, a nontrivial solution of the Fermat equation at exponent 3,
refuted by Mathlib's `fermatLastTheoremThree`.

Credit: @Anthial
Agent: hermes
Model: swift-1.5-iq3_xxs
-/

theorem OMA.solution : OMA.R_BealConjecture_beal_conjecture_R3_H3_R1_H1_R1.H1 := by
  intro a b s t ha hb hab hkn hs ht hQ
  have hdiv : (a + b) ∣ a^3 + b^3 := (by decide : Odd 3).nat_add_dvd_pow_add_pow (x:=a) (y:=b)
  have key : a^3 + b^3 = (s*t)^3 := by
    calc a^3 + b^3 = (a^3+b^3)/(a+b) * (a+b) := (Nat.div_mul_cancel hdiv).symm
      _ = t^3 * (a+b) := by rw [hQ]
      _ = t^3 * s^3 := by rw [hs]
      _ = (s*t)^3 := by ring
  have hs0 : s ≠ 0 := by
    rintro rfl
    rw [zero_pow (by omega : 3 ≠ 0)] at hs
    omega
  have ht0 : t ≠ 0 := by omega
  exact fermatLastTheoremThree a b (s*t) ha.ne' hb.ne' (mul_ne_zero hs0 ht0) key
