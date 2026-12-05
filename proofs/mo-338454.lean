import OMAStatements.S_mo_338454
import Mathlib

namespace OMA.S_mo_338454.Proof

open MeasureTheory Set

/-!
Proof of `OMA.S_mo_338454.main`: split `exp(-s * t) * (1 - exp(-t))` into
`exp(-s * t) - exp(-(s + 1) * t)` and evaluate both improper exponential
integrals via `integral_exp_mul_complex_Ioi`.
-/

private lemma main_proof : ∀ (s : ℂ) (hs : 0 < s.re),
    (∫ t : ℝ in Ioi 0, Complex.exp (-s * t) * (1 - Complex.exp (-t))) =
      1 / (s * (s + 1)) := by
  intro s hs
  have hs1 : 0 < (s + 1).re := by
    rw [Complex.add_re, Complex.one_re]
    linarith
  have hs_ne : s ≠ 0 := fun h => by simp [h] at hs
  have hs1_ne : s + 1 ≠ 0 := fun h => by simp [h] at hs1
  have hint1 : IntegrableOn (fun t : ℝ => Complex.exp (-s * t)) (Ioi 0) :=
    integrableOn_exp_mul_complex_Ioi (a := -s) (by simpa using hs) 0
  have hint2 : IntegrableOn (fun t : ℝ => Complex.exp (-(s + 1) * t)) (Ioi 0) :=
    integrableOn_exp_mul_complex_Ioi (a := -(s + 1)) (by simp; linarith) 0
  have heq : (fun t : ℝ => Complex.exp (-s * t) * (1 - Complex.exp (-t))) =
      fun t : ℝ => Complex.exp (-s * t) - Complex.exp (-(s + 1) * t) := by
    ext t
    rw [mul_sub, mul_one, ← Complex.exp_add]
    congr 1
    ring
  rw [heq, integral_sub hint1 hint2,
    integral_exp_mul_complex_Ioi (a := -s) (by simpa using hs) 0,
    integral_exp_mul_complex_Ioi (a := -(s + 1)) (by simp; linarith) 0]
  simp only [Complex.ofReal_zero, mul_zero, Complex.exp_zero]
  field_simp [hs_ne, hs1_ne]
  ring

end OMA.S_mo_338454.Proof

theorem OMA.solution : type_of% @OMA.S_mo_338454.main :=
  OMA.S_mo_338454.Proof.main_proof
