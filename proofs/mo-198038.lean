import OMAStatements.S_mo_198038
import Mathlib

open MeasureTheory Set

theorem OMA.solution : type_of% @OMA.S_mo_198038.main := by
  classical
  intro Ω _ μ _ A hA c d U V hU hV hV0
  have h1 : OMA.S_mo_198038.payoff μ A c d U V = ∫ ω in A, c * U ω - d * V ω ∂μ := by
    unfold OMA.S_mo_198038.payoff
    rw [integral_piecewise hA ((hU.const_mul c).integrableOn) ((hV.const_mul d).integrableOn),
      setIntegral_compl hA (hV.const_mul d),
      show ∫ x, d * V x ∂μ = d * ∫ x, V x ∂μ from integral_const_mul d V, hV0,
      integral_sub ((hU.const_mul c).integrableOn) ((hV.const_mul d).integrableOn)]
    ring
  refine ⟨h1, ?_, ?_⟩
  · intro hUV
    rw [h1, integral_sub ((hU.const_mul c).integrableOn) ((hV.const_mul d).integrableOn),
      integral_const_mul, integral_const_mul, hUV]
    ring
  · intro Z z hZ hZi hmeas
    set S : Set Ω := {ω | z ≤ Z ω} with hSdef
    have hS : MeasurableSet S := measurableSet_le measurable_const hZ
    have eA := integral_inter_add_sdiff (μ := μ) (f := Z) hS hZi.integrableOn (s := A)
    have eS := integral_inter_add_sdiff (μ := μ) (f := Z) hA hZi.integrableOn (s := S)
    have mA := measureReal_inter_add_sdiff (μ := μ) (s := A) hS
    have mS := measureReal_inter_add_sdiff (μ := μ) (s := S) hA
    have hint : A ∩ S = S ∩ A := inter_comm A S
    have i1 : z * μ.real (S \ A) ≤ ∫ ω in S \ A, Z ω ∂μ :=
      setIntegral_ge_of_const_le_real (hS.diff hA) (measure_ne_top _ _)
        (fun x hx => hx.1) hZi.integrableOn
    have i2 : ∫ ω in A \ S, Z ω ∂μ ≤ z * μ.real (A \ S) := by
      have := setIntegral_ge_of_const_le_real (μ := μ) (f := fun ω => -Z ω) (c := -z)
        (hA.diff hS) (measure_ne_top _ _)
        (fun x hx => by
          have : ¬ z ≤ Z x := hx.2
          simp only [neg_le_neg_iff]; linarith [not_le.mp this])
        hZi.neg.integrableOn
      rw [integral_neg] at this
      linarith
    rw [← eA, ← eS, hint]
    have : μ.real (S \ A) = μ.real (A \ S) := by
      rw [hint] at mA; linarith
    rw [this] at i1
    linarith
