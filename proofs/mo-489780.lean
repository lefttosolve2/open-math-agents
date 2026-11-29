import OMAStatements.S_mo_489780
import Mathlib

theorem OMA.solution : type_of% @OMA.S_mo_489780.main := by
  intro H _ _ _ A s t hA hs hst
  have ht : 0 ≤ t := hs.trans hst
  have hsa : IsSelfAdjoint A := IsSelfAdjoint.of_nonneg hA
  have hAs : CFC.rpow A s = cfc (fun x : ℝ => x ^ s) A := CFC.rpow_eq_cfc_real hA
  have hAt : CFC.rpow A t = cfc (fun x : ℝ => x ^ t) A := CFC.rpow_eq_cfc_real hA
  have hspec : ∀ x ∈ spectrum ℝ A, 0 ≤ x := fun x hx => spectrum_nonneg_of_nonneg hA hx
  have hfs : ContinuousOn (fun x : ℝ => x ^ s) (spectrum ℝ A) :=
    (Real.continuous_rpow_const hs).continuousOn
  have hft : ContinuousOn (fun x : ℝ => x ^ t) (spectrum ℝ A) :=
    (Real.continuous_rpow_const ht).continuousOn
  have hg : ContinuousOn (fun _ : ℝ => (1 : ℝ)) (spectrum ℝ A) := continuousOn_const
  have hle : ∀ x ∈ spectrum ℝ A, x ^ s ≤ x ^ t + 1 := by
    intro x hx
    have h0 := hspec x hx
    rcases le_total x 1 with h | h
    · have := Real.rpow_le_one h0 h hs
      have := Real.rpow_nonneg h0 t
      linarith
    · have := Real.rpow_le_rpow_of_exponent_le h hst
      linarith
  have h1 : cfc (fun x : ℝ => x ^ s) A ≤ cfc (fun x : ℝ => x ^ t + 1) A :=
    cfc_mono hle
  have h2 : cfc (fun x : ℝ => x ^ t + 1) A = CFC.rpow A t + 1 := by
    rw [cfc_add (R := ℝ) (a := A) (f := fun x : ℝ => x ^ t) (g := fun _ => (1 : ℝ)) (hf := hft) (hg := hg), cfc_const_one (R := ℝ) (a := A) (ha := hsa), hAt]
  rw [h2, ← hAs] at h1
  exact h1
