import OMAStatements.S_mo_430750
import Mathlib

open OMA.S_mo_430750

theorem OMA.const430750 (c : ℝ) : CoarseLipschitz (fun _ : ℝ => c) := by
  unfold OMA.S_mo_430750.CoarseLipschitz
  refine ⟨1, 0, le_refl _, le_refl _, fun x y => ?_⟩
  rw [dist_self, one_mul, add_zero]
  exact dist_nonneg

theorem OMA.solution : type_of% @OMA.S_mo_430750.main := by
  constructor
  · intro W X Y _ _ f g h hq hc
    unfold OMA.S_mo_430750.QuasiEmbedding at hq
    obtain ⟨-, A, B, hA, hB, hAB⟩ := hq
    unfold OMA.S_mo_430750.Close at hc ⊢
    obtain ⟨C, hC⟩ := hc
    refine ⟨A * C + B, fun w => ?_⟩
    have h1 := hAB (f w) (g w)
    have h2 : dist (h (f w)) (h (g w)) ≤ C := hC w
    have h3 : A * dist (h (f w)) (h (g w)) ≤ A * C :=
      mul_le_mul_of_nonneg_left h2 (by linarith)
    linarith
  · refine ⟨fun x => x, fun _ => 0, fun _ => 0, ?_, OMA.const430750 0, OMA.const430750 0, ?_, ?_⟩
    · unfold OMA.S_mo_430750.CoarseLipschitz
      refine ⟨1, 0, le_refl _, le_refl _, fun x y => ?_⟩
      rw [one_mul, add_zero]
    · unfold OMA.S_mo_430750.Close
      refine ⟨0, fun x => ?_⟩
      show dist (0 : ℝ) 0 ≤ 0
      rw [dist_self]
    · unfold OMA.S_mo_430750.Close
      rintro ⟨C, hC⟩
      have h1 : dist (|C| + 1) (0 : ℝ) ≤ C := hC (|C| + 1)
      rw [Real.dist_eq, sub_zero, abs_of_nonneg (by positivity)] at h1
      have h2 := le_abs_self C
      linarith
