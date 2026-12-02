import OMAStatements.S_mo_288295
import Mathlib

open OMA.S_mo_288295

theorem OMA.solution : type_of% @OMA.S_mo_288295.main := by
  intro d x hne
  obtain ⟨s, hs⟩ : ∃ s : ℝ, s = ‖x 0 - x 1‖ ^ 2 := ⟨_, rfl⟩
  have hspos : 0 < s := by
    rw [hs]
    exact pow_pos (norm_pos_iff.2 (sub_ne_zero.2 hne)) 2
  have hdet : (fun l : ℝ => (gaussKernel x l).det)
      = fun l => 1 - Real.exp (-(l * s)) * Real.exp (-(l * s)) := by
    funext l
    unfold OMA.S_mo_288295.gaussKernel
    rw [Matrix.det_fin_two]
    simp only [Matrix.of_apply, sub_self, norm_zero]
    have e : ‖x 1 - x 0‖ = ‖x 0 - x 1‖ := norm_sub_rev _ _
    rw [e, ← hs]
    simp
  have hh : ∀ l : ℝ, HasDerivAt (fun l : ℝ => Real.exp (-(l * s)))
      (Real.exp (-(l * s)) * (-s)) l := by
    intro l
    have h := ((hasDerivAt_id l).mul_const s).neg.exp
    simpa using h
  have hg : HasDerivAt (fun l : ℝ => 1 - Real.exp (-(l * s)) * Real.exp (-(l * s))) (2 * s) 0 := by
    have h := ((hh 0).mul (hh 0)).const_sub 1
    refine h.congr_deriv ?_
    simp
    ring
  refine ⟨?_, fun k hk => ?_⟩
  · show iteratedDeriv 1 (fun l : ℝ => (gaussKernel x l).det) 0 ≠ 0
    rw [iteratedDeriv_one, hdet, hg.deriv]
    positivity
  · by_contra hlt
    have hk0 : k = 0 := by omega
    apply hk
    rw [hk0, iteratedDeriv_zero]
    have h0 := congrFun hdet 0
    show (gaussKernel x 0).det = 0
    rw [h0]
    simp
