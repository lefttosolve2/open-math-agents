import OMAStatements.S_arxiv_2010_14600
import Mathlib

namespace OMA.PTikhonov

open OMA.S_arxiv_2010_14600
open scoped RealInnerProductSpace

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [CompleteSpace E]

lemma hess_apply (K : E →L[ℝ] E) (β : ℝ) (z : E) :
    hessian K β z = ContinuousLinearMap.adjoint K (K z) + β • z := by
  simp [hessian]

lemma expand (K : E →L[ℝ] E) (u : E) (β : ℝ) (z e : E) :
    cost K u β (z + e) - cost K u β z =
      ⟪hessian K β z - ContinuousLinearMap.adjoint K u, e⟫
        + (‖K e‖ ^ 2 + β * ‖e‖ ^ 2) / 2 := by
  have h1 : K (z + e) - u = (K z - u) + K e := by rw [map_add]; abel
  have h2 : ⟪K z - u, K e⟫ =
      ⟪ContinuousLinearMap.adjoint K (K z), e⟫ - ⟪ContinuousLinearMap.adjoint K u, e⟫ := by
    rw [← inner_sub_left, ← map_sub, ContinuousLinearMap.adjoint_inner_left]
  simp only [cost, h1, norm_add_sq_real, hess_apply, h2, inner_add_left, inner_sub_left,
    real_inner_smul_left]
  ring

lemma expand_smul (K : E →L[ℝ] E) (u : E) (β : ℝ) (z e : E) (t : ℝ) :
    cost K u β (z + t • e) - cost K u β z =
      t * ⟪hessian K β z - ContinuousLinearMap.adjoint K u, e⟫
        + t ^ 2 * ((‖K e‖ ^ 2 + β * ‖e‖ ^ 2) / 2) := by
  rw [expand]
  simp only [map_smul, norm_smul, real_inner_smul_right, mul_pow, Real.norm_eq_abs, sq_abs]
  ring

lemma min_of_eq (K : E →L[ℝ] E) (u : E) (β : ℝ) (hβ : 0 < β) (z : E)
    (hz : hessian K β z = ContinuousLinearMap.adjoint K u) (w : E) :
    cost K u β w - cost K u β z = (‖K (w - z)‖ ^ 2 + β * ‖w - z‖ ^ 2) / 2 := by
  have := expand K u β z (w - z)
  rw [hz, sub_self, inner_zero_left, zero_add, add_sub_cancel] at this
  exact this

lemma eq_of_min (K : E →L[ℝ] E) (u : E) (β : ℝ) (hβ : 0 < β) (z : E)
    (hz : ∀ w, cost K u β z ≤ cost K u β w) :
    hessian K β z = ContinuousLinearMap.adjoint K u := by
  set g := hessian K β z - ContinuousLinearMap.adjoint K u with hg
  set C := (‖K g‖ ^ 2 + β * ‖g‖ ^ 2) / 2 with hC
  have hC0 : 0 ≤ C := by positivity
  have hA : ⟪g, g⟫ = ‖g‖ ^ 2 := real_inner_self_eq_norm_sq g
  have key : ∀ s : ℝ, 0 ≤ -s * ‖g‖ ^ 2 + s ^ 2 * C := by
    intro s
    have h := expand_smul K u β z g (-s)
    rw [← hg, hA] at h
    have := hz (z + (-s) • g)
    nlinarith
  have hA0 : ‖g‖ ^ 2 = 0 := by
    by_contra hne
    have hpos : 0 < ‖g‖ ^ 2 := lt_of_le_of_ne (by positivity) (Ne.symm hne)
    set A := ‖g‖ ^ 2 with hAdef
    have hs : 0 < A / (2 * (C + 1)) := by positivity
    have h := key (A / (2 * (C + 1)))
    have h' : 0 ≤ A / (2 * (C + 1)) * (A / (2 * (C + 1)) * C - A) := by nlinarith [h]
    have h'' : 0 ≤ A / (2 * (C + 1)) * C - A := (mul_nonneg_iff_of_pos_left hs).1 h'
    have h3 : A / (2 * (C + 1)) * C < A := by
      rw [div_mul_eq_mul_div, div_lt_iff₀ (by positivity)]
      nlinarith
    linarith
  have : g = 0 := by
    have := pow_eq_zero_iff (n := 2) (by norm_num) |>.1 hA0
    exact norm_eq_zero.1 this
  exact sub_eq_zero.1 this

lemma exists_sol (K : E →L[ℝ] E) (u : E) (β : ℝ) (hβ : 0 < β) :
    ∃ z, hessian K β z = ContinuousLinearMap.adjoint K u := by
  set H := hessian K β with hH
  let B : E →L[ℝ] E →L[ℝ] ℝ := (innerSL ℝ).comp H
  have hB : ∀ v w, B v w = ⟪H v, w⟫ := fun v w => by simp [B, innerSL_apply_apply]
  have hc : IsCoercive B := by
    refine ⟨β, hβ, fun v => ?_⟩
    rw [hB, hH, hess_apply, inner_add_left, ContinuousLinearMap.adjoint_inner_left,
      real_inner_smul_left, real_inner_self_eq_norm_sq, real_inner_self_eq_norm_sq]
    nlinarith [sq_nonneg ‖K v‖]
  set L := hc.continuousLinearEquivOfBilin
  have hL : ∀ v, L v = H v := fun v => ext_inner_right ℝ (fun w => by
    rw [hc.continuousLinearEquivOfBilin_apply, hB])
  refine ⟨L.symm (ContinuousLinearMap.adjoint K u), ?_⟩
  rw [← hL, ContinuousLinearEquiv.apply_symm_apply]

end OMA.PTikhonov

theorem OMA.solution : type_of% @OMA.S_arxiv_2010_14600.main := by
  intro E _ _ _ K u β hβ
  have key : ∀ z, (∀ w, OMA.S_arxiv_2010_14600.cost K u β z ≤ OMA.S_arxiv_2010_14600.cost K u β w)
      ↔ OMA.S_arxiv_2010_14600.hessian K β z = ContinuousLinearMap.adjoint K u := by
    intro z
    refine ⟨OMA.PTikhonov.eq_of_min K u β hβ z, fun hz w => ?_⟩
    have := OMA.PTikhonov.min_of_eq K u β hβ z hz w
    have h0 : 0 ≤ (‖K (w - z)‖ ^ 2 + β * ‖w - z‖ ^ 2) / 2 := by positivity
    linarith
  refine ⟨?_, key⟩
  obtain ⟨z, hz⟩ := OMA.PTikhonov.exists_sol K u β hβ
  refine ⟨z, (key z).2 hz, fun y hy => ?_⟩
  have h1 := OMA.PTikhonov.min_of_eq K u β hβ z hz y
  have h2 := hy z
  have h3 : 0 ≤ ‖K (y - z)‖ ^ 2 := by positivity
  have h4 : β * ‖y - z‖ ^ 2 ≤ 0 := by linarith
  have h5 : ‖y - z‖ ^ 2 = 0 := by
    have : 0 ≤ ‖y - z‖ ^ 2 := by positivity
    nlinarith
  have h6 : y - z = 0 := norm_eq_zero.1 (pow_eq_zero_iff (n := 2) (by norm_num) |>.1 h5)
  exact sub_eq_zero.1 h6
