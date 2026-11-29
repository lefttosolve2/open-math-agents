import OMAStatements.S_mo_231738
import Mathlib

/-!
# mo-231738: the p = 1 projection iteration need not converge to a rank-one projection

AI-assisted (Claude). Credit @timlantin.

Source: https://mathoverflow.net/questions/231738

Proof. Take `n = 2`, `N = 4` and the vectors `e₁, e₂, e₁ + e₂, e₁ - e₂`. They are distinct,
nonzero, span `ℝ²`, and `e₁ ⬝ (e₁ + e₂) = 1 ≠ 0`. With `X = I/2` the four transformed vectors
are half of the originals, and the four rank-one projections onto them sum to `2 I`, so the
step maps `I/2` to `¼ · 2 I = I/2`. The iterates are therefore constantly `I/2`, the limit is
`I/2` by uniqueness of limits, and `I/2` is not idempotent (`1/4 ≠ 1/2`).
-/

open Filter
open scoped Matrix Topology

namespace OMA.P231738

/-- The four vectors `e₁, e₂, e₁ + e₂, e₁ - e₂`. -/
def v : Fin 4 → Fin 2 → ℝ := ![![1, 0], ![0, 1], ![1, 1], ![1, -1]]

lemma v_inj : Function.Injective v := by
  intro a b h
  have h0 := congrFun h 0
  have h1 := congrFun h 1
  fin_cases a <;> fin_cases b <;> simp [v] at h0 h1 ⊢ <;> norm_num at h0 h1

lemma v_ne (a : Fin 4) : v a ≠ 0 := by
  intro h
  have h0 := congrFun h 0
  have h1 := congrFun h 1
  fin_cases a <;> simp [v] at h0 h1

lemma v_span : Submodule.span ℝ (Set.range v) = ⊤ := by
  refine top_unique fun x _ => ?_
  have hx : x = x 0 • v 0 + x 1 • v 1 := by
    ext i
    fin_cases i <;> simp [v]
  rw [hx]
  exact Submodule.add_mem _
    (Submodule.smul_mem _ _ (Submodule.subset_span ⟨0, rfl⟩))
    (Submodule.smul_mem _ _ (Submodule.subset_span ⟨1, rfl⟩))

lemma v_not_orth : ¬ Pairwise (fun a b => v a ⬝ᵥ v b = 0) := by
  intro h
  have h02 := h (show (0 : Fin 4) ≠ 2 by decide)
  simp [v, dotProduct, Fin.sum_univ_two] at h02

lemma step_fixed (X : Matrix (Fin 2) (Fin 2) ℝ) (hX : X = ((2 : ℝ)⁻¹) • 1) :
    OMA.S_mo_231738.step v X = X := by
  subst hX
  ext i j
  fin_cases i <;> fin_cases j <;>
    simp [OMA.S_mo_231738.step, Fin.sum_univ_four, v, Matrix.mulVec, dotProduct,
      Fin.sum_univ_two, Matrix.one_apply] <;> norm_num

end OMA.P231738

theorem OMA.solution : type_of% @OMA.S_mo_231738.main := by
  intro H
  obtain ⟨L, -, hLL, -, hlim⟩ := H 2 4 (by norm_num) (by norm_num) OMA.P231738.v
    OMA.P231738.v_inj OMA.P231738.v_ne OMA.P231738.v_span OMA.P231738.v_not_orth
  have hinit : OMA.S_mo_231738.initial 2 = ((2 : ℝ)⁻¹) • 1 := by
    simp [OMA.S_mo_231738.initial]
  have hconst : ∀ k : ℕ, (OMA.S_mo_231738.step OMA.P231738.v)^[k]
      (OMA.S_mo_231738.initial 2) = OMA.S_mo_231738.initial 2 :=
    fun k => Function.iterate_fixed (OMA.P231738.step_fixed _ hinit) k
  have hL : L = OMA.S_mo_231738.initial 2 := by
    refine tendsto_nhds_unique hlim ?_
    simp only [hconst]
    exact tendsto_const_nhds
  rw [hL, hinit] at hLL
  have h00 := congrFun (congrFun hLL 0) 0
  simp [Matrix.mul_apply, Matrix.one_apply] at h00
