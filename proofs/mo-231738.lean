import OMAStatements.S_mo_231738
import Mathlib

/-!
# Proof of MO 231738: counterexample to rank-one convergence of the p = 1 projection iteration

We refute the inner universal claim using `n = 2`, `N = 4`, and the four vectors
`v = ![![1, 0], ![0, 1], ![1, 1], ![1, -1]]`.
These vectors are pairwise distinct, nonzero, span `ℝ²`, and are not pairwise orthogonal
(`v 0 ⬝ᵥ v 2 = 1 ≠ 0`). Because the four rank-one projections onto `v 0, v 1, v 2, v 3` average to
`(1 / 2) • I = initial 2`, the matrix `initial 2` is a fixed point of `step v`. Hence the constant
sequence of iterates converges to `L = initial 2`, contradicting `L * L = L` since
`(initial 2 * initial 2) 0 0 = 1 / 4 ≠ 1 / 2 = initial 2 0 0`.
-/

-- Credit: @Oceanswave

open OMA.S_mo_231738 Filter
open scoped Matrix Topology

theorem OMA.solution : type_of% @OMA.S_mo_231738.main := by
  intro h
  let v : Fin 4 → Fin 2 → ℝ := ![![1, 0], ![0, 1], ![1, 1], ![1, -1]]
  have hv_inj : Function.Injective v := by
    intro a b hab
    have h0 := congrFun hab 0
    have h1 := congrFun hab 1
    fin_cases a <;> fin_cases b <;> first | rfl | (simp [v] at h0 h1; try linarith)
  have hv_ne : ∀ a, v a ≠ 0 := by
    intro a ha
    have h0 := congrFun ha 0
    have h1 := congrFun ha 1
    fin_cases a <;> (simp [v] at h0 h1; try linarith)
  have hv_span : Submodule.span ℝ (Set.range v) = ⊤ := by
    rw [eq_top_iff]
    intro x _
    have hx : x = x 0 • v 0 + x 1 • v 1 := by
      ext i
      fin_cases i <;> simp [v]
    rw [hx]
    exact Submodule.add_mem _
      (Submodule.smul_mem _ _ (Submodule.subset_span ⟨0, rfl⟩))
      (Submodule.smul_mem _ _ (Submodule.subset_span ⟨1, rfl⟩))
  have hv_not_orth : ¬ Pairwise (fun a b => v a ⬝ᵥ v b = 0) := by
    intro hp
    have h02 := hp (by decide : (0 : Fin 4) ≠ 2)
    simp [v, dotProduct, Fin.sum_univ_two] at h02
  obtain ⟨L, _, hL_idem, _, hL_tend⟩ :=
    h 2 4 (by norm_num) (by norm_num) v hv_inj hv_ne hv_span hv_not_orth
  have hmul : ∀ a : Fin 4, initial 2 *ᵥ v a = (2 : ℝ)⁻¹ • v a := by
    intro a
    rw [initial, Matrix.smul_mulVec, Matrix.one_mulVec, Nat.cast_ofNat]
  have hfix : step v (initial 2) = initial 2 := by
    ext i j
    dsimp only [step]
    simp only [hmul, Fin.sum_univ_four, dotProduct, Fin.sum_univ_two, Pi.smul_apply, smul_eq_mul]
    fin_cases i <;> fin_cases j <;> (simp [v, initial]; norm_num)
  have hiter : (fun k : ℕ => (step v)^[k] (initial 2)) = fun _ => initial 2 := by
    funext k
    exact Function.iterate_fixed hfix k
  rw [hiter] at hL_tend
  have hL : L = initial 2 := tendsto_nhds_unique hL_tend tendsto_const_nhds
  have h00 : (initial 2 * initial 2) 0 0 = initial 2 0 0 := by
    rw [← hL, hL_idem]
  simp [initial, Matrix.mul_apply, Fin.sum_univ_two] at h00
