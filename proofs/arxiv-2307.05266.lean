import OMAStatements.S_arxiv_2307_05266

open Matrix OMA.S_arxiv_2307_05266
open scoped Matrix

namespace OMA.StaggeredStokes

private theorem dot_self_nonneg {ι : Type} [Fintype ι] (v : ι → ℝ) :
    0 ≤ v ⬝ᵥ v :=
  Finset.sum_nonneg fun i _ => mul_self_nonneg (v i)

private theorem eq_zero_of_dot_self_eq_zero {ι : Type} [Fintype ι] {v : ι → ℝ}
    (h : v ⬝ᵥ v = 0) : v = 0 := by
  funext i
  have hv : v i * v i ≤ 0 := h ▸ Finset.single_le_sum
    (f := fun j => v j * v j) (fun j _ => mul_self_nonneg (v j)) (Finset.mem_univ i)
  simpa using (show v i = 0 by nlinarith)

theorem wall_mode {P V Q : Type} [Fintype P] [Fintype V] [Fintype Q] [DecidableEq V]
    (B : Matrix P V ℝ) (C : Matrix Q V ℝ) (wall : V → ℝ)
    (compatible : B * Cᵀ = 0) (p : P → ℝ) (u : V → ℝ) (eigenvalue : ℝ)
    (hp : p ≠ 0) (heigenvalue : eigenvalue ≠ 0)
    (solve : velocityLaplacian B C wall *ᵥ u = Bᵀ *ᵥ p)
    (eigen : B *ᵥ u = eigenvalue • p) :
    eigenvalue = 1 ↔ diagonal wall *ᵥ u = 0 := by
  have hsolve : Bᵀ *ᵥ (B *ᵥ u) + Cᵀ *ᵥ (C *ᵥ u) +
      (diagonal wall)ᵀ *ᵥ (diagonal wall *ᵥ u) = Bᵀ *ᵥ p := by
    simpa only [velocityLaplacian, add_mulVec, ← mulVec_mulVec] using solve
  constructor
  · intro h
    have heq : B *ᵥ u = p := by simpa [h] using eigen
    rw [heq, add_assoc] at hsolve
    have hsum : Cᵀ *ᵥ (C *ᵥ u) + (diagonal wall)ᵀ *ᵥ (diagonal wall *ᵥ u) = 0 :=
      add_left_cancel (hsolve.trans (add_zero _).symm)
    have henergy := congrArg (fun v : V → ℝ => u ⬝ᵥ v) hsum
    change u ⬝ᵥ (Cᵀ *ᵥ (C *ᵥ u) + (diagonal wall)ᵀ *ᵥ (diagonal wall *ᵥ u)) =
      u ⬝ᵥ (0 : V → ℝ) at henergy
    rw [dotProduct_add, dotProduct_zero, dotProduct_transpose_mulVec,
      dotProduct_transpose_mulVec] at henergy
    exact eq_zero_of_dot_self_eq_zero
      (by linarith [dot_self_nonneg (C *ᵥ u), dot_self_nonneg (diagonal wall *ᵥ u)])
  · intro h
    rw [h, mulVec_zero, add_zero] at hsolve
    have hcurl : B *ᵥ (Cᵀ *ᵥ (C *ᵥ u)) = 0 := by
      rw [mulVec_mulVec, compatible, zero_mulVec]
    have hnormal := congrArg (fun v : V → ℝ => B *ᵥ v) hsolve
    change B *ᵥ (Bᵀ *ᵥ (B *ᵥ u) + Cᵀ *ᵥ (C *ᵥ u)) = B *ᵥ (Bᵀ *ᵥ p) at hnormal
    rw [mulVec_add, hcurl, add_zero, eigen, mulVec_smul, mulVec_smul] at hnormal
    have hnz : B *ᵥ (Bᵀ *ᵥ p) ≠ 0 := by
      intro hz
      have henergy := congrArg (fun v : P → ℝ => p ⬝ᵥ v) hz
      change p ⬝ᵥ (B *ᵥ (Bᵀ *ᵥ p)) = p ⬝ᵥ (0 : P → ℝ) at henergy
      rw [dotProduct_zero, ← transpose_transpose B, dotProduct_transpose_mulVec,
        transpose_transpose] at henergy
      have hgrad := eq_zero_of_dot_self_eq_zero henergy
      have hadj : 0 = p ⬝ᵥ (B *ᵥ u) := by
        calc
          0 = u ⬝ᵥ (Bᵀ *ᵥ p) := by rw [hgrad, dotProduct_zero]
          _ = p ⬝ᵥ (B *ᵥ u) := dotProduct_transpose_mulVec B u p
      rw [eigen, dotProduct_smul] at hadj
      exact hp (eq_zero_of_dot_self_eq_zero
        ((mul_eq_zero.mp hadj.symm).resolve_left heigenvalue))
    have hdiff : (eigenvalue - 1) • (B *ᵥ (Bᵀ *ᵥ p)) = 0 := by
      rw [sub_smul, one_smul, hnormal, sub_self]
    exact sub_eq_zero.mp ((smul_eq_zero.mp hdiff).resolve_right hnz)

end OMA.StaggeredStokes

theorem OMA.solution : type_of% @OMA.S_arxiv_2307_05266.main :=
  @OMA.StaggeredStokes.wall_mode
