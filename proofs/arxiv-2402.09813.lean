import OMAStatements.S_arxiv_2402_09813

namespace OMA.X_arxiv_2402_09813

open Matrix OMA.S_arxiv_2402_09813
open scoped Matrix

private abbrev Ix := KineticIndex 2 1

private def v (k : Fin 2) (_ : Fin 1) : ℝ := if k = 0 then -1 else 1

private def H (k : Fin 2) : Matrix (Fin 1) (Fin 1) ℝ :=
  fun _ _ => if k = 0 then 2 else -1

private def P : Matrix Ix Ix ℝ := fun i j =>
  if i.1 = 1 ∧ j.1 = 1 then 28 else 27

private theorem moment : HasMomentBasis (d := 1) (c := 0) v H := by
  let B : Matrix (Fin 2) (Fin 2) ℝ := !![1, 1; -1, 1]
  have hB : B.det = 2 := by norm_num [B, Matrix.det_fin_two_of]
  refine ⟨B, hB ▸ (isUnit_iff_ne_zero.mpr (by norm_num : (2:ℝ) ≠ 0)), ?_, ?_, ?_⟩
  · intro k
    fin_cases k <;> rfl
  · intro i k
    fin_cases i <;> fin_cases k <;> rfl
  · intro j hj
    omega

private theorem sum_H : (∑ k, H k) = 1 := by
  ext i j
  fin_cases i <;> fin_cases j <;>
    norm_num [Fin.sum_univ_two, H, Matrix.one_apply]

private theorem sum_pos : PositiveSymmetric (∑ k, H k) := by
  rw [sum_H]
  refine ⟨by simp [Matrix.IsSymm], ?_⟩
  intro x hx
  have hn : x 0 ≠ 0 := by
    intro h
    apply hx
    funext i
    fin_cases i
    exact h
  simpa [one_mulVec, dotProduct, Fin.sum_univ_one] using mul_self_pos.mpr hn

private theorem H_symm (k : Fin 2) : (H k).IsSymm := by
  ext i j
  rfl

private theorem H_not_positive : ¬ PositiveSymmetric (H 1) := by
  intro h
  have htest := h.2 (fun _ => 1) (by intro h; have := congrFun h (0:Fin 1); norm_num at this)
  norm_num [dotProduct, Matrix.mulVec, Fin.sum_univ_one, H] at htest

private theorem P_pos : PositiveSymmetric P := by
  constructor
  · ext i j
    change (if j.1 = 1 ∧ i.1 = 1 then (28:ℝ) else 27) = _
    simp only [P, and_comm]
  · intro x hx
    let a := x (0,0)
    let b := x (1,0)
    have hab : a ≠ 0 ∨ b ≠ 0 := by
      by_contra! h
      apply hx
      funext z
      rcases z with ⟨i,j⟩
      fin_cases i <;> fin_cases j
      · exact h.1
      · exact h.2
    have hsum : x ⬝ᵥ (P *ᵥ x) = 27*(a+b)^2 + b^2 := by
      simp only [dotProduct, mulVec, Fintype.sum_prod_type, Fin.sum_univ_two, Fin.sum_univ_one]
      norm_num [P, a, b]
      <;> ring
    rw [hsum]
    by_cases hz : b = 0
    · have ha := hab.resolve_right (not_ne_iff.mpr hz)
      rw [hz, add_zero, zero_pow (by decide : (2:ℕ) ≠ 0), add_zero]
      exact mul_pos (by norm_num) (sq_pos_of_ne_zero ha)
    · nlinarith [sq_pos_of_ne_zero hz, sq_nonneg (a+b)]

private theorem coefficient_symm (i : Fin 1) :
    (P * equivalentMatrix v H (3/2) i).IsSymm := by
  have hi : i = 0 := Subsingleton.elim _ _
  subst i
  let A := equivalentMatrix v H (3/2) 0
  have hproj : equilibriumProjection H = fun a b : Ix => if a.1 = 0 then 2 else -1 := by
    ext a b
    unfold equilibriumProjection
    rw [sum_H, inv_one, mul_one]
    rfl
  have hR (r : ℝ) (a b : Ix) : relaxation (equilibriumProjection H) r a b =
      (if a.1 = 0 then 2 else -1) + r*((if a = b then 1 else 0) -
        (if a.1 = 0 then 2 else -1)) := by
    rw [relaxation, Matrix.add_apply, Matrix.smul_apply, Matrix.sub_apply,
      smul_eq_mul, Matrix.one_apply, hproj]
  have hA (a b : Ix) : A a b =
      if a.1 = 0 then (if b.1 = 0 then -89/8 else -135/8)
      else (if b.1 = 0 then 135/16 else 29/2) := by
    rcases a with ⟨a₁,a₂⟩
    rcases b with ⟨b₁,b₂⟩
    fin_cases a₁ <;> fin_cases a₂ <;> fin_cases b₁ <;> fin_cases b₂ <;>
      simp only [A, equivalentMatrix, v, splitCoefficient, Matrix.mul_apply,
        Matrix.diagonal_apply, Fintype.sum_prod_type, Fin.sum_univ_two, Fin.sum_univ_one,
        Matrix.add_apply, Matrix.smul_apply, smul_eq_mul, hR] <;> norm_num
  change (P*A).IsSymm
  ext a b
  rcases a with ⟨a₁,a₂⟩
  rcases b with ⟨b₁,b₂⟩
  fin_cases a₁ <;> fin_cases a₂ <;> fin_cases b₁ <;> fin_cases b₂ <;>
    norm_num [Matrix.transpose_apply, Matrix.mul_apply, Fintype.sum_prod_type,
      Fin.sum_univ_two, Fin.sum_univ_one, P, hA]

theorem result : ¬ (type_of% @OMA.S_arxiv_2402_09813.main) := by
  intro h
  have hiff := h 1 1 0 (by decide) (by decide) v H moment H_symm sum_pos
    (3/2) (by norm_num) (by norm_num)
  exact H_not_positive (hiff.mp ⟨P, P_pos, coefficient_symm⟩ 1)

end OMA.X_arxiv_2402_09813

theorem OMA.disproof : ¬ (type_of% @OMA.S_arxiv_2402_09813.main) :=
  OMA.X_arxiv_2402_09813.result
