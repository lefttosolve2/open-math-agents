import OMAStatements.S_mo_348289
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic
import Mathlib.LinearAlgebra.AffineSpace.FiniteDimensional

-- Problem: (5 sin t, 5 cos t, sin 2t, cos 2t) has "equal arcs iff equal chords" but is not a
-- circle (MathOverflow 348289)
-- Credit: @yhay81
-- |γ(s) - γ(t)|² = 54 - 50c - 4c² with c = cos(s - t), strictly decreasing in c ∈ [-1, 1];
-- arccos is injective on [-1, 1]. Four points of γ span a 3-dimensional affine subspace.

namespace OMA.P348289

open OMA.S_mo_348289 Real

theorem dist_sq (s t : ℝ) :
    dist (γ s) (γ t) ^ 2 = 54 - 50 * cos (s - t) - 4 * cos (s - t) ^ 2 := by
  rw [EuclideanSpace.dist_eq, Real.sq_sqrt (Finset.sum_nonneg fun i _ => sq_nonneg _)]
  simp only [Fin.sum_univ_four, γ, Real.dist_eq, sq_abs]
  simp [cos_sub, sin_two_mul, cos_two_mul]
  have h1 := sin_sq_add_cos_sq s
  have h2 := sin_sq_add_cos_sq t
  linear_combination (25 + 4 * (cos s ^ 2 + sin t ^ 2)) * h1 +
    (25 + 4 * (cos t ^ 2 + 1 - cos s ^ 2)) * h2

theorem part1 (s t s' t' : ℝ) :
    dist (γ s) (γ t) = dist (γ s') (γ t') ↔ dγ s t = dγ s' t' := by
  have hc1 := neg_one_le_cos (s - t)
  have hc2 := cos_le_one (s - t)
  have hc3 := neg_one_le_cos (s' - t')
  have hc4 := cos_le_one (s' - t')
  have key : dist (γ s) (γ t) = dist (γ s') (γ t') ↔ cos (s - t) = cos (s' - t') := by
    constructor
    · intro h
      have e := congrArg (· ^ 2) h
      simp only [dist_sq] at e
      nlinarith
    · intro h
      have e : dist (γ s) (γ t) ^ 2 = dist (γ s') (γ t') ^ 2 := by rw [dist_sq, dist_sq, h]
      exact (pow_left_inj₀ dist_nonneg dist_nonneg (by norm_num)).1 e
  rw [key]
  unfold dγ
  have h29 : Real.sqrt 29 ≠ 0 := by positivity
  rw [mul_right_inj' h29]
  constructor
  · intro h; rw [h]
  · intro h
    have := congrArg Real.cos h
    rwa [Real.cos_arccos hc1 hc2, Real.cos_arccos hc3 hc4] at this

theorem g0 : γ 0 = !₂[0, 5, 0, 1] := by
  ext i; fin_cases i <;> simp [γ]

theorem g1 : γ (π / 2) = !₂[5, 0, 0, -1] := by
  ext i; fin_cases i <;> simp [γ, show 2 * (π / 2) = π by ring]

theorem g2 : γ π = !₂[0, -5, 0, 1] := by
  ext i; fin_cases i <;> simp [γ]

theorem g3 : γ (π / 4) = !₂[5 * (√2 / 2), 5 * (√2 / 2), 1, 0] := by
  ext i; fin_cases i <;> simp [γ, show 2 * (π / 4) = π / 2 by ring]

theorem part2 : ¬ ∃ P : AffineSubspace ℝ (EuclideanSpace ℝ (Fin 4)),
    Module.finrank ℝ P.direction ≤ 2 ∧ ∀ t, γ t ∈ P := by
  rintro ⟨P, hdim, hP⟩
  let v : Fin 3 → P.direction :=
    ![⟨γ (π / 2) -ᵥ γ 0, P.vsub_mem_direction (hP _) (hP _)⟩,
      ⟨γ π -ᵥ γ 0, P.vsub_mem_direction (hP _) (hP _)⟩,
      ⟨γ (π / 4) -ᵥ γ 0, P.vsub_mem_direction (hP _) (hP _)⟩]
  have hli : LinearIndependent ℝ v := by
    apply LinearIndependent.of_comp P.direction.subtype
    rw [Fintype.linearIndependent_iff]
    intro g hg
    simp only [Fin.sum_univ_three, Function.comp_apply, v, Matrix.cons_val_zero,
      Matrix.cons_val_one, Matrix.cons_val_two, Matrix.head_cons, Matrix.tail_cons,
      Submodule.subtype_apply, vsub_eq_sub, g0, g1, g2, g3] at hg
    have e0 := congrArg (fun x : EuclideanSpace ℝ (Fin 4) => x 0) hg
    have e1 := congrArg (fun x : EuclideanSpace ℝ (Fin 4) => x 1) hg
    have e2 := congrArg (fun x : EuclideanSpace ℝ (Fin 4) => x 2) hg
    simp at e0 e1 e2
    have hg2 : g 2 = 0 := e2
    rw [hg2] at e0 e1
    have hg0 : g 0 = 0 := by linarith
    have hg1 : g 1 = 0 := by rw [hg0] at e1; linarith
    intro i; fin_cases i <;> assumption
  have := hli.fintype_card_le_finrank
  simp at this
  omega

end OMA.P348289

open OMA.S_mo_348289 OMA.P348289 in
theorem OMA.solution : type_of% @OMA.S_mo_348289.main := by
  exact ⟨part1, part2⟩
