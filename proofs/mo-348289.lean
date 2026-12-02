import OMAStatements.S_mo_348289
import Mathlib

open OMA.S_mo_348289

namespace OMA.X_mo_348289

private theorem chord (s t : ℝ) :
    dist (γ s) (γ t) ^ 2 =
      54 - 50 * Real.cos (s-t) - 4 * Real.cos (s-t) ^ 2 := by
  rw [EuclideanSpace.dist_sq_eq, Fin.sum_univ_four]
  simp [γ, Real.dist_eq, sq_abs]
  have h1 := Real.cos_sub s t
  have h2 := Real.cos_sub (2*s) (2*t)
  have h3 := Real.cos_two_mul (s-t)
  rw [show 2*(s-t) = 2*s-2*t by ring] at h3
  nlinarith [Real.sin_sq_add_cos_sq s, Real.sin_sq_add_cos_sq t,
    Real.sin_sq_add_cos_sq (2*s), Real.sin_sq_add_cos_sq (2*t)]

private theorem axis_mem (P : AffineSubspace ℝ (EuclideanSpace ℝ (Fin 4)))
    (hP : ∀ t, γ t ∈ P) :
    EuclideanSpace.single (0 : Fin 4) (1 : ℝ) ∈ P.direction ∧
    EuclideanSpace.single (1 : Fin 4) (1 : ℝ) ∈ P.direction ∧
    EuclideanSpace.single (3 : Fin 4) (1 : ℝ) ∈ P.direction := by
  have hd (s t : ℝ) : γ s - γ t ∈ P.direction := AffineSubspace.vsub_mem_direction (hP s) (hP t)
  have h0 := P.direction.smul_mem (1/10 : ℝ) (hd (Real.pi / 2) (-(Real.pi / 2)))
  have h1 := P.direction.smul_mem (1/10 : ℝ) (hd 0 Real.pi)
  have h3 := P.direction.smul_mem (1/4 : ℝ)
    (P.direction.add_mem (hd Real.pi (Real.pi/2)) (hd 0 (-(Real.pi/2))))
  have hdbl : 2 * (Real.pi / 2) = Real.pi := by ring
  have hdbl' : 2 * -(Real.pi / 2) = -Real.pi := by ring
  constructor
  · convert h0 using 1
    ext i
    fin_cases i <;> norm_num [γ, EuclideanSpace.single_apply, hdbl, hdbl',
      Real.sin_neg, Real.cos_neg]
  constructor
  · convert h1 using 1
    ext i
    fin_cases i <;> norm_num [γ, EuclideanSpace.single_apply, Real.cos_two_pi, Real.sin_two_pi]
  · convert h3 using 1
    ext i
    fin_cases i <;> norm_num [γ, EuclideanSpace.single_apply, hdbl, hdbl',
      Real.sin_neg, Real.cos_neg, Real.cos_two_pi, Real.sin_two_pi] <;> decide

end OMA.X_mo_348289

open OMA.X_mo_348289

theorem OMA.solution : type_of% @OMA.S_mo_348289.main := by
  constructor
  · intro s t u v
    rw [← sq_eq_sq₀ dist_nonneg dist_nonneg, chord, chord]
    have hr : 0 < Real.sqrt (29 : ℝ) := by positivity
    rw [dγ, dγ, mul_right_inj' hr.ne',
      Real.arccos_inj (Real.neg_one_le_cos _) (Real.cos_le_one _)
        (Real.neg_one_le_cos _) (Real.cos_le_one _)]
    constructor
    · intro h
      have hh : (Real.cos (s-t) - Real.cos (u-v)) *
          (50 + 4 * (Real.cos (s-t) + Real.cos (u-v))) = 0 := by linear_combination -h
      have hpos : 0 < 50 + 4 * (Real.cos (s-t) + Real.cos (u-v)) := by
        linarith [Real.neg_one_le_cos (s-t), Real.neg_one_le_cos (u-v)]
      exact sub_eq_zero.mp ((mul_eq_zero.mp hh).resolve_right hpos.ne')
    · intro h
      rw [h]
  · rintro ⟨P, hp, hP⟩
    obtain ⟨h0, h1, h3⟩ := axis_mem P hP
    let e : Fin 3 → Fin 4 := ![0,1,3]
    have he : Function.Injective e := by
      change ∀ a b : Fin 3, ![(0 : Fin 4), 1, 3] a = ![0,1,3] b → a = b
      decide
    have hm (i : Fin 3) : EuclideanSpace.single (e i) (1 : ℝ) ∈ P.direction := by
      fin_cases i
      · exact h0
      · exact h1
      · exact h3
    let w (i : Fin 3) : P.direction := ⟨EuclideanSpace.single (e i) (1 : ℝ), hm i⟩
    have hi : LinearIndependent ℝ w := by
      have horth := EuclideanSpace.orthonormal_single (𝕜 := ℝ) (ι := Fin 4)
      exact ((horth.linearIndependent.comp e he)).of_comp P.direction.subtype
    have hh := hi.fintype_card_le_finrank
    simp only [Fintype.card_fin] at hh
    omega
