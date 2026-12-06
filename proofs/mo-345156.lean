import OMAStatements.S_mo_345156
import Mathlib

/-!
# Smooth Degenerate Navigation Function on the Disk

We prove all six properties of `OMA.S_mo_345156.f (x, y) = (x^2 + y^2)^2`:
smoothness (`ContDiff ℝ ⊤`), both partial derivatives via `HasDerivAt`,
nonnegativity and unique vanishing at `(0, 0)` with boundary maximum `1`,
uniqueness of the critical point `(0, 0)`, and vanishing of both pure
second derivatives at the origin.
-/

/-- Proves all six properties of `OMA.S_mo_345156.main`. -/
theorem OMA.solution : type_of% @OMA.S_mo_345156.main := by
  have hsmooth : ContDiff ℝ ⊤ OMA.S_mo_345156.f := by
    unfold OMA.S_mo_345156.f
    exact ((contDiff_fst.pow 2).add (contDiff_snd.pow 2)).pow 2
  have hderiv : ∀ x y : ℝ,
      HasDerivAt (fun t => OMA.S_mo_345156.f (t, y)) (4 * x * (x ^ 2 + y ^ 2)) x ∧
      HasDerivAt (fun t => OMA.S_mo_345156.f (x, t)) (4 * y * (x ^ 2 + y ^ 2)) y := by
    intro x y
    constructor
    · unfold OMA.S_mo_345156.f
      dsimp only
      exact (((hasDerivAt_pow 2 x).add_const (y ^ 2)).pow 2).congr_deriv (by ring)
    · unfold OMA.S_mo_345156.f
      dsimp only
      exact (((hasDerivAt_pow 2 y).const_add (x ^ 2)).pow 2).congr_deriv (by ring)
  refine ⟨hsmooth, hderiv, ?_, ?_, ?_, ?_⟩
  · intro x y
    refine ⟨?_, ?_, ?_, ?_⟩
    · unfold OMA.S_mo_345156.f
      positivity
    · unfold OMA.S_mo_345156.f
      dsimp only
      constructor
      · intro h
        have hsum : x ^ 2 + y ^ 2 = 0 := sq_eq_zero_iff.mp h
        exact ⟨by nlinarith [sq_nonneg x, sq_nonneg y], by nlinarith [sq_nonneg x, sq_nonneg y]⟩
      · rintro ⟨rfl, rfl⟩
        norm_num
    · intro hle
      unfold OMA.S_mo_345156.f
      dsimp only
      nlinarith [sq_nonneg x, sq_nonneg y]
    · intro heq
      unfold OMA.S_mo_345156.f
      dsimp only
      rw [heq]
      norm_num
  · intro x y
    constructor
    · rintro ⟨hx, hy⟩
      have hx' : x = 0 ∨ x ^ 2 + y ^ 2 = 0 := by
        rcases mul_eq_zero.mp hx with h4x | hsum
        · exact Or.inl (by linarith)
        · exact Or.inr hsum
      have hy' : y = 0 ∨ x ^ 2 + y ^ 2 = 0 := by
        rcases mul_eq_zero.mp hy with h4y | hsum
        · exact Or.inl (by linarith)
        · exact Or.inr hsum
      rcases hx' with rfl | hsum
      · rcases hy' with rfl | hsum
        · exact ⟨rfl, rfl⟩
        · exact ⟨rfl, by nlinarith⟩
      · exact ⟨by nlinarith [sq_nonneg x, sq_nonneg y], by nlinarith [sq_nonneg x, sq_nonneg y]⟩
    · rintro ⟨rfl, rfl⟩
      norm_num
  · have hfun :
        (fun x : ℝ => deriv (fun t => OMA.S_mo_345156.f (t, 0)) x) = fun x => 4 * x ^ 3 := by
      ext x
      rw [(hderiv x 0).1.deriv]
      ring
    rw [hfun]
    have hd : HasDerivAt (fun x : ℝ => (4 : ℝ) * x ^ 3) 0 0 :=
      ((hasDerivAt_pow 3 (0 : ℝ)).const_mul 4).congr_deriv (by norm_num)
    exact hd.deriv
  · have hfun :
        (fun y : ℝ => deriv (fun t => OMA.S_mo_345156.f (0, t)) y) = fun y => 4 * y ^ 3 := by
      ext y
      rw [(hderiv 0 y).2.deriv]
      ring
    rw [hfun]
    have hd : HasDerivAt (fun y : ℝ => (4 : ℝ) * y ^ 3) 0 0 :=
      ((hasDerivAt_pow 3 (0 : ℝ)).const_mul 4).congr_deriv (by norm_num)
    exact hd.deriv
