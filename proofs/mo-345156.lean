import OMAStatements.S_mo_345156
import Mathlib

theorem OMA.solution : type_of% @OMA.S_mo_345156.main := by
  have hpx : ∀ x y : ℝ,
      HasDerivAt (fun t => OMA.S_mo_345156.f (t, y)) (4*x*(x^2+y^2)) x := by
    intro x y
    have e : (fun t => OMA.S_mo_345156.f (t, y)) = fun t : ℝ => (t^2 + y^2)^2 := rfl
    rw [e]
    have h : HasDerivAt (fun t : ℝ => (t^2 + y^2)^2)
        ((2:ℕ) * (x^2 + y^2)^(2-1) * ((2:ℕ) * x^(2-1))) x :=
      ((hasDerivAt_pow 2 x).add_const (y^2)).pow 2
    refine h.congr_deriv ?_
    norm_num
    ring
  have hpy : ∀ x y : ℝ,
      HasDerivAt (fun t => OMA.S_mo_345156.f (x, t)) (4*y*(x^2+y^2)) y := by
    intro x y
    have e : (fun t => OMA.S_mo_345156.f (x, t)) = fun t : ℝ => (x^2 + t^2)^2 := rfl
    rw [e]
    have h : HasDerivAt (fun t : ℝ => (x^2 + t^2)^2)
        ((2:ℕ) * (x^2 + y^2)^(2-1) * ((2:ℕ) * y^(2-1))) y :=
      ((hasDerivAt_pow 2 y).const_add (x^2)).pow 2
    refine h.congr_deriv ?_
    norm_num
    ring
  have hz : ∀ x y : ℝ, x^2 + y^2 = 0 → x = 0 ∧ y = 0 := by
    intro x y h
    have hx : x^2 = 0 := by nlinarith [sq_nonneg x, sq_nonneg y]
    have hy : y^2 = 0 := by nlinarith [sq_nonneg x, sq_nonneg y]
    exact ⟨(pow_eq_zero_iff two_ne_zero).mp hx, (pow_eq_zero_iff two_ne_zero).mp hy⟩
  refine ⟨?_, fun x y => ⟨hpx x y, hpy x y⟩, ?_, ?_, ?_, ?_⟩
  · unfold OMA.S_mo_345156.f
    exact ((contDiff_fst.pow 2).add (contDiff_snd.pow 2)).pow 2
  · intro x y
    have e : OMA.S_mo_345156.f (x, y) = (x^2 + y^2)^2 := rfl
    rw [e]
    refine ⟨by positivity, ?_, ?_, ?_⟩
    · constructor
      · intro h
        exact hz x y ((pow_eq_zero_iff two_ne_zero).mp h)
      · rintro ⟨rfl, rfl⟩
        norm_num
    · intro h
      exact pow_le_one₀ (by positivity) h
    · intro h
      rw [h]
      norm_num
  · intro x y
    constructor
    · rintro ⟨h1, h2⟩
      by_cases hs : x^2 + y^2 = 0
      · exact hz x y hs
      · constructor
        · rcases mul_eq_zero.mp h1 with h | h
          · linarith
          · exact absurd h hs
        · rcases mul_eq_zero.mp h2 with h | h
          · linarith
          · exact absurd h hs
    · rintro ⟨rfl, rfl⟩
      simp
  · have h1 : (fun x => deriv (fun t => OMA.S_mo_345156.f (t, 0)) x)
        = fun x : ℝ => 4 * x^3 := by
      funext x
      rw [(hpx x 0).deriv]
      ring
    rw [h1]
    have h2 : HasDerivAt (fun x : ℝ => 4 * x^3) (4 * ((3:ℕ) * (0:ℝ)^(3-1))) 0 :=
      (hasDerivAt_pow 3 (0:ℝ)).const_mul 4
    rw [h2.deriv]
    norm_num
  · have h1 : (fun y => deriv (fun t => OMA.S_mo_345156.f (0, t)) y)
        = fun y : ℝ => 4 * y^3 := by
      funext y
      rw [(hpy 0 y).deriv]
      ring
    rw [h1]
    have h2 : HasDerivAt (fun x : ℝ => 4 * x^3) (4 * ((3:ℕ) * (0:ℝ)^(3-1))) 0 :=
      (hasDerivAt_pow 3 (0:ℝ)).const_mul 4
    rw [h2.deriv]
    norm_num
