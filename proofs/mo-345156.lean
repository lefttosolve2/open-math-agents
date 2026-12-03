import OMAStatements.S_mo_345156

namespace OMA.P_mo_345156
open OMA.S_mo_345156

theorem solution : ContDiff ℝ ⊤ f ∧
  (∀ x y : ℝ, HasDerivAt (fun t => f (t,y)) (4*x*(x^2+y^2)) x ∧
    HasDerivAt (fun t => f (x,t)) (4*y*(x^2+y^2)) y) ∧
  (∀ x y : ℝ, 0 ≤ f (x,y) ∧ (f (x,y)=0 ↔ x=0 ∧ y=0) ∧
    (x^2+y^2 ≤ 1 → f (x,y) ≤ 1) ∧ (x^2+y^2=1 → f (x,y)=1)) ∧
  (∀ x y : ℝ, (4*x*(x^2+y^2)=0 ∧ 4*y*(x^2+y^2)=0) ↔ x=0 ∧ y=0) ∧
  (deriv (fun x => deriv (fun t => f (t,0)) x) 0 = 0) ∧
  (deriv (fun y => deriv (fun t => f (0,t)) y) 0 = 0) := by
  have hdx : ∀ x y : ℝ, HasDerivAt (fun t => f (t, y)) (4 * x * (x ^ 2 + y ^ 2)) x := by
    intro x y
    have h1 : HasDerivAt (fun t : ℝ => t ^ 2 + y ^ 2) ((2 : ℕ) * x ^ (2 - 1) + 0) x :=
      (hasDerivAt_pow 2 x).add (hasDerivAt_const x (y ^ 2))
    exact (h1.pow 2).congr_deriv (by norm_num; ring)
  have hdy : ∀ x y : ℝ, HasDerivAt (fun t => f (x, t)) (4 * y * (x ^ 2 + y ^ 2)) y := by
    intro x y
    have h1 : HasDerivAt (fun t : ℝ => x ^ 2 + t ^ 2) (0 + (2 : ℕ) * y ^ (2 - 1)) y :=
      (hasDerivAt_const y (x ^ 2)).add (hasDerivAt_pow 2 y)
    exact (h1.pow 2).congr_deriv (by norm_num; ring)
  refine ⟨?_, fun x y => ⟨hdx x y, hdy x y⟩, fun x y => ?_, fun x y => ?_, ?_, ?_⟩
  · have : f = fun p : ℝ × ℝ => (p.1 ^ 2 + p.2 ^ 2) ^ 2 := rfl
    rw [this]
    fun_prop
  · refine ⟨sq_nonneg _, ?_, fun hle => ?_, fun heq => by dsimp only [f]; rw [heq]; norm_num⟩
    · dsimp only [f]
      constructor
      · intro h0
        have hsum : x ^ 2 + y ^ 2 = 0 := sq_eq_zero_iff.mp h0
        exact ⟨by nlinarith [sq_nonneg x, sq_nonneg y], by nlinarith [sq_nonneg x, sq_nonneg y]⟩
      · rintro ⟨rfl, rfl⟩; norm_num
    · dsimp only [f]
      nlinarith [sq_nonneg x, sq_nonneg y]
  · constructor
    · rintro ⟨hx, hy⟩
      by_cases hsum : x ^ 2 + y ^ 2 = 0
      · exact ⟨by nlinarith [sq_nonneg x, sq_nonneg y], by nlinarith [sq_nonneg x, sq_nonneg y]⟩
      · have hx0 : 4 * x = 0 := (mul_eq_zero.mp hx).resolve_right hsum
        have hy0 : 4 * y = 0 := (mul_eq_zero.mp hy).resolve_right hsum
        exact ⟨by linarith, by linarith⟩
    · rintro ⟨rfl, rfl⟩; norm_num
  · have h1 : (fun x : ℝ => deriv (fun t => f (t, 0)) x) = fun x : ℝ => 4 * x ^ 3 := by
      ext x
      rw [(hdx x 0).deriv]
      ring
    rw [h1]
    have hd : HasDerivAt (fun x : ℝ => 4 * x ^ 3) (4 * ((3 : ℕ) * (0 : ℝ) ^ (3 - 1))) 0 :=
      (hasDerivAt_pow 3 (0 : ℝ)).const_mul 4
    rw [hd.deriv]; norm_num
  · have h1 : (fun y : ℝ => deriv (fun t => f (0, t)) y) = fun y : ℝ => 4 * y ^ 3 := by
      ext y
      rw [(hdy 0 y).deriv]
      ring
    rw [h1]
    have hd : HasDerivAt (fun y : ℝ => 4 * y ^ 3) (4 * ((3 : ℕ) * (0 : ℝ) ^ (3 - 1))) 0 :=
      (hasDerivAt_pow 3 (0 : ℝ)).const_mul 4
    rw [hd.deriv]; norm_num

end OMA.P_mo_345156

theorem OMA.solution : type_of% @OMA.S_mo_345156.main := OMA.P_mo_345156.solution
