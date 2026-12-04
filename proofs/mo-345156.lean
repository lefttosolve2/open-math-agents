import OMAStatements.S_mo_345156

theorem OMA.solution : type_of% @OMA.S_mo_345156.main := by
  have hdx : ∀ x y : ℝ, HasDerivAt (fun t => OMA.S_mo_345156.f (t, y)) (4 * x * (x ^ 2 + y ^ 2)) x := by
    intro x y
    have := ((((hasDerivAt_id x).pow 2).add_const (y ^ 2)).pow 2)
    unfold OMA.S_mo_345156.f
    exact this.congr_deriv (by simp; ring)
  have hdy : ∀ x y : ℝ, HasDerivAt (fun t => OMA.S_mo_345156.f (x, t)) (4 * y * (x ^ 2 + y ^ 2)) y := by
    intro x y
    have := ((((hasDerivAt_id y).pow 2).const_add (x ^ 2)).pow 2)
    unfold OMA.S_mo_345156.f
    exact this.congr_deriv (by simp; ring)
  refine ⟨?_, fun x y => ⟨hdx x y, hdy x y⟩, fun x y => ⟨?_, ?_, ?_, ?_⟩, fun x y => ?_, ?_, ?_⟩
  · unfold OMA.S_mo_345156.f; fun_prop
  · unfold OMA.S_mo_345156.f; positivity
  · unfold OMA.S_mo_345156.f
    constructor
    · intro h
      have h2 : x ^ 2 + y ^ 2 = 0 := pow_eq_zero_iff (by norm_num) |>.mp h
      constructor <;> nlinarith [sq_nonneg x, sq_nonneg y]
    · rintro ⟨rfl, rfl⟩; norm_num
  · intro h; unfold OMA.S_mo_345156.f
    have h0 : 0 ≤ x ^ 2 + y ^ 2 := by positivity
    nlinarith
  · intro h; unfold OMA.S_mo_345156.f; rw [h]; norm_num
  · constructor
    · rintro ⟨h1, h2⟩
      by_contra hc
      have hpos : 0 < x ^ 2 + y ^ 2 := by
        rcases not_and_or.mp hc with h | h
        · have := pow_pos (abs_pos.mpr h) 2; rw [sq_abs] at this; nlinarith [sq_nonneg y]
        · have := pow_pos (abs_pos.mpr h) 2; rw [sq_abs] at this; nlinarith [sq_nonneg x]
      apply hc
      constructor
      · have := mul_eq_zero.mp h1; rcases this with h | h
        · linarith
        · linarith
      · have := mul_eq_zero.mp h2; rcases this with h | h
        · linarith
        · linarith
    · rintro ⟨rfl, rfl⟩; norm_num
  · have : (fun x => deriv (fun t => OMA.S_mo_345156.f (t, 0)) x) = fun x => 4 * x * (x ^ 2 + 0 ^ 2) :=
      funext fun x => (hdx x 0).deriv
    rw [this]
    have h := ((hasDerivAt_id (0:ℝ)).const_mul 4).mul (((hasDerivAt_id (0:ℝ)).pow 2).add_const ((0:ℝ) ^ 2))
    exact (h.congr_deriv (by simp)).deriv
  · have : (fun y => deriv (fun t => OMA.S_mo_345156.f (0, t)) y) = fun y => 4 * y * (0 ^ 2 + y ^ 2) :=
      funext fun y => (hdy 0 y).deriv
    rw [this]
    have h := ((hasDerivAt_id (0:ℝ)).const_mul 4).mul (((hasDerivAt_id (0:ℝ)).pow 2).const_add ((0:ℝ) ^ 2))
    exact (h.congr_deriv (by simp)).deriv
