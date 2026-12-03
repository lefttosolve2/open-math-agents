import OMAStatements.S_mo_345156
import Mathlib

theorem OMA.solution : type_of% @OMA.S_mo_345156.main := by
  have hd : ∀ c : ℝ, ∀ x : ℝ, HasDerivAt (fun t : ℝ => (t ^ 2 + c ^ 2) ^ 2) (4 * x * (x ^ 2 + c ^ 2)) x := by
    intro c x
    have h := ((hasDerivAt_pow 2 x).add_const (c ^ 2)).pow 2
    exact h.congr_deriv (by push_cast; ring)
  have hd' : ∀ c : ℝ, ∀ x : ℝ, HasDerivAt (fun t : ℝ => (c ^ 2 + t ^ 2) ^ 2) (4 * x * (c ^ 2 + x ^ 2)) x := by
    intro c x
    have h := ((hasDerivAt_pow 2 x).const_add (c ^ 2)).pow 2
    exact h.congr_deriv (by push_cast; ring)
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩
  · unfold OMA.S_mo_345156.f
    exact ((contDiff_fst.pow 2).add (contDiff_snd.pow 2)).pow 2
  · intro x y
    exact ⟨hd y x, hd' x y⟩
  · intro x y
    simp only [OMA.S_mo_345156.f]
    refine ⟨by positivity, ?_, ?_, ?_⟩
    · constructor
      · intro h
        have h2 : x ^ 2 + y ^ 2 = 0 := pow_eq_zero_iff (n := 2) (by norm_num) |>.mp h
        constructor <;> nlinarith [sq_nonneg x, sq_nonneg y]
      · rintro ⟨rfl, rfl⟩; norm_num
    · intro h
      have h0 : 0 ≤ x ^ 2 + y ^ 2 := by positivity
      nlinarith
    · intro h; rw [h]; norm_num
  · intro x y
    constructor
    · rintro ⟨h1, h2⟩
      by_contra hc
      have hpos : x ^ 2 + y ^ 2 ≠ 0 := by
        intro h0
        apply hc
        constructor <;> nlinarith [sq_nonneg x, sq_nonneg y]
      have hx : x = 0 := by
        rcases mul_eq_zero.mp h1 with h | h
        · linarith
        · exact absurd h hpos
      have hy : y = 0 := by
        rcases mul_eq_zero.mp h2 with h | h
        · linarith
        · exact absurd h hpos
      exact hc ⟨hx, hy⟩
    · rintro ⟨rfl, rfl⟩; norm_num
  · have e : (fun x : ℝ => deriv (fun t => OMA.S_mo_345156.f (t, 0)) x) = fun x => 4 * x * (x ^ 2 + 0 ^ 2) := by
      funext x; exact (hd 0 x).deriv
    have e2 : (fun x : ℝ => 4 * x * (x ^ 2 + 0 ^ 2)) = fun x => 4 * x ^ 3 := by funext x; ring
    rw [e, e2]
    have h := (hasDerivAt_pow 3 (0:ℝ)).const_mul 4
    simp at h; exact h.deriv
  · have e : (fun x : ℝ => deriv (fun t => OMA.S_mo_345156.f (0, t)) x) = fun x => 4 * x * (0 ^ 2 + x ^ 2) := by
      funext x; exact (hd' 0 x).deriv
    have e2 : (fun x : ℝ => 4 * x * (0 ^ 2 + x ^ 2)) = fun x => 4 * x ^ 3 := by funext x; ring
    rw [e, e2]
    have h := (hasDerivAt_pow 3 (0:ℝ)).const_mul 4
    simp at h; exact h.deriv
