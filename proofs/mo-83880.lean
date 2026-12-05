import OMAStatements.S_mo_83880
import Mathlib

theorem OMA.solution : type_of% @OMA.S_mo_83880.main := by
  rintro ⟨a1, a2⟩ ⟨b1, b2⟩ ⟨c1, c2⟩
  have key : (∃ x y : ℤ, x • ((a1, a2) : ℤ × ℤ) + y • (b1, b2) = (c1, c2)) ↔
      ∃ x y : ℤ, x * a1 + y * b1 = c1 ∧ x * a2 + y * b2 = c2 := by
    simp [Prod.ext_iff]
  rw [key]
  unfold OMA.S_mo_83880.latticeTest OMA.S_mo_83880.det
  simp only
  split_ifs with h1 h2 h3
  · constructor
    · rintro ⟨x, y, hx, hy⟩
      refine ⟨⟨x, ?_⟩, ⟨y, ?_⟩⟩
      · rw [← hx, ← hy]; ring
      · rw [← hx, ← hy]; ring
    · rintro ⟨⟨x, hx⟩, ⟨y, hy⟩⟩
      refine ⟨x, y, ?_, ?_⟩
      · apply mul_left_cancel₀ h1
        linear_combination (-a1) * hx + (-b1) * hy
      · apply mul_left_cancel₀ h1
        linear_combination (-a2) * hx + (-b2) * hy
  · push_neg at h1
    constructor
    · rintro ⟨x, y, hx, hy⟩
      refine ⟨?_, ?_, ?_⟩
      · rw [← hx, ← hy]; linear_combination y * h1
      · rw [← hx, ← hy]; linear_combination (-x) * h1
      · rw [← hx]
        exact dvd_add (dvd_mul_of_dvd_right (Int.gcd_dvd_left _ _) _)
          (dvd_mul_of_dvd_right (Int.gcd_dvd_right _ _) _)
    · rintro ⟨hac, hbc, ⟨k, hk⟩⟩
      have hb := Int.gcd_eq_gcd_ab a1 b1
      have hc1 : (Int.gcdA a1 b1 * k) * a1 + (Int.gcdB a1 b1 * k) * b1 = c1 := by
        rw [hk, hb]; ring
      refine ⟨Int.gcdA a1 b1 * k, Int.gcdB a1 b1 * k, hc1, ?_⟩
      set x := Int.gcdA a1 b1 * k
      set y := Int.gcdB a1 b1 * k
      rcases h2 with h2 | h2
      · apply mul_left_cancel₀ h2
        linear_combination y * h1 + a2 * hc1 - hac
      · apply mul_left_cancel₀ h2
        linear_combination (-x) * h1 + b2 * hc1 - hbc
  · push_neg at h1 h2
    obtain ⟨ha1, hb1⟩ := h2
    subst ha1 hb1
    constructor
    · rintro ⟨x, y, hx, hy⟩
      refine ⟨by rw [← hx]; ring, ?_⟩
      rw [← hy]
      exact dvd_add (dvd_mul_of_dvd_right (Int.gcd_dvd_left _ _) _)
        (dvd_mul_of_dvd_right (Int.gcd_dvd_right _ _) _)
    · rintro ⟨hc1, ⟨k, hk⟩⟩
      have hb := Int.gcd_eq_gcd_ab a2 b2
      refine ⟨Int.gcdA a2 b2 * k, Int.gcdB a2 b2 * k, by rw [hc1]; ring, ?_⟩
      rw [hk, hb]; ring
  · push_neg at h1 h2 h3
    obtain ⟨ha1, hb1⟩ := h2
    obtain ⟨ha2, hb2⟩ := h3
    subst ha1 hb1 ha2 hb2
    constructor
    · rintro ⟨x, y, hx, hy⟩
      rw [← hx, ← hy]; simp
    · intro h
      simp only [Prod.mk.injEq] at h
      exact ⟨0, 0, by simp [h.1], by simp [h.2]⟩
