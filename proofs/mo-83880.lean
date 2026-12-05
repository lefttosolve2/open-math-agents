import OMAStatements.S_mo_83880
import Mathlib

open OMA.S_mo_83880 in
theorem OMA.solution : type_of% @OMA.S_mo_83880.main := by
  rintro ⟨a1, a2⟩ ⟨b1, b2⟩ ⟨c1, c2⟩
  simp only [latticeTest, det, Prod.smul_mk, Prod.mk_add_mk, Prod.mk.injEq, smul_eq_mul]
  split_ifs with h1 h2 h3
  · constructor
    · rintro ⟨x, y, rfl, rfl⟩
      exact ⟨⟨x, by ring⟩, ⟨y, by ring⟩⟩
    · rintro ⟨⟨x, hx⟩, ⟨y, hy⟩⟩
      refine ⟨x, y, mul_left_cancel₀ h1 ?_, mul_left_cancel₀ h1 ?_⟩
      · linear_combination (-a1) * hx - b1 * hy
      · linear_combination (-a2) * hx - b2 * hy
  · have hD : a1 * b2 - a2 * b1 = 0 := not_not.mp h1
    have hg : (Int.gcd a1 b1 : ℤ) ≠ 0 := by
      intro h
      have := Int.gcd_eq_zero_iff.mp (by exact_mod_cast h)
      tauto
    constructor
    · rintro ⟨x, y, rfl, rfl⟩
      refine ⟨by linear_combination y * hD, by linear_combination (-x) * hD, ?_⟩
      exact dvd_add (Dvd.dvd.mul_left (Int.gcd_dvd_left a1 b1) x) (Dvd.dvd.mul_left (Int.gcd_dvd_right a1 b1) y)
    · rintro ⟨h4, h5, ⟨k, hk⟩⟩
      have hb := Int.gcd_eq_gcd_ab a1 b1
      refine ⟨k * Int.gcdA a1 b1, k * Int.gcdB a1 b1, ?_, mul_left_cancel₀ hg ?_⟩
      · rw [hk, hb]; ring
      · linear_combination (-c2) * hb - Int.gcdA a1 b1 * h4 - Int.gcdB a1 b1 * h5 - (a2 * Int.gcdA a1 b1 + b2 * Int.gcdB a1 b1) * hk
  · rw [not_or, not_not, not_not] at h2
    obtain ⟨rfl, rfl⟩ := h2
    constructor
    · rintro ⟨x, y, rfl, rfl⟩
      refine ⟨by ring, ?_⟩
      exact dvd_add (Dvd.dvd.mul_left (Int.gcd_dvd_left a2 b2) x) (Dvd.dvd.mul_left (Int.gcd_dvd_right a2 b2) y)
    · rintro ⟨rfl, ⟨k, hk⟩⟩
      have hb := Int.gcd_eq_gcd_ab a2 b2
      refine ⟨k * Int.gcdA a2 b2, k * Int.gcdB a2 b2, by ring, ?_⟩
      rw [hk, hb]; ring
  · rw [not_or, not_not, not_not] at h2 h3
    obtain ⟨rfl, rfl⟩ := h2
    obtain ⟨rfl, rfl⟩ := h3
    constructor
    · rintro ⟨x, y, rfl, rfl⟩
      simp
    · rintro ⟨rfl, rfl⟩
      exact ⟨0, 0, by ring, by ring⟩
