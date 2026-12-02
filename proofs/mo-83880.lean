import OMAStatements.S_mo_83880
import Mathlib

theorem OMA.solution : type_of% @OMA.S_mo_83880.main := by
  rintro ⟨a1, a2⟩ ⟨b1, b2⟩ ⟨c1, c2⟩
  unfold OMA.S_mo_83880.latticeTest OMA.S_mo_83880.det
  simp only [Prod.smul_mk, Prod.mk_add_mk, Prod.mk.injEq, smul_eq_mul]
  split_ifs with h1 h2 h3
  · constructor
    · rintro ⟨x, y, rfl, rfl⟩
      exact ⟨⟨x, by ring⟩, ⟨y, by ring⟩⟩
    · rintro ⟨⟨x, hx⟩, ⟨y, hy⟩⟩
      refine ⟨x, y, ?_, ?_⟩
      · apply mul_left_cancel₀ h1
        linear_combination (-a1) * hx + (-b1) * hy
      · apply mul_left_cancel₀ h1
        linear_combination (-a2) * hx + (-b2) * hy
  · have hD : a1 * b2 - a2 * b1 = 0 := not_not.1 h1
    have hbez := Int.gcd_eq_gcd_ab a1 b1
    have hg : (Int.gcd a1 b1 : ℤ) ≠ 0 := by
      intro h0
      have h4 : Int.gcd a1 b1 = 0 := by exact_mod_cast h0
      rw [Int.gcd_eq_zero_iff] at h4
      rcases h2 with h | h
      · exact h h4.1
      · exact h h4.2
    constructor
    · rintro ⟨x, y, rfl, rfl⟩
      refine ⟨by linear_combination y * hD, by linear_combination (-x) * hD, ?_⟩
      exact dvd_add (Dvd.dvd.mul_left (Int.gcd_dvd_left ..) x)
        (Dvd.dvd.mul_left (Int.gcd_dvd_right ..) y)
    · rintro ⟨ha, hb, k, hk⟩
      refine ⟨k * Int.gcdA a1 b1, k * Int.gcdB a1 b1, ?_, ?_⟩
      · linear_combination (-k) * hbez - hk
      · apply mul_left_cancel₀ hg
        linear_combination (-c2) * hbez - Int.gcdA a1 b1 * ha - Int.gcdB a1 b1 * hb
          - (Int.gcdA a1 b1 * a2 + Int.gcdB a1 b1 * b2) * hk
  · have ha1 : a1 = 0 := by
      by_contra h
      exact h2 (Or.inl h)
    have hb1 : b1 = 0 := by
      by_contra h
      exact h2 (Or.inr h)
    subst ha1 hb1
    have hbez := Int.gcd_eq_gcd_ab a2 b2
    constructor
    · rintro ⟨x, y, rfl, rfl⟩
      refine ⟨by ring, ?_⟩
      exact dvd_add (Dvd.dvd.mul_left (Int.gcd_dvd_left ..) x)
        (Dvd.dvd.mul_left (Int.gcd_dvd_right ..) y)
    · rintro ⟨hc1, k, hk⟩
      refine ⟨k * Int.gcdA a2 b2, k * Int.gcdB a2 b2, ?_, ?_⟩
      · rw [hc1]
        ring
      · linear_combination (-k) * hbez - hk
  · have ha1 : a1 = 0 := by
      by_contra h
      exact h2 (Or.inl h)
    have hb1 : b1 = 0 := by
      by_contra h
      exact h2 (Or.inr h)
    have ha2 : a2 = 0 := by
      by_contra h
      exact h3 (Or.inl h)
    have hb2 : b2 = 0 := by
      by_contra h
      exact h3 (Or.inr h)
    subst ha1 hb1 ha2 hb2
    constructor
    · rintro ⟨x, y, rfl, rfl⟩
      exact ⟨by ring, by ring⟩
    · rintro ⟨rfl, rfl⟩
      exact ⟨0, 0, by ring, by ring⟩
