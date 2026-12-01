import OMAStatements.S_arxiv_2509_22390
import Mathlib

/-! Write `s = 2 ⌊N / 2⌋ - 1`. A direct computation in each of the cases `N = 2k`,
`N = 4j + 1`, `N = 4j + 3` gives `s * m N ≡ ±1 (mod 2N)`. If also `r * m N ≡ ±1`, then
multiplying the two congruences by `s` and `r` gives `r ≡ ±s (mod 2N)`; for `0 < r < s < 2N`
neither `r - s` nor `r + s` is a multiple of `2N`, so `s` is the least such `r`. -/

open OMA.S_arxiv_2509_22390

theorem OMA.solution : type_of% @OMA.S_arxiv_2509_22390.main := by
  intro N hN
  have hcase : (∃ k, N = 2 * k) ∨ (∃ j, N = 4 * j + 1) ∨ (∃ j, N = 4 * j + 3) := by
    rcases Nat.even_or_odd N with ⟨k, hk⟩ | ⟨k, hk⟩
    · exact Or.inl ⟨k, by omega⟩
    · rcases Nat.even_or_odd k with ⟨j, hj⟩ | ⟨j, hj⟩
      · exact Or.inr (Or.inl ⟨j, by omega⟩)
      · exact Or.inr (Or.inr ⟨j, by omega⟩)
  have hspec : (2 * ((N / 2 : ℕ) : ℤ) - 1) * m N ≡ 1 [ZMOD 2 * (N : ℤ)] ∨
      (2 * ((N / 2 : ℕ) : ℤ) - 1) * m N ≡ -1 [ZMOD 2 * (N : ℤ)] := by
    rcases hcase with ⟨k, rfl⟩ | ⟨j, rfl⟩ | ⟨j, rfl⟩
    · right
      have h2 : 2 * k / 2 = k := by omega
      have hm : m (2 * k) = 2 * (k : ℤ) + 1 := by
        simp [m]
      rw [h2, hm, Int.modEq_iff_dvd]
      exact ⟨-(k : ℤ), by push_cast; ring⟩
    · left
      have h2 : (4 * j + 1) / 2 = 2 * j := by omega
      have hm : m (4 * j + 1) = 6 * (j : ℤ) + 1 := by
        have hne : ¬ Even (4 * j + 1) := by
          rw [Nat.not_even_iff_odd]; exact ⟨2 * j, by ring⟩
        have he : (4 * j + 1 + 1) / 2 = 2 * j + 1 := by omega
        simp only [m, hne, if_false, he, pow_succ, pow_mul]
        push_cast
        norm_num
        omega
      rw [h2, hm, Int.modEq_iff_dvd]
      exact ⟨-3 * (j : ℤ) + 1, by push_cast; ring⟩
    · right
      have h2 : (4 * j + 3) / 2 = 2 * j + 1 := by omega
      have hm : m (4 * j + 3) = 6 * (j : ℤ) + 5 := by
        have hne : ¬ Even (4 * j + 3) := by
          rw [Nat.not_even_iff_odd]; exact ⟨2 * j + 1, by ring⟩
        have he : (4 * j + 3 + 1) / 2 = 2 * (j + 1) := by omega
        simp only [m, hne, if_false, he, pow_mul, neg_one_sq, one_pow]
        push_cast
        omega
      rw [h2, hm, Int.modEq_iff_dvd]
      exact ⟨-3 * (j : ℤ) - 1, by push_cast; ring⟩
  have hlo : 2 ≤ 2 * ((N / 2 : ℕ) : ℤ) := by
    have : 1 ≤ N / 2 := by omega
    omega
  have hhi : 2 * ((N / 2 : ℕ) : ℤ) ≤ N := by
    have : 2 * (N / 2) ≤ N := Nat.mul_div_le N 2
    omega
  refine ⟨⟨by omega, hspec⟩, ?_⟩
  rintro r ⟨hr, hr'⟩
  by_contra hlt
  push Not at hlt
  set s : ℤ := 2 * ((N / 2 : ℕ) : ℤ) - 1 with hs
  have key : ∀ ε ε' : ℤ, r * m N ≡ ε [ZMOD 2 * (N : ℤ)] → s * m N ≡ ε' [ZMOD 2 * (N : ℤ)] →
      s * ε ≡ r * ε' [ZMOD 2 * (N : ℤ)] := by
    intro ε ε' h1 h2
    have a := h1.mul_left s
    have b := h2.mul_left r
    rw [show s * (r * m N) = r * (s * m N) by ring] at a
    exact a.symm.trans b
  have fin : ∀ x : ℤ, 2 * (N : ℤ) ∣ x → |x| < 2 * (N : ℤ) → x = 0 :=
    fun x hx hlt => Int.eq_zero_of_abs_lt_dvd hx hlt
  have hpos : (0 : ℤ) < N := by omega
  rcases hr' with h1 | h1 <;> rcases hspec with h2 | h2
  · have := (Int.modEq_iff_dvd.1 (key _ _ h1 h2))
    have := fin _ this (by rw [abs_lt]; constructor <;> linarith)
    linarith
  · have := (Int.modEq_iff_dvd.1 (key _ _ h1 h2))
    have := fin _ this (by rw [abs_lt]; constructor <;> linarith)
    linarith
  · have := (Int.modEq_iff_dvd.1 (key _ _ h1 h2))
    have := fin _ this (by rw [abs_lt]; constructor <;> linarith)
    linarith
  · have := (Int.modEq_iff_dvd.1 (key _ _ h1 h2))
    have := fin _ this (by rw [abs_lt]; constructor <;> linarith)
    linarith
