import OMAStatements.S_arxiv_2509_03998
import Mathlib

open OMA.S_arxiv_2509_03998

namespace OMA.P_arxiv_2509_03998

/-- Descent (equivalent to the 2-adic valuation argument of the paper): if `m` is odd and
`2 y^2 = x^2 m` with `|y| = k`, then `y = 0`. -/
theorem descent (m : ℤ) (hm : Odd m) :
    ∀ (k : ℕ) (x y : ℤ), y.natAbs = k → 2 * y ^ 2 = x ^ 2 * m → y = 0 := by
  intro k
  induction k using Nat.strong_induction_on with
  | _ k ih =>
    intro x y hk h
    by_contra hy
    have hx : Even x := by
      have : Even (x ^ 2 * m) := ⟨y ^ 2, by rw [← h]; ring⟩
      rcases Int.even_mul.mp this with h1 | h1
      · exact (Int.even_pow.mp h1).1
      · exact absurd h1 (Int.not_even_iff_odd.mpr hm)
    obtain ⟨a, rfl⟩ := hx
    have h2 : y ^ 2 = 2 * (a ^ 2 * m) := by
      have : 2 * y ^ 2 = 2 * (2 * (a ^ 2 * m)) := by rw [h]; ring
      exact mul_left_cancel₀ two_ne_zero this
    have hy2 : Even y := by
      have : Even (y ^ 2) := ⟨a ^ 2 * m, by rw [h2]; ring⟩
      exact (Int.even_pow.mp this).1
    obtain ⟨b, rfl⟩ := hy2
    have h3 : 2 * b ^ 2 = a ^ 2 * m := by
      have : 2 * (2 * b ^ 2) = 2 * (a ^ 2 * m) := by rw [← h2]; ring
      exact mul_left_cancel₀ two_ne_zero this
    have hb : b.natAbs < k := by
      rw [← hk]
      have : b ≠ 0 := by rintro rfl; exact hy (by ring)
      have : (b + b).natAbs = 2 * b.natAbs := by
        rw [show b + b = 2 * b by ring, Int.natAbs_mul]; rfl
      rw [this]
      have := Int.natAbs_pos.mpr ‹b ≠ 0›
      omega
    have := ih _ hb a b rfl h3
    exact hy (by rw [this]; ring)

end OMA.P_arxiv_2509_03998

theorem OMA.solution : type_of% @OMA.S_arxiv_2509_03998.main := by
  intro x y
  constructor
  · intro h
    have hy := OMA.P_arxiv_2509_03998.descent (2 * x + 1) ⟨x, rfl⟩ _ x y rfl h
    subst hy
    have : x ^ 2 * (2 * x + 1) = 0 := by linarith
    rcases mul_eq_zero.mp this with h1 | h1
    · exact ⟨pow_eq_zero_iff (by norm_num) |>.mp h1, rfl⟩
    · omega
  · rintro ⟨rfl, rfl⟩
    norm_num
