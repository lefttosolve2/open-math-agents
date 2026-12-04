import OMAStatements.S_arxiv_2407_18678
import Mathlib

/-!
Let `s` be the least natural number with `r + 1 ≤ s² a`; it is positive because `r > 0`. The
first inequality is this property. For the second, `(4 a - 1) s² ≤ 4 r`: if `s ≤ 8 a - 1` it follows
from the hypothesis `(4 a - 1) (8 a - 1)² ≤ 4 r`; if `s ≥ 8 a`, minimality gives `(s - 1)² a ≤ r` and
`(4 a - 1) s² ≤ 4 a (s - 1)²` because `8 a s ≤ s²`.
-/

theorem OMA.solution : type_of% @OMA.S_arxiv_2407_18678.main := by
  intro a r ha h
  have hr : 0 < r := by
    have h1 := mul_pos (by linarith : (0 : ℤ) < 4 * a - 1)
      (pow_pos (by linarith : (0 : ℤ) < 8 * a - 1) 2)
    linarith
  have hex : ∃ n : ℕ, r + 1 ≤ (n : ℤ) ^ 2 * a := by
    refine ⟨(r + 1).toNat, ?_⟩
    have h1 : ((r + 1).toNat : ℤ) = r + 1 := Int.toNat_of_nonneg (by linarith)
    rw [h1]
    have h3 : (2 : ℤ) ≤ (r + 1) * a := by
      nlinarith [mul_nonneg (by linarith : (0 : ℤ) ≤ r) (by linarith : (0 : ℤ) ≤ a - 2)]
    nlinarith [mul_le_mul_of_nonneg_left h3 (by linarith : (0 : ℤ) ≤ r + 1)]
  classical
  obtain ⟨s, hs, hmin⟩ : ∃ s : ℕ, r + 1 ≤ (s : ℤ) ^ 2 * a ∧
      ∀ m : ℕ, m < s → ¬ (r + 1 ≤ (m : ℤ) ^ 2 * a) :=
    ⟨Nat.find hex, Nat.find_spec hex, fun m hm => Nat.find_min hex hm⟩
  have hs0 : 0 < s := by
    by_contra hneg
    have h0 : s = 0 := by omega
    rw [h0] at hs
    have h2 : ((0 : ℕ) : ℤ) ^ 2 * a = 0 := by norm_num
    rw [h2] at hs
    linarith
  have hs' : (0 : ℤ) ≤ (s : ℤ) := Nat.cast_nonneg s
  refine ⟨s, hs0, by nlinarith [hs], ?_⟩
  rcases le_or_gt (s : ℤ) (8 * a - 1) with hle | hgt
  · have hsq : (s : ℤ) ^ 2 ≤ (8 * a - 1) ^ 2 := pow_le_pow_left₀ hs' hle 2
    nlinarith [mul_le_mul_of_nonneg_left hsq (by linarith : (0 : ℤ) ≤ 4 * a - 1)]
  · have hm := hmin (s - 1) (by omega)
    rw [Nat.cast_pred hs0] at hm
    have hm' : ((s : ℤ) - 1) ^ 2 * a ≤ r := Int.lt_add_one_iff.mp (not_le.mp hm)
    nlinarith [hm', mul_le_mul_of_nonneg_right (by linarith : 8 * a ≤ (s : ℤ)) hs']
