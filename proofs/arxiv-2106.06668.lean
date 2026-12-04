import OMAStatements.S_arxiv_2106_06668
import Mathlib

-- Proof against a statement another account has sent (pull request 150177); not merged yet.
-- Prove EXACTLY this target, or write `theorem OMA.disproof : ¬ (type_of% @OMA.S_arxiv_2106_06668.main)`.

namespace OMA.S_arxiv_2106_06668

theorem int_sq_cases (j k : ℤ) (h : j ≠ k) :
    ((k : ℝ) - j) ^ 2 = 1 ∨ 4 ≤ ((k : ℝ) - j) ^ 2 := by
  have h1 : (k - j) ^ 2 = 1 ∨ 4 ≤ (k - j) ^ 2 := by
    have hne : k - j ≠ 0 := sub_ne_zero.2 (Ne.symm h)
    rcases lt_trichotomy (k - j) 0 with hl | he | hg
    · rcases eq_or_lt_of_le (show k - j ≤ -1 by omega) with h2 | h2
      · left; rw [h2]; norm_num
      · right; nlinarith
    · exact absurd he hne
    · rcases eq_or_lt_of_le (show (1 : ℤ) ≤ k - j by omega) with h2 | h2
      · left; rw [← h2]; norm_num
      · right; nlinarith
  rcases h1 with h1 | h1
  · left; exact_mod_cast h1
  · right; exact_mod_cast h1

theorem div_r (z : ℝ) : z / Real.sqrt 3 = z * Real.sqrt 3 / 3 := by
  have hr : Real.sqrt 3 ^ 2 = 3 := Real.sq_sqrt (by norm_num)
  have hr0 : 0 < Real.sqrt 3 := Real.sqrt_pos.2 (by norm_num)
  field_simp
  linear_combination (-z) * hr

theorem core (a b p q y r D : ℝ) (hr : r ^ 2 = 3) (ha0 : 0 ≤ a) (hb0 : 0 ≤ b)
    (hj : a ^ 2 + p ^ 2 = 16 / 9) (hk : b ^ 2 + q ^ 2 = 16 / 9)
    (hsum : 2 * D ^ 2 + 2 * y ^ 2 ≤ a + b) (hD : D ^ 2 = 1 ∨ 4 ≤ D ^ 2)
    (hqp : q - p = -(D * (8 * r / 3 + 4 * y))) : False := by
  have ha : a ≤ 4 / 3 := by nlinarith [sq_nonneg p]
  have hb : b ≤ 4 / 3 := by nlinarith [sq_nonneg q]
  rcases hD with hD | hD
  · have hqp2 : (q - p) ^ 2 = (8 * r / 3 + 4 * y) ^ 2 := by
      rw [hqp, neg_sq, mul_pow, hD, one_mul]
    have h2 : (q - p) ^ 2 ≤ 2 * (p ^ 2 + q ^ 2) := by nlinarith [sq_nonneg (q + p)]
    have h0 : 0 ≤ 2 + 2 * y ^ 2 := by positivity
    have h1 : 2 + 2 * y ^ 2 ≤ a + b := by nlinarith
    have h3 : (2 + 2 * y ^ 2) ^ 2 ≤ (a + b) ^ 2 := pow_le_pow_left₀ h0 h1 2
    have e1 : 2 * a ^ 2 + 2 * b ^ 2 = (a + b) ^ 2 + (a - b) ^ 2 := by ring
    have hineq : (8 * r / 3 + 4 * y) ^ 2 + (2 + 2 * y ^ 2) ^ 2 ≤ 64 / 9 := by
      nlinarith [sq_nonneg (a - b)]
    have key : (8 * r / 3 + 4 * y) ^ 2 + (2 + 2 * y ^ 2) ^ 2 - 64 / 9 =
        24 * (y + 4 * r / 9) ^ 2 + 4 * (y ^ 2) ^ 2 + 64 * r ^ 2 / 27 + 4 - 64 / 9 := by ring
    nlinarith [sq_nonneg (y + 4 * r / 9), sq_nonneg (y ^ 2)]
  · nlinarith [sq_nonneg y]

theorem core2 (a b p q y w r D : ℝ) (hr : r ^ 2 = 3) (hw : w = y + 2 * r / 3) (ha0 : 0 ≤ a)
    (hb0 : 0 ≤ b) (hj : a ^ 2 + p ^ 2 = 16 / 9) (hk : b ^ 2 + q ^ 2 = 16 / 9)
    (hsum : 2 * D ^ 2 + 2 * w ^ 2 ≤ a + b) (hD : D ^ 2 = 1 ∨ 4 ≤ D ^ 2)
    (hqp : q - p = -(D * (4 * y))) : False := by
  have ha : a ≤ 4 / 3 := by nlinarith [sq_nonneg p]
  have hb : b ≤ 4 / 3 := by nlinarith [sq_nonneg q]
  rcases hD with hD | hD
  · have hqp2 : (q - p) ^ 2 = (4 * y) ^ 2 := by
      rw [hqp, neg_sq, mul_pow, hD, one_mul]
    have h2 : (q - p) ^ 2 ≤ 2 * (p ^ 2 + q ^ 2) := by nlinarith [sq_nonneg (q + p)]
    have h0 : 0 ≤ 2 + 2 * w ^ 2 := by positivity
    have h1 : 2 + 2 * w ^ 2 ≤ a + b := by nlinarith
    have h3 : (2 + 2 * w ^ 2) ^ 2 ≤ (a + b) ^ 2 := pow_le_pow_left₀ h0 h1 2
    have e1 : 2 * a ^ 2 + 2 * b ^ 2 = (a + b) ^ 2 + (a - b) ^ 2 := by ring
    have hineq : (4 * y) ^ 2 + (2 + 2 * w ^ 2) ^ 2 ≤ 64 / 9 := by
      nlinarith [sq_nonneg (a - b)]
    have hy : y = w - 2 * r / 3 := by linarith
    rw [hy] at hineq
    have key : (4 * (w - 2 * r / 3)) ^ 2 + (2 + 2 * w ^ 2) ^ 2 - 64 / 9 =
        24 * (w - 4 * r / 9) ^ 2 + 4 * (w ^ 2) ^ 2 + 64 * r ^ 2 / 27 + 4 - 64 / 9 := by ring
    nlinarith [sq_nonneg (w - 4 * r / 9), sq_nonneg (w ^ 2)]
  · nlinarith [sq_nonneg w]

theorem sol : Pairwise (fun j k => Disjoint (plusSphere j) (plusSphere k)) ∧
    Pairwise (fun j k => Disjoint (minusSphere j) (minusSphere k)) := by
  have hr : Real.sqrt 3 ^ 2 = 3 := Real.sq_sqrt (by norm_num)
  constructor
  · intro j k hjk
    rw [Set.disjoint_left]
    rintro ⟨x, y, t, u⟩ hj hk
    simp only [plusSphere, Set.mem_ofPred_eq] at hj hk
    obtain ⟨hu, hj⟩ := hj
    obtain ⟨-, hk⟩ := hk
    rw [div_r] at hj hk
    exact core _ _ _ _ y (Real.sqrt 3) ((k : ℝ) - j) hr (by positivity) (by positivity) hj hk
      (by nlinarith [sq_nonneg ((x + 2 * (j : ℝ)) + (x + 2 * (k : ℝ)))])
      (int_sq_cases j k hjk) (by ring)
  · intro j k hjk
    rw [Set.disjoint_left]
    rintro ⟨x, y, t, u⟩ hj hk
    simp only [minusSphere, Set.mem_ofPred_eq] at hj hk
    obtain ⟨hu, hj⟩ := hj
    obtain ⟨-, hk⟩ := hk
    rw [div_r, div_r] at hj hk
    exact core2 _ _ _ _ y _ (Real.sqrt 3) ((k : ℝ) - j) hr rfl (by positivity) (by positivity) hj hk
      (by nlinarith [sq_nonneg ((x + 2 * (j : ℝ)) + (x + 2 * (k : ℝ)))])
      (int_sq_cases j k hjk) (by ring)

end OMA.S_arxiv_2106_06668

theorem OMA.solution : type_of% @OMA.S_arxiv_2106_06668.main := OMA.S_arxiv_2106_06668.sol
