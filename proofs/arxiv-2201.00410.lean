import OMAStatements.S_arxiv_2201_00410

open Polynomial Polynomial.Chebyshev

private lemma U_add_sub_eq (x : ℝ) : ∀ m : ℕ, ∀ n : ℤ,
    (U ℝ (n + m)).eval x + (U ℝ (n - m)).eval x =
      2 * (T ℝ m).eval x * (U ℝ n).eval x := by
  intro m
  induction m using Nat.twoStepInduction with
  | zero =>
    intro n
    simp only [Nat.cast_zero, add_zero, sub_zero, T_zero, eval_one]
    ring
  | one =>
    intro n
    simp only [Nat.cast_one, T_one, eval_X]
    have h := congrArg (eval x) (U_add_two ℝ (n - 1))
    have h1 : n - 1 + 2 = n + 1 := by ring
    have h2 : n - 1 + 1 = n := by ring
    rw [h1, h2] at h
    simp only [eval_sub, eval_mul, eval_ofNat, eval_X] at h
    linarith
  | more m ih0 ih1 =>
    intro n
    have hT := congrArg (eval x) (T_add_two ℝ m)
    simp only [eval_sub, eval_mul, eval_ofNat, eval_X] at hT
    have h1 := ih1 (n + 1)
    have h2 := ih1 (n - 1)
    have h3 := ih0 n
    have hU1 := congrArg (eval x) (U_add_two ℝ (n + m))
    have hU2 := congrArg (eval x) (U_add_two ℝ (n - m - 2))
    simp only [eval_sub, eval_mul, eval_ofNat, eval_X] at hU1 hU2
    have e1 : (n : ℤ) + ((m + 2 : ℕ) : ℤ) = n + m + 2 := by push_cast; ring
    have e2 : (n : ℤ) - ((m + 2 : ℕ) : ℤ) = n - m - 2 := by push_cast; ring
    have e3 : n + 1 + ((m + 1 : ℕ) : ℤ) = n + m + 2 := by push_cast; ring
    have e4 : n + 1 - ((m + 1 : ℕ) : ℤ) = n - m := by push_cast; ring
    have e5 : n - 1 + ((m + 1 : ℕ) : ℤ) = n + m := by push_cast; ring
    have e6 : n - 1 - ((m + 1 : ℕ) : ℤ) = n - m - 2 := by push_cast; ring
    have e7 : ((m + 2 : ℕ) : ℤ) = (m : ℤ) + 2 := by push_cast; ring
    have e8 : ((m + 1 : ℕ) : ℤ) = (m : ℤ) + 1 := by push_cast; ring
    have e9 : n + m + 1 = n + ((m + 1 : ℕ) : ℤ) := by push_cast; ring
    have e10 : n - m - 2 + 2 = n - m := by ring
    have e11 : n - m - 2 + 1 = n - ((m + 1 : ℕ) : ℤ) := by push_cast; ring
    rw [e1, e2, e7, hT]
    rw [e8] at h1 h2
    have hsum1 : (U ℝ (n + m + 2)).eval x + (U ℝ (n - m)).eval x =
        2 * x * (U ℝ (n + ((m + 1 : ℕ) : ℤ))).eval x - (U ℝ (n + m)).eval x + (U ℝ (n - m)).eval x := by
      rw [e9] at hU1; linarith
    have hU1' : (U ℝ (n + m + 2)).eval x =
        2 * x * (U ℝ (n + ((m + 1 : ℕ) : ℤ))).eval x - (U ℝ (n + m)).eval x := by
      rw [e9] at hU1; exact hU1
    have hU2' : (U ℝ (n - m - 2)).eval x =
        2 * x * (U ℝ (n - ((m + 1 : ℕ) : ℤ))).eval x - (U ℝ (n - m)).eval x := by
      rw [e10, e11] at hU2; linarith
    have h4 := ih1 n
    rw [e8] at h4 hU1' hU2'
    linear_combination hU1' + hU2' + 2 * x * h4 - h3

private lemma U_mul_sub_one (κ : ℕ) (x : ℝ) : ∀ α : ℕ,
    (U ℝ ((α : ℤ) * κ - 1)).eval x =
      (U ℝ ((κ : ℤ) - 1)).eval x * (U ℝ ((α : ℤ) - 1)).eval ((T ℝ κ).eval x) := by
  intro α
  induction α using Nat.twoStepInduction with
  | zero =>
    simp only [Nat.cast_zero, zero_mul, zero_sub, U_neg_one, eval_zero, mul_zero]
  | one =>
    simp only [Nat.cast_one, one_mul, sub_self, U_zero, eval_one, mul_one]
  | more α ih0 ih1 =>
    have hrec := U_add_sub_eq x κ (((α + 1 : ℕ) : ℤ) * κ - 1)
    have ha1 : ((α + 1 : ℕ) : ℤ) * κ - 1 + (κ : ℤ) = ((α + 2 : ℕ) : ℤ) * κ - 1 := by
      push_cast; ring
    have ha2 : ((α + 1 : ℕ) : ℤ) * κ - 1 - (κ : ℤ) = (α : ℤ) * κ - 1 := by
      push_cast; ring
    rw [ha1, ha2] at hrec
    have hU := congrArg (eval ((T ℝ κ).eval x)) (U_add_two ℝ ((α : ℤ) - 1))
    have hb1 : (α : ℤ) - 1 + 2 = ((α + 2 : ℕ) : ℤ) - 1 := by push_cast; ring
    have hb2 : (α : ℤ) - 1 + 1 = ((α + 1 : ℕ) : ℤ) - 1 := by push_cast; ring
    rw [hb1, hb2] at hU
    simp only [eval_sub, eval_mul, eval_ofNat, eval_X] at hU
    rw [hU]
    linear_combination hrec + 2 * (T ℝ κ).eval x * ih1 - ih0

theorem OMA.solution : type_of% @OMA.S_arxiv_2201_00410.main := by
  intro κ _ x y _ _
  constructor
  · intro hall
    have h12 := hall 1 2 (by omega) (by omega)
    rw [U_mul_sub_one κ x 1, U_mul_sub_one κ y 2, U_mul_sub_one κ y 1, U_mul_sub_one κ x 2] at h12
    have h0 : ((1 : ℕ) : ℤ) - 1 = 0 := by norm_num
    have h1 : ((2 : ℕ) : ℤ) - 1 = 1 := by norm_num
    rw [h0, h1, U_zero, U_one] at h12
    simp only [eval_one, eval_mul, eval_ofNat, eval_X] at h12
    have hfac : 2 * (U ℝ ((κ : ℤ) - 1)).eval x * (U ℝ ((κ : ℤ) - 1)).eval y *
        ((T ℝ κ).eval y - (T ℝ κ).eval x) = 0 := by linarith
    rcases mul_eq_zero.mp hfac with h123 | hT
    · rcases mul_eq_zero.mp h123 with h12' | hUy
      · rcases mul_eq_zero.mp h12' with h2 | hUx
        · norm_num at h2
        · exact Or.inl hUx
      · exact Or.inr (Or.inl hUy)
    · exact Or.inr (Or.inr (sub_eq_zero.mp hT).symm)
  · intro h α β _ _
    rw [U_mul_sub_one κ x α, U_mul_sub_one κ y β, U_mul_sub_one κ y α, U_mul_sub_one κ x β]
    rcases h with hUx | hUy | hT
    · rw [hUx]; ring
    · rw [hUy]; ring
    · rw [hT]; ring
