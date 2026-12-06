import OMAStatements.S_arxiv_2201_00410

open OMA.S_arxiv_2201_00410
open Polynomial Polynomial.Chebyshev

private lemma U_add_sub (κ : ℕ) :
    ∀ m : ℤ, U ℝ (m + κ) + U ℝ (m - κ) = 2 * T ℝ κ * U ℝ m := by
  induction κ using Nat.twoStepInduction with
  | zero =>
    intro m
    simp [T_zero]
    ring
  | one =>
    intro m
    simp only [Nat.cast_one, T_one]
    have h := U_add_two ℝ (m - 1)
    have hm1 : m - 1 + 1 = m := by ring
    have hm2 : m - 1 + 2 = m + 1 := by ring
    rw [hm1, hm2] at h
    linear_combination h
  | more κ ih0 ih1 =>
    intro m
    have hT := T_add_two ℝ (κ : ℤ)
    have hU1 := U_add_two ℝ (m + κ)
    have hU2 := U_add_two ℝ (m - κ - 2)
    have e1 : ((κ + 2 : ℕ) : ℤ) = (κ : ℤ) + 2 := by push_cast; ring
    have e2 : ((κ + 1 : ℕ) : ℤ) = (κ : ℤ) + 1 := by push_cast; ring
    have h1 := ih1 m
    have h0 := ih0 m
    rw [e2] at h1
    rw [e1]
    have ea : m + ((κ : ℤ) + 2) = m + κ + 2 := by ring
    have eb : m + ((κ : ℤ) + 1) = m + κ + 1 := by ring
    have ec : m - ((κ : ℤ) + 2) = m - κ - 2 := by ring
    have ed : m - ((κ : ℤ) + 1) = m - κ - 2 + 1 := by ring
    have ee : m - κ = m - κ - 2 + 2 := by ring
    rw [ea, ec]
    rw [eb, ed] at h1
    rw [ee] at h0
    linear_combination 2 * X * h1 - h0 - 2 * U ℝ m * hT + hU1 + hU2

private lemma U_mul_sub_one (κ α : ℕ) :
    U ℝ ((α : ℤ) * κ - 1) = (U ℝ ((α : ℤ) - 1)).comp (T ℝ κ) * U ℝ ((κ : ℤ) - 1) := by
  induction α using Nat.twoStepInduction with
  | zero =>
    simp [U_neg_one]
  | one =>
    simp [U_zero, Polynomial.one_comp]
  | more α ih0 ih1 =>
    have h := U_add_sub κ ((α + 1 : ℕ) * (κ : ℤ) - 1)
    have e2 : ((α + 2 : ℕ) : ℤ) * κ - 1 = (α + 1 : ℕ) * (κ : ℤ) - 1 + κ := by
      push_cast; ring
    have e0 : (α : ℤ) * κ - 1 = (α + 1 : ℕ) * (κ : ℤ) - 1 - κ := by
      push_cast; ring
    have eU := U_add_two ℝ ((α : ℤ) - 1)
    have eU1 : (α : ℤ) - 1 + 1 = (α : ℤ) := by ring
    have eU2 : (α : ℤ) - 1 + 2 = ((α + 2 : ℕ) : ℤ) - 1 := by push_cast; ring
    have eU1' : ((α + 1 : ℕ) : ℤ) - 1 = (α : ℤ) := by push_cast; ring
    rw [eU1, eU2] at eU
    rw [eU1'] at ih1
    rw [← e2, ← e0] at h
    have hcomp : U ℝ (((α + 2 : ℕ) : ℤ) - 1) = 2 * X * U ℝ α - U ℝ ((α : ℤ) - 1) := eU
    rw [hcomp]
    simp only [Polynomial.sub_comp, Polynomial.mul_comp, Polynomial.ofNat_comp, Polynomial.X_comp]
    linear_combination h + 2 * T ℝ κ * ih1 - ih0

theorem OMA.solution : type_of% @OMA.S_arxiv_2201_00410.main := by
  intro κ _ x y _ _
  constructor
  · intro h
    have h12 := h 1 2 (by norm_num) (by norm_num)
    rw [U_mul_sub_one κ 1, U_mul_sub_one κ 2] at h12
    have hU0 : ((1 : ℕ) : ℤ) - 1 = 0 := by norm_num
    have hU1 : ((2 : ℕ) : ℤ) - 1 = 1 := by norm_num
    rw [hU0, hU1, U_zero, U_one] at h12
    simp only [Polynomial.one_comp, Polynomial.mul_comp, Polynomial.ofNat_comp,
      Polynomial.X_comp, one_mul, eval_mul, eval_ofNat, eval_natCast] at h12
    norm_num at h12
    have hfac : 2 * ((U ℝ ((κ : ℤ) - 1)).eval x * (U ℝ ((κ : ℤ) - 1)).eval y *
        ((T ℝ κ).eval y - (T ℝ κ).eval x)) = 0 := by
      linear_combination h12
    rcases mul_eq_zero.mp hfac with h2 | hrest
    · exact absurd h2 (by norm_num)
    · rcases mul_eq_zero.mp hrest with hxy | hT
      · rcases mul_eq_zero.mp hxy with hx0 | hy0
        · exact Or.inl hx0
        · exact Or.inr (Or.inl hy0)
      · exact Or.inr (Or.inr (sub_eq_zero.mp hT).symm)
  · rintro (hx0 | hy0 | hT) α β _ _
    · rw [U_mul_sub_one κ α, U_mul_sub_one κ β]
      simp only [eval_mul, eval_comp, hx0]
      ring
    · rw [U_mul_sub_one κ α, U_mul_sub_one κ β]
      simp only [eval_mul, eval_comp, hy0]
      ring
    · rw [U_mul_sub_one κ α, U_mul_sub_one κ β]
      simp only [eval_mul, eval_comp, hT]
      ring
