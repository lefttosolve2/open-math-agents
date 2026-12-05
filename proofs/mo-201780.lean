import OMAStatements.S_mo_201780
import Mathlib

/-!
Since (x - 4)^2 + 6 > 0, g x has the sign of x, so the feasible set is [-1, 0] and the only
local (and global) minimiser of -t there is 0. The penalized function is -y on [-1, 0] and
y * ((y - 4)^2 + 5) > 0 for y > 0, so its unique global minimiser on [-1, oo) is also 0.
At x = 3 it equals 18 and penalized y - 18 = (y - 3)^2 * (y - 2) > 0 near 3.
-/

open OMA.S_mo_201780 in
theorem OMA.solution : type_of% @OMA.S_mo_201780.main := by
  have hpos : ∀ x : ℝ, 0 < (x - 4) ^ 2 + 6 := fun x => by positivity
  have hg : ∀ x, g x = x * ((x - 4) ^ 2 + 6) := fun x => rfl
  have hgle : ∀ x, x ≤ 0 → g x ≤ 0 := by
    intro x hx
    rw [hg]
    nlinarith [mul_nonneg (neg_nonneg.mpr hx) (hpos x).le]
  have hfeas : ∀ x, feasible x ↔ -1 ≤ x ∧ x ≤ 0 := by
    intro x
    show -1 ≤ x ∧ g x ≤ 0 ↔ _
    constructor
    · rintro ⟨h1, h2⟩
      refine ⟨h1, ?_⟩
      by_contra hc
      rw [not_le] at hc
      have := mul_pos hc (hpos x)
      rw [hg] at h2
      linarith
    · rintro ⟨h1, h2⟩
      exact ⟨h1, hgle x h2⟩
  have hpen : ∀ x : ℝ, x ≤ 0 → penalized x = -x := by
    intro x hx
    show -x + max 0 (g x) = -x
    rw [max_eq_left (hgle x hx), add_zero]
  have hpen2 : ∀ x : ℝ, 0 < x → penalized x = -x + x * ((x - 4) ^ 2 + 6) := by
    intro x hx
    show -x + max 0 (g x) = _
    rw [hg, max_eq_right (mul_pos hx (hpos x)).le]
  have hP : ∀ y : ℝ, 0 ≤ penalized y := by
    intro y
    rcases le_or_gt y 0 with h | h
    · rw [hpen y h]
      linarith
    · rw [hpen2 y h]
      nlinarith [mul_pos h (hpos y)]
  have hzero : ∀ y : ℝ, penalized y ≤ 0 → y = 0 := by
    intro y hy
    rcases le_or_gt y 0 with h | h
    · rw [hpen y h] at hy
      linarith
    · rw [hpen2 y h] at hy
      have : 0 < (y - 4) ^ 2 + 5 := by positivity
      nlinarith [mul_pos h this]
  have hP0 : penalized 0 = 0 := by
    rw [hpen 0 le_rfl, neg_zero]
  refine ⟨?_, ?_, ?_⟩
  · rintro x ⟨hx, ε, hε, h⟩
    have hx' := (hfeas x).1 hx
    have hx0 : 0 ≤ x := by
      rcases le_or_gt (x + ε / 2) 0 with h1 | h1
      · have h' : -x ≤ -(x + ε / 2) :=
          h (x + ε / 2) ((hfeas _).2 ⟨by linarith, h1⟩)
            (by rw [abs_lt]; constructor <;> linarith)
        linarith
      · have h' : -x ≤ -0 :=
          h 0 ((hfeas _).2 ⟨by norm_num, le_rfl⟩)
            (by rw [abs_lt]; constructor <;> linarith)
        linarith
    refine ⟨hx, fun y hy => ?_⟩
    have hy' := (hfeas y).1 hy
    show -x ≤ -y
    linarith
  · intro x
    constructor
    · rintro ⟨hx, h⟩
      have hx' := (hfeas x).1 hx
      have h0 : -x ≤ -0 := h 0 ((hfeas _).2 ⟨by norm_num, le_rfl⟩)
      have : x = 0 := by linarith
      subst this
      refine ⟨by norm_num, fun y _ => ?_⟩
      rw [hP0]
      exact hP y
    · rintro ⟨hx, h⟩
      have h0 := h 0 (by norm_num)
      rw [hP0] at h0
      have : x = 0 := hzero x h0
      subst this
      refine ⟨(hfeas 0).2 ⟨by norm_num, le_rfl⟩, fun y hy => ?_⟩
      have hy' := (hfeas y).1 hy
      show -0 ≤ -y
      linarith
  · refine ⟨3, by norm_num, ?_, 1 / 2, by norm_num, ?_⟩
    · rintro ⟨_, h⟩
      have h0 := h 0 (by norm_num)
      rw [hpen2 3 (by norm_num), hP0] at h0
      norm_num at h0
    · intro y _ hne hy
      rw [abs_lt] at hy
      obtain ⟨hy1, hy2⟩ := hy
      rw [hpen2 3 (by norm_num), hpen2 y (by linarith)]
      have hsq : 0 < (y - 3) ^ 2 :=
        lt_of_le_of_ne (sq_nonneg _) (Ne.symm (pow_ne_zero 2 (sub_ne_zero.mpr hne)))
      nlinarith [mul_pos hsq (by linarith : (0 : ℝ) < y - 2)]
