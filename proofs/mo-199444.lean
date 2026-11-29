import OMAStatements.S_mo_199444

/-!
# Sublinear growth of a convex partial infimum

Source: https://mathoverflow.net/questions/199444
Credit: @marcusbuffett

The partial infimum `g f l = inf_{x ≥ 0} f(x, l)` of a jointly convex nonnegative
function `f` on the first quadrant is itself midpoint-convex in `l`. In particular,
`2 * g f 1 ≤ g f 0 + g f 2 = g f 2`, which contradicts the strict sublinearity
assumption `g f (2 * 1) < 2 * g f 1`.
-/

open Set
open OMA.S_mo_199444

theorem OMA.solution : type_of% @OMA.S_mo_199444.main := by
  rintro ⟨f, hnonneg, -, -, hconv, hg0, -, hsub⟩
  have hbdd1 : BddBelow ((fun x : ℝ => f (x, 1)) '' Ici 0) := by
    refine ⟨0, ?_⟩
    rintro _ ⟨x, hx, rfl⟩
    exact hnonneg (x, 1) ⟨hx, by norm_num⟩
  have hmid : ∀ x₁ ∈ Ici (0 : ℝ), ∀ x₂ ∈ Ici (0 : ℝ),
      g f 1 ≤ (1 / 2 : ℝ) * f (x₁, 0) + (1 / 2 : ℝ) * f (x₂, 2) := by
    intro x₁ hx₁ x₂ hx₂
    have h1 : (x₁, (0 : ℝ)) ∈ quadrant := ⟨hx₁, by simp⟩
    have h2 : (x₂, (2 : ℝ)) ∈ quadrant := ⟨hx₂, by norm_num⟩
    have hc := hconv.2 h1 h2 (by norm_num : (0 : ℝ) ≤ 1 / 2)
      (by norm_num : (0 : ℝ) ≤ 1 / 2) (by norm_num)
    have hpt : (1 / 2 : ℝ) • (x₁, (0 : ℝ)) + (1 / 2 : ℝ) • (x₂, (2 : ℝ)) =
        ((1 / 2 : ℝ) * x₁ + (1 / 2 : ℝ) * x₂, 1) := by
      ext <;> simp [smul_eq_mul]
    rw [hpt, smul_eq_mul, smul_eq_mul] at hc
    have hmem : f ((1 / 2 : ℝ) * x₁ + (1 / 2 : ℝ) * x₂, 1) ∈
        (fun x : ℝ => f (x, 1)) '' Ici 0 :=
      ⟨(1 / 2 : ℝ) * x₁ + (1 / 2 : ℝ) * x₂, by
        change 0 ≤ (1 / 2 : ℝ) * x₁ + (1 / 2 : ℝ) * x₂
        have hx₁' : 0 ≤ x₁ := hx₁
        have hx₂' : 0 ≤ x₂ := hx₂
        linarith, rfl⟩
    exact (csInf_le hbdd1 hmem).trans hc
  have hle0 : 2 * g f 1 - g f 2 ≤ g f 0 := by
    refine le_csInf ⟨f (0, 0), 0, by simp, rfl⟩ ?_
    rintro _ ⟨x₁, hx₁, rfl⟩
    have hle2 : 2 * g f 1 - f (x₁, 0) ≤ g f 2 := by
      refine le_csInf ⟨f (0, 2), 0, by simp, rfl⟩ ?_
      rintro _ ⟨x₂, hx₂, rfl⟩
      linarith [hmid x₁ hx₁ x₂ hx₂]
    linarith
  have hlt : g f (2 * 1) < 2 * g f 1 := hsub 1 one_pos 2 one_lt_two
  rw [mul_one] at hlt
  linarith
