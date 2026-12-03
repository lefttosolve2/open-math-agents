import OMAStatements.S_arxiv_2611_05576
import Mathlib

/-!
With `g r = (r - p)^2 - (A r - B) = (r - p - A/2)^2 - Δ`, the interval `[lower, upper]` is exactly
`g ≤ 0`. The left side says `A r ≥ B` and either `r ≤ p` or `g r ≤ 0`. Since `B - A p = p^2 (p^2 - 5)`,
for `p < √5` the point `p` lies in `[lower, upper]`, and for `p ≥ √5` we get `B ≥ A p`, so `r ≤ p`
together with `A r ≥ B` forces `r = p` and `g p ≤ 0`.
-/

theorem OMA.solution : type_of% @OMA.S_arxiv_2611_05576.main := by
  intro p r hp hr A B Δ lower upper
  have hA : A = 4 * p + 2 * p ^ 2 := rfl
  have hB : B = p ^ 4 + 2 * p ^ 3 - p ^ 2 := rfl
  have hΔ : Δ = A ^ 2 / 4 + A * p - B := rfl
  have hl : lower = p + A / 2 - Real.sqrt Δ := rfl
  have hu : upper = p + A / 2 + Real.sqrt Δ := rfl
  clear_value upper lower Δ B A
  have hA0 : 0 < A := by rw [hA]; positivity
  have gp : B - A * p = p ^ 2 * (p ^ 2 - 5) := by rw [hA, hB]; ring
  have hΔpos : 0 ≤ Δ := by
    have h1 : Δ = 4 * p ^ 3 + 9 * p ^ 2 := by rw [hΔ, hA, hB]; ring
    rw [h1]; positivity
  have hs0 : 0 ≤ Real.sqrt Δ := Real.sqrt_nonneg _
  have hss : Real.sqrt Δ ^ 2 = Δ := Real.sq_sqrt hΔpos
  generalize Real.sqrt Δ = s at hs0 hss hl hu
  have F1 : ∀ x : ℝ, (x - p) ^ 2 ≤ A * x - B ↔ lower ≤ x ∧ x ≤ upper := by
    intro x
    rw [hl, hu]
    constructor
    · intro h
      constructor <;> nlinarith
    · rintro ⟨h1, h2⟩
      nlinarith
  have key : (0 ≤ A * r - B ∧ r - p ≤ Real.sqrt (A * r - B)) ↔
      (0 ≤ A * r - B ∧ (r ≤ p ∨ (r - p) ^ 2 ≤ A * r - B)) := by
    constructor
    · rintro ⟨h1, h2⟩
      refine ⟨h1, ?_⟩
      by_cases hrp : r ≤ p
      · exact Or.inl hrp
      · right
        have h3 := Real.sq_sqrt h1
        nlinarith [Real.sqrt_nonneg (A * r - B)]
    · rintro ⟨h1, h2⟩
      refine ⟨h1, ?_⟩
      rcases h2 with h | h
      · linarith [Real.sqrt_nonneg (A * r - B)]
      · exact le_trans (le_abs_self _) (Real.abs_le_sqrt h)
  rw [key]
  have h50 : 0 ≤ Real.sqrt 5 := Real.sqrt_nonneg _
  have h55 : Real.sqrt 5 ^ 2 = 5 := Real.sq_sqrt (by norm_num)
  have hp2 : 0 < p ^ 2 := by positivity
  split_ifs with h
  · have hp5 : p ^ 2 < 5 := by nlinarith
    have hgp : B - A * p < 0 := by rw [gp]; nlinarith
    have hlp : lower ≤ p ∧ p ≤ upper := (F1 p).1 (by nlinarith)
    rw [div_le_iff₀ hA0]
    constructor
    · rintro ⟨h1, h2⟩
      refine ⟨by linarith, ?_⟩
      rcases h2 with h2 | h2
      · linarith
      · exact ((F1 r).1 h2).2
    · rintro ⟨h1, h2⟩
      refine ⟨by linarith, ?_⟩
      by_cases hrp : r ≤ p
      · exact Or.inl hrp
      · exact Or.inr ((F1 r).2 ⟨by linarith, h2⟩)
  · rw [not_lt] at h
    have hp5 : 5 ≤ p ^ 2 := by nlinarith
    have hgp : 0 ≤ B - A * p := by rw [gp]; nlinarith
    constructor
    · rintro ⟨h1, h2⟩
      apply (F1 r).1
      rcases h2 with h2 | h2
      · have hrp : p ≤ r := by
          by_contra hc
          rw [not_le] at hc
          have := mul_lt_mul_of_pos_left hc hA0
          linarith
        have hre : r = p := le_antisymm h2 hrp
        have h0 : (r - p) ^ 2 = 0 := by rw [hre]; ring
        linarith
      · exact h2
    · intro h2
      have h3 := (F1 r).2 h2
      exact ⟨by nlinarith [sq_nonneg (r - p)], Or.inr h3⟩
