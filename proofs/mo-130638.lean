import OMAStatements.S_mo_130638

/- Credit: @MattGaiser. Independent shifted-square invariants and telescoping.
Statement: @Genbox #88438. Source: mer, MathOverflow question130638.
The exact finite identity is proved; convergence is outside the target. -/

/-!
# The modified arithmetic-geometric mean as a telescoping sum

Let `β > 1`. The question defines the arithmetic-geometric iteration `x₀ = β`, `y₀ = 1`,
`x_{n+1} = (x_n + y_n) / 2`, `y_{n+1} = √(x_n y_n)`, and the "modified" iteration
`ξ₀ = β²`, `η₀ = 1`, `ζ₀ = 0`, `ξ_{n+1} = (ξ_n + η_n) / 2`,
`η_{n+1} = ζ_n + √((ξ_n - ζ_n)(η_n - ζ_n))`, `ζ_{n+1} = ζ_n - √((ξ_n - ζ_n)(η_n - ζ_n))`
(all over `ℝ`, with the nonnegative square root), and asks for a proof of
`ξ_n = β² - ∑_{m=0}^{n-1} 2^m (x_m² - y_m²) / 2`.

This file formalizes exactly that identity, for every `β > 1` and every `n`. (Convergence of the two
iterations to a common limit is not part of the statement.)

Source: https://mathoverflow.net/questions/130638
Formalization: AI-generated with Claude Code (model claude-sonnet-5-5), submitted by @Genbox.
-/

namespace OMA.S_mo_130638

private lemma agm_nonneg (β : ℝ) (hβ : 0 ≤ β) (n : ℕ) :
    0 ≤ (agm β n).1 ∧ 0 ≤ (agm β n).2 := by
  induction n with
  | zero => simp [agm, hβ]
  | succ n ih =>
    simp only [agm, Prod.fst, Prod.snd]
    exact ⟨div_nonneg (add_nonneg ih.1 ih.2) (by norm_num), Real.sqrt_nonneg _⟩

private lemma shifted_squares (β : ℝ) (hβ : 0 ≤ β) (n : ℕ) :
    (magm β n).1 - (magm β n).2.2 = 2 ^ n * (agm β n).1 ^ 2 ∧
    (magm β n).2.1 - (magm β n).2.2 = 2 ^ n * (agm β n).2 ^ 2 := by
  induction n with
  | zero => simp [magm, agm]
  | succ n ih =>
    obtain ⟨hx,hy⟩ := agm_nonneg β hβ n
    have hm : ((magm β n).1 - (magm β n).2.2) *
        ((magm β n).2.1 - (magm β n).2.2) =
        (2 ^ n * (agm β n).1 * (agm β n).2) ^ 2 := by
      rw [ih.1, ih.2]
      ring
    have hrt : Real.sqrt (((magm β n).1 - (magm β n).2.2) *
        ((magm β n).2.1 - (magm β n).2.2)) =
        2 ^ n * (agm β n).1 * (agm β n).2 := by
      rw [hm, Real.sqrt_sq (by positivity)]
    constructor
    · simp only [magm, agm, Prod.fst, Prod.snd]
      rw [hrt, pow_succ]
      linear_combination (1/2 : ℝ) * ih.1 + (1/2 : ℝ) * ih.2
    · simp only [magm, agm, Prod.fst, Prod.snd]
      rw [hrt, pow_succ, Real.sq_sqrt (mul_nonneg hx hy)]
      ring

lemma whole : ∀ β : ℝ, 1 < β → ∀ n : ℕ,
    (magm β n).1 = β ^ 2 - ∑ m ∈ Finset.range n,
      2 ^ m * (((agm β m).1 ^ 2 - (agm β m).2 ^ 2) / 2) := by
  intro β hβ n
  have hβ0 : 0 ≤ β := by linarith
  induction n with
  | zero => simp [magm]
  | succ n ih =>
    have hd : (magm β n).1 - (magm β n).2.1 =
        2 ^ n * ((agm β n).1 ^ 2 - (agm β n).2 ^ 2) := by
      obtain ⟨h1,h2⟩ := shifted_squares β hβ0 n
      linear_combination h1 - h2
    rw [Finset.sum_range_succ]
    simp only [magm, Prod.fst]
    linear_combination ih - (1/2 : ℝ) * hd

end OMA.S_mo_130638

theorem OMA.solution : type_of% @OMA.S_mo_130638.main := OMA.S_mo_130638.whole
