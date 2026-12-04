import OMAReductions.R_DirichletCharacter_distinct_prop_one_hundred_R2
import Mathlib

/-!
# Step `DirichletCharacter.distinct_prop_one_hundred.R2.H1`: an explicit `o(1)` error

Fix a modulus `M` and a Dirichlet character `χ` modulo `M`. Write `N(T) = N(T, 2T)` for the zeros
of `L(s, χ)` in `(T, 2T]` counted with multiplicity and `Nd(T)` for the number of distinct ones.
The open statement asks for a real function with `o = o(1)` and `(1 - o(T)) N(T) ≤ Nd(T)` for every
`T > 0`; the reduction's integer core (its `H2`) says that for every `j ≥ 1` one has
`(j - 1) N(T) ≤ j Nd(T)` for all large `T`.

`H1` is the explicit construction, for an arbitrary character:

  `o(T) = max (1 - Nd(T)/N(T)) 0`, read as `0` where `N(T) = 0`.

* The pointwise inequality: `o(T) ≥ 1 - Nd/N` by the maximum, so `1 - o(T) ≤ Nd/N`, and `N > 0`
  gives `(1 - o(T)) N ≤ Nd`; where `N = 0` both sides vanish.
* `o ≥ 0` by construction. Threshold: given `δ > 0` choose `j ≥ 1` with `1/j < δ` (Archimedean).
  For large `T` the integer core gives `(j-1) N ≤ j Nd`, i.e. `Nd/N ≥ (j-1)/j = 1 - 1/j`, hence
  `o(T) ≤ 1/j < δ`. So `‖o(T)‖ ≤ δ ‖1‖` eventually, which is `o = o(1)`.

Nothing here assumes the truth of the open estimate: the error function is a ratio of the two
integer counts, and its decay is the integer core read through `1/j → 0`.
-/

open ZetaZeros Filter Asymptotics

namespace DirichletCharacterDistinctR2H1

variable {M : ℕ} [NeZero M]

/-- The zeros of `L(s, χ)` in `(T, 2T]`, counted with multiplicity. -/
private noncomputable def bigN (χ : DirichletCharacter ℂ M) (T : ℝ) : ℕ :=
  N (DirichletCharacter.LFunction χ) T (2 * T)

/-- The distinct zeros of `L(s, χ)` in `(T, 2T]`. -/
private noncomputable def bigNd (χ : DirichletCharacter ℂ M) (T : ℝ) : ℕ :=
  Nd (DirichletCharacter.LFunction χ) T (2 * T)

/-- The explicit error function `max (1 - Nd/N) 0`, read as `0` where `N = 0`. -/
private noncomputable def err (χ : DirichletCharacter ℂ M) (T : ℝ) : ℝ :=
  if bigN χ T = 0 then 0 else max (1 - (bigNd χ T : ℝ) / (bigN χ T : ℝ)) 0

private lemma err_nonneg (χ : DirichletCharacter ℂ M) (T : ℝ) : 0 ≤ err χ T := by
  simp only [err]
  split_ifs with h
  · exact le_refl 0
  · exact le_max_right _ _

/-- The pointwise inequality `(1 - o(T)) N(T) ≤ Nd(T)`. -/
private lemma err_spec (χ : DirichletCharacter ℂ M) (T : ℝ) :
    (1 - err χ T) * (bigN χ T : ℝ) ≤ (bigNd χ T : ℝ) := by
  by_cases hN : bigN χ T = 0
  · simp only [err, hN, if_true, sub_zero, one_mul, Nat.cast_zero]
    exact Nat.cast_nonneg _
  · have hNpos : (0 : ℝ) < (bigN χ T : ℝ) := by exact_mod_cast Nat.pos_of_ne_zero hN
    have hle : 1 - (bigNd χ T : ℝ) / (bigN χ T : ℝ) ≤ err χ T := by
      simp only [err, hN, if_false]
      exact le_max_left _ _
    have h1 : 1 - err χ T ≤ (bigNd χ T : ℝ) / (bigN χ T : ℝ) := by linarith
    have h2 := mul_le_mul_of_nonneg_right h1 hNpos.le
    rwa [div_mul_cancel₀ _ hNpos.ne'] at h2

/-- For every tolerance there is an integer `j ≥ 1` with `1/j` below it. -/
private lemma exists_one_div_lt {δ : ℝ} (hδ : 0 < δ) : ∃ j : ℕ, 1 ≤ j ∧ 1 / (j : ℝ) < δ := by
  obtain ⟨k, hk⟩ := exists_nat_gt (1 / δ)
  refine ⟨k + 1, by omega, ?_⟩
  have hk' : 1 / δ < ((k + 1 : ℕ) : ℝ) := by
    have : (k : ℝ) ≤ ((k + 1 : ℕ) : ℝ) := by push_cast; linarith
    linarith
  have h1 : 1 < δ * ((k + 1 : ℕ) : ℝ) := by
    have := mul_lt_mul_of_pos_left hk' hδ
    rwa [one_div, mul_inv_cancel₀ hδ.ne'] at this
  rw [div_lt_iff₀ (by positivity : (0 : ℝ) < ((k + 1 : ℕ) : ℝ))]
  linarith

/-- The integer core bounds the error function by `1/j` eventually. -/
private lemma err_le (χ : DirichletCharacter ℂ M) {j : ℕ} (hj : 1 ≤ j) {T₀ T : ℝ} (hT : T₀ ≤ T)
    (hcore : ∀ T ≥ T₀, (j - 1) * bigN χ T ≤ j * bigNd χ T) : err χ T ≤ 1 / (j : ℝ) := by
  have hjpos : (0 : ℝ) < (j : ℝ) := by exact_mod_cast hj
  by_cases hN : bigN χ T = 0
  · simp only [err, hN, if_true]
    positivity
  · have hNpos : (0 : ℝ) < (bigN χ T : ℝ) := by exact_mod_cast Nat.pos_of_ne_zero hN
    have hcast : (((j - 1) * bigN χ T : ℕ) : ℝ) ≤ ((j * bigNd χ T : ℕ) : ℝ) := by
      exact_mod_cast hcore T hT
    have hjs : (((j - 1 : ℕ)) : ℝ) = (j : ℝ) - 1 := by
      rw [Nat.cast_sub hj]
      norm_num
    push_cast at hcast
    rw [hjs] at hcast
    have key : 1 - (bigNd χ T : ℝ) / (bigN χ T : ℝ) ≤ 1 / (j : ℝ) := by
      rw [le_div_iff₀ hjpos]
      have expand : (1 - (bigNd χ T : ℝ) / (bigN χ T : ℝ)) * (j : ℝ)
          = ((j : ℝ) * ((bigN χ T : ℝ) - (bigNd χ T : ℝ))) / (bigN χ T : ℝ) := by
        field_simp
      rw [expand, div_le_one hNpos]
      nlinarith [hcast]
    calc err χ T = max (1 - (bigNd χ T : ℝ) / (bigN χ T : ℝ)) 0 := by
          simp only [err, hN, if_false]
      _ ≤ 1 / (j : ℝ) := max_le key (by positivity)

end DirichletCharacterDistinctR2H1

theorem OMA.solution : OMA.R_DirichletCharacter_distinct_prop_one_hundred_R2.H1 := by
  intro M _inst χ h
  refine ⟨DirichletCharacterDistinctR2H1.err χ, ?_, ?_⟩
  · rw [Asymptotics.isLittleO_iff]
    intro c hc
    obtain ⟨j, hj, hjc⟩ := DirichletCharacterDistinctR2H1.exists_one_div_lt hc
    obtain ⟨T₀, hT₀⟩ := h j hj
    filter_upwards [Filter.eventually_ge_atTop T₀] with T hT
    have hbound := DirichletCharacterDistinctR2H1.err_le χ hj hT hT₀
    have hnn := DirichletCharacterDistinctR2H1.err_nonneg χ T
    rw [Real.norm_of_nonneg hnn]
    have hfun : ‖(1 : ℝ → ℝ) T‖ = 1 := by simp
    rw [hfun, mul_one]
    linarith
  · intro T _
    exact DirichletCharacterDistinctR2H1.err_spec χ T
