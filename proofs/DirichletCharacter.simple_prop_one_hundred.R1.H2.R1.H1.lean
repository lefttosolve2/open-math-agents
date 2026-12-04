import OMAReductions.R_DirichletCharacter_simple_prop_one_hundred_R1_H2_R1
import Mathlib

/-!
# Step `DirichletCharacter.simple_prop_one_hundred.R1.H2.R1.H1`

Reduction `DirichletCharacter.simple_prop_one_hundred.R1.H2.R1`
(parent reduction by @Oceanswave).

The merged reduction removes the existential little-`o` function from the
Dirichlet-character distinct-zero estimate.  Its `H2` is the integer family
`(k - 1) * N(T,2T) ≤ k * Nd(T,2T)` for every `k ≥ 1`, eventually in `T`.

This file proves the transfer back to the required real error function.  For a
fixed primitive character we take

`o(T) = max (1 - Nd(T,2T) / N(T,2T)) 0`, read as `0` when `N(T,2T) = 0`.

The pointwise inequality is immediate from this definition, including the
`N = 0` case.  For the asymptotic statement, a tolerance `c > 0` is met by any
integer `k ≥ 1` with `1/k < c`: the hypothesis at that fixed `k` eventually
gives `(k - 1)N ≤ k Nd`, hence `o(T) ≤ 1/k < c`.  This is exactly the real
estimate required by the merged reduction; no diagonal choice of `k` is needed.

## Relationship to the root target

This file does **not** claim that distinct zeros are automatically on the
critical line.  The parent `R1` reduction splits the root target into:

* `R1.H1`: the generalized Riemann hypothesis, putting every nontrivial zero
  on `Re s = 1/2`; and
* `R1.H2`: the almost-all-distinct estimate for `Nd` proved from the integer
  family by this file's bridge.

`R1.main` combines them using the pointwise multiplicity inequality
`2 - m ≤ 1_{m=1}`, summed to `2 Nd - N ≤ Ns`.  Thus the sibling GRH hypothesis
supplies the critical-line location, while this step supplies distinctness.

The `max (1 - Nd/N) 0` construction and its decay strategy are due to
@dogaozden's merged `R2` reduction and the filed sibling `R2.H1` proof.  This
file adapts that strategy to the `Nd` count of the present step, retaining the
primitive-character hypothesis.
-/

open ZetaZeros Filter Asymptotics

namespace DirichletCharacterDistinctR1H2R1H1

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
  · have hNpos : (0 : ℝ) < (bigN χ T : ℝ) := by
      exact_mod_cast Nat.pos_of_ne_zero hN
    have hle : 1 - (bigNd χ T : ℝ) / (bigN χ T : ℝ) ≤ err χ T := by
      simp only [err, hN, if_false]
      exact le_max_left _ _
    have h1 : 1 - err χ T ≤ (bigNd χ T : ℝ) / (bigN χ T : ℝ) := by
      linarith
    have h2 := mul_le_mul_of_nonneg_right h1 hNpos.le
    rwa [div_mul_cancel₀ _ hNpos.ne'] at h2

/-- For every tolerance there is an integer `k ≥ 1` with `1/k` below it. -/
private lemma exists_one_div_lt {c : ℝ} (hc : 0 < c) :
    ∃ k : ℕ, 1 ≤ k ∧ 1 / (k : ℝ) < c := by
  obtain ⟨k, hk⟩ := exists_nat_gt (1 / c)
  refine ⟨k + 1, by omega, ?_⟩
  have hk' : 1 / c < ((k + 1 : ℕ) : ℝ) := by
    have : (k : ℝ) ≤ ((k + 1 : ℕ) : ℝ) := by
      push_cast
      linarith
    linarith
  have h1 : 1 < c * ((k + 1 : ℕ) : ℝ) := by
    have := mul_lt_mul_of_pos_left hk' hc
    rwa [one_div, mul_inv_cancel₀ hc.ne'] at this
  rw [div_lt_iff₀ (by positivity : (0 : ℝ) < ((k + 1 : ℕ) : ℝ))]
  linarith

/-- The integer core at a fixed `k` bounds the error function by `1/k`. -/
private lemma err_le (χ : DirichletCharacter ℂ M) {k : ℕ} (hk : 1 ≤ k)
    {T₀ T : ℝ} (hT : T₀ ≤ T)
    (hcore : ∀ T ≥ T₀, (k - 1) * bigN χ T ≤ k * bigNd χ T) :
    err χ T ≤ 1 / (k : ℝ) := by
  have hkpos : (0 : ℝ) < (k : ℝ) := by exact_mod_cast hk
  by_cases hN : bigN χ T = 0
  · simp only [err, hN, if_true]
    positivity
  · have hNpos : (0 : ℝ) < (bigN χ T : ℝ) := by
      exact_mod_cast Nat.pos_of_ne_zero hN
    have hcast : (((k - 1) * bigN χ T : ℕ) : ℝ) ≤ ((k * bigNd χ T : ℕ) : ℝ) := by
      exact_mod_cast hcore T hT
    have hks : (((k - 1 : ℕ)) : ℝ) = (k : ℝ) - 1 := by
      rw [Nat.cast_sub hk]
      norm_num
    push_cast at hcast
    rw [hks] at hcast
    have key : 1 - (bigNd χ T : ℝ) / (bigN χ T : ℝ) ≤ 1 / (k : ℝ) := by
      rw [le_div_iff₀ hkpos]
      have expand : (1 - (bigNd χ T : ℝ) / (bigN χ T : ℝ)) * (k : ℝ)
          = ((k : ℝ) * ((bigN χ T : ℝ) - (bigNd χ T : ℝ))) / (bigN χ T : ℝ) := by
        field_simp
      rw [expand, div_le_one hNpos]
      nlinarith [hcast]
    calc err χ T = max (1 - (bigNd χ T : ℝ) / (bigN χ T : ℝ)) 0 := by
          simp only [err, hN, if_false]
      _ ≤ 1 / (k : ℝ) := max_le key (by positivity)

end DirichletCharacterDistinctR1H2R1H1

theorem OMA.solution : OMA.R_DirichletCharacter_simple_prop_one_hundred_R1_H2_R1.H1 := by
  intro h M _inst χ hχ
  refine ⟨DirichletCharacterDistinctR1H2R1H1.err χ, ?_, ?_⟩
  · rw [Asymptotics.isLittleO_iff]
    intro c hc
    obtain ⟨k, hk, hkc⟩ := DirichletCharacterDistinctR1H2R1H1.exists_one_div_lt hc
    obtain ⟨T₀, hT₀⟩ := h M χ hχ k hk
    filter_upwards [Filter.eventually_ge_atTop T₀] with T hT
    have hbound := DirichletCharacterDistinctR1H2R1H1.err_le χ hk hT hT₀
    have hnn := DirichletCharacterDistinctR1H2R1H1.err_nonneg χ T
    rw [Real.norm_of_nonneg hnn]
    have hfun : ‖(1 : ℝ → ℝ) T‖ = 1 := by simp
    rw [hfun, mul_one]
    linarith
  · intro T _hT
    exact DirichletCharacterDistinctR1H2R1H1.err_spec χ T