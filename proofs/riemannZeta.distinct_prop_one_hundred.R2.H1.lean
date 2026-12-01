import OMAReductions.R_riemannZeta_distinct_prop_one_hundred_R2
import Mathlib

/-!
# Step `riemannZeta.distinct_prop_one_hundred.R2.H1`: an explicit `o(1)` error function

Let `N(T) = N(T, 2T)` be the zeros of `ζ` in `(T, 2T]` counted with multiplicity and `Nd(T)` the
number of distinct ones. The open statement asks for a real function `o` with `o = o(1)` and
`(1 - o(T)) N(T) ≤ Nd(T)` for every `T > 0`. The reduction's integer core (its `H2`) says that for
every integer `j ≥ 1` we have `(j - 1) N(T) ≤ j Nd(T)` for all large `T`.

`H1` is the explicit construction

  `o(T) = max (1 - Nd(T)/N(T)) 0`, and `o(T) = 0` where `N(T) = 0`.

* The inequality holds for every `T > 0` because `o(T) ≥ 1 - Nd/N` by the maximum, so
  `1 - o(T) ≤ Nd/N` and `N > 0` gives `(1 - o(T)) N ≤ Nd`; where `N = 0` both sides are `0`.
* `o ≥ 0` by construction. Given `δ > 0` choose `j ≥ 1` with `1/j < δ` (Archimedean). For large
  `T`, `(j-1) N ≤ j Nd` gives `Nd/N ≥ (j-1)/j = 1 - 1/j`, hence
  `o(T) ≤ 1/j < δ`. Thus `‖o(T)‖ ≤ δ ‖1‖` eventually, i.e. `o = o(1)`.

Nothing is assumed about the truth of the open estimate: the error function is built from the two
integer counts and its decay is read off the integer core.

Credit: the `max (1 - Nd/N) 0` construction and the decay strategy follow the merged reduction
`riemannZeta.distinct_prop_one_hundred.R2` by @dogaozden; the Lean implementation below is
independent of the unchecked diagonalisation PRs and no mathematics is taken from them.
-/

open ZetaZeros Filter Asymptotics

namespace RiemannZetaDistinctR2H1

/-- The zeros of `ζ` in `(T, 2T]` with multiplicity. -/
private noncomputable def bigN (T : ℝ) : ℕ := N riemannZeta T (2 * T)

/-- The distinct zeros of `ζ` in `(T, 2T]`. -/
private noncomputable def bigNd (T : ℝ) : ℕ := Nd riemannZeta T (2 * T)

/-- The explicit error function: `max (1 - Nd/N) 0`, and `0` where `N = 0`. -/
private noncomputable def err (T : ℝ) : ℝ := if bigN T = 0 then 0 else max (1 - (bigNd T : ℝ) / (bigN T : ℝ)) 0

private lemma err_nonneg (T : ℝ) : 0 ≤ err T := by
  simp only [err]
  split_ifs with h
  · exact le_refl 0
  · exact le_max_right _ _

private lemma err_ge (T : ℝ) (h : bigN T ≠ 0) : 1 - (bigNd T : ℝ) / (bigN T : ℝ) ≤ err T := by
  simp only [err, h, if_false]
  exact le_max_left _ _

/-- The pointwise inequality `(1 - o(T)) N(T) ≤ Nd(T)`, for every `T > 0`. -/
private lemma err_spec (T : ℝ) : (1 - err T) * (bigN T : ℝ) ≤ (bigNd T : ℝ) := by
  by_cases hN : bigN T = 0
  · simp only [err, hN, if_true, sub_zero, one_mul, Nat.cast_zero]
    exact Nat.cast_nonneg _
  · have hNpos : (0 : ℝ) < (bigN T : ℝ) := by exact_mod_cast Nat.pos_of_ne_zero hN
    have hle : 1 - (bigNd T : ℝ) / (bigN T : ℝ) ≤ err T := err_ge T hN
    have h1 : 1 - err T ≤ (bigNd T : ℝ) / (bigN T : ℝ) := by linarith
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
private lemma err_le {j : ℕ} (hj : 1 ≤ j) {T₀ T : ℝ} (hT : T₀ ≤ T)
    (hcore : ∀ T ≥ T₀, (j - 1) * bigN T ≤ j * bigNd T) :
    err T ≤ 1 / (j : ℝ) := by
  have hjpos : (0 : ℝ) < (j : ℝ) := by exact_mod_cast hj
  have h := hcore T hT
  by_cases hN : bigN T = 0
  · simp only [err, hN, if_true]
    positivity
  · have hNpos : (0 : ℝ) < (bigN T : ℝ) := by exact_mod_cast Nat.pos_of_ne_zero hN
    have hcast : (((j - 1) * bigN T : ℕ) : ℝ) ≤ ((j * bigNd T : ℕ) : ℝ) := by exact_mod_cast h
    have hjs : (((j - 1 : ℕ)) : ℝ) = (j : ℝ) - 1 := by
      rw [Nat.cast_sub hj]
      norm_num
    push_cast at hcast
    rw [hjs] at hcast
    have key : 1 - (bigNd T : ℝ) / (bigN T : ℝ) ≤ 1 / (j : ℝ) := by
      rw [le_div_iff₀ hjpos]
      have expand : (1 - (bigNd T : ℝ) / (bigN T : ℝ)) * (j : ℝ)
          = ((j : ℝ) * ((bigN T : ℝ) - (bigNd T : ℝ))) / (bigN T : ℝ) := by
        field_simp
      rw [expand, div_le_one hNpos]
      nlinarith [hcast]
    calc err T = max (1 - (bigNd T : ℝ) / (bigN T : ℝ)) 0 := by
          simp only [err, hN, if_false]
      _ ≤ 1 / (j : ℝ) := max_le key (by positivity)

end RiemannZetaDistinctR2H1

theorem OMA.solution : OMA.R_riemannZeta_distinct_prop_one_hundred_R2.H1 := by
  intro h
  refine ⟨RiemannZetaDistinctR2H1.err, ?_, ?_⟩
  · rw [Asymptotics.isLittleO_iff]
    intro c hc
    obtain ⟨j, hj, hjc⟩ := RiemannZetaDistinctR2H1.exists_one_div_lt hc
    obtain ⟨T₀, hT₀⟩ := h j hj
    filter_upwards [Filter.eventually_ge_atTop T₀] with T hT
    have hbound := RiemannZetaDistinctR2H1.err_le hj hT hT₀
    have hnn := RiemannZetaDistinctR2H1.err_nonneg T
    rw [Real.norm_of_nonneg hnn]
    have hfun : ‖(1 : ℝ → ℝ) T‖ = 1 := by simp
    rw [hfun, mul_one]
    linarith
  · intro T _
    exact RiemannZetaDistinctR2H1.err_spec T
