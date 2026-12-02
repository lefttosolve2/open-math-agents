import OMAReductions.R_Green40_green_40_variants_all_n_R1
import Mathlib

/-!
# Green's Problem 40 for all `n`: the integer covering core drives `f_all` to infinity

`f_all r` is the `limsup`, over the dimension `n`, of the minimal covering density
`|V| * |H(r)| / 2^n` taken over the covering subspaces `V <= F_2^n`.  The integer core says that
for every target `M` there is a radius `R` such that for every `r >= R` and every bound `N`
some dimension `n >= N` admits no covering subspace with `|V| * |H(r)| < M * 2^n`.

The argument has three steps.

* Pointwise bound.  Fix `M`, `r` and `n`, and suppose every covering subspace of `F_2^n`
  satisfies `M * 2^n <= |V| * |H(r)|`.  Dividing by the nonzero, finite factor `2^n` in `R>=0∞`
  turns this into `M <= |V| * |H(r)| / 2^n` for every covering subspace, and taking the infimum
  over all of them gives `M <= minDensity n r`.

* Frequency.  The core supplies, for every `N`, such a dimension `n >= N` once `r >= R(M)`.
  Hence the set of `n` with `minDensity n r >= M` is cofinal in `N`, that is, it holds
  frequently at `atTop`.

* Limsup and divergence.  A `limsup` dominates any bound that is attained frequently, so
  `M <= f_all r` for every `r >= R(M)`: the inequality `M < f_all r` holds eventually in `r`.
  That is precisely the criterion for convergence to the top element in `R>=0∞`.
-/

open Filter
open scoped ENNReal

namespace Green40AllNBridge

/-- A uniform integer lower bound on the density of every covering subspace gives the same lower
bound on the minimal covering density. -/
lemma le_minDensity {n r M : ℕ}
    (h : ∀ V : Submodule (ZMod 2) (Fin n → ZMod 2),
      Green40.IsCoveringSubspace n r V →
        M * 2 ^ n ≤ Nat.card V * Nat.card (Green40.hammingBall n r)) :
    (M : ℝ≥0∞) ≤ Green40.minDensity n r := by
  unfold Green40.minDensity
  refine le_iInf₂ fun V hV => ?_
  have hcast : ((M * 2 ^ n : ℕ) : ℝ≥0∞) ≤
      ((Nat.card V * Nat.card (Green40.hammingBall n r) : ℕ) : ℝ≥0∞) := by
    exact_mod_cast h V hV
  rw [Nat.cast_mul, Nat.cast_mul, Nat.cast_pow] at hcast
  rw [ENNReal.le_div_iff_mul_le (Or.inl (by positivity))
    (Or.inl (ENNReal.pow_ne_top (by simp)))]
  simpa using hcast

/-- The integer core, read pointwise: above `R(M)` the density bound is met frequently in `n`. -/
lemma frequently_le_minDensity {M r : ℕ}
    (h : ∀ N : ℕ, ∃ n ≥ N, ∀ V : Submodule (ZMod 2) (Fin n → ZMod 2),
      Green40.IsCoveringSubspace n r V →
        M * 2 ^ n ≤ Nat.card V * Nat.card (Green40.hammingBall n r)) :
    ∃ᶠ n in atTop, (M : ℝ≥0∞) ≤ Green40.minDensity n r := by
  rw [Filter.frequently_atTop]
  intro N
  obtain ⟨n, hnN, hb⟩ := h N
  exact ⟨n, hnN, le_minDensity hb⟩

/-- `f_all` dominates every bound that the minimal covering density meets frequently. -/
lemma le_f_all_of_frequently {r : ℕ} {x : ℝ≥0∞}
    (h : ∃ᶠ n in atTop, x ≤ Green40.minDensity n r) : x ≤ Green40.f_all r := by
  unfold Green40.f_all
  exact le_limsup_of_frequently_le' h

end Green40AllNBridge

theorem OMA.solution : OMA.R_Green40_green_40_variants_all_n_R1.H1 := by
  intro hcore
  refine ENNReal.tendsto_nhds_top fun M => ?_
  obtain ⟨R, hR⟩ := hcore (M + 1)
  filter_upwards [Filter.eventually_ge_atTop R] with r hr
  have hfreq := Green40AllNBridge.frequently_le_minDensity (M := M + 1) (hR r hr)
  have hM : ((M + 1 : ℕ) : ℝ≥0∞) ≤ Green40.f_all r :=
    Green40AllNBridge.le_f_all_of_frequently hfreq
  exact lt_of_lt_of_le (by exact_mod_cast Nat.lt_succ_self M) hM
