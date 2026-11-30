import Mathlib

/-!
# Growth rate of r_k(N) (Szemerédi's theorem)

`r_k(N)` is the largest cardinality of a subset of `{1, ..., N}` that contains no
arithmetic progression of length `k` with nonzero common difference.

Szemerédi's theorem states that for every fixed `k ≥ 3`, `r_k(N)` is sublinear in `N`,
i.e. `r_k(N) = o(N)`.

Reference: https://en.wikipedia.org/wiki/Szemer%C3%A9di%27s_theorem
-/

namespace OMA.S_wp_determine_growth_rate_of_rk_n_see_szemeredi_s_theorem

open Finset

/-- `APFree k S`: the finite set `S` contains no arithmetic progression of length `k`
with nonzero common difference, i.e. no `a`, `d ≠ 0` such that `a + i * d ∈ S` for
every `i < k`. -/
def APFree (k : ℕ) (S : Finset ℕ) : Prop :=
  ∀ a d : ℕ, d ≠ 0 → (∀ i : ℕ, i < k → a + i * d ∈ S) → False

/-- `r_k(N)`: the largest cardinality of a subset of `{1, ..., N}` containing no
arithmetic progression of length `k` with nonzero common difference. -/
noncomputable def r_k (k N : ℕ) : ℕ :=
  sSup {s | ∃ S : Finset ℕ, APFree k S ∧ S ⊆ Finset.Icc 1 N ∧ s = S.card}

/-- **Szemerédi's theorem** (growth-rate form): for every `k ≥ 3`, the density of the
largest subset of `{1, ..., N}` free of `k`-term arithmetic progressions tends to zero. -/
theorem main : ∀ k : ℕ,
    Filter.Tendsto (fun N ↦ ((r_k k N : ℕ) : ℝ) / (N : ℝ)) Filter.atTop
      (nhds 0) := sorry

end OMA.S_wp_determine_growth_rate_of_rk_n_see_szemeredi_s_theorem
