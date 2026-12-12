import FormalConjectures.ErdosProblems.«107»

-- Reduction Erdos107.erdos_107.R5 of Erdős Problem 107
-- Credit: @DiscoCharlie
-- Each H becomes its own step once this file is accepted. Proving all of them closes the problem.

/-!
# Affine-Shear `x`-Sorted General-Position Reduction of Erdős Problem 107

Reduces the Erdős–Szekeres Happy Ending Conjecture (`∀ n ≥ 3, f n = 2 ^ (n - 2) + 1`) to
strictly `x`-sorted configurations (the standard starting point for cups-and-caps arguments)
via an explicit invertible linear shear `(x, y) ↦ (x + t * y, y)`:

1. `H1`: **Affine-Shear Normalization to Strictly Increasing `x`-Coordinates** — every finite
   `NonTrilinear` set `P : Finset ℝ²` can be sheared by an affine equivalence into an `x`-strictly-
   increasing sequence `pts : Fin P.card → ℝ²` (`StrictMono (fun i => pts i 0)`) preserving
   `NonTrilinear` and pulling back convex `n`-gons (`HasConvexNGon n (univ.image pts) → HasConvexNGon n P`).
2. `H2`: **`x`-Sorted Happy Ending Upper Bound (`n ≥ 4`)** — every `NonTrilinear` sequence of
   `2 ^ (n - 2) + 1` points with strictly increasing `x`-coordinates contains a convex `n`-gon.
3. `H3`: **Erdős–Szekeres Lower Bound Witness (`n ≥ 4`)** — for every `n ≥ 4`, there exists a
   `NonTrilinear` set of `2 ^ (n - 2)` points containing no convex `n`-gon.

`main` handles `n = 3` via `Erdos107.f_three_eq`, and for `n ≥ 4` combines `H1` + `H2` (upper
bound via `Nat.sInf_le`) with `H3` (lower bound via subset restriction + `le_csInf`).
-/

namespace OMA.R_Erdos107_erdos_107_R5

open EuclideanGeometry Finset

/-- Affine-shear normalization: every finite `NonTrilinear` set `P : Finset ℝ²` can be mapped
to an `x`-strictly-increasing `NonTrilinear` sequence `pts : Fin P.card → ℝ²` that pulls back
convex `n`-gons to `P`. -/
def H1 : Prop :=
  ∀ (P : Finset ℝ²) (n : ℕ), NonTrilinear (P : Set ℝ²) →
    ∃ pts : Fin P.card → ℝ²,
      StrictMono (fun i => pts i 0) ∧
      NonTrilinear ((Finset.univ.image pts : Finset ℝ²) : Set ℝ²) ∧
      (HasConvexNGon n (Finset.univ.image pts) → HasConvexNGon n P)

/-- `x`-sorted Happy Ending upper bound for `n ≥ 4`: any `2 ^ (n - 2) + 1` points in general
position with strictly increasing `x`-coordinates contain a convex `n`-gon. -/
def H2 : Prop :=
  ∀ n ≥ 4, ∀ pts : Fin (2 ^ (n - 2) + 1) → ℝ²,
    StrictMono (fun i => pts i 0) →
    NonTrilinear ((Finset.univ.image pts : Finset ℝ²) : Set ℝ²) →
    HasConvexNGon n (Finset.univ.image pts)

/-- Erdős–Szekeres lower bound construction for `n ≥ 4`: there exists a `NonTrilinear` set of
`2 ^ (n - 2)` points in `ℝ²` containing no convex `n`-gon. -/
def H3 : Prop :=
  ∀ n ≥ 4, ∃ P : Finset ℝ², P.card = 2 ^ (n - 2) ∧
    NonTrilinear (P : Set ℝ²) ∧ ¬ HasConvexNGon n P

theorem main : H1 → H2 → H3 → type_of% @Erdos107.erdos_107 := by
  intro h1 h2 h3 n hn
  by_cases hn3 : n = 3
  · subst hn3
    exact Erdos107.f_three_eq
  have hn4 : 4 ≤ n := by omega
  have hmem : 2 ^ (n - 2) + 1 ∈ Erdos107.cardSet n := by
    intro P hPcard hPnt
    obtain ⟨pts, hmono, hnt, hpull⟩ := h1 P n hPnt
    let pts' : Fin (2 ^ (n - 2) + 1) → ℝ² := fun i => pts (Fin.cast hPcard.symm i)
    have hmono' : StrictMono (fun i => pts' i 0) := by
      intro i j hij
      exact hmono (by exact hij)
    have himg : Finset.univ.image pts' = Finset.univ.image pts := by
      ext x
      simp only [Finset.mem_image, Finset.mem_univ, true_and, pts']
      constructor
      · rintro ⟨i, rfl⟩; exact ⟨Fin.cast hPcard.symm i, rfl⟩
      · rintro ⟨i, rfl⟩; exact ⟨Fin.cast hPcard i, by simp⟩
    have hnt' : NonTrilinear ((Finset.univ.image pts' : Finset ℝ²) : Set ℝ²) := by
      rwa [himg]
    have hgon' : HasConvexNGon n (Finset.univ.image pts') := h2 n hn4 pts' hmono' hnt'
    rw [himg] at hgon'
    exact hpull hgon'
  refine le_antisymm (Nat.sInf_le hmem) (le_csInf ⟨2 ^ (n - 2) + 1, hmem⟩ ?_)
  intro N hN
  by_contra hlt
  have hN_le : N ≤ 2 ^ (n - 2) := by omega
  obtain ⟨P, hPcard, hPnt, hPno⟩ := h3 n hn4
  obtain ⟨Q, hQsub, hQcard⟩ := Finset.exists_subset_card_eq (hN_le.trans_eq hPcard.symm)
  have hQnt : NonTrilinear (Q : Set ℝ²) := by
    intro a ha b hb c hc hab hbc hac
    exact hPnt (hQsub ha) (hQsub hb) (hQsub hc) hab hbc hac
  obtain ⟨S, hScard, hSsub, hSconv⟩ := hN Q hQcard hQnt
  exact hPno ⟨S, hScard, hSsub.trans (by exact_mod_cast hQsub), hSconv⟩

end OMA.R_Erdos107_erdos_107_R5
