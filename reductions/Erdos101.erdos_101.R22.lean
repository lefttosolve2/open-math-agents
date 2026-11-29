import FormalConjectures.ErdosProblems.«101»

/-!
# Erdős Problem 101: minimum-degree reduction

Many four-point lines can be concentrated on a linear-size subset where every point is rich:

- `H1` (extraction): if a no-five-collinear set `S` spans at least `δ |S|^2` four-point lines, then
  some `S' ⊆ S` with `|S'| ≥ η |S|` has every point on at least `η |S'|` four-point lines of `S'`.
  (A minimum-cardinality argument on the four-point lines, plus the pair bound `12 t₄ ≤ |S'|^2`.)
- `H2` (minimum-degree core): every large no-five-collinear set has a point lying on fewer than
  `η |S|` of its own four-point lines.

`main` combines them: a set of size `n` with more than `ε n^2` four-point lines yields `S'`, which is
large and has no poor point, contradicting `H2`. Since `numLinesWithFourPointMax` is a supremum of
naturals bounded pointwise by `ε n^2`, the bound passes to it.
-/

-- Credit: @dogaozden

namespace OMA.R_Erdos101_erdos_101_R22

open EuclideanGeometry Filter Asymptotics
open scoped Classical

/-- Extraction of a rich linear-size subset from a quadratic family of four-point lines. -/
def H1 : Prop :=
  ∀ δ : ℝ, 0 < δ → ∃ η : ℝ, 0 < η ∧
    ∀ S : Finset ℝ², NonCollinearFor 5 (S : Set ℝ²) →
      δ * (S.card : ℝ) ^ 2 ≤ ((linesWithPointsFor 4 (S : Set ℝ²)).ncard : ℝ) →
      ∃ S' ⊆ S, η * (S.card : ℝ) ≤ (S'.card : ℝ) ∧
        ∀ p ∈ S', η * (S'.card : ℝ) ≤
          (({L | L ∈ linesWithPointsFor 4 (S' : Set ℝ²) ∧ p ∈ L} :
            Set (AffineSubspace ℝ ℝ²)).ncard : ℝ)

/-- Minimum-degree form of Erdős 101: a large no-five-collinear set has a point on few of its
four-point lines. -/
def H2 : Prop :=
  ∀ η : ℝ, 0 < η → ∃ N : ℕ, ∀ S : Finset ℝ², N ≤ S.card → NonCollinearFor 5 (S : Set ℝ²) →
    ∃ p ∈ S, (({L | L ∈ linesWithPointsFor 4 (S : Set ℝ²) ∧ p ∈ L} :
      Set (AffineSubspace ℝ ℝ²)).ncard : ℝ) < η * (S.card : ℝ)

theorem main : H1 → H2 → type_of% @Erdos101.erdos_101 := by
  intro h1 h2
  show (fun n => (Erdos101.numLinesWithFourPointMax n : ℝ)) =o[atTop] (fun n => (n : ℝ) ^ 2)
  rw [Asymptotics.isLittleO_iff]
  intro ε hε
  obtain ⟨η, hη, hH1⟩ := h1 ε hε
  obtain ⟨N, hN⟩ := h2 η hη
  rw [Filter.eventually_atTop]
  refine ⟨⌈(N : ℝ) / η⌉₊ + 1, fun n hn => ?_⟩
  have hnN : (N : ℝ) < η * n := by
    have h1' : (N : ℝ) / η ≤ ⌈(N : ℝ) / η⌉₊ := Nat.le_ceil _
    have h2' : ((⌈(N : ℝ) / η⌉₊ + 1 : ℕ) : ℝ) ≤ n := by exact_mod_cast hn
    push_cast at h2'
    have h3 : (N : ℝ) / η < n := by linarith
    rw [div_lt_iff₀ hη] at h3
    linarith
  have key : Erdos101.numLinesWithFourPointMax n ≤ ⌊ε * (n : ℝ) ^ 2⌋₊ := by
    unfold Erdos101.numLinesWithFourPointMax
    apply csSup_le'
    rintro m ⟨S, hSn, hSf, hNC, rfl⟩
    apply Nat.le_floor
    by_contra hlt
    push_neg at hlt
    have hTS : ((hSf.toFinset : Finset ℝ²) : Set ℝ²) = S := hSf.coe_toFinset
    have hTc : hSf.toFinset.card = n := by
      rw [← Set.ncard_eq_toFinset_card S hSf]; exact hSn
    have hNCT : NonCollinearFor 5 ((hSf.toFinset : Finset ℝ²) : Set ℝ²) := by
      rw [hTS]; exact hNC
    obtain ⟨S', hS'T, hS'size, hdeg⟩ := hH1 hSf.toFinset hNCT (by rw [hTS, hTc]; exact hlt.le)
    have hNS' : N ≤ S'.card := by
      have h4 : (N : ℝ) ≤ S'.card := by rw [hTc] at hS'size; linarith
      exact_mod_cast h4
    obtain ⟨p, hp, hlow⟩ :=
      hN S' hNS' (NonCollinearFor.subset (Finset.coe_subset.mpr hS'T) hNCT)
    have h5 := hdeg p hp
    linarith
  have hk : (Erdos101.numLinesWithFourPointMax n : ℝ) ≤ ε * (n : ℝ) ^ 2 :=
    (Nat.cast_le.mpr key).trans (Nat.floor_le (by positivity))
  simp only [norm_pow, Real.norm_eq_abs, Nat.abs_cast]
  exact hk

end OMA.R_Erdos101_erdos_101_R22
