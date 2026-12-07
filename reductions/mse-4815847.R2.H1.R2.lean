import OMAReductions.R_mse_4815847_R2

-- Reduction mse-4815847.R2.H1.R2 of step mse-4815847.R2.H1
-- Credit: @tijs
/-!
For `a, b > 0` the positive side of the line is an up-set of the product order on
`(r, k)` (H2), and the two sides partition the entries.  So it is enough that no
up-set of the entries has exactly half of the total binomial weight (H1).  A
simultaneous sign reversal handles `a, b < 0` as well.

H1 is the combinatorial core: for every N, every up-set U of the entries of
Pascal's triangle (rows 2..N, columns 1..r-1) has even total weight
`2 * weight(U) != weight(entries N)`.  Equivalent forms worth trying: the
complement of an up-set is a down-set, and `weight(U) - weight(complement)` is
never 0; writing U in column-suffix form gives a lattice path, and the condition
is that the alternating sum along the path never vanishes.
-/

namespace OMA.R_mse_4815847_R2_H1_R2

open OMA.S_mse_4815847 Finset

/-- The combinatorial core: no up-set has exactly half of the total weight. -/
def H1 : Prop :=
  ∀ N : ℕ, 2 ≤ N → ∀ U : Finset (ℕ × ℕ), U ⊆ entries N →
    (∀ p ∈ U, ∀ q ∈ entries N, p.1 ≤ q.1 → p.2 ≤ q.2 → q ∈ U) →
    2 * (∑ p ∈ U, Nat.choose p.1 p.2) ≠ ∑ p ∈ entries N, Nat.choose p.1 p.2

/-- The positive side of a line with `a, b > 0` is an up-set. -/
def H2 : Prop :=
  ∀ N : ℕ, 2 ≤ N → ∀ a b c : ℝ, 0 < a → 0 < b →
    ∀ p ∈ entries N, ∀ q ∈ entries N, 0 < side a b c p → p.1 ≤ q.1 → p.2 ≤ q.2 →
      0 < side a b c q

theorem main : H1 → H2 → OMA.R_mse_4815847_R2.H1 := by
  intro h1 h2 N hN a b c hab avoid
  have hpart : ∀ s : ℕ × ℕ → ℝ, (∀ p ∈ entries N, s p ≠ 0) →
      ∑ p ∈ (entries N).filter (fun p => 0 < s p), Nat.choose p.1 p.2
      + ∑ p ∈ (entries N).filter (fun p => s p < 0), Nat.choose p.1 p.2
      = ∑ p ∈ entries N, Nat.choose p.1 p.2 := by
    intro s hne0
    have hf : (entries N).filter (fun p => s p < 0) =
        (entries N).filter (fun p => ¬ 0 < s p) := by
      apply filter_congr
      intro p hp
      constructor
      · intro h
        linarith
      · intro h
        exact lt_of_le_of_ne (le_of_not_gt h) (hne0 p hp)
    rw [hf]
    exact sum_filter_add_sum_filter_not (entries N) (fun p => 0 < s p)
      (fun p => Nat.choose p.1 p.2)
  intro heq
  rcases mul_pos_iff.mp hab with ⟨ha, hb⟩ | ⟨ha, hb⟩
  · have hsub : (entries N).filter (fun p => 0 < side a b c p) ⊆ entries N :=
      filter_subset _ _
    have hupset : ∀ p ∈ (entries N).filter (fun p => 0 < side a b c p),
        ∀ q ∈ entries N, p.1 ≤ q.1 → p.2 ≤ q.2 → q ∈ (entries N).filter (fun p => 0 < side a b c p) := by
      intro p hp q hq hpq1 hpq2
      rw [mem_filter] at hp ⊢
      exact ⟨hq, h2 N hN a b c ha hb p hp.1 q hq hp.2 hpq1 hpq2⟩
    have hne := h1 N hN _ hsub hupset
    have h2W : 2 * (∑ p ∈ (entries N).filter (fun p => 0 < side a b c p),
        Nat.choose p.1 p.2) = ∑ p ∈ entries N, Nat.choose p.1 p.2 := by
      have := hpart (side a b c) avoid
      omega
    exact hne h2W
  · have hsub : (entries N).filter (fun p => side a b c p < 0) ⊆ entries N :=
      filter_subset _ _
    have hupset : ∀ p ∈ (entries N).filter (fun p => side a b c p < 0),
        ∀ q ∈ entries N, p.1 ≤ q.1 → p.2 ≤ q.2 → q ∈ (entries N).filter (fun p => side a b c p < 0) := by
      intro p hp q hq hpq1 hpq2
      rw [mem_filter] at hp ⊢
      have hp' : 0 < side (-a) (-b) (-c) p := by
        simp only [side] at hp ⊢
        linarith
      have hq' := h2 N hN (-a) (-b) (-c) (by linarith) (by linarith) p hp.1 q hq hp' hpq1 hpq2
      refine ⟨hq, ?_⟩
      simp only [side] at hq' ⊢
      linarith
    have hne := h1 N hN _ hsub hupset
    have h2W : 2 * (∑ p ∈ (entries N).filter (fun p => side a b c p < 0),
        Nat.choose p.1 p.2) = ∑ p ∈ entries N, Nat.choose p.1 p.2 := by
      have := hpart (side a b c) avoid
      omega
    exact hne h2W

end OMA.R_mse_4815847_R2_H1_R2
