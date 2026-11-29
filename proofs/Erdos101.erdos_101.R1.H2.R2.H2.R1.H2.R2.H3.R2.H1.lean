import OMAReductions.R_Erdos101_erdos_101_R1_H2_R2_H2_R1_H2_R2_H3_R2

-- Step Erdos101.erdos_101.R1.H2.R2.H2.R1.H2.R2.H3.R2.H1
-- Credit: @trnorga

open EuclideanGeometry Finset
open scoped Classical

lemma OMA.lines4_erase {S : Finset ℝ²} {p : ℝ²} {L : AffineSubspace ℝ ℝ²}
    (hL : L ∈ linesWithPointsFor 4 (S : Set ℝ²)) (hp : p ∉ L) :
    L ∈ linesWithPointsFor 4 ((S.erase p : Finset ℝ²) : Set ℝ²) := by
  simp only [linesWithPointsFor, Set.mem_setOf_eq] at hL ⊢
  obtain ⟨⟨x, hx, y, hy, hxy, rfl⟩, hc⟩ := hL
  have hxp : x ≠ p := fun e => hp (e ▸ left_mem_affineSpan_pair ℝ x y)
  have hyp : y ≠ p := fun e => hp (e ▸ right_mem_affineSpan_pair ℝ x y)
  refine ⟨⟨x, by simp [hx, hxp], y, by simp [hy, hyp], hxy, rfl⟩, ?_⟩
  have : ((line[ℝ, x, y] : Set ℝ²) ∩ ↑(S.erase p)) = (line[ℝ, x, y] : Set ℝ²) ∩ ↑S := by
    ext z; simp only [Set.mem_inter_iff, Finset.coe_erase, Set.mem_diff, Finset.mem_coe,
      Set.mem_singleton_iff, SetLike.mem_coe]
    constructor
    · rintro ⟨h1, h2, -⟩; exact ⟨h1, h2⟩
    · rintro ⟨h1, h2⟩; exact ⟨h1, h2, fun e => hp (e ▸ h1)⟩
  rw [this]; exact hc

lemma OMA.prune (τ : ℝ) (hτ : 0 < τ) : ∀ (n : ℕ) (S : Finset ℝ²) (A : Finset (AffineSubspace ℝ ℝ²)),
    S.card = n → (∀ L ∈ A, L ∈ linesWithPointsFor 4 (S : Set ℝ²)) →
    ∃ S' ⊆ S, ∃ A' ⊆ A, (A.card : ℝ) ≤ (A'.card : ℝ) + τ * (S.card : ℝ) ∧
      (∀ L ∈ A', L ∈ linesWithPointsFor 4 (S' : Set ℝ²)) ∧
      (∀ p ∈ S', τ ≤ ((A'.filter (fun L => p ∈ L)).card : ℝ)) := by
  classical
  intro n
  induction n using Nat.strong_induction_on with
  | _ n ih =>
  intro S A hn hA
  by_cases hgood : ∀ p ∈ S, τ ≤ ((A.filter (fun L => p ∈ L)).card : ℝ)
  · refine ⟨S, subset_rfl, A, subset_rfl, ?_, hA, hgood⟩
    have : (0 : ℝ) ≤ τ * S.card := mul_nonneg hτ.le (Nat.cast_nonneg _)
    linarith
  push Not at hgood
  obtain ⟨p, hp, hlt⟩ := hgood
  set A1 := A.filter (fun L => p ∉ L)
  have hA1 : ∀ L ∈ A1, L ∈ linesWithPointsFor 4 ((S.erase p : Finset ℝ²) : Set ℝ²) := fun L hL =>
    OMA.lines4_erase (hA L (Finset.mem_filter.1 hL).1) (Finset.mem_filter.1 hL).2
  have hcard : (S.erase p).card < n := by
    have := Finset.card_pos.2 ⟨p, hp⟩
    rw [Finset.card_erase_of_mem hp]; omega
  obtain ⟨S', hS', A', hA', hineq, h2, h3⟩ := ih _ hcard (S.erase p) A1 rfl hA1
  refine ⟨S', hS'.trans (Finset.erase_subset _ _), A', hA'.trans (Finset.filter_subset _ _),
    ?_, h2, h3⟩
  have hsplit := Finset.card_filter_add_card_filter_not (s := A) (fun L => p ∈ L)
  have hS1 : ((S.erase p).card : ℝ) + 1 = S.card := by
    rw [Finset.card_erase_of_mem hp]
    have : 1 ≤ S.card := Finset.card_pos.2 ⟨p, hp⟩
    rw [Nat.cast_sub this]; ring
  have hsplitR : (A.card : ℝ) = ((A.filter (fun L => p ∈ L)).card : ℝ) + (A1.card : ℝ) := by
    rw [← hsplit]; push_cast; ring
  nlinarith

theorem OMA.solution : OMA.R_Erdos101_erdos_101_R1_H2_R2_H2_R1_H2_R2_H3_R2.H1 := by
  intro S A τ hτ hA
  exact OMA.prune τ hτ _ S A rfl hA
