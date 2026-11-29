import OMAReductions.R_Erdos101_erdos_101_R1_H2_R2_H2_R3_H2_R4

-- Step Erdos101.erdos_101.R1.H2.R2.H2.R3.H2.R4.H1
-- Credit: @trnorga

open EuclideanGeometry Finset
open scoped Classical

lemma OMA.prune2 (c : ℝ) (hc : 0 ≤ c) (S : Finset ℝ²) : ∀ (m : ℕ) (A : Finset (AffineSubspace ℝ ℝ²)),
    (S.filter (fun p => ∃ L ∈ A, p ∈ L)).card = m →
    ∃ A' ⊆ A, (A.card : ℝ) ≤ (A'.card : ℝ) + c * (m : ℝ) ∧
      ∀ p ∈ S, (∃ L ∈ A', p ∈ L) → c ≤ ((A'.filter (fun L => p ∈ L)).card : ℝ) := by
  intro m
  induction m using Nat.strong_induction_on with
  | _ m ih =>
  intro A hm
  by_cases hgood : ∀ p ∈ S, (∃ L ∈ A, p ∈ L) → c ≤ ((A.filter (fun L => p ∈ L)).card : ℝ)
  · exact ⟨A, subset_rfl, by have : (0 : ℝ) ≤ c * m := mul_nonneg hc (Nat.cast_nonneg _); linarith, hgood⟩
  push Not at hgood
  obtain ⟨p, hp, hact, hlt⟩ := hgood
  set A1 := A.filter (fun L => p ∉ L)
  have hsub : S.filter (fun q => ∃ L ∈ A1, q ∈ L) ⊆ (S.filter (fun q => ∃ L ∈ A, q ∈ L)).erase p := by
    intro q hq
    obtain ⟨hqS, L, hL, hqL⟩ := mem_filter.1 hq
    obtain ⟨hLA, hpL⟩ := mem_filter.1 hL
    refine mem_erase.2 ⟨fun e => hpL (e ▸ hqL), mem_filter.2 ⟨hqS, L, hLA, hqL⟩⟩
  have hpm : p ∈ S.filter (fun q => ∃ L ∈ A, q ∈ L) := mem_filter.2 ⟨hp, hact⟩
  have hlt' : (S.filter (fun q => ∃ L ∈ A1, q ∈ L)).card < m := by
    have := card_le_card hsub
    rw [card_erase_of_mem hpm, hm] at this
    have : 0 < m := hm ▸ card_pos.2 ⟨p, hpm⟩
    omega
  obtain ⟨A', hA', hineq, hgood'⟩ := ih _ hlt' A1 rfl
  refine ⟨A', hA'.trans (filter_subset _ _), ?_, hgood'⟩
  have hsplit := card_filter_add_card_filter_not (s := A) (fun L => p ∈ L)
  have hsplitR : (A.card : ℝ) = ((A.filter (fun L => p ∈ L)).card : ℝ) + (A1.card : ℝ) := by
    rw [← hsplit]; push_cast; ring
  have hmR : ((S.filter (fun q => ∃ L ∈ A1, q ∈ L)).card : ℝ) + 1 ≤ m := by exact_mod_cast hlt'
  nlinarith

theorem OMA.solution : OMA.R_Erdos101_erdos_101_R1_H2_R2_H2_R3_H2_R4.H1 := by
  intro δ hδ n S A
  have hc : (0 : ℝ) ≤ δ * n := mul_nonneg hδ.le (Nat.cast_nonneg _)
  obtain ⟨A', hA', hineq, hgood⟩ := OMA.prune2 (δ * n) hc S _ A rfl
  refine ⟨A', hA', ?_, hgood⟩
  have : ((S.filter (fun p => ∃ L ∈ A, p ∈ L)).card : ℝ) ≤ S.card := by
    exact_mod_cast card_le_card (filter_subset _ _)
  nlinarith
