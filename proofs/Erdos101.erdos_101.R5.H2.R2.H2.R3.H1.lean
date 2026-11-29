import OMAReductions.R_Erdos101_erdos_101_R5_H2_R2_H2_R3
import Mathlib

-- Proof of Erdos101.erdos_101.R5.H2.R2.H2.R3.H1
-- Credit: @joffewilliam

/-!
# Proof of Iterative Complete-4-Line Minimum-Degree Core Peeling on Planar Point Sets

Original proof of `OMA.R_Erdos101_erdos_101_R5_H2_R2_H2_R3.H1`:

1. **Invariant-preserving iterative peeling (`peel_lines_ind`)**: let `L0` be the finite set of
   all four-point lines of `S` (`|L0| ≥ c * |S|^2`) and set `τ = (c / 2) * |S|`. By strong
   induction on `|A|`, whenever some point `p ∈ A` lies on strictly fewer than `τ` lines of `M`,
   erasing `p` from `A` and deleting all lines containing `p` from `M` preserves complete 4-point
   traces `∀ l ∈ M, S.filter (· ∈ l) ⊆ A` and the loss bound `|L0| - |M| ≤ τ * (|S| - |A|)`.
2. **Surviving density and complete 4-point traces**: at termination,
   `|L'| ≥ (c / 2) * |S|^2`, every `l ∈ L'` remains a four-point line of `S'` via
   `OMA.R_Erdos101_erdos_101_R5.line_mem_four_of_subset`, and every `p ∈ S'` has degree
   `≥ (c / 2) * |S|`.
3. **Quadratic core-size lower bound**: `four_line_pair_packing` on `(S', L')` gives
   `12 * |L'| ≤ |S'| * (|S'| - 1) ≤ |S'|^2`, yielding `(6 * c) * |S|^2 ≤ |S'|^2`.
-/

namespace OMA.Proof_Erdos101_R5_H2_R2_H2_R3_H1

open EuclideanGeometry Finset
open scoped Classical

lemma peel_lines_ind (S : Finset ℝ²) (L0 : Finset (AffineSubspace ℝ ℝ²)) (τ : ℝ) :
    ∀ m : ℕ, ∀ (A : Finset ℝ²) (M : Finset (AffineSubspace ℝ ℝ²)),
      A.card = m →
      A ⊆ S → M ⊆ L0 →
      (∀ l ∈ M, S.filter (fun q => q ∈ l) ⊆ A) →
      (L0.card : ℝ) - (M.card : ℝ) ≤ τ * ((S.card : ℝ) - (A.card : ℝ)) →
      ∃ (S' : Finset ℝ²) (L' : Finset (AffineSubspace ℝ ℝ²)),
        S' ⊆ A ∧ L' ⊆ M ∧
        (∀ l ∈ L', S.filter (fun q => q ∈ l) ⊆ S') ∧
        (L0.card : ℝ) - (L'.card : ℝ) ≤ τ * ((S.card : ℝ) - (S'.card : ℝ)) ∧
        (∀ p ∈ S', τ ≤ ((L'.filter (fun l => p ∈ l)).card : ℝ)) := by
  intro m
  induction m using Nat.strong_induction_on with
  | h m ih =>
    intro A M hm hAS hML htrace hinv
    by_cases hlow : ∃ p ∈ A, ((M.filter (fun l => p ∈ l)).card : ℝ) < τ
    · obtain ⟨p₀, hp₀, hlt⟩ := hlow
      set A' := A.erase p₀
      set M' := M.filter (fun l => p₀ ∉ l)
      have hdrop : A'.card + 1 = A.card := Finset.card_erase_add_one hp₀
      have hm' : A'.card < m := by omega
      have hsplit : (M.filter (fun l => p₀ ∈ l)).card + M'.card = M.card :=
        Finset.card_filter_add_card_filter_not (s := M) (p := fun l => p₀ ∈ l)
      have hsplitR : ((M.filter (fun l => p₀ ∈ l)).card : ℝ) + (M'.card : ℝ) = (M.card : ℝ) := by
        exact_mod_cast hsplit
      have hdropR : (A'.card : ℝ) + 1 = (A.card : ℝ) := by exact_mod_cast hdrop
      have hinv' : (L0.card : ℝ) - (M'.card : ℝ) ≤ τ * ((S.card : ℝ) - (A'.card : ℝ)) := by
        rw [← hdropR] at hinv
        linarith
      have htrace' : ∀ l ∈ M', S.filter (fun q => q ∈ l) ⊆ A' := by
        intro l hl q hq
        obtain ⟨hlM, hp₀_not⟩ := Finset.mem_filter.mp hl
        have hqA : q ∈ A := htrace l hlM hq
        have hql : q ∈ l := (Finset.mem_filter.mp hq).2
        have hqne : q ≠ p₀ := fun h => hp₀_not (h ▸ hql)
        exact Finset.mem_erase.mpr ⟨hqne, hqA⟩
      obtain ⟨S', L', hS'sub, hL'sub, hS'tr, hS'inv, hdeg⟩ :=
        ih _ hm' A' M' rfl ((Finset.erase_subset p₀ A).trans hAS)
          ((Finset.filter_subset _ M).trans hML) htrace' hinv'
      exact ⟨S', L', hS'sub.trans (Finset.erase_subset p₀ A),
        hL'sub.trans (Finset.filter_subset _ M), hS'tr, hS'inv, hdeg⟩
    · push Not at hlow
      exact ⟨A, M, Finset.Subset.rfl, Finset.Subset.rfl, htrace, hinv, hlow⟩

end OMA.Proof_Erdos101_R5_H2_R2_H2_R3_H1

open EuclideanGeometry Finset
open scoped Classical

theorem OMA.solution : OMA.R_Erdos101_erdos_101_R5_H2_R2_H2_R3.H1 := by
  intro c hc _ S _ hScard
  have hfin := OMA.R_Erdos101_erdos_101_R5.four_lines_finite S
  set L0 := hfin.toFinset
  have hncard : (linesWithPointsFor 4 (S : Set ℝ²)).ncard = L0.card := by
    rw [← Set.ncard_coe_finset]
    congr 1
    ext l
    exact (Set.Finite.mem_toFinset hfin).symm
  rw [hncard] at hScard
  have hinv0 : (L0.card : ℝ) - (L0.card : ℝ) ≤
      ((c / 2) * (S.card : ℝ)) * ((S.card : ℝ) - (S.card : ℝ)) := by
    simp
  obtain ⟨S', L', hS'sub, hL'sub, htr, hinv, hdeg⟩ :=
    OMA.Proof_Erdos101_R5_H2_R2_H2_R3_H1.peel_lines_ind S L0 ((c / 2) * (S.card : ℝ)) S.card
      S L0 rfl Finset.Subset.rfl Finset.Subset.rfl
      (fun _ _ => Finset.filter_subset _ S) hinv0
  have hL'4 : ∀ l ∈ L', l ∈ linesWithPointsFor 4 (S' : Set ℝ²) := fun l hl =>
    OMA.R_Erdos101_erdos_101_R5.line_mem_four_of_subset hS'sub
      ((Set.Finite.mem_toFinset hfin).mp (hL'sub hl)) (htr l hl)
  have hL'card : (c / 2) * (S.card : ℝ) ^ 2 ≤ (L'.card : ℝ) := by
    have hτnn : (0 : ℝ) ≤ (c / 2) * (S.card : ℝ) := by positivity
    have hprod_nn : (0 : ℝ) ≤ (c / 2) * (S.card : ℝ) * (S'.card : ℝ) :=
      mul_nonneg hτnn (Nat.cast_nonneg _)
    nlinarith
  have hpack := OMA.R_Erdos101_erdos_101_R5_H2_R2_H2_R3.four_line_pair_packing hL'4
  have hpack_sq : 12 * L'.card ≤ S'.card ^ 2 := by
    have hle : S'.card * (S'.card - 1) ≤ S'.card * S'.card :=
      Nat.mul_le_mul_left S'.card (Nat.sub_le S'.card 1)
    rw [sq]
    exact hpack.trans hle
  have hpackR : (12 : ℝ) * (L'.card : ℝ) ≤ (S'.card : ℝ) ^ 2 := by exact_mod_cast hpack_sq
  have hS'sq : (6 * c) * (S.card : ℝ) ^ 2 ≤ (S'.card : ℝ) ^ 2 := by linarith
  exact ⟨S', L', hS'sub, hL'4, hL'card, hS'sq, hdeg⟩
