import OMAReductions.R_Erdos101_erdos_101_R7_H2_R1_H2_R3
import Mathlib

-- Proof of Erdos101.erdos_101.R7.H2.R1.H2.R3.H1
-- Credit: @joffewilliam

/-!
# Proof of Iterative Complete-4-Line Minimum-Degree Core Peeling

Original proof of `OMA.R_Erdos101_erdos_101_R7_H2_R1_H2_R3.H1`:

1. **Subset preservation for complete 4-point lines (`line_mem_four_of_trace_subset`)**: whenever a
   four-point line `l ∈ linesWithPointsFor 4 W` has its entire 4-point trace `W.filter (· ∈ l)`
   contained in `A ⊆ W`, `l` remains an exact four-point line of `A`.
2. **Invariant-preserving iterative peeling (`peel_lines_ind`)**: set `τ = ρ * |W|`. By strong
   induction on `|A|`, whenever some point `p ∈ A` lies on strictly fewer than `τ` lines of `M`,
   deleting `p` from `A` and deleting all lines containing `p` from `M` preserves the complete-trace
   invariant `∀ l ∈ M, W.filter (· ∈ l) ⊆ A` and the loss bound
   `|L| - |M| ≤ τ * (|W| - |A|)`.
3. **Surviving density and quadratic vertex-core lower bound**: at termination,
   `|M| ≥ (3 * ρ) * |W|^2 - ρ * |W|^2 = (2 * ρ) * |W|^2`, every surviving vertex has degree `≥ τ`,
   and `four_line_pair_packing` on `(A, M)` yields `12 * |M| ≤ |A| * (|A| - 1) ≤ |A|^2`, giving
   `(24 * ρ) * |W|^2 ≤ |A|^2`.
-/

namespace OMA.Proof_Erdos101_R7_H2_R1_H2_R3_H1

open EuclideanGeometry Finset
open scoped Classical

lemma line_mem_four_of_trace_subset {W A : Finset ℝ²} (hAW : A ⊆ W)
    {l : AffineSubspace ℝ ℝ²} (hl : l ∈ linesWithPointsFor 4 (W : Set ℝ²))
    (htrace : W.filter (fun q => q ∈ l) ⊆ A) :
    l ∈ linesWithPointsFor 4 (A : Set ℝ²) := by
  have hfilt : A.filter (fun q => q ∈ l) = W.filter (fun q => q ∈ l) := by
    ext q
    simp only [Finset.mem_filter]
    constructor
    · rintro ⟨hqA, hql⟩; exact ⟨hAW hqA, hql⟩
    · rintro ⟨hqW, hql⟩; exact ⟨htrace (Finset.mem_filter.mpr ⟨hqW, hql⟩), hql⟩
  have hcard : (A.filter (fun q => q ∈ l)).card = 4 := by
    rw [hfilt]
    exact OMA.R_Erdos101_erdos_101_R7.four_points hl
  have hgt : 1 < (A.filter (fun q => q ∈ l)).card := by omega
  obtain ⟨a, ha, b, hb, hab⟩ := Finset.one_lt_card.mp hgt
  obtain ⟨haA, hal⟩ := Finset.mem_filter.mp ha
  obtain ⟨hbA, hbl⟩ := Finset.mem_filter.mp hb
  have hle : line[ℝ, a, b] = l := OMA.R_Erdos101_erdos_101_R7.line_through hl hal hbl hab
  refine ⟨⟨a, haA, b, hbA, hab, hle⟩, ?_⟩
  have he : ((A.filter (fun q => q ∈ l) : Finset ℝ²) : Set ℝ²) = (l : Set ℝ²) ∩ (A : Set ℝ²) := by
    ext q
    simp [and_comm]
  rw [← he, Set.ncard_coe_finset]
  exact hcard

lemma peel_lines_ind (W : Finset ℝ²) (L : Finset (AffineSubspace ℝ ℝ²)) (τ : ℝ) :
    ∀ m : ℕ, ∀ (A : Finset ℝ²) (M : Finset (AffineSubspace ℝ ℝ²)),
      A.card = m →
      A ⊆ W → M ⊆ L →
      (∀ l ∈ M, W.filter (fun q => q ∈ l) ⊆ A) →
      (L.card : ℝ) - (M.card : ℝ) ≤ τ * ((W.card : ℝ) - (A.card : ℝ)) →
      ∃ (W' : Finset ℝ²) (L' : Finset (AffineSubspace ℝ ℝ²)),
        W' ⊆ A ∧ L' ⊆ M ∧
        (∀ l ∈ L', W.filter (fun q => q ∈ l) ⊆ W') ∧
        (L.card : ℝ) - (L'.card : ℝ) ≤ τ * ((W.card : ℝ) - (W'.card : ℝ)) ∧
        (∀ p ∈ W', τ ≤ ((L'.filter (fun l => p ∈ l)).card : ℝ)) := by
  intro m
  induction m using Nat.strong_induction_on with
  | h m ih =>
    intro A M hm hAW hML htrace hinv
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
      have hinv' : (L.card : ℝ) - (M'.card : ℝ) ≤ τ * ((W.card : ℝ) - (A'.card : ℝ)) := by
        rw [← hdropR] at hinv
        linarith
      have htrace' : ∀ l ∈ M', W.filter (fun q => q ∈ l) ⊆ A' := by
        intro l hl q hq
        obtain ⟨hlM, hp₀_not⟩ := Finset.mem_filter.mp hl
        have hqA : q ∈ A := htrace l hlM hq
        have hql : q ∈ l := (Finset.mem_filter.mp hq).2
        have hqne : q ≠ p₀ := fun h => hp₀_not (h ▸ hql)
        exact Finset.mem_erase.mpr ⟨hqne, hqA⟩
      obtain ⟨W', L', hW'sub, hL'sub, hW'tr, hW'inv, hdeg⟩ :=
        ih _ hm' A' M' rfl ((Finset.erase_subset p₀ A).trans hAW)
          ((Finset.filter_subset _ M).trans hML) htrace' hinv'
      exact ⟨W', L', hW'sub.trans (Finset.erase_subset p₀ A),
        hL'sub.trans (Finset.filter_subset _ M), hW'tr, hW'inv, hdeg⟩
    · push Not at hlow
      exact ⟨A, M, Finset.Subset.rfl, Finset.Subset.rfl, htrace, hinv, hlow⟩

end OMA.Proof_Erdos101_R7_H2_R1_H2_R3_H1

open EuclideanGeometry Finset
open scoped Classical

theorem OMA.solution : OMA.R_Erdos101_erdos_101_R7_H2_R1_H2_R3.H1 := by
  intro ρ hρ _ W L _ hL hLcard
  have hinv0 : (L.card : ℝ) - (L.card : ℝ) ≤
      (ρ * (W.card : ℝ)) * ((W.card : ℝ) - (W.card : ℝ)) := by
    simp
  obtain ⟨W', L', hW'sub, hL'sub, htr, hinv, hdeg⟩ :=
    OMA.Proof_Erdos101_R7_H2_R1_H2_R3_H1.peel_lines_ind W L (ρ * (W.card : ℝ)) W.card
      W L rfl Finset.Subset.rfl Finset.Subset.rfl
      (fun l _ => Finset.filter_subset _ W) hinv0
  have hL'4 : ∀ l ∈ L', l ∈ linesWithPointsFor 4 (W' : Set ℝ²) := fun l hl =>
    OMA.Proof_Erdos101_R7_H2_R1_H2_R3_H1.line_mem_four_of_trace_subset hW'sub
      (hL l (hL'sub hl)) (htr l hl)
  have hL'card : (2 * ρ) * (W.card : ℝ) ^ 2 ≤ (L'.card : ℝ) := by
    have hτnn : (0 : ℝ) ≤ ρ * (W.card : ℝ) := by positivity
    have hprod_nn : (0 : ℝ) ≤ ρ * (W.card : ℝ) * (W'.card : ℝ) :=
      mul_nonneg hτnn (Nat.cast_nonneg _)
    nlinarith
  have hpack := OMA.R_Erdos101_erdos_101_R7_H2_R1_H2_R3.four_line_pair_packing hL'4
  have hpack_sq : 12 * L'.card ≤ W'.card ^ 2 := by
    have hle : W'.card * (W'.card - 1) ≤ W'.card * W'.card :=
      Nat.mul_le_mul_left W'.card (Nat.sub_le W'.card 1)
    rw [sq]
    exact hpack.trans hle
  have hpackR : (12 : ℝ) * (L'.card : ℝ) ≤ (W'.card : ℝ) ^ 2 := by exact_mod_cast hpack_sq
  have hW'sq : (24 * ρ) * (W.card : ℝ) ^ 2 ≤ (W'.card : ℝ) ^ 2 := by linarith
  exact ⟨W', L', hW'sub, hL'sub, hL'4, hL'card, hW'sq, hdeg⟩
