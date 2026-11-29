import OMAReductions.R_Erdos101_erdos_101_R5_H2_R4_H2_R3
import Mathlib

-- Proof of Erdos101.erdos_101.R5.H2.R4.H2.R3.H1
-- Credit: @joffewilliam

/-!
# Proof of Star-to-Hypergraph Collection and Complete-4-Line Minimum-Degree Core Peeling

Original proof of `OMA.R_Erdos101_erdos_101_R5_H2_R4_H2_R3.H1`:

1. **Bipartite incidence double-counting (`four_lines_card_ge_of_stars`)**: collecting all
   four-point lines `L0` of `V` and double-counting point-line incidences on `W' × L0` yields
   `c ^ 2 * |V| ^ 2 ≤ |W'| * (c * |V|) ≤ ∑_{p ∈ W'} deg_{L0}(p) = ∑_{l ∈ L0} |W' ∩ l| ≤ 4 * |L0|`,
   giving `(c ^ 2 / 4) * |V| ^ 2 ≤ |L0|`.
2. **Invariant-preserving iterative peeling (`peel_core_ind`)**: strong induction on `|A|` with
   threshold `τ = (c ^ 2 / 8) * |V|` deletes any point `p ∈ A` of line-degree `< τ` along with
   all incident lines, preserving complete 4-point traces `V.filter (· ∈ l) ⊆ A` and the loss
   bound `|L0| - |M| ≤ τ * (|V| - |A|)`.
3. **Surviving density and quadratic vertex-core lower bound**: at termination,
   `|L'| ≥ (c ^ 2 / 8) * |V| ^ 2`, every `l ∈ L'` remains a four-point line of `V'`, every
   `p ∈ V'` has degree `≥ (c ^ 2 / 8) * |V|`, and `four_line_pair_packing` on `(V', L')` gives
   `12 * |L'| ≤ |V'| ^ 2`, yielding `(3 * c ^ 2 / 2) * |V| ^ 2 ≤ |V'| ^ 2`.
-/

namespace OMA.Proof_Erdos101_R5_H2_R4_H2_R3_H1

open EuclideanGeometry Finset
open scoped BigOperators Classical

lemma four_lines_card_ge_of_stars {V W' : Finset ℝ²} {c : ℝ} (hc : 0 < c)
    (hW'V : W' ⊆ V)
    (hstars : ∀ p ∈ W', ∃ A : Finset (AffineSubspace ℝ ℝ²), c * (V.card : ℝ) ≤ A.card ∧
      ∀ L ∈ A, p ∈ L ∧ L ∈ linesWithPointsFor 4 (V : Set ℝ²))
    (hW'card : c * (V.card : ℝ) ≤ (W'.card : ℝ)) :
    let hfin := OMA.R_Erdos101_erdos_101_R5.four_lines_finite V
    (c ^ 2 / 4) * (V.card : ℝ) ^ 2 ≤ (hfin.toFinset.card : ℝ) := by
  intro hfin
  set L0 := hfin.toFinset
  have hdeg_ge : ∀ p ∈ W', c * (V.card : ℝ) ≤ ((L0.filter (fun l => p ∈ l)).card : ℝ) := by
    intro p hp
    obtain ⟨A, hAcard, hA⟩ := hstars p hp
    have hsub : A ⊆ L0.filter (fun l => p ∈ l) := by
      intro l hl
      exact Finset.mem_filter.mpr
        ⟨(Set.Finite.mem_toFinset hfin).mpr (hA l hl).2, (hA l hl).1⟩
    have hle : (A.card : ℝ) ≤ ((L0.filter (fun l => p ∈ l)).card : ℝ) := by
      exact_mod_cast Finset.card_le_card hsub
    exact hAcard.trans hle
  have hinc_swap :
      (∑ p ∈ W', (L0.filter (fun l => p ∈ l)).card) =
      ∑ l ∈ L0, (W'.filter (fun p => p ∈ l)).card := by
    simp_rw [Finset.card_filter]
    exact Finset.sum_comm
  have hinc_le : ∑ l ∈ L0, (W'.filter (fun p => p ∈ l)).card ≤ 4 * L0.card := by
    calc
      ∑ l ∈ L0, (W'.filter (fun p => p ∈ l)).card
          ≤ ∑ l ∈ L0, (V.filter (fun p => p ∈ l)).card :=
        Finset.sum_le_sum fun l _ => Finset.card_le_card (Finset.filter_subset_filter _ hW'V)
      _ = ∑ _l ∈ L0, 4 :=
        Finset.sum_congr rfl fun l hl =>
          OMA.R_Erdos101_erdos_101_R5.four_points ((Set.Finite.mem_toFinset hfin).mp hl)
      _ = 4 * L0.card := by simp [mul_comm]
  have hsum_ge : (W'.card : ℝ) * (c * (V.card : ℝ)) ≤
      ∑ p ∈ W', ((L0.filter (fun l => p ∈ l)).card : ℝ) := by
    calc
      (W'.card : ℝ) * (c * (V.card : ℝ)) = ∑ _p ∈ W', (c * (V.card : ℝ)) := by simp
      _ ≤ ∑ p ∈ W', ((L0.filter (fun l => p ∈ l)).card : ℝ) := Finset.sum_le_sum hdeg_ge
  have hsum_le : ∑ p ∈ W', ((L0.filter (fun l => p ∈ l)).card : ℝ) ≤ 4 * (L0.card : ℝ) := by
    have hnat : ∑ p ∈ W', (L0.filter (fun l => p ∈ l)).card ≤ 4 * L0.card :=
      hinc_swap.symm ▸ hinc_le
    rw [← Nat.cast_sum]
    exact_mod_cast hnat
  have hprod_ge : c ^ 2 * (V.card : ℝ) ^ 2 ≤ (W'.card : ℝ) * (c * (V.card : ℝ)) := by
    have hcv_nn : (0 : ℝ) ≤ c * (V.card : ℝ) := by positivity
    nlinarith
  linarith

lemma peel_core_ind (V : Finset ℝ²) (L0 : Finset (AffineSubspace ℝ ℝ²)) (τ : ℝ) :
    ∀ m : ℕ, ∀ (A : Finset ℝ²) (M : Finset (AffineSubspace ℝ ℝ²)),
      A.card = m →
      A ⊆ V → M ⊆ L0 →
      (∀ l ∈ M, V.filter (fun q => q ∈ l) ⊆ A) →
      (L0.card : ℝ) - (M.card : ℝ) ≤ τ * ((V.card : ℝ) - (A.card : ℝ)) →
      ∃ (V' : Finset ℝ²) (L' : Finset (AffineSubspace ℝ ℝ²)),
        V' ⊆ A ∧ L' ⊆ M ∧
        (∀ l ∈ L', V.filter (fun q => q ∈ l) ⊆ V') ∧
        (L0.card : ℝ) - (L'.card : ℝ) ≤ τ * ((V.card : ℝ) - (V'.card : ℝ)) ∧
        (∀ p ∈ V', τ ≤ ((L'.filter (fun l => p ∈ l)).card : ℝ)) := by
  intro m
  induction m using Nat.strong_induction_on with
  | h m ih =>
    intro A M hm hAV hML htrace hinv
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
      have hinv' : (L0.card : ℝ) - (M'.card : ℝ) ≤ τ * ((V.card : ℝ) - (A'.card : ℝ)) := by
        rw [← hdropR] at hinv
        linarith
      have htrace' : ∀ l ∈ M', V.filter (fun q => q ∈ l) ⊆ A' := by
        intro l hl q hq
        obtain ⟨hlM, hp₀_not⟩ := Finset.mem_filter.mp hl
        have hqA : q ∈ A := htrace l hlM hq
        have hql : q ∈ l := (Finset.mem_filter.mp hq).2
        have hqne : q ≠ p₀ := fun h => hp₀_not (h ▸ hql)
        exact Finset.mem_erase.mpr ⟨hqne, hqA⟩
      obtain ⟨V', L', hV'sub, hL'sub, hV'tr, hV'inv, hdeg⟩ :=
        ih _ hm' A' M' rfl ((Finset.erase_subset p₀ A).trans hAV)
          ((Finset.filter_subset _ M).trans hML) htrace' hinv'
      exact ⟨V', L', hV'sub.trans (Finset.erase_subset p₀ A),
        hL'sub.trans (Finset.filter_subset _ M), hV'tr, hV'inv, hdeg⟩
    · push Not at hlow
      exact ⟨A, M, Finset.Subset.rfl, Finset.Subset.rfl, htrace, hinv, hlow⟩

end OMA.Proof_Erdos101_R5_H2_R4_H2_R3_H1

open EuclideanGeometry Finset
open scoped Classical

theorem OMA.solution : OMA.R_Erdos101_erdos_101_R5_H2_R4_H2_R3.H1 := by
  intro c hc _ V W' hW'V _ hstars hW'card
  have hfin := OMA.R_Erdos101_erdos_101_R5.four_lines_finite V
  set L0 := hfin.toFinset
  have hL0_ge : (c ^ 2 / 4) * (V.card : ℝ) ^ 2 ≤ (L0.card : ℝ) :=
    OMA.Proof_Erdos101_R5_H2_R4_H2_R3_H1.four_lines_card_ge_of_stars hc hW'V hstars hW'card
  have hinv0 : (L0.card : ℝ) - (L0.card : ℝ) ≤
      ((c ^ 2 / 8) * (V.card : ℝ)) * ((V.card : ℝ) - (V.card : ℝ)) := by
    simp
  obtain ⟨V', L', hV'V, hL'L0, htr, hinv, hdeg⟩ :=
    OMA.Proof_Erdos101_R5_H2_R4_H2_R3_H1.peel_core_ind V L0 ((c ^ 2 / 8) * (V.card : ℝ)) V.card
      V L0 rfl Finset.Subset.rfl Finset.Subset.rfl
      (fun _ _ => Finset.filter_subset _ V) hinv0
  have hL'4 : ∀ l ∈ L', l ∈ linesWithPointsFor 4 (V' : Set ℝ²) := fun l hl =>
    OMA.R_Erdos101_erdos_101_R5.line_mem_four_of_subset hV'V
      ((Set.Finite.mem_toFinset hfin).mp (hL'L0 hl)) (htr l hl)
  have hL'card : (c ^ 2 / 8) * (V.card : ℝ) ^ 2 ≤ (L'.card : ℝ) := by
    have hτnn : (0 : ℝ) ≤ (c ^ 2 / 8) * (V.card : ℝ) := by positivity
    have hprod_nn : (0 : ℝ) ≤ (c ^ 2 / 8) * (V.card : ℝ) * (V'.card : ℝ) :=
      mul_nonneg hτnn (Nat.cast_nonneg _)
    nlinarith
  have hpack := OMA.R_Erdos101_erdos_101_R5_H2_R4_H2_R3.four_line_pair_packing hL'4
  have hpack_sq : 12 * L'.card ≤ V'.card ^ 2 := by
    have hle : V'.card * (V'.card - 1) ≤ V'.card * V'.card :=
      Nat.mul_le_mul_left V'.card (Nat.sub_le V'.card 1)
    rw [sq]
    exact hpack.trans hle
  have hpackR : (12 : ℝ) * (L'.card : ℝ) ≤ (V'.card : ℝ) ^ 2 := by exact_mod_cast hpack_sq
  have hV'sq : (3 * c ^ 2 / 2) * (V.card : ℝ) ^ 2 ≤ (V'.card : ℝ) ^ 2 := by linarith
  exact ⟨V', L', hV'V, hL'4, hL'card, hV'sq, hdeg⟩
