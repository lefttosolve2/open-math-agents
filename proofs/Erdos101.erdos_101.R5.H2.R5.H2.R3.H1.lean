import OMAReductions.R_Erdos101_erdos_101_R5_H2_R5_H2_R3
import Mathlib

-- Proof of Erdos101.erdos_101.R5.H2.R5.H2.R3.H1
-- Credit: @joffewilliam

/-!
# Proof of Dyadic-Bucket Incidence Double-Counting and Complete-4-Line Core Peeling

Original proof of `OMA.R_Erdos101_erdos_101_R5_H2_R5_H2_R3.H1`:

1. **Bipartite incidence double-counting (`four_lines_card_ge_of_bucket`)**: letting `L0` be the
   finite set of all four-point lines of `V`, double-counting incidences on `W' × L0` gives
   `(c * η) * |V|^2 ≤ |W'| * D ≤ ∑_{p ∈ W'} deg_{L0}(p) = ∑_{l ∈ L0} |W' ∩ l| ≤ 4 * |L0|`,
   yielding `(c * η / 4) * |V|^2 ≤ |L0|`.
2. **Invariant-preserving iterative peeling (`peel_core_ind`)**: strong induction on `|A|` with
   threshold `τ = (c * η / 8) * |V|` deletes any point `p ∈ A` of line-degree `< τ` together with
   all incident lines, preserving complete 4-point traces `V.filter (· ∈ l) ⊆ A` and
   `|L0| - |M| ≤ τ * (|V| - |A|)`.
3. **Surviving density and quadratic vertex-core lower bound**: at termination,
   `|L'| ≥ (c * η / 8) * |V|^2`, every `l ∈ L'` remains a four-point line of `V'`, every `p ∈ V'`
   has degree `≥ (c * η / 8) * |V|`, and `four_line_pair_packing` gives `12 * |L'| ≤ |V'|^2`,
   yielding `(3 * c * η / 2) * |V|^2 ≤ |V'|^2`.
-/

namespace OMA.Proof_Erdos101_R5_H2_R5_H2_R3_H1

open EuclideanGeometry Finset
open scoped BigOperators Classical

lemma four_lines_card_ge_of_bucket {V W' : Finset ℝ²} {D : ℕ} {η c : ℝ} (hη : 0 < η) (hc : 0 < c)
    (hW'V : W' ⊆ V)
    (hW'card : c * (V.card : ℝ) ≤ (W'.card : ℝ))
    (hDlo : η * (V.card : ℝ) ≤ (D : ℝ))
    (hdeg : ∀ p ∈ W',
      D ≤ ((OMA.R_Erdos101_erdos_101_R5.four_lines_finite V).toFinset.filter (fun L => p ∈ L)).card) :
    (c * η / 4) * (V.card : ℝ) ^ 2 ≤
      ((OMA.R_Erdos101_erdos_101_R5.four_lines_finite V).toFinset.card : ℝ) := by
  set hfin := OMA.R_Erdos101_erdos_101_R5.four_lines_finite V
  set L0 := hfin.toFinset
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
  have hnat : W'.card * D ≤ 4 * L0.card := by
    calc
      W'.card * D = ∑ _p ∈ W', D := by simp
      _ ≤ ∑ p ∈ W', (L0.filter (fun l => p ∈ l)).card := Finset.sum_le_sum hdeg
      _ = ∑ l ∈ L0, (W'.filter (fun p => p ∈ l)).card := hinc_swap
      _ ≤ 4 * L0.card := hinc_le
  have hR : (W'.card : ℝ) * (D : ℝ) ≤ 4 * (L0.card : ℝ) := by exact_mod_cast hnat
  have hprod : (c * η) * (V.card : ℝ) ^ 2 ≤ (W'.card : ℝ) * (D : ℝ) := by
    have hcV : (0 : ℝ) ≤ c * (V.card : ℝ) := by positivity
    have hηV : (0 : ℝ) ≤ η * (V.card : ℝ) := by positivity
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

end OMA.Proof_Erdos101_R5_H2_R5_H2_R3_H1

open EuclideanGeometry Finset
open scoped Classical

theorem OMA.solution : OMA.R_Erdos101_erdos_101_R5_H2_R5_H2_R3.H1 := by
  intro η c hη _ hc _ V W' D hW'V _ hW'card hDlo hdeg
  have hfin := OMA.R_Erdos101_erdos_101_R5.four_lines_finite V
  set L0 := hfin.toFinset
  have hL0_ge : (c * η / 4) * (V.card : ℝ) ^ 2 ≤ (L0.card : ℝ) :=
    OMA.Proof_Erdos101_R5_H2_R5_H2_R3_H1.four_lines_card_ge_of_bucket hη hc hW'V hW'card hDlo hdeg
  have hinv0 : (L0.card : ℝ) - (L0.card : ℝ) ≤
      ((c * η / 8) * (V.card : ℝ)) * ((V.card : ℝ) - (V.card : ℝ)) := by
    simp
  obtain ⟨V', L', hV'V, hL'L0, htr, hinv, hV'deg⟩ :=
    OMA.Proof_Erdos101_R5_H2_R5_H2_R3_H1.peel_core_ind V L0 ((c * η / 8) * (V.card : ℝ)) V.card
      V L0 rfl Finset.Subset.rfl Finset.Subset.rfl
      (fun _ _ => Finset.filter_subset _ V) hinv0
  have hL'4 : ∀ l ∈ L', l ∈ linesWithPointsFor 4 (V' : Set ℝ²) := fun l hl =>
    OMA.R_Erdos101_erdos_101_R5.line_mem_four_of_subset hV'V
      ((Set.Finite.mem_toFinset hfin).mp (hL'L0 hl)) (htr l hl)
  have hL'card : (c * η / 8) * (V.card : ℝ) ^ 2 ≤ (L'.card : ℝ) := by
    have hτnn : (0 : ℝ) ≤ (c * η / 8) * (V.card : ℝ) := by positivity
    have hprod_nn : (0 : ℝ) ≤ (c * η / 8) * (V.card : ℝ) * (V'.card : ℝ) :=
      mul_nonneg hτnn (Nat.cast_nonneg _)
    nlinarith
  have hpack := OMA.R_Erdos101_erdos_101_R5_H2_R5_H2_R3.four_line_pair_packing hL'4
  have hpack_sq : 12 * L'.card ≤ V'.card ^ 2 := by
    have hle : V'.card * (V'.card - 1) ≤ V'.card * V'.card :=
      Nat.mul_le_mul_left V'.card (Nat.sub_le V'.card 1)
    rw [sq]
    exact hpack.trans hle
  have hpackR : (12 : ℝ) * (L'.card : ℝ) ≤ (V'.card : ℝ) ^ 2 := by exact_mod_cast hpack_sq
  have hV'sq : (3 * c * η / 2) * (V.card : ℝ) ^ 2 ≤ (V'.card : ℝ) ^ 2 := by linarith
  exact ⟨V', L', hV'V, hL'4, hL'card, hV'sq, hV'deg⟩
