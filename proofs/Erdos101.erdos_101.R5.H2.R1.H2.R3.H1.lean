import OMAReductions.R_Erdos101_erdos_101_R5_H2_R1_H2_R3
import Mathlib

-- Proof of Erdos101.erdos_101.R5.H2.R1.H2.R3.H1
-- Credit: @joffewilliam

/-!
# Proof of Quadrant Concentration and Complete-4-Line Minimum-Degree Core Peeling

Original proof of `OMA.R_Erdos101_erdos_101_R5_H2_R1_H2_R3.H1`:

1. **Four-quadrant pigeonhole (`quadrant_pigeonhole`)**: every `u ∈ W` has `u 0 ≠ 0` and `u 1 ≠ 0`,
   partitioning `W` into the four open quadrants `(±1, ±1)`. Selecting the largest quadrant yields
   signs `s0, s1 ∈ {-1, 1}` and `W' ⊆ W` with `(c / 4) * |U| ≤ |W'|`.
2. **Bipartite incidence double-counting (`four_lines_card_ge_of_stars`)**: collecting all
   four-point lines `L0` of `U` and counting point-line incidences `(u, l) ∈ W × L0` both ways
   gives `c ^ 2 * |U| ^ 2 ≤ |W| * (c * |U|) ≤ ∑_{u ∈ W} deg_{L0}(u) = ∑_{l ∈ L0} |W ∩ l| ≤ 4 * |L0|`,
   hence `(c ^ 2 / 4) * |U| ^ 2 ≤ |L0|`.
3. **Iterative complete-4-line minimum-degree peeling (`peel_core_ind`)**: strong induction on `|A|`
   with threshold `τ = (c ^ 2 / 8) * |U|` repeatedly removes any vertex `p ∈ A` of line-degree `< τ`
   and all lines through `p`, preserving complete 4-point traces `U.filter (· ∈ l) ⊆ A` and the
   loss bound `|L0| - |M| ≤ τ * (|U| - |A|)`. At termination, `|L'| ≥ (c ^ 2 / 8) * |U| ^ 2`, every
   `l ∈ L'` remains a four-point line of `U'`, and every `p ∈ U'` has degree `≥ (c ^ 2 / 8) * |U|`.
-/

namespace OMA.Proof_Erdos101_R5_H2_R1_H2_R3_H1

open EuclideanGeometry Finset
open scoped BigOperators Classical

lemma quadrant_pigeonhole {W : Finset ℝ²} (hnz : ∀ u ∈ W, u 0 ≠ 0 ∧ u 1 ≠ 0) :
    ∃ (s0 s1 : ℝ) (W' : Finset ℝ²),
      (s0 = 1 ∨ s0 = -1) ∧ (s1 = 1 ∨ s1 = -1) ∧
      W' ⊆ W ∧ W.card ≤ 4 * W'.card ∧
      (∀ u ∈ W', 0 < s0 * u 0 ∧ 0 < s1 * u 1) := by
  set Qpp := W.filter (fun u => 0 < u 0 ∧ 0 < u 1)
  set Qpm := W.filter (fun u => 0 < u 0 ∧ u 1 < 0)
  set Qmp := W.filter (fun u => u 0 < 0 ∧ 0 < u 1)
  set Qmm := W.filter (fun u => u 0 < 0 ∧ u 1 < 0)
  have hcov : W ⊆ Qpp ∪ Qpm ∪ Qmp ∪ Qmm := by
    intro u hu
    obtain ⟨h0, h1⟩ := hnz u hu
    simp only [Finset.mem_union]
    rcases lt_or_gt_of_ne h0 with hxneg | hxpos
    · rcases lt_or_gt_of_ne h1 with hyneg | hypos
      · right; exact Finset.mem_filter.mpr ⟨hu, hxneg, hyneg⟩
      · left; right; exact Finset.mem_filter.mpr ⟨hu, hxneg, hypos⟩
    · rcases lt_or_gt_of_ne h1 with hyneg | hypos
      · left; left; right; exact Finset.mem_filter.mpr ⟨hu, hxpos, hyneg⟩
      · left; left; left; exact Finset.mem_filter.mpr ⟨hu, hxpos, hypos⟩
  have hsum : W.card ≤ Qpp.card + Qpm.card + Qmp.card + Qmm.card := by
    have c1 := Finset.card_le_card hcov
    have c2 := Finset.card_union_le (Qpp ∪ Qpm ∪ Qmp) Qmm
    have c3 := Finset.card_union_le (Qpp ∪ Qpm) Qmp
    have c4 := Finset.card_union_le Qpp Qpm
    omega
  by_cases h1 : Qpm.card ≤ Qpp.card ∧ Qmp.card ≤ Qpp.card ∧ Qmm.card ≤ Qpp.card
  · refine ⟨1, 1, Qpp, Or.inl rfl, Or.inl rfl, Finset.filter_subset _ W, by omega, ?_⟩
    intro u hu
    obtain ⟨_, hx, hy⟩ := Finset.mem_filter.mp hu
    exact ⟨by linarith, by linarith⟩
  · by_cases h2 : Qpp.card ≤ Qpm.card ∧ Qmp.card ≤ Qpm.card ∧ Qmm.card ≤ Qpm.card
    · refine ⟨1, -1, Qpm, Or.inl rfl, Or.inr rfl, Finset.filter_subset _ W, by omega, ?_⟩
      intro u hu
      obtain ⟨_, hx, hy⟩ := Finset.mem_filter.mp hu
      exact ⟨by linarith, by linarith⟩
    · by_cases h3 : Qpp.card ≤ Qmp.card ∧ Qpm.card ≤ Qmp.card ∧ Qmm.card ≤ Qmp.card
      · refine ⟨-1, 1, Qmp, Or.inr rfl, Or.inl rfl, Finset.filter_subset _ W, by omega, ?_⟩
        intro u hu
        obtain ⟨_, hx, hy⟩ := Finset.mem_filter.mp hu
        exact ⟨by linarith, by linarith⟩
      · refine ⟨-1, -1, Qmm, Or.inr rfl, Or.inr rfl, Finset.filter_subset _ W, by omega, ?_⟩
        intro u hu
        obtain ⟨_, hx, hy⟩ := Finset.mem_filter.mp hu
        exact ⟨by linarith, by linarith⟩

lemma four_lines_card_ge_of_stars {U W : Finset ℝ²} {c : ℝ} (hc : 0 < c)
    (hWU : W ⊆ U)
    (hstars : ∀ u ∈ W, ∃ Lset : Finset (AffineSubspace ℝ ℝ²), c * (U.card : ℝ) ≤ Lset.card ∧
      ∀ L ∈ Lset, u ∈ L ∧ L ∈ linesWithPointsFor 4 (U : Set ℝ²))
    (hWcard : c * (U.card : ℝ) ≤ (W.card : ℝ)) :
    let hfin := OMA.R_Erdos101_erdos_101_R5.four_lines_finite U
    (c ^ 2 / 4) * (U.card : ℝ) ^ 2 ≤ (hfin.toFinset.card : ℝ) := by
  intro hfin
  set L0 := hfin.toFinset
  have hdeg_ge : ∀ u ∈ W, c * (U.card : ℝ) ≤ ((L0.filter (fun l => u ∈ l)).card : ℝ) := by
    intro u hu
    obtain ⟨Lset, hLcard, hL⟩ := hstars u hu
    have hsub : Lset ⊆ L0.filter (fun l => u ∈ l) := by
      intro l hl
      exact Finset.mem_filter.mpr
        ⟨(Set.Finite.mem_toFinset hfin).mpr (hL l hl).2, (hL l hl).1⟩
    have hle : (Lset.card : ℝ) ≤ ((L0.filter (fun l => u ∈ l)).card : ℝ) := by
      exact_mod_cast Finset.card_le_card hsub
    exact hLcard.trans hle
  have hinc_swap :
      (∑ u ∈ W, (L0.filter (fun l => u ∈ l)).card) =
      ∑ l ∈ L0, (W.filter (fun u => u ∈ l)).card := by
    simp_rw [Finset.card_filter]
    exact Finset.sum_comm
  have hinc_le : ∑ l ∈ L0, (W.filter (fun u => u ∈ l)).card ≤ 4 * L0.card := by
    calc
      ∑ l ∈ L0, (W.filter (fun u => u ∈ l)).card
          ≤ ∑ l ∈ L0, (U.filter (fun u => u ∈ l)).card :=
        Finset.sum_le_sum fun l _ => Finset.card_le_card (Finset.filter_subset_filter _ hWU)
      _ = ∑ _l ∈ L0, 4 :=
        Finset.sum_congr rfl fun l hl =>
          OMA.R_Erdos101_erdos_101_R5.four_points ((Set.Finite.mem_toFinset hfin).mp hl)
      _ = 4 * L0.card := by simp [mul_comm]
  have hsum_ge : (W.card : ℝ) * (c * (U.card : ℝ)) ≤
      ∑ u ∈ W, ((L0.filter (fun l => u ∈ l)).card : ℝ) := by
    calc
      (W.card : ℝ) * (c * (U.card : ℝ)) = ∑ _u ∈ W, (c * (U.card : ℝ)) := by simp
      _ ≤ ∑ u ∈ W, ((L0.filter (fun l => u ∈ l)).card : ℝ) := Finset.sum_le_sum hdeg_ge
  have hsum_le : ∑ u ∈ W, ((L0.filter (fun l => u ∈ l)).card : ℝ) ≤ 4 * (L0.card : ℝ) := by
    have hnat : ∑ u ∈ W, (L0.filter (fun l => u ∈ l)).card ≤ 4 * L0.card :=
      hinc_swap.symm ▸ hinc_le
    rw [← Nat.cast_sum]
    exact_mod_cast hnat
  have hprod_ge : c ^ 2 * (U.card : ℝ) ^ 2 ≤ (W.card : ℝ) * (c * (U.card : ℝ)) := by
    have hcu_nn : (0 : ℝ) ≤ c * (U.card : ℝ) := by positivity
    nlinarith
  linarith

lemma peel_core_ind (U : Finset ℝ²) (L0 : Finset (AffineSubspace ℝ ℝ²)) (τ : ℝ) :
    ∀ m : ℕ, ∀ (A : Finset ℝ²) (M : Finset (AffineSubspace ℝ ℝ²)),
      A.card = m →
      A ⊆ U → M ⊆ L0 →
      (∀ l ∈ M, U.filter (fun q => q ∈ l) ⊆ A) →
      (L0.card : ℝ) - (M.card : ℝ) ≤ τ * ((U.card : ℝ) - (A.card : ℝ)) →
      ∃ (U' : Finset ℝ²) (L' : Finset (AffineSubspace ℝ ℝ²)),
        U' ⊆ A ∧ L' ⊆ M ∧
        (∀ l ∈ L', U.filter (fun q => q ∈ l) ⊆ U') ∧
        (L0.card : ℝ) - (L'.card : ℝ) ≤ τ * ((U.card : ℝ) - (U'.card : ℝ)) ∧
        (∀ p ∈ U', τ ≤ ((L'.filter (fun l => p ∈ l)).card : ℝ)) := by
  intro m
  induction m using Nat.strong_induction_on with
  | h m ih =>
    intro A M hm hAU hML htrace hinv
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
      have hinv' : (L0.card : ℝ) - (M'.card : ℝ) ≤ τ * ((U.card : ℝ) - (A'.card : ℝ)) := by
        rw [← hdropR] at hinv
        linarith
      have htrace' : ∀ l ∈ M', U.filter (fun q => q ∈ l) ⊆ A' := by
        intro l hl q hq
        obtain ⟨hlM, hp₀_not⟩ := Finset.mem_filter.mp hl
        have hqA : q ∈ A := htrace l hlM hq
        have hql : q ∈ l := (Finset.mem_filter.mp hq).2
        have hqne : q ≠ p₀ := fun h => hp₀_not (h ▸ hql)
        exact Finset.mem_erase.mpr ⟨hqne, hqA⟩
      obtain ⟨U', L', hU'sub, hL'sub, hU'tr, hU'inv, hdeg⟩ :=
        ih _ hm' A' M' rfl ((Finset.erase_subset p₀ A).trans hAU)
          ((Finset.filter_subset _ M).trans hML) htrace' hinv'
      exact ⟨U', L', hU'sub.trans (Finset.erase_subset p₀ A),
        hL'sub.trans (Finset.filter_subset _ M), hU'tr, hU'inv, hdeg⟩
    · push Not at hlow
      exact ⟨A, M, Finset.Subset.rfl, Finset.Subset.rfl, htrace, hinv, hlow⟩

end OMA.Proof_Erdos101_R5_H2_R1_H2_R3_H1

open EuclideanGeometry Finset
open scoped Classical

theorem OMA.solution : OMA.R_Erdos101_erdos_101_R5_H2_R1_H2_R3.H1 := by
  intro c hc _ U W hWU _ hnz hstars hWcard
  obtain ⟨s0, s1, W', hs0, hs1, hW'W, hW_le4, hquad⟩ :=
    OMA.Proof_Erdos101_R5_H2_R1_H2_R3_H1.quadrant_pigeonhole hnz
  have hW'card : (c / 4) * (U.card : ℝ) ≤ (W'.card : ℝ) := by
    have hleR : (W.card : ℝ) ≤ 4 * (W'.card : ℝ) := by exact_mod_cast hW_le4
    linarith
  have hfin := OMA.R_Erdos101_erdos_101_R5.four_lines_finite U
  set L0 := hfin.toFinset
  have hL0_ge : (c ^ 2 / 4) * (U.card : ℝ) ^ 2 ≤ (L0.card : ℝ) :=
    OMA.Proof_Erdos101_R5_H2_R1_H2_R3_H1.four_lines_card_ge_of_stars hc hWU hstars hWcard
  have hinv0 : (L0.card : ℝ) - (L0.card : ℝ) ≤
      ((c ^ 2 / 8) * (U.card : ℝ)) * ((U.card : ℝ) - (U.card : ℝ)) := by
    simp
  obtain ⟨U', L', hU'U, hL'L0, htr, hinv, hdeg⟩ :=
    OMA.Proof_Erdos101_R5_H2_R1_H2_R3_H1.peel_core_ind U L0 ((c ^ 2 / 8) * (U.card : ℝ)) U.card
      U L0 rfl Finset.Subset.rfl Finset.Subset.rfl
      (fun _ _ => Finset.filter_subset _ U) hinv0
  have hL'4 : ∀ l ∈ L', l ∈ linesWithPointsFor 4 (U' : Set ℝ²) := fun l hl =>
    OMA.R_Erdos101_erdos_101_R5.line_mem_four_of_subset hU'U
      ((Set.Finite.mem_toFinset hfin).mp (hL'L0 hl)) (htr l hl)
  have hL'card : (c ^ 2 / 8) * (U.card : ℝ) ^ 2 ≤ (L'.card : ℝ) := by
    have hτnn : (0 : ℝ) ≤ (c ^ 2 / 8) * (U.card : ℝ) := by positivity
    have hprod_nn : (0 : ℝ) ≤ (c ^ 2 / 8) * (U.card : ℝ) * (U'.card : ℝ) :=
      mul_nonneg hτnn (Nat.cast_nonneg _)
    nlinarith
  exact ⟨s0, s1, W', U', L', hs0, hs1, hW'W, hU'U, hW'card, hquad, hL'4, hL'card, hdeg⟩
