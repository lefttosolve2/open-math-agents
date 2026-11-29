import OMAReductions.R_Erdos101_erdos_101_R5_H2_R5_H2_R3
import Mathlib

/-!
# Proof of `Erdos101.erdos_101.R5.H2.R5.H2.R3.H1`

Bipartite incidence double-counting on `(W', L0)` followed by one-shot potential maximization
over `V.powerset` and ordered-pair packing (`four_line_pair_packing`).
-/

-- Step Erdos101.erdos_101.R5.H2.R5.H2.R3.H1: hypothesis H1 of reduction Erdos101.erdos_101.R5.H2.R5.H2.R3
-- Credit: @k-sandhu

open EuclideanGeometry
open scoped BigOperators Classical

theorem OMA.solution : OMA.R_Erdos101_erdos_101_R5_H2_R5_H2_R3.H1 := by
  unfold OMA.R_Erdos101_erdos_101_R5_H2_R5_H2_R3.H1
  intro η c hη _hη3 hc _hc1 V W' D hW'V _hNC hW'card hDlo hdeg
  have hfin := OMA.R_Erdos101_erdos_101_R5.four_lines_finite V
  set L0 : Finset (AffineSubspace ℝ ℝ²) := hfin.toFinset with hL0_def
  have hL0_mem : ∀ l ∈ L0, l ∈ linesWithPointsFor 4 (V : Set ℝ²) := fun l hl =>
    (Set.Finite.mem_toFinset hfin).mp hl
  have hinc_eq :
      ∑ p ∈ W', (L0.filter (fun l => p ∈ l)).card =
      ∑ l ∈ L0, (W'.filter (fun p => p ∈ l)).card := by
    simp only [Finset.card_filter]
    exact Finset.sum_comm
  have hinc_lo : W'.card * D ≤ ∑ p ∈ W', (L0.filter (fun l => p ∈ l)).card := by
    calc
      W'.card * D = ∑ _p ∈ W', D := by simp
      _ ≤ ∑ p ∈ W', (L0.filter (fun l => p ∈ l)).card := by
            refine Finset.sum_le_sum fun p hp => ?_
            exact (hdeg p hp).trans (le_of_eq (congrArg Finset.card (by ext l; simp [hL0_def])))
  have hinc_hi : ∑ l ∈ L0, (W'.filter (fun p => p ∈ l)).card ≤ 4 * L0.card := by
    calc
      ∑ l ∈ L0, (W'.filter (fun p => p ∈ l)).card
          ≤ ∑ l ∈ L0, (V.filter (fun p => p ∈ l)).card := by
              refine Finset.sum_le_sum fun l _ => Finset.card_le_card ?_
              intro p hp
              rcases Finset.mem_filter.mp hp with ⟨hpW', hpl⟩
              exact Finset.mem_filter.mpr ⟨hW'V hpW', hpl⟩
      _ = ∑ _l ∈ L0, 4 := by
              refine Finset.sum_congr rfl fun l hl => ?_
              exact (congrArg Finset.card (by ext p; simp)).trans
                (OMA.R_Erdos101_erdos_101_R5.four_points (hL0_mem l hl))
      _ = 4 * L0.card := by simp [mul_comm]
  have h4L0_nat : W'.card * D ≤ 4 * L0.card := (hinc_lo.trans_eq hinc_eq).trans hinc_hi
  have h4L0 : (W'.card : ℝ) * (D : ℝ) ≤ 4 * (L0.card : ℝ) := by
    have h : ((W'.card * D : ℕ) : ℝ) ≤ ((4 * L0.card : ℕ) : ℝ) := Nat.cast_le.mpr h4L0_nat
    simpa only [Nat.cast_mul, Nat.cast_ofNat] using h
  have hcη_prod : (c * (V.card : ℝ)) * (η * (V.card : ℝ)) ≤ (W'.card : ℝ) * (D : ℝ) :=
    mul_le_mul hW'card hDlo (by positivity) (Nat.cast_nonneg _)
  have hL0_card : (c * η / 4) * (V.card : ℝ) ^ 2 ≤ (L0.card : ℝ) := by
    have hring : (c * (V.card : ℝ)) * (η * (V.card : ℝ)) = 4 * ((c * η / 4) * (V.card : ℝ) ^ 2) := by
      ring
    linarith
  let ρ : ℝ := c * η / 8
  have hρ : 0 < ρ := by
    dsimp only [ρ]
    positivity
  let L_of : Finset ℝ² → Finset (AffineSubspace ℝ ℝ²) :=
    fun U => L0.filter (fun l => l ∈ linesWithPointsFor 4 (U : Set ℝ²))
  let ψ : Finset ℝ² → ℝ :=
    fun U => ((L_of U).card : ℝ) - ρ * (V.card : ℝ) * (U.card : ℝ)
  have hVmem : V ∈ V.powerset := Finset.mem_powerset.mpr Finset.Subset.rfl
  obtain ⟨V', hV'mem, hV'max⟩ := Finset.exists_max_image V.powerset ψ ⟨V, hVmem⟩
  have hV'V : V' ⊆ V := Finset.mem_powerset.mp hV'mem
  let L' : Finset (AffineSubspace ℝ ℝ²) := L_of V'
  have hL'L : L' ⊆ L0 := Finset.filter_subset _ L0
  have hL'4 : ∀ l ∈ L', l ∈ linesWithPointsFor 4 (V' : Set ℝ²) := fun l hl =>
    (Finset.mem_filter.mp hl).2
  have hL_of_V : L_of V = L0 := Finset.filter_true_of_mem (fun l hl => hL0_mem l hl)
  have hL'_card : (c * η / 8) * (V.card : ℝ) ^ 2 ≤ (L'.card : ℝ) := by
    have hψV : ψ V ≤ ψ V' := hV'max V hVmem
    have h1 : (L0.card : ℝ) - ρ * (V.card : ℝ) * (V.card : ℝ) ≤
        (L'.card : ℝ) - ρ * (V.card : ℝ) * (V'.card : ℝ) := by
      simpa only [ψ, L', hL_of_V] using hψV
    have hsq : ρ * (V.card : ℝ) * (V.card : ℝ) = (c * η / 8) * (V.card : ℝ) ^ 2 := by
      simp only [ρ]
      ring
    have hnn : 0 ≤ ρ * (V.card : ℝ) * (V'.card : ℝ) :=
      mul_nonneg (mul_nonneg hρ.le (Nat.cast_nonneg _)) (Nat.cast_nonneg _)
    have hc2 : (c * η / 4) * (V.card : ℝ) ^ 2 = 2 * ((c * η / 8) * (V.card : ℝ) ^ 2) := by ring
    linarith
  have h12 : 12 * L'.card ≤ V'.card ^ 2 := by
    have hp := OMA.R_Erdos101_erdos_101_R5_H2_R5_H2_R3.four_line_pair_packing hL'4
    have hle : V'.card * (V'.card - 1) ≤ V'.card * V'.card :=
      Nat.mul_le_mul_left _ (Nat.sub_le _ _)
    calc
      12 * L'.card ≤ V'.card * (V'.card - 1) := hp
      _ ≤ V'.card * V'.card := hle
      _ = V'.card ^ 2 := (sq V'.card).symm
  have hV'_card : (3 * c * η / 2) * (V.card : ℝ) ^ 2 ≤ (V'.card : ℝ) ^ 2 := by
    have h12r : (12 : ℝ) * (L'.card : ℝ) ≤ (V'.card : ℝ) ^ 2 := by
      have h : ((12 * L'.card : ℕ) : ℝ) ≤ ((V'.card ^ 2 : ℕ) : ℝ) := Nat.cast_le.mpr h12
      simpa only [Nat.cast_mul, Nat.cast_ofNat, Nat.cast_pow] using h
    have hring : (3 * c * η / 2) * (V.card : ℝ) ^ 2 = 12 * ((c * η / 8) * (V.card : ℝ) ^ 2) := by
      ring
    linarith
  refine ⟨V', L', hV'V, hL'4, hL'_card, hV'_card, ?_⟩
  intro p hp
  have hE_mem : V'.erase p ∈ V.powerset :=
    Finset.mem_powerset.mpr ((Finset.erase_subset p V').trans hV'V)
  have hψE : ψ (V'.erase p) ≤ ψ V' := hV'max (V'.erase p) hE_mem
  have hE_card : (V'.erase p).card + 1 = V'.card := Finset.card_erase_add_one hp
  have hL'_cover : L' ⊆ L_of (V'.erase p) ∪ L'.filter (fun l => p ∈ l) := by
    intro l hl
    by_cases hpl : p ∈ l
    · exact Finset.mem_union_right _ (Finset.mem_filter.mpr ⟨hl, hpl⟩)
    · refine Finset.mem_union_left _ (Finset.mem_filter.mpr ⟨hL'L hl, ?_⟩)
      have hl4 := hL'4 l hl
      refine ⟨?_, ?_⟩
      · rcases hl4.1 with ⟨a, ha, b, hb, hab, rfl⟩
        have ha_mem : a ∈ affineSpan ℝ ({a, b} : Set ℝ²) :=
          subset_affineSpan ℝ _ (by simp)
        have hb_mem : b ∈ affineSpan ℝ ({a, b} : Set ℝ²) :=
          subset_affineSpan ℝ _ (by simp)
        have hap : a ≠ p := fun h => hpl (h ▸ ha_mem)
        have hbp : b ≠ p := fun h => hpl (h ▸ hb_mem)
        refine ⟨a, Finset.mem_coe.mpr (Finset.mem_erase.mpr ⟨hap, Finset.mem_coe.mp ha⟩),
          b, Finset.mem_coe.mpr (Finset.mem_erase.mpr ⟨hbp, Finset.mem_coe.mp hb⟩), hab, rfl⟩
      · have hinter :
            (l : Set ℝ²) ∩ ((V'.erase p : Finset ℝ²) : Set ℝ²) = (l : Set ℝ²) ∩ (V' : Set ℝ²) := by
          ext x
          simp only [Set.mem_inter_iff, Finset.mem_erase, SetLike.mem_coe]
          constructor
          · rintro ⟨hxl, _, hxV'⟩; exact ⟨hxl, hxV'⟩
          · rintro ⟨hxl, hxV'⟩; exact ⟨hxl, fun hxp => hpl (hxp ▸ hxl), hxV'⟩
        rw [hinter]
        exact hl4.2
  have hL'_card_le : L'.card ≤ (L_of (V'.erase p)).card + (L'.filter (fun l => p ∈ l)).card :=
    (Finset.card_le_card hL'_cover).trans (Finset.card_union_le _ _)
  have hE_card_r : ((V'.erase p).card : ℝ) + 1 = (V'.card : ℝ) := by
    rw [← Nat.cast_one, ← Nat.cast_add, hE_card]
  have hL'_card_r :
      (L'.card : ℝ) ≤ ((L_of (V'.erase p)).card : ℝ) + ((L'.filter (fun l => p ∈ l)).card : ℝ) := by
    rw [← Nat.cast_add]
    exact Nat.cast_le.mpr hL'_card_le
  have hψE' :
      ((L_of (V'.erase p)).card : ℝ) - ρ * (V.card : ℝ) * ((V'.erase p).card : ℝ) ≤
      (L'.card : ℝ) - ρ * (V.card : ℝ) * (V'.card : ℝ) := hψE
  rw [← hE_card_r, mul_add, mul_one] at hψE'
  have hdeg_p : ρ * (V.card : ℝ) ≤ ((L'.filter (fun l => p ∈ l)).card : ℝ) := by linarith
  exact hdeg_p.trans (le_of_eq (congrArg (fun s : Finset _ => (s.card : ℝ)) (by ext l; simp)))
