import OMAReductions.R_Erdos101_erdos_101_R3_H2_R2_H2_R3_H2_R2_H2_R2
import Mathlib

-- Step Erdos101.erdos_101.R3.H2.R2.H2.R3.H2.R2.H2.R2.H1: hypothesis H1 of reduction Erdos101.erdos_101.R3.H2.R2.H2.R3.H2.R2.H2.R2
-- Credit: @k-sandhu
-- Potential maximizer psi(U) = 2 * m * |L(U)| - |T| * |U| over subsets U of T.

open EuclideanGeometry Finset
open scoped Classical

theorem OMA.solution : OMA.R_Erdos101_erdos_101_R3_H2_R2_H2_R3_H2_R2_H2_R2.H1 := by
  unfold OMA.R_Erdos101_erdos_101_R3_H2_R2_H2_R3_H2_R2_H2_R2.H1
  intro m hm T A hA hTA
  let Lf : Finset ℝ² → Finset (AffineSubspace ℝ ℝ²) :=
    fun U => A.filter (fun l => l ∈ linesWithPointsFor 4 (U : Set ℝ²))
  let ψ : Finset ℝ² → ℤ :=
    fun U => 2 * (m : ℤ) * ((Lf U).card : ℤ) - (T.card : ℤ) * (U.card : ℤ)
  have hTmem : T ∈ T.powerset := Finset.mem_powerset.mpr Subset.rfl
  obtain ⟨U, hUmem, hUmax⟩ := Finset.exists_max_image T.powerset ψ ⟨T, hTmem⟩
  have hUT : U ⊆ T := Finset.mem_powerset.mp hUmem
  let L : Finset (AffineSubspace ℝ ℝ²) := Lf U
  have hLA : L ⊆ A := Finset.filter_subset _ A
  have hL4 : ∀ l ∈ L, l ∈ linesWithPointsFor 4 (U : Set ℝ²) := fun l hl =>
    (Finset.mem_filter.mp hl).2
  have hLfT : Lf T = A := Finset.filter_true_of_mem (fun l hl => hA l hl)
  have hψT_le : ψ T ≤ ψ U := hUmax T hTmem
  have hTL : T.card ^ 2 ≤ 2 * m * L.card := by
    have h1 : 2 * (m : ℤ) * (A.card : ℤ) - (T.card : ℤ) * (T.card : ℤ) ≤
        2 * (m : ℤ) * (L.card : ℤ) - (T.card : ℤ) * (U.card : ℤ) := by
      simpa only [ψ, L, hLfT] using hψT_le
    have hTAz : (T.card : ℤ) ^ 2 ≤ (m : ℤ) * (A.card : ℤ) := by exact_mod_cast hTA
    have hnonneg : (0 : ℤ) ≤ (T.card : ℤ) * (U.card : ℤ) := by positivity
    have h2 : (T.card : ℤ) ^ 2 ≤ 2 * (m : ℤ) * (L.card : ℤ) := by nlinarith
    exact_mod_cast h2
  have hL_le : L.card ≤ U.card ^ 2 := by
    have hL_sub :
        L ⊆ (U ×ˢ U).image (fun xy : ℝ² × ℝ² => affineSpan ℝ ({xy.1, xy.2} : Set ℝ²)) := by
      intro l hl
      have hl4 := hL4 l hl
      rcases hl4.1 with ⟨a, ha, b, hb, _, rfl⟩
      exact Finset.mem_image.mpr
        ⟨(a, b), Finset.mem_product.mpr ⟨Finset.mem_coe.mp ha, Finset.mem_coe.mp hb⟩, rfl⟩
    calc L.card
        ≤ ((U ×ˢ U).image (fun xy : ℝ² × ℝ² => affineSpan ℝ ({xy.1, xy.2} : Set ℝ²))).card :=
          Finset.card_le_card hL_sub
      _ ≤ (U ×ˢ U).card := Finset.card_image_le
      _ = U.card * U.card := Finset.card_product U U
      _ = U.card ^ 2 := (sq U.card).symm
  have hTU : T.card ≤ 2 * m * U.card := by
    have h2m : 2 * m ≤ (2 * m) * (2 * m) := Nat.le_mul_of_pos_left (2 * m) (by omega)
    have hsq : T.card ^ 2 ≤ (2 * m * U.card) ^ 2 := by
      calc T.card ^ 2 ≤ 2 * m * L.card := hTL
        _ ≤ 2 * m * U.card ^ 2 := Nat.mul_le_mul_left (2 * m) hL_le
        _ ≤ (2 * m) * (2 * m) * U.card ^ 2 := Nat.mul_le_mul_right (U.card ^ 2) h2m
        _ = (2 * m * U.card) ^ 2 := by ring
    by_contra hlt
    have hlt' : 2 * m * U.card < T.card := Nat.lt_of_not_ge hlt
    rw [sq, sq] at hsq
    have hle1 : (2 * m * U.card) * (2 * m * U.card) ≤ (2 * m * U.card) * T.card :=
      Nat.mul_le_mul_left _ (Nat.le_of_lt hlt')
    have hlt2 : (2 * m * U.card) * T.card < T.card * T.card :=
      Nat.mul_lt_mul_of_pos_right hlt' (by omega)
    omega
  have hdeg : ∀ p ∈ U, T.card ≤ 2 * m * (L.filter (p ∈ ·)).card := by
    intro p hp
    have hE_mem : U.erase p ∈ T.powerset :=
      Finset.mem_powerset.mpr ((Finset.erase_subset p U).trans hUT)
    have hψE : ψ (U.erase p) ≤ ψ U := hUmax (U.erase p) hE_mem
    have hE_card : (U.erase p).card + 1 = U.card := Finset.card_erase_add_one hp
    have hL_cover : L ⊆ Lf (U.erase p) ∪ L.filter (p ∈ ·) := by
      intro l hl
      by_cases hpl : p ∈ l
      · exact Finset.mem_union_right _ (Finset.mem_filter.mpr ⟨hl, hpl⟩)
      · refine Finset.mem_union_left _ (Finset.mem_filter.mpr ⟨hLA hl, ?_⟩)
        have hl4 := hL4 l hl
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
              (l : Set ℝ²) ∩ ((U.erase p : Finset ℝ²) : Set ℝ²) = (l : Set ℝ²) ∩ (U : Set ℝ²) := by
            ext x
            simp only [Set.mem_inter_iff, Finset.mem_erase, SetLike.mem_coe]
            constructor
            · rintro ⟨hxl, _, hxU⟩; exact ⟨hxl, hxU⟩
            · rintro ⟨hxl, hxU⟩; exact ⟨hxl, fun hxp => hpl (hxp ▸ hxl), hxU⟩
          rw [hinter]
          exact hl4.2
    have hL_card_le : L.card ≤ (Lf (U.erase p)).card + (L.filter (p ∈ ·)).card :=
      (Finset.card_le_card hL_cover).trans (Finset.card_union_le _ _)
    have hstep1 :
        2 * (m : ℤ) * ((Lf (U.erase p)).card : ℤ) - (T.card : ℤ) * ((U.erase p).card : ℤ) ≤
        2 * (m : ℤ) * (L.card : ℤ) - (T.card : ℤ) * (U.card : ℤ) := hψE
    have hE_card_z : ((U.erase p).card : ℤ) + 1 = (U.card : ℤ) := by exact_mod_cast hE_card
    have hL_card_z :
        (L.card : ℤ) ≤ ((Lf (U.erase p)).card : ℤ) + ((L.filter (p ∈ ·)).card : ℤ) := by
      exact_mod_cast hL_card_le
    have hdiff : (T.card : ℤ) ≤ 2 * (m : ℤ) * ((L.card : ℤ) - ((Lf (U.erase p)).card : ℤ)) := by
      rw [← hE_card_z] at hstep1
      linarith
    have hmul_le :
        2 * (m : ℤ) * ((L.card : ℤ) - ((Lf (U.erase p)).card : ℤ)) ≤
        2 * (m : ℤ) * ((L.filter (p ∈ ·)).card : ℤ) :=
      mul_le_mul_of_nonneg_left (by linarith) (by positivity)
    have hfinal : (T.card : ℤ) ≤ 2 * (m : ℤ) * ((L.filter (p ∈ ·)).card : ℤ) :=
      hdiff.trans hmul_le
    exact_mod_cast hfinal
  exact ⟨U, L, hUT, hLA, hTU, hTL, hL4, hdeg⟩
