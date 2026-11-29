import OMAReductions.R_Erdos101_erdos_101_R1_H1_R1_H1_R1_H2_R3_H3_R1
import Mathlib

namespace OMAProof57490H1

open EuclideanGeometry
open scoped Classical

theorem main : OMA.R_Erdos101_erdos_101_R1_H1_R1_H1_R1_H2_R3_H3_R1.H1 := by
  intro η hη
  refine ⟨η / 2, by positivity, ?_⟩
  intro S T hS hT hTc
  have hn : (1 : ℝ) ≤ S.card := by exact_mod_cast Finset.card_pos.mpr hS
  set c : ℝ := η / 2 * S.card with hc
  have hc0 : 0 ≤ c := by positivity
  let V : Finset (ℝ² × ℝ² × ℝ²) → Finset ℝ² := fun X => X.biUnion (fun t => {t.1, t.2.1, t.2.2})
  let g : Finset (ℝ² × ℝ² × ℝ²) → ℝ := fun X => (X.card : ℝ) - c * (V X).card
  obtain ⟨X, hXmem, hmax⟩ := T.powerset.exists_max_image g ⟨T, Finset.mem_powerset_self T⟩
  have hXT : X ⊆ T := Finset.mem_powerset.mp hXmem
  have hVT : (V T).card ≤ S.card := by
    apply Finset.card_le_card
    intro q hq
    obtain ⟨t, ht, hqt⟩ := Finset.mem_biUnion.mp hq
    obtain ⟨h1, h2, h3⟩ := hT t ht
    simp only [Finset.mem_insert, Finset.mem_singleton] at hqt
    rcases hqt with rfl | rfl | rfl
    · exact h1
    · exact h2
    · exact h3
  have hVTR : ((V T).card : ℝ) ≤ S.card := by exact_mod_cast hVT
  have hgT : 0 < g T := by
    have h1 : c * (V T).card ≤ c * S.card := mul_le_mul_of_nonneg_left hVTR hc0
    have h2 : c * (S.card : ℝ) = η / 2 * (S.card : ℝ) ^ 2 := by rw [hc]; ring
    have h3 : 0 < η / 2 * (S.card : ℝ) ^ 2 := by positivity
    show 0 < (T.card : ℝ) - c * (V T).card
    linarith
  have hgX : g T ≤ g X := hmax T (Finset.mem_powerset_self T)
  have hXne : X.Nonempty := by
    rw [← Finset.card_pos]
    have : 0 < g X := lt_of_lt_of_le hgT hgX
    have hV0 : 0 ≤ c * ((V X).card : ℝ) := mul_nonneg hc0 (Nat.cast_nonneg _)
    have : (0 : ℝ) < X.card := by
      show (0 : ℝ) < X.card
      have : 0 < (X.card : ℝ) - c * (V X).card := this
      linarith
    exact_mod_cast this
  refine ⟨X, hXT, hXne, ?_⟩
  intro e he p hp
  by_contra hlt
  push Not at hlt
  set X' := X.filter (fun t => ¬ (p = t.1 ∨ p = t.2.1 ∨ p = t.2.2)) with hX'
  have hX'mem : X' ∈ T.powerset :=
    Finset.mem_powerset.mpr ((Finset.filter_subset _ _).trans hXT)
  have hsplit : (X.filter (fun t => p = t.1 ∨ p = t.2.1 ∨ p = t.2.2)).card + X'.card = X.card :=
    Finset.card_filter_add_card_filter_not _
  have hpV : p ∈ V X := Finset.mem_biUnion.mpr ⟨e, he, hp⟩
  have hsub : V X' ⊆ (V X).erase p := by
    intro q hq
    obtain ⟨t, ht, hqt⟩ := Finset.mem_biUnion.mp hq
    obtain ⟨htX, htp⟩ := Finset.mem_filter.mp ht
    refine Finset.mem_erase.mpr ⟨?_, Finset.mem_biUnion.mpr ⟨t, htX, hqt⟩⟩
    rintro rfl
    simp only [Finset.mem_insert, Finset.mem_singleton] at hqt
    exact htp hqt
  have hVc : (V X').card + 1 ≤ (V X).card := by
    have := Finset.card_le_card hsub
    rw [Finset.card_erase_of_mem hpV] at this
    have : 0 < (V X).card := Finset.card_pos.mpr ⟨p, hpV⟩
    omega
  have hVcR : ((V X').card : ℝ) + 1 ≤ (V X).card := by exact_mod_cast hVc
  have hsplitR : ((X.filter (fun t => p = t.1 ∨ p = t.2.1 ∨ p = t.2.2)).card : ℝ) + X'.card =
      X.card := by exact_mod_cast hsplit
  have hgX' : g X' ≤ g X := hmax X' hX'mem
  have hm : c * (((V X').card : ℝ) + 1) ≤ c * (V X).card := mul_le_mul_of_nonneg_left hVcR hc0
  have hgX'' : (X'.card : ℝ) - c * (V X').card ≤ (X.card : ℝ) - c * (V X).card := hgX'
  nlinarith

end OMAProof57490H1

theorem OMA.solution : OMA.R_Erdos101_erdos_101_R1_H1_R1_H1_R1_H2_R3_H3_R1.H1 := OMAProof57490H1.main
