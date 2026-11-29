import OMAReductions.R_Erdos101_erdos_101_R3_H2_R1_H2_R1_H2_R3

-- Step Erdos101.erdos_101.R3.H2.R1.H2.R1.H2.R3.H1: hypothesis H1 of reduction Erdos101.erdos_101.R1.H2.R3_H2_R1_H2_R3
-- Credit: @heftystepon123-bit

namespace Erdos101LineIncidence

open EuclideanGeometry Finset
open scoped Classical

private lemma affineSpan_pair_eq_of_mem {a b p q : ℝ²} (hpq : p ≠ q) (hab : a ≠ b)
    (ha : a ∈ affineSpan ℝ ({p, q} : Set ℝ²)) (hb : b ∈ affineSpan ℝ ({p, q} : Set ℝ²)) :
    affineSpan ℝ ({a, b} : Set ℝ²) = affineSpan ℝ ({p, q} : Set ℝ²) := by
  have hle : affineSpan ℝ ({a, b} : Set ℝ²) ≤ affineSpan ℝ ({p, q} : Set ℝ²) := by
    rw [affineSpan_le]
    intro x hx
    rcases hx with rfl | rfl
    · exact ha
    · exact hb
  have hdir_le : (affineSpan ℝ ({a, b} : Set ℝ²)).direction ≤
      (affineSpan ℝ ({p, q} : Set ℝ²)).direction :=
    AffineSubspace.direction_le hle
  have hfin1 : Module.finrank ℝ (affineSpan ℝ ({a, b} : Set ℝ²)).direction = 1 := by
    rw [direction_affineSpan, vectorSpan_pair]
    exact finrank_span_singleton (vsub_ne_zero.mpr hab)
  have hfin2 : Module.finrank ℝ (affineSpan ℝ ({p, q} : Set ℝ²)).direction = 1 := by
    rw [direction_affineSpan, vectorSpan_pair]
    exact finrank_span_singleton (vsub_ne_zero.mpr hpq)
  have hdir_eq : (affineSpan ℝ ({a, b} : Set ℝ²)).direction =
      (affineSpan ℝ ({p, q} : Set ℝ²)).direction :=
    Submodule.eq_of_le_of_finrank_eq hdir_le (hfin1.trans hfin2.symm)
  refine le_antisymm hle fun x hx => ?_
  have hmem : x -ᵥ a ∈ (affineSpan ℝ ({a, b} : Set ℝ²)).direction := by
    rw [hdir_eq]
    exact AffineSubspace.vsub_mem_direction hx ha
  simpa [vsub_vadd] using
    AffineSubspace.vadd_mem_of_mem_direction hmem
      (subset_affineSpan ℝ ({a, b} : Set ℝ²) (Set.mem_insert a {b}))

end Erdos101LineIncidence

open EuclideanGeometry in
theorem OMA.solution : OMA.R_Erdos101_erdos_101_R3_H2_R1_H2_R1_H2_R3.H1 := by
  classical
  intro T B L4 hL4
  let F := L4.filter (fun L => ∃ b ∈ B, b ∈ L)
  have hex : ∀ L ∈ F, ∃ bt : ℝ² × ℝ², bt.1 ∈ B ∧ bt.2 ∈ T ∧ bt.1 ≠ bt.2 ∧
      bt.1 ∈ L ∧ bt.2 ∈ L ∧ affineSpan ℝ ({bt.1, bt.2} : Set ℝ²) = L := by
    intro L hLF
    obtain ⟨hLL4, b, hbB, hbL⟩ := Finset.mem_filter.mp hLF
    have hline := hL4 L hLL4
    obtain ⟨p, _, q, _, hpq, hLpq⟩ := hline.1
    have hset : ((T.filter (fun z => z ∈ L) : Finset ℝ²) : Set ℝ²) =
        (L : Set ℝ²) ∩ (T : Set ℝ²) := by
      ext x
      simp [and_comm]
    have hcard4 : (T.filter (fun z => z ∈ L)).card = 4 := by
      have hnc := hline.2
      rw [← hset, Set.ncard_coe_finset] at hnc
      exact hnc
    have herase : 0 < ((T.filter (fun z => z ∈ L)).erase b).card := by
      have := Finset.card_erase_le (s := T.filter (fun z => z ∈ L)) (a := b)
      by_cases hmem : b ∈ T.filter (fun z => z ∈ L)
      · rw [Finset.card_erase_of_mem hmem, hcard4]; omega
      · rw [Finset.erase_eq_of_notMem hmem, hcard4]; omega
    obtain ⟨t, ht⟩ := Finset.card_pos.mp herase
    obtain ⟨htb, htF⟩ := Finset.mem_erase.mp ht
    obtain ⟨htT, htL⟩ := Finset.mem_filter.mp htF
    refine ⟨(b, t), hbB, htT, Ne.symm htb, hbL, htL, ?_⟩
    rw [← hLpq] at hbL htL ⊢
    exact Erdos101LineIncidence.affineSpan_pair_eq_of_mem hpq (Ne.symm htb) hbL htL
  let f : AffineSubspace ℝ ℝ² → ℝ² × ℝ² := fun L =>
    if h : L ∈ F then (hex L h).choose else (0, 0)
  have hf_maps : ∀ L ∈ F, f L ∈ B ×ˢ T := by
    intro L hLF
    simp only [f, dif_pos hLF]
    have hspec := (hex L hLF).choose_spec
    exact Finset.mem_product.mpr ⟨hspec.1, hspec.2.1⟩
  have hf_inj : Set.InjOn f (F : Set (AffineSubspace ℝ ℝ²)) := by
    intro L1 hL1 L2 hL2 heq
    have h1 : L1 ∈ F := hL1
    have h2 : L2 ∈ F := hL2
    simp only [f, dif_pos h1, dif_pos h2] at heq
    have hs1 := (hex L1 h1).choose_spec.2.2.2.2.2
    have hs2 := (hex L2 h2).choose_spec.2.2.2.2.2
    rw [← hs1, ← hs2, heq]
  have hle := Finset.card_le_card_of_injOn f hf_maps hf_inj
  simpa only [Finset.card_product] using hle
