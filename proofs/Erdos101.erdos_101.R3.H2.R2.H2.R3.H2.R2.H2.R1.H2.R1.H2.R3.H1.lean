import OMAReductions.R_Erdos101_erdos_101_R3_H2_R2_H2_R3_H2_R2_H2_R1_H2_R1_H2_R3

open EuclideanGeometry Finset
open scoped EuclideanGeometry Classical

lemma lineChar (m : ℝ) (a b : ℝ²) (hab : a ≠ b) (hf : b 1 - m * b 0 = a 1 - m * a 0) (y : ℝ²) :
    y ∈ affineSpan ℝ {a, b} ↔ y 1 - m * y 0 = a 1 - m * a 0 := by
  have hb0 : b 0 ≠ a 0 := by
    intro h
    apply hab
    ext i; fin_cases i
    · simp [h]
    · simp; rw [h] at hf; nlinarith
  constructor
  · intro hy
    obtain ⟨t, rfl⟩ := (mem_affineSpan_pair_iff_exists_lineMap_eq).mp hy
    simp [AffineMap.lineMap_apply]
    linear_combination t * hf
  · intro hy
    rw [mem_affineSpan_pair_iff_exists_lineMap_eq]
    refine ⟨(y 0 - a 0) / (b 0 - a 0), ?_⟩
    have hne : b 0 - a 0 ≠ 0 := sub_ne_zero.mpr hb0
    ext i; fin_cases i
    · simp [AffineMap.lineMap_apply]
      field_simp
      ring
    · simp [AffineMap.lineMap_apply]
      field_simp
      linear_combination (y 0 - a 0) * hf - (b 0 - a 0) * hy

lemma slopeLines (m : ℝ) (S : Finset ℝ²) (A : Finset (AffineSubspace ℝ ℝ²))
    (hA : ∀ L ∈ A, L ∈ linesWithPointsFor 4 (S : Set ℝ²)) :
    4 * (A.filter (fun L => ∃ p ∈ S, ∃ q ∈ S, p ∈ L ∧ q ∈ L ∧ p ≠ q ∧
      p 1 - m * p 0 = q 1 - m * q 0)).card ≤ S.card := by
  set F := A.filter (fun L => ∃ p ∈ S, ∃ q ∈ S, p ∈ L ∧ q ∈ L ∧ p ≠ q ∧
      p 1 - m * p 0 = q 1 - m * q 0) with hF
  -- characterisation of each line in F
  have key : ∀ L ∈ F, ∃ c : ℝ, ∀ y, y ∈ L ↔ y 1 - m * y 0 = c := by
    intro L hL
    obtain ⟨hLA, p, hp, q, hq, hpL, hqL, hpq, hfpq⟩ := Finset.mem_filter.mp hL
    obtain ⟨⟨a, ha, b, hb, hab, rfl⟩, -⟩ := hA L hLA
    obtain ⟨r, hr⟩ := (mem_affineSpan_pair_iff_exists_lineMap_eq).mp hpL
    obtain ⟨s, hs⟩ := (mem_affineSpan_pair_iff_exists_lineMap_eq).mp hqL
    have hrs : r ≠ s := by
      rintro rfl
      exact hpq (hr.symm.trans hs)
    have hfab : b 1 - m * b 0 = a 1 - m * a 0 := by
      rw [← hr, ← hs] at hfpq
      simp [AffineMap.lineMap_apply] at hfpq
      have : (r - s) * ((b 1 - m * b 0) - (a 1 - m * a 0)) = 0 := by nlinarith
      rcases mul_eq_zero.mp this with h | h
      · exact absurd (sub_eq_zero.mp h) hrs
      · linarith
    exact ⟨a 1 - m * a 0, lineChar m a b hab hfab⟩
  have hcard : ∀ L ∈ F, (S.filter (fun p => p ∈ L)).card = 4 := by
    intro L hL
    obtain ⟨hLA, -⟩ := Finset.mem_filter.mp hL
    have h := (hA L hLA).2
    have he : ((S.filter (fun p => p ∈ L) : Finset ℝ²) : Set ℝ²) = (L : Set ℝ²) ∩ (S : Set ℝ²) := by
      ext p; simp [and_comm]
    rw [← Set.ncard_coe_finset, he]
    exact h
  have hdisj : ∀ L ∈ F, ∀ L' ∈ F, L ≠ L' →
      Disjoint (S.filter (fun p => p ∈ L)) (S.filter (fun p => p ∈ L')) := by
    intro L hL L' hL' hne
    rw [Finset.disjoint_left]
    intro x hx hx'
    obtain ⟨c, hc⟩ := key L hL
    obtain ⟨c', hc'⟩ := key L' hL'
    have h1 := (hc x).mp (Finset.mem_filter.mp hx).2
    have h2 := (hc' x).mp (Finset.mem_filter.mp hx').2
    apply hne
    ext y
    have hcc : c = c' := h1.symm.trans h2
    subst hcc
    rw [hc y, hc' y]
  calc 4 * F.card = ∑ L ∈ F, (S.filter (fun p => p ∈ L)).card := by
        rw [Finset.sum_congr rfl hcard]; simp [mul_comm]
    _ = (F.biUnion (fun L => S.filter (fun p => p ∈ L))).card :=
        (Finset.card_biUnion hdisj).symm
    _ ≤ S.card := Finset.card_le_card (Finset.biUnion_subset.mpr (fun L _ => Finset.filter_subset _ _))


theorem OMA.solution : OMA.R_Erdos101_erdos_101_R3_H2_R2_H2_R3_H2_R2_H2_R1_H2_R1_H2_R3.H1 :=
  fun S A hA => ⟨slopeLines 2 S A hA, slopeLines (-2) S A hA⟩
