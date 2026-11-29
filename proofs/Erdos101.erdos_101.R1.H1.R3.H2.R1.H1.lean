import OMAReductions.R_Erdos101_erdos_101_R1_H1_R3_H2_R1
import Mathlib

/-! Insert each focal point into its vertical fiber before counting the four-point line. -/

open EuclideanGeometry Finset
open scoped Classical

private theorem vertical_member {q p u : ℝ²} (pq : p ≠ q)
    (same : p 0 = q 0) (u0 : u 0 = q 0) : u ∈ line[ℝ, q, p] := by
  have nonzero : p 1-q 1 ≠ 0 := by
    intro zero
    apply pq
    ext i
    fin_cases i
    · exact same
    · exact sub_eq_zero.mp zero
  apply mem_affineSpan_pair_iff_exists_lineMap_eq.mpr
  refine ⟨(u 1-q 1)/(p 1-q 1), ?_⟩
  ext i
  change (u 1-q 1)/(p 1-q 1) * (p i-q i)+q i = u i
  fin_cases i
  · change (u 1-q 1)/(p 1-q 1) * (p 0-q 0)+q 0 = u 0
    rw [same, sub_self, mul_zero, zero_add, u0]
  · change (u 1-q 1)/(p 1-q 1) * (p 1-q 1)+q 1 = u 1
    rw [div_mul_cancel₀ _ nonzero]
    ring

private theorem focal_fiber_le_three {S W : Finset ℝ²} (sub : W ⊆ S)
    {q : ℝ²} (qS : q ∈ S) (qW : q ∉ W)
    (four : ∀ p ∈ W, line[ℝ, q, p] ∈ linesWithPointsFor 4 (S : Set ℝ²)) :
    (W.filter (fun p => p 0 = q 0)).card ≤ 3 := by
  let F := W.filter (fun p => p 0 = q 0)
  by_contra! tooMany
  change 3 < F.card at tooMany
  obtain ⟨p, hp⟩ : F.Nonempty := card_pos.mp (by omega)
  obtain ⟨pW, p0⟩ := mem_filter.mp hp
  have pq : p ≠ q := fun h => qW (h ▸ pW)
  let L := S.filter (fun u => u ∈ line[ℝ,q,p])
  have Lsize : L.card = 4 := by
    have shape : (L : Set ℝ²) = (line[ℝ,q,p] : Set ℝ²) ∩ S := by
      ext u
      simp [L, and_comm]
    rw [← Set.ncard_coe_finset, shape]
    exact (four p pW).2
  have contained : insert q F ⊆ L := by
    intro u h
    rcases mem_insert.mp h with same | h
    · subst u
      exact mem_filter.mpr ⟨qS, left_mem_affineSpan_pair ℝ q p⟩
    · obtain ⟨uW,u0⟩ := mem_filter.mp h
      exact mem_filter.mpr ⟨sub uW, vertical_member pq p0 u0⟩
  have distinct : q ∉ F := fun h => qW (mem_filter.mp h).1
  have cardinal := card_le_card contained
  rw [card_insert_of_notMem distinct, Lsize] at cardinal
  omega

theorem OMA.solution : OMA.R_Erdos101_erdos_101_R1_H1_R3_H2_R1.H1 := by
  intro S W sub _ q1 q2 q3 q1S q2S q3S _ property
  have q1W : q1 ∉ W := fun h => (property q1 h).1 (left_mem_affineSpan_pair ℝ q1 q2)
  have q2W : q2 ∉ W := fun h => (property q2 h).1 (right_mem_affineSpan_pair ℝ q1 q2)
  have q3W : q3 ∉ W := fun h => (property q3 h).2.1 (right_mem_affineSpan_pair ℝ q2 q3)
  have h1 := focal_fiber_le_three sub q1S q1W (fun p h => (property p h).2.2.2.1)
  have h2 := focal_fiber_le_three sub q2S q2W (fun p h => (property p h).2.2.2.2.1)
  have h3 := focal_fiber_le_three sub q3S q3W (fun p h => (property p h).2.2.2.2.2)
  rw [Finset.filter_or, Finset.filter_or]
  have union := Finset.card_union_le (W.filter (fun p => p 0=q2 0)) (W.filter (fun p => p 0=q3 0))
  exact (Finset.card_union_le _ _).trans (by omega)
