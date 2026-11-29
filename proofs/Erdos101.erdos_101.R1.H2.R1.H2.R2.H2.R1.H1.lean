import OMAReductions.R_Erdos101_erdos_101_R1_H2_R1_H2_R2_H2_R1

open EuclideanGeometry
open scoped BigOperators

namespace OMA.Erdos101Vertical

theorem mem_vertical {x y p : ℝ²} (hne : x ≠ y) (hxy : x 0 = y 0) :
    p ∈ line[ℝ, x, y] ↔ p 0 = x 0 := by
  constructor
  · intro hp
    obtain ⟨t, ht⟩ := mem_affineSpan_pair_iff_exists_lineMap_eq.mp hp
    have h0 := congrArg (fun z : ℝ² => z 0) ht
    rw [AffineMap.lineMap_apply] at h0
    change t * (y 0 - x 0) + x 0 = p 0 at h0
    rw [← hxy, sub_self, mul_zero, zero_add] at h0
    exact h0.symm
  · intro hp
    have hd : y 1 - x 1 ≠ 0 := by
      intro h
      apply hne
      ext i
      fin_cases i
      · exact hxy
      · exact (sub_eq_zero.mp h).symm
    apply mem_affineSpan_pair_iff_exists_lineMap_eq.mpr
    refine ⟨(p 1 - x 1) / (y 1 - x 1), ?_⟩
    rw [AffineMap.lineMap_apply]
    ext i
    fin_cases i
    · change (p 1 - x 1) / (y 1 - x 1) * (y 0 - x 0) + x 0 = p 0
      rw [← hxy, sub_self, mul_zero, zero_add]
      exact hp.symm
    · change (p 1 - x 1) / (y 1 - x 1) * (y 1 - x 1) + x 1 = p 1
      rw [div_mul_cancel₀ _ hd]
      ring

end OMA.Erdos101Vertical

theorem OMA.solution : OMA.R_Erdos101_erdos_101_R1_H2_R1_H2_R2_H2_R1.H1 := by
  classical
  intro S B hB
  let V := B.filter (fun L => ∃ p ∈ S, ∃ q ∈ S, p ∈ L ∧ q ∈ L ∧ p ≠ q ∧ p 0 = q 0)
  change 3 * V.card ≤ S.card ∧ ∀ p ∈ S, (V.filter (fun L => p ∈ L)).card ≤ 1
  let pts := fun L : AffineSubspace ℝ ℝ² => S.filter (fun p => p ∈ L)
  have hvertical (L : AffineSubspace ℝ ℝ²) (hL : L ∈ V) :
      ∃ x : ℝ², ∀ p : ℝ², p ∈ L ↔ p 0 = x 0 := by
    obtain ⟨hLB, p, _, q, _, hp, hq, hpq, h0⟩ := Finset.mem_filter.mp hL
    obtain ⟨x, _, y, _, z, _, _, _, _, hxy, _⟩ := hB L hLB
    have hp' : p ∈ line[ℝ, x, y] := by simpa only [hxy] using hp
    have hq' : q ∈ line[ℝ, x, y] := by simpa only [hxy] using hq
    have hspan : line[ℝ, p, q] = L :=
      (affineSpan_pair_eq_of_mem_of_mem_of_ne hp' hq' hpq).trans hxy
    refine ⟨p, fun r => ?_⟩
    rw [← hspan]
    exact OMA.Erdos101Vertical.mem_vertical hpq h0
  have hunique (L M : AffineSubspace ℝ ℝ²) (hL : L ∈ V) (hM : M ∈ V)
      (p : ℝ²) (hpL : p ∈ L) (hpM : p ∈ M) : L = M := by
    obtain ⟨x, hx⟩ := hvertical L hL
    obtain ⟨y, hy⟩ := hvertical M hM
    have he := ((hx p).mp hpL).symm.trans ((hy p).mp hpM)
    ext q
    rw [hx q, hy q, he]
  have hthree (L : AffineSubspace ℝ ℝ²) (hL : L ∈ V) : 3 ≤ (pts L).card := by
    obtain ⟨x, hx, y, hy, z, hz, hxy, hzx, hzy, hLxy, hzL⟩ :=
      hB L (Finset.mem_filter.mp hL).1
    have hxL : x ∈ L := hLxy ▸ left_mem_affineSpan_pair (k := ℝ) x y
    have hyL : y ∈ L := hLxy ▸ right_mem_affineSpan_pair (k := ℝ) x y
    have hsub : ({x, y, z} : Finset ℝ²) ⊆ pts L := by
      intro p hp
      simp only [Finset.mem_insert, Finset.mem_singleton] at hp
      rcases hp with rfl | rfl | rfl
      · exact Finset.mem_filter.mpr ⟨hx, hxL⟩
      · exact Finset.mem_filter.mpr ⟨hy, hyL⟩
      · exact Finset.mem_filter.mpr ⟨hz, hzL⟩
    simpa [hxy, Ne.symm hzx, Ne.symm hzy] using Finset.card_le_card hsub
  have hdis : (V : Set (AffineSubspace ℝ ℝ²)).PairwiseDisjoint pts := by
    intro L hL M hM hne
    apply Finset.disjoint_left.mpr
    intro p hpL hpM
    exact hne (hunique L M hL hM p (Finset.mem_filter.mp hpL).2 (Finset.mem_filter.mp hpM).2)
  have hsub : V.biUnion pts ⊆ S := by
    intro p hp
    obtain ⟨L, hL, hpL⟩ := Finset.mem_biUnion.mp hp
    exact (Finset.mem_filter.mp hpL).1
  constructor
  · calc
      3 * V.card = ∑ L ∈ V, (3 : ℕ) := by simp [Nat.mul_comm]
      _ ≤ ∑ L ∈ V, (pts L).card := Finset.sum_le_sum hthree
      _ = (V.biUnion pts).card := (Finset.card_biUnion hdis).symm
      _ ≤ S.card := Finset.card_le_card hsub
  · intro p _
    apply Finset.card_le_one.mpr
    intro L hL M hM
    exact hunique L M (Finset.mem_filter.mp hL).1 (Finset.mem_filter.mp hM).1 p
      (Finset.mem_filter.mp hL).2 (Finset.mem_filter.mp hM).2
