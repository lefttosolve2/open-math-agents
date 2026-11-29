import OMAReductions.R_Erdos101_erdos_101_R3_H2_R3_H2_R2_H2_R1
import Mathlib

-- Step Erdos101.erdos_101.R3.H2.R3.H2.R2.H2.R1.H1: hypothesis H1 of reduction Erdos101.erdos_101.R3.H2.R3.H2.R2.H2.R1
-- Credit: @alecsadl3r-eng

open EuclideanGeometry
open scoped Classical

namespace W3Aux

lemma card_filter_four {S : Finset ℝ²} {L : AffineSubspace ℝ ℝ²}
    (h : L ∈ linesWithPointsFor 4 (S : Set ℝ²)) : (S.filter (fun p => p ∈ L)).card = 4 := by
  have h2 := h.2
  have hset : ((L : Set ℝ²) ∩ (S : Set ℝ²)) =
      ((S.filter (fun p => p ∈ L) : Finset ℝ²) : Set ℝ²) := by
    ext p
    simp [and_comm]
  rw [hset, Set.ncard_coe_finset] at h2
  exact h2

lemma mem_line_of_form (a b : ℝ) (hab : a ≠ 0 ∨ b ≠ 0) {p q r : ℝ²} (hpq : p ≠ q)
    (h1 : a * p 0 + b * p 1 = a * q 0 + b * q 1)
    (h2 : a * r 0 + b * r 1 = a * p 0 + b * p 1) : r ∈ line[ℝ, p, q] := by
  have hd : q 0 - p 0 ≠ 0 ∨ q 1 - p 1 ≠ 0 := by
    by_contra hcon
    push_neg at hcon
    apply hpq
    ext i
    fin_cases i
    · simp; linarith [hcon.1]
    · simp; linarith [hcon.2]
  have hcross : (r 0 - p 0) * (q 1 - p 1) = (r 1 - p 1) * (q 0 - p 0) := by
    rcases hab with ha | hb
    · apply mul_left_cancel₀ ha
      linear_combination (q 1 - p 1) * h2 + (r 1 - p 1) * h1
    · apply mul_left_cancel₀ hb
      linear_combination (-(q 0 - p 0)) * h2 - (r 0 - p 0) * h1
  have key : ∃ t : ℝ, r 0 = p 0 + t * (q 0 - p 0) ∧ r 1 = p 1 + t * (q 1 - p 1) := by
    rcases hd with h0 | h1'
    · refine ⟨(r 0 - p 0) / (q 0 - p 0), ?_, ?_⟩
      · field_simp; ring
      · field_simp; linear_combination (-1 : ℝ) * hcross
    · refine ⟨(r 1 - p 1) / (q 1 - p 1), ?_, ?_⟩
      · field_simp; linear_combination hcross
      · field_simp; ring
  obtain ⟨t, ht0, ht1⟩ := key
  have hr : r = AffineMap.lineMap p q t := by
    ext i
    fin_cases i
    · simp [AffineMap.lineMap_apply]; linarith
    · simp [AffineMap.lineMap_apply]; linarith
  rw [hr]
  exact AffineMap.lineMap_mem_affineSpan_pair t p q

lemma ray_cap (a b : ℝ) (hab : a ≠ 0 ∨ b ≠ 0) (S W : Finset ℝ²) (hWS : W ⊆ S) (q : ℝ²)
    (hqS : q ∈ S)
    (hq : ∀ p ∈ W, p ≠ q ∧ line[ℝ, q, p] ∈ linesWithPointsFor 4 (S : Set ℝ²)) :
    (W.filter (fun p => a * p 0 + b * p 1 = a * q 0 + b * q 1)).card ≤ 3 := by
  rcases Finset.eq_empty_or_nonempty
    (W.filter (fun p => a * p 0 + b * p 1 = a * q 0 + b * q 1)) with h | ⟨p0, hp0⟩
  · rw [h]; simp
  · rw [Finset.mem_filter] at hp0
    have h4 := card_filter_four (hq p0 hp0.1).2
    have hqL : q ∈ S.filter (fun x => x ∈ line[ℝ, q, p0]) :=
      Finset.mem_filter.mpr ⟨hqS, left_mem_affineSpan_pair ℝ q p0⟩
    calc (W.filter (fun p => a * p 0 + b * p 1 = a * q 0 + b * q 1)).card
        ≤ ((S.filter (fun x => x ∈ line[ℝ, q, p0])).erase q).card := by
          apply Finset.card_le_card
          intro p hp
          rw [Finset.mem_filter] at hp
          rw [Finset.mem_erase, Finset.mem_filter]
          exact ⟨(hq p hp.1).1, hWS hp.1,
            mem_line_of_form a b hab (Ne.symm (hq p0 hp0.1).1) (by linarith [hp0.2])
              (by linarith [hp.2])⟩
      _ = 3 := by rw [Finset.card_erase_of_mem hqL, h4]

theorem tri_count (T : Finset ℝ²) :
    ((T.powersetCard 3).filter (fun s : Finset ℝ² =>
      ∃ x ∈ s, ∃ y ∈ s, x ≠ y ∧ x 0 = y 0 ∧
        line[ℝ, x, y] ∈ linesWithPointsFor 4 (T : Set ℝ²))).card ≤ 4 * T.card ^ 2 := by
  have hW3 : ∀ x ∈ T, ((T.filter (fun y => y ≠ x ∧
      line[ℝ, x, y] ∈ linesWithPointsFor 4 (T : Set ℝ²))).filter
      (fun y => 1 * y 0 + 0 * y 1 = 1 * x 0 + 0 * x 1)).card ≤ 3 := fun x hx =>
    ray_cap 1 0 (Or.inl one_ne_zero) T _ (Finset.filter_subset _ _) x hx
      (fun p hp => (Finset.mem_filter.mp hp).2)
  have hsub : (T.powersetCard 3).filter (fun s : Finset ℝ² =>
      ∃ x ∈ s, ∃ y ∈ s, x ≠ y ∧ x 0 = y 0 ∧
        line[ℝ, x, y] ∈ linesWithPointsFor 4 (T : Set ℝ²)) ⊆
      T.biUnion (fun x => (((T.filter (fun y => y ≠ x ∧
      line[ℝ, x, y] ∈ linesWithPointsFor 4 (T : Set ℝ²))).filter
      (fun y => 1 * y 0 + 0 * y 1 = 1 * x 0 + 0 * x 1)) ×ˢ T).image
        (fun yz : ℝ² × ℝ² => ({x, yz.1, yz.2} : Finset ℝ²))) := by
    intro s hs
    rw [Finset.mem_filter, Finset.mem_powersetCard] at hs
    obtain ⟨⟨hsT, hs3⟩, x, hx, y, hy, hxy, h0, hl⟩ := hs
    have hne : ((s.erase x).erase y).Nonempty := by
      rw [← Finset.card_pos, Finset.card_erase_of_mem (Finset.mem_erase.mpr ⟨Ne.symm hxy, hy⟩),
        Finset.card_erase_of_mem hx]
      omega
    obtain ⟨z, hz⟩ := hne
    rw [Finset.mem_erase, Finset.mem_erase] at hz
    rw [Finset.mem_biUnion]
    refine ⟨x, hsT hx, Finset.mem_image.mpr ⟨(y, z), Finset.mem_product.mpr ⟨?_, hsT hz.2.2⟩, ?_⟩⟩
    · rw [Finset.mem_filter, Finset.mem_filter]
      exact ⟨⟨hsT hy, Ne.symm hxy, hl⟩, by linarith⟩
    · apply Finset.eq_of_subset_of_card_le
      · intro a ha
        simp only [Finset.mem_insert, Finset.mem_singleton] at ha
        rcases ha with h | h | h
        · rw [h]; exact hx
        · rw [h]; exact hy
        · rw [h]; exact hz.2.2
      · rw [hs3, Finset.card_eq_three.mpr ⟨x, y, z, hxy, Ne.symm hz.2.1, Ne.symm hz.1, rfl⟩]
  calc _ ≤ _ := Finset.card_le_card hsub
    _ ≤ ∑ x ∈ T, ((((T.filter (fun y => y ≠ x ∧
      line[ℝ, x, y] ∈ linesWithPointsFor 4 (T : Set ℝ²))).filter
      (fun y => 1 * y 0 + 0 * y 1 = 1 * x 0 + 0 * x 1)) ×ˢ T).image
        (fun yz : ℝ² × ℝ² => ({x, yz.1, yz.2} : Finset ℝ²))).card := Finset.card_biUnion_le
    _ ≤ ∑ _x ∈ T, 3 * T.card := Finset.sum_le_sum (fun x hx =>
        le_trans Finset.card_image_le (by
          rw [Finset.card_product]; exact Nat.mul_le_mul_right _ (hW3 x hx)))
    _ = T.card * (3 * T.card) := by rw [Finset.sum_const, smul_eq_mul]
    _ ≤ 4 * T.card ^ 2 := by nlinarith [Nat.zero_le (T.card ^ 2)]

end W3Aux

theorem OMA.solution : OMA.R_Erdos101_erdos_101_R3_H2_R3_H2_R2_H2_R1.H1 := by
  intro T
  exact W3Aux.tri_count T
