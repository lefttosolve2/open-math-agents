import OMAReductions.R_Erdos101_erdos_101_R3_H2_R8_H2_R1_H2_R2

/-! A line cover and two finite Cauchy–Schwarz bounds count ordered rectangles. -/

open EuclideanGeometry Finset
open scoped Classical

private lemma line_eq_of_mem_linesWithPointsFor {S : Set ℝ²} {L : AffineSubspace ℝ ℝ²}
    (hL : L ∈ linesWithPointsFor 4 S) {a b : ℝ²} (ha : a ∈ L) (hb : b ∈ L) (hab : a ≠ b) :
    line[ℝ, a, b] = L := by
  obtain ⟨⟨p, _, q, _, hpq, rfl⟩, _⟩ := hL
  have hfinL : Module.finrank ℝ (line[ℝ, p, q]).direction = 1 := by
    rw [direction_affineSpan, vectorSpan_pair]
    exact finrank_span_singleton (vsub_ne_zero.mpr hpq)
  have hfinab : Module.finrank ℝ (line[ℝ, a, b]).direction = 1 := by
    rw [direction_affineSpan, vectorSpan_pair]
    exact finrank_span_singleton (vsub_ne_zero.mpr hab)
  apply (AffineSubspace.eq_iff_direction_eq_of_mem (left_mem_affineSpan_pair ℝ a b) ha).mpr
  apply Submodule.eq_of_le_of_finrank_eq
  · exact AffineSubspace.direction_le (affineSpan_pair_le_of_mem_of_mem ha hb)
  · exact hfinab.trans hfinL.symm

private lemma filter_count {α : Type*} (s : Finset α) (p : α → Prop) [DecidablePred p] :
    (s.filter p).card = ∑ x ∈ s, (if p x then 1 else 0 : ℕ) := by
  simpa using (sum_boole (R := ℕ) p s).symm

theorem OMA.solution : OMA.R_Erdos101_erdos_101_R3_H2_R8_H2_R1_H2_R2.H1 := by
  classical
  intro T U hu hd F hf R hr
  let E := (U 0 ×ˢ U 1).filter fun p => R p.1 p.2
  have cover : F ⊆ E.image (fun p => line[ℝ, p.1, p.2]) := by
    intro L hL
    obtain ⟨x, hx, hxL⟩ := (hf L hL).2 0
    obtain ⟨y, hy, hyL⟩ := (hf L hL).2 1
    refine mem_image.mpr ⟨(x,y), mem_filter.mpr ⟨mem_product.mpr ⟨hx,hy⟩,
      (hr x hx y hy).2 ⟨L,hL,hxL,hyL⟩⟩, ?_⟩
    exact line_eq_of_mem_linesWithPointsFor (hf L hL).1 hxL hyL
      (show x ≠ y from fun e => disjoint_left.mp hd hx (e.symm ▸ hy))
  let d := fun y => ((U 0).filter fun x => R x y).card
  let c := fun p : ℝ² × ℝ² => ((U 1).filter fun y => R p.1 y ∧ R p.2 y).card
  have edges : E.card = ∑ y ∈ U 1, d y := by
    simp only [E, d, filter_count, sum_product]
    exact sum_comm
  have pairs : ∑ y ∈ U 1, (d y)^2 = ∑ p ∈ U 0 ×ˢ U 0, c p := by
    calc
      _ = ∑ y ∈ U 1, ((U 0 ×ˢ U 0).filter fun p => R p.1 y ∧ R p.2 y).card := by
        apply sum_congr rfl
        intro y _
        simp only [d, sq, ← card_product]
        apply congrArg Finset.card
        ext p
        simp [d, mem_product, and_assoc, and_left_comm, and_comm]
      _ = _ := by
        simp only [c, filter_count]
        exact sum_comm
  have h := sq_sum_le_card_mul_sum_sq (s := U 1) (f := d)
  rw [← edges, pairs] at h
  have k := sq_sum_le_card_mul_sum_sq (s := U 0 ×ˢ U 0) (f := c)
  rw [card_product] at k
  have he := (card_le_card cover).trans card_image_le
  have a := card_le_card (hu 0)
  have b := card_le_card (hu 1)
  calc
    F.card ^ 4 ≤ (E.card ^ 2)^2 := by rw [← pow_mul]; exact Nat.pow_le_pow_left he 4
    _ ≤ _ := Nat.pow_le_pow_left h 2
    _ = _ := mul_pow _ _ _
    _ ≤ (U 1).card ^ 2 * (((U 0).card * (U 0).card) * ∑ p ∈ U 0 ×ˢ U 0, c p ^ 2) :=
      Nat.mul_le_mul_left _ k
    _ ≤ T.card ^ 2 * ((T.card * T.card) * ∑ p ∈ U 0 ×ˢ U 0, c p ^ 2) := by gcongr
    _ = _ := by change _ = T.card ^ 4 * ∑ p ∈ U 0 ×ˢ U 0, c p ^ 2; ring
