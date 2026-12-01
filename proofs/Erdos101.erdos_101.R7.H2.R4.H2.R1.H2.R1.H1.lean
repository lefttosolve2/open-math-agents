import OMAReductions.R_Erdos101_erdos_101_R7_H2_R4_H2_R1_H2_R1

/-! Count ordered pairs of triangles in each base fiber. -/

open EuclideanGeometry Finset
open scoped Classical

theorem OMA.solution : OMA.R_Erdos101_erdos_101_R7_H2_R4_H2_R1_H2_R1.H1 := by
  classical
  intro U B D T hB hD hT
  let bases := U ×ˢ U
  let fiber (b : ℝ² × ℝ²) := T.filter fun t => t.2 = b
  let pairs := (T ×ˢ T).filter fun z => z.1.2 = z.2.2
  have supports (t) (ht : t ∈ T) : t.2 ∈ bases := by
    obtain ⟨hb, hd⟩ := mem_product.mp (hT t ht)
    exact mem_product.mpr ⟨hB hb, hD hd⟩
  have total : T.card = ∑ b ∈ bases, (fiber b).card :=
    card_eq_sum_card_fiberwise supports
  have pairSupports (z) (hz : z ∈ pairs) : z.1.2 ∈ bases :=
    supports _ (mem_product.mp (mem_filter.mp hz).1).1
  have moment : pairs.card = ∑ b ∈ bases, (fiber b).card ^ 2 := by
    rw [card_eq_sum_card_fiberwise pairSupports]
    apply sum_congr rfl
    intro b _
    rw [pow_two, ← card_product]
    congr 1
    ext z
    simp only [pairs, fiber, mem_filter, mem_product]
    grind
  have cs := sq_sum_le_card_mul_sum_sq (s := bases) (f := fun b => (fiber b).card)
  rw [← total, ← moment] at cs
  simpa only [bases, card_product, ← pow_two, Nat.cast_pow] using
    (show (T.card : ℝ) ^ 2 ≤ (bases.card : ℝ) * pairs.card by exact_mod_cast cs)
