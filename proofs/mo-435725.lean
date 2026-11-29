import OMAStatements.S_mo_435725

open scoped BigOperators

theorem OMA.solution : type_of% @OMA.S_mo_435725.main := by
  classical
  intro V _ D hD p hp U u v hgap σ hσ
  let r (x : V) : ℝ := D x (σ x) - p x - p (σ x)
  have hr (x : V) : 0 ≤ r x := by
    dsimp [r]
    linarith only [hp x (σ x)]
  have he : (∑ x, r x) = (∑ x, D x (σ x)) - 2*(∑ x, p x) := by
    unfold r
    simp only [Finset.sum_sub_distrib]
    rw [Equiv.sum_comp σ p]
    ring
  have hb (x : V) : r x ≤ U - 2 * (∑ y, p y) := by
    have ht : r x ≤ ∑ y, r y := Finset.single_le_sum (fun y _ => hr y) (Finset.mem_univ x)
    linarith
  constructor
  · intro h
    have ht := hb u
    dsimp [r] at ht
    rw [h] at ht
    linarith
  · intro h
    have ht := hb v
    dsimp [r] at ht
    rw [h, hD v u] at ht
    linarith