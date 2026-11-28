import OMAReductions.R_Erdos101_erdos_101_R2_H1_R1_H1_R1_H2_R1

/-! A balanced rectangle preserves a scalar given by the two stars at the pivot. -/

open EuclideanGeometry

private lemma invariantClosure {α β : Type*} {E : α → α → Prop} (f : α → β)
    (edge : ∀ x y, E x y → f x = f y) {x y : α} (h : Relation.EqvGen E x y) :
    f x = f y := by
  induction h with
  | rel a b hab => exact edge a b hab
  | refl => rfl
  | symm _ _ _ ih => exact ih.symm
  | trans _ _ _ _ _ ih₁ ih₂ => exact ih₁.trans ih₂

theorem OMA.solution : OMA.R_Erdos101_erdos_101_R2_H1_R1_H1_R1_H2_R1.H2 := by
  intro g c u v x i j h
  let w (z : ℝ²) : ℝˣ := if c z = 0 then g z v else g u v / g u z
  have conserved := invariantClosure (fun p : ℝ² × ℝˣ => p.2 * w p.1) (E := fun p q =>
    c p.1 = 0 ∧ c q.1 = 1 ∧ g p.1 q.1 * g u v = g p.1 v * g u q.1 ∧
      g p.1 q.1 = q.2 / p.2) (fun p q e => ?_) h
  · exact mul_right_cancel conserved
  · obtain ⟨hp,hq,rectangle,ratio⟩ := e
    have hn : c q.1 ≠ 0 := by rw [hq]; decide
    simp only [w, if_pos hp, if_neg hn]
    rw [← eq_div_iff_mul_eq'.mp ratio]
    calc
      p.2 * g p.1 v = p.2 * ((g p.1 v * g u q.1) / g u q.1) := by simp
      _ = _ := by rw [← rectangle]; simp only [div_eq_mul_inv]; ac_rfl
