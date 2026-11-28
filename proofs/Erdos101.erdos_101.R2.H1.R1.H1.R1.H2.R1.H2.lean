import OMAReductions.R_Erdos101_erdos_101_R2_H1_R1_H1_R1_H2_R1

-- Step Erdos101.erdos_101.R2.H1.R1.H1.R1.H2.R1.H2: hypothesis H2 of reduction Erdos101.erdos_101.R2.H1.R1.H1.R1.H2.R1
-- Credit: @weed1231
-- The relation only joins a point of colour 0 to a point of colour 1, and across such an edge the
-- rectangle identity makes  p.2 * g p.1 v / g u v  (colour 0) equal to  q.2 / g u q.1  (colour 1).
-- This quantity is therefore constant on every equivalence class, and it determines the unit.

open EuclideanGeometry

namespace OMA.Potential

/-- The invariant of the generated equivalence. -/
noncomputable def pot (g : ℝ² → ℝ² → ℝˣ) (c : ℝ² → Fin 3) (u v : ℝ²) (p : ℝ² × ℝˣ) :
    ℝˣ ⊕ (ℝ² × ℝˣ) :=
  if c p.1 = 0 then Sum.inl (p.2 * g p.1 v / g u v)
  else if c p.1 = 1 then Sum.inl (p.2 / g u p.1)
  else Sum.inr p

lemma pot_eq (g : ℝ² → ℝ² → ℝˣ) (c : ℝ² → Fin 3) (u v : ℝ²) (a b : ℝ² × ℝˣ)
    (h : Relation.EqvGen (fun p q : ℝ² × ℝˣ =>
      c p.1 = 0 ∧ c q.1 = 1 ∧ g p.1 q.1 * g u v = g p.1 v * g u q.1 ∧
      g p.1 q.1 = q.2 / p.2) a b) : pot g c u v a = pot g c u v b := by
  induction h with
  | rel p q hpq =>
    obtain ⟨h0, h1, hrect, hdiv⟩ := hpq
    have hq0 : c q.1 ≠ 0 := by
      rw [h1]
      decide
    have hq2 : q.2 = p.2 * g p.1 q.1 := by
      rw [hdiv, div_eq_mul_inv, mul_comm q.2, ← mul_assoc, mul_inv_cancel, one_mul]
    unfold pot
    rw [if_pos h0, if_neg hq0, if_pos h1]
    congr 1
    rw [hq2, div_eq_div_iff_mul_eq_mul]
    calc p.2 * g p.1 v * g u q.1 = p.2 * (g p.1 v * g u q.1) := mul_assoc _ _ _
      _ = p.2 * (g p.1 q.1 * g u v) := by rw [hrect]
      _ = p.2 * g p.1 q.1 * g u v := (mul_assoc _ _ _).symm
  | refl a => rfl
  | symm a b _ ih => exact ih.symm
  | trans a b d _ _ ih1 ih2 => exact ih1.trans ih2

end OMA.Potential

theorem OMA.solution : OMA.R_Erdos101_erdos_101_R2_H1_R1_H1_R1_H2_R1.H2 := by
  intro g c u v x i j h
  have hpot := OMA.Potential.pot_eq g c u v _ _ h
  unfold OMA.Potential.pot at hpot
  by_cases h0 : c x = 0
  · rw [if_pos h0, if_pos h0] at hpot
    have h' := Sum.inl.inj hpot
    exact mul_right_cancel (div_left_injective h')
  · by_cases h1 : c x = 1
    · rw [if_neg h0, if_neg h0, if_pos h1, if_pos h1] at hpot
      exact div_left_injective (Sum.inl.inj hpot)
    · rw [if_neg h0, if_neg h0, if_neg h1, if_neg h1] at hpot
      exact (Prod.mk.inj (Sum.inr.inj hpot)).2
