import OMAStatements.S_mo_248557

namespace OMA.P_mo_248557

theorem solution : type_of% @OMA.S_mo_248557.main := by
  intro X _ p q a b ha hb
  constructor
  · intro x y
    have htri : dist p q ≤ dist x y + (dist x p + dist y q) := by
      have h1 := dist_triangle p x q
      have h2 := dist_triangle x y q
      rw [dist_comm p x] at h1
      linarith
    have hmin_nonneg : 0 ≤ min a b := le_min ha hb
    have h1 : min a b * dist p q ≤ min a b * (dist x y + (dist x p + dist y q)) :=
      mul_le_mul_of_nonneg_left htri hmin_nonneg
    have h2 : min a b * dist x y ≤ a * dist x y :=
      mul_le_mul_of_nonneg_right (min_le_left a b) dist_nonneg
    have h3 : min a b * (dist x p + dist y q) ≤ b * (dist x p + dist y q) :=
      mul_le_mul_of_nonneg_right (min_le_right a b) (add_nonneg dist_nonneg dist_nonneg)
    linarith
  · rcases le_total a b with hab | hba
    · refine ⟨p, q, ?_⟩
      simp [min_eq_left hab]
    · refine ⟨p, p, ?_⟩
      simp [min_eq_right hba, dist_comm]

end OMA.P_mo_248557

theorem OMA.solution : type_of% @OMA.S_mo_248557.main :=
  OMA.P_mo_248557.solution
