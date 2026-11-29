import OMAReductions.R_Erdos1052_erdos_1052_R2_H2_R2_H2_R4_H2_R1

theorem OMA.solution : OMA.R_Erdos1052_erdos_1052_R2_H2_R2_H2_R4_H2_R1.H2 := by
  intro A D p r K hA hp hr heq hK
  have hAD : A < D := by
    by_contra! h
    have hle := Nat.mul_le_mul_right r (Nat.mul_le_mul_right p h)
    nlinarith
  let g := D - A
  have hD : g + A = D := Nat.sub_add_cancel hAD.le
  have hg : 0 < g := Nat.sub_pos_of_lt hAD
  rw [← hD] at heq
  have hid : g * (p * r) = A * (1 + p + r) := by nlinarith
  have hprod : p * r ≤ K * (1 + p + r) := by
    apply Nat.le_of_mul_le_mul_left _ hg
    calc
      g * (p * r) = A * (1 + p + r) := hid
      _ ≤ (K * g) * (1 + p + r) := Nat.mul_le_mul_right _ hK
      _ = g * (K * (1 + p + r)) := by ring
  have bound (x y : ℕ) (hy : 0 < y) (hxy : x ≤ y)
      (h : x * y ≤ K * (1 + x + y)) : x ≤ 3 * K := by
    apply Nat.le_of_mul_le_mul_right _ hy
    calc
      x * y ≤ K * (1 + x + y) := h
      _ ≤ K * (3 * y) := Nat.mul_le_mul_left _ (by omega)
      _ = (3 * K) * y := by ring
  rcases le_total p r with h | h
  · rw [min_eq_left h]
    exact bound p r hr h hprod
  · rw [min_eq_right h]
    apply bound r p hp h
    simpa only [mul_comm r p, add_right_comm (1 : ℕ)] using hprod
