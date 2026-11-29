import OMAReductions.R_Erdos396_erdos_396_R1_H2_R1_H2_R3_H2_R1_H2_R1_H2_R1

-- Step Erdos396.erdos_396.R1.H2.R1.H2.R3.H2.R1.H2.R1.H2.R1.H1: hypothesis H1 of reduction Erdos396.erdos_396.R1.H2.R1.H2.R3.H2.R1.H2.R1.H2.R1
-- Credit: @Bondyboy2001
-- H1 := ∀ p x r : ℕ, 2 ≤ p → p ≤ 2 * (x / p ^ r % p) → ∃ v ∈ p.digits x, p ≤ 2 * v

theorem OMA.solution : OMA.R_Erdos396_erdos_396_R1_H2_R1_H2_R3_H2_R1_H2_R1_H2_R1.H1 := by
  intro p x r hp h
  let v := x / p ^ r % p
  have hvpos : 0 < v := by
    by_contra hv
    have hv0 : v = 0 := by omega
    change p ≤ 2 * v at h
    rw [hv0, mul_zero] at h
    omega
  have hlt : r < (p.digits x).length := by
    by_contra hnot
    have hle : (p.digits x).length ≤ r := Nat.le_of_not_gt hnot
    have hzero : (p.digits x).getD r 0 = 0 := List.getD_eq_default (p.digits x) 0 hle
    have hdigit : (p.digits x).getD r 0 = v := Nat.getD_digits x r hp
    rw [hdigit] at hzero
    omega
  rw [List.exists_mem_iff_getElem]
  refine ⟨r, hlt, ?_⟩
  have hdigit : (p.digits x).getD r 0 = v := Nat.getD_digits x r hp
  rw [List.getD_eq_getElem (p.digits x) 0 hlt] at hdigit
  rw [hdigit]
  exact h

