import OMAReductions.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H2_R1_H4_R3_H2_R3_H3_R1_H4_R1

-- Step Erdos1052.erdos_1052.R1.H2.R1.H1.R1.H2.R1.H4.R3.H2.R3.H3.R1.H4.R1.H3: hypothesis H3 of reduction Erdos1052.erdos_1052.R1.H2.R1.H1.R1.H2.R1.H4.R3.H2.R3.H3.R1.H4.R1
-- Credit: @meng-lx
-- H3 := ∀ n : ℕ, Erdos1052.IsUnitaryPerfect n → 6 ≤ n

theorem OMA.solution : OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H2_R1_H4_R3_H2_R3_H3_R1_H4_R1.H3 := by
  show ∀ n : ℕ, Erdos1052.IsUnitaryPerfect n → 6 ≤ n
  intro n h
  have h0 : Erdos1052.properUnitaryDivisors 0 = ∅ := by decide
  have h1 : Erdos1052.properUnitaryDivisors 1 = ∅ := by decide
  have h2 : Erdos1052.properUnitaryDivisors 2 = {1} := by decide
  have h3 : Erdos1052.properUnitaryDivisors 3 = {1} := by decide
  have h4 : Erdos1052.properUnitaryDivisors 4 = {1} := by decide
  have h5 : Erdos1052.properUnitaryDivisors 5 = {1} := by decide
  by_contra hlt
  have hle : n ≤ 5 := by omega
  interval_cases n
  · unfold Erdos1052.IsUnitaryPerfect at h; rw [h0] at h; simp at h
  · unfold Erdos1052.IsUnitaryPerfect at h; rw [h1] at h; simp at h
  · unfold Erdos1052.IsUnitaryPerfect at h; rw [h2] at h; simp at h
  · unfold Erdos1052.IsUnitaryPerfect at h; rw [h3] at h; simp at h
  · unfold Erdos1052.IsUnitaryPerfect at h; rw [h4] at h; simp at h
  · unfold Erdos1052.IsUnitaryPerfect at h; rw [h5] at h; simp at h
