import OMAReductions.R_Erdos1052_erdos_1052_R2_H2_R3_H2_R3_H2_R1_H2_R1_H2_R1_H2_R1_H1_R2

theorem OMA.solution :
    OMA.R_Erdos1052_erdos_1052_R2_H2_R3_H2_R3_H2_R1_H2_R1_H2_R1_H2_R1_H1_R2.H1 := by
  intro L g M hnz hstep i hi h01 h12 h23 h34
  have hs (j : ℕ) (hj : j < L) :
      g (j + 1) % 7 = (if M j = 128 then 4 else 2) * (1 + g j % 7) % 7 := by
    obtain ⟨he, hm | hm⟩ := hstep j hj <;> simp [hm] at he ⊢ <;> omega
  have s0 := hs i (by omega); have s1 := hs (i + 1) (by omega)
  have s2 := hs (i + 2) (by omega); have s3 := hs (i + 3) (by omega)
  have s4 := hs (i + 4) (by omega); have s5 := hs (i + 5) (by omega)
  have m0 := (hstep i (by omega)).2; have m1 := (hstep (i + 1) (by omega)).2
  have m2 := (hstep (i + 2) (by omega)).2; have m3 := (hstep (i + 3) (by omega)).2
  have m4 := (hstep (i + 4) (by omega)).2; have m5 := (hstep (i + 5) (by omega)).2
  have n0 := hnz i (by omega); have n1 := hnz (i + 1) (by omega)
  have n2 := hnz (i + 2) (by omega); have n3 := hnz (i + 3) (by omega)
  have n4 := hnz (i + 4) (by omega); have n5 := hnz (i + 5) (by omega)
  have n6 := hnz (i + 6) (by omega)
  have h1 : M (i + 1) = if M i = 128 then 2048 else 128 := by rcases m0 with h | h <;> simp [h] <;> omega
  have h2 : M (i + 2) = if M i = 128 then 2048 else 128 := by rw [← h12, h1]
  have h3 : M (i + 3) = M i := by rcases m0 with h | h <;> simp [h] at h2 <;> omega
  have h4 : M (i + 4) = if M i = 128 then 2048 else 128 := by rcases m0 with h | h <;> simp [h] at h3 ⊢ <;> omega
  have hr : g i % 7 < 7 := Nat.mod_lt _ (by decide)
  rcases m0 with h0 | h0 <;> rcases m5 with h5 | h5 <;>
  · simp [h0, h1, h2, h3, h4, h5, Nat.add_assoc] at s0 s1 s2 s3 s4 s5
    clear hnz hstep hs h01 h12 h23 h34 m1 m2 m3 m4 h1 h2 h3 h4 h5 hi
    generalize g i % 7 = r at *
    interval_cases r <;> simp_all
