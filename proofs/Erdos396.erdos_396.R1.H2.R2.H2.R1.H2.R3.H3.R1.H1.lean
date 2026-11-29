import OMAReductions.R_Erdos396_erdos_396_R1_H2_R2_H2_R1_H2_R3_H3_R1

-- Step Erdos396.erdos_396.R1.H2.R2.H2.R1.H2.R3.H3.R1.H1: hypothesis H1 of reduction Erdos396.erdos_396.R1.H2.R2.H2.R1.H2.R3.H3.R1
-- Credit: @perturbedmuffin
-- H1 := ∀ p m : ℕ, p.Prime → 0 < m → p ∣ m → m.factorization p = (m / p).factorization p + 1

theorem OMA.solution : OMA.R_Erdos396_erdos_396_R1_H2_R2_H2_R1_H2_R3_H3_R1.H1 := by
  intro p m hp hm hdiv
  have hone : p.factorization p = 1 := hp.factorization_self
  have hge : 1 ≤ m.factorization p := (hp.dvd_iff_one_le_factorization hm.ne').mp hdiv
  have hsub : (m / p).factorization p = m.factorization p - 1 := by
    rw [Nat.factorization_div hdiv]
    simp [Finsupp.sub_apply, hone]
  rw [hsub]
  exact (Nat.sub_add_cancel hge).symm
