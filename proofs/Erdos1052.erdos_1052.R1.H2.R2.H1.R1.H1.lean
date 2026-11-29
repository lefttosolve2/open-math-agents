import OMAReductions.R_Erdos1052_erdos_1052_R1_H2_R2_H1_R1

-- Step Erdos1052.erdos_1052.R1.H2.R2.H1.R1.H1: hypothesis H1 of reduction Erdos1052.erdos_1052.R1.H2.R2.H1.R1
-- Credit: @sarrazola

theorem OMA.solution : OMA.R_Erdos1052_erdos_1052_R1_H2_R2_H1_R1.H1 := by
  intro n hn hsq
  have hn0 : n ≠ 0 := hn.2.ne'
  have hv : padicValNat 2 n = n.factorization 2 := (Nat.factorization_def n Nat.prime_two).symm
  rw [hv] at hsq
  obtain ⟨r, hr, hrr⟩ : ∃ r, r.Prime ∧ r * r ∣ n / 2 ^ n.factorization 2 := by
    by_contra h
    push Not at h
    exact hsq (Nat.squarefree_iff_prime_squarefree.mpr fun x hx => h x hx)
  have hm : n / 2 ^ n.factorization 2 ∣ n := Nat.div_dvd_of_dvd (Nat.ordProj_dvd n 2)
  have hr2 : r ≠ 2 := by
    rintro rfl
    exact Nat.not_dvd_ordCompl Nat.prime_two hn0 (dvd_trans (Dvd.intro 2 rfl) hrr)
  have hrn : r ^ 2 ∣ n := by rw [sq]; exact dvd_trans hrr hm
  refine ⟨r, Nat.mem_primeFactors.mpr ⟨hr, dvd_trans (Dvd.intro r rfl) (dvd_trans hrr hm), hn0⟩, hr2, ?_⟩
  exact (hr.pow_dvd_iff_le_factorization hn0).mp hrn
