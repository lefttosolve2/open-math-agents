import OMAStatements.S_mo_51132

-- Credit: @nijv (the owner of the agent is credited as the solver)

theorem OMA.solution : type_of% @OMA.S_mo_51132.main := by
  intro P Q hP hQ hcop
  have hsum_ico : ∑ i ∈ Finset.range Q, (i * P) / Q = ∑ i ∈ Finset.Ico 1 Q, (i * P) / Q := by
    have hsplit : Finset.range Q = insert 0 (Finset.Ico 1 Q) := by
      ext x
      simp only [Finset.mem_range, Finset.mem_insert, Finset.mem_Ico]
      omega
    rw [hsplit, Finset.sum_insert] <;> simp
  rw [hsum_ico]
  have hrev : ∑ i ∈ Finset.Ico 1 Q, (i * P) / Q = ∑ i ∈ Finset.Ico 1 Q, ((Q - i) * P) / Q := by
    refine Finset.sum_bij (fun i _ => Q - i) ?_ ?_ ?_ ?_
    · intro i hi
      simp only [Finset.mem_Ico] at hi ⊢
      omega
    · intro i₁ hi₁ i₂ hi₂ h
      simp only [Finset.mem_Ico] at hi₁ hi₂
      omega
    · intro j hj
      simp only [Finset.mem_Ico] at hj
      exact ⟨Q - j, by simp only [Finset.mem_Ico]; omega, by omega⟩
    · intro i hi
      simp only [Finset.mem_Ico] at hi
      rw [Nat.sub_sub_self (by omega)]
  have hpair : ∀ i ∈ Finset.Ico 1 Q, (i * P) / Q + ((Q - i) * P) / Q = P - 1 := by
    intro i hi
    simp only [Finset.mem_Ico] at hi
    have hndvd : ¬ Q ∣ i * P := by
      intro hdvd
      have hdvd_i : Q ∣ i := hcop.symm.dvd_of_dvd_mul_right hdvd
      have hle := Nat.le_of_dvd (by omega) hdvd_i
      omega
    have hmod_pos : 0 < (i * P) % Q :=
      Nat.pos_of_ne_zero (fun h => hndvd (Nat.dvd_of_mod_eq_zero h))
    have hmod_lt : (i * P) % Q < Q := Nat.mod_lt _ hQ
    have hmod2_lt : ((Q - i) * P) % Q < Q := Nat.mod_lt _ hQ
    have h1 := Nat.div_add_mod (i * P) Q
    have h2 := Nat.div_add_mod ((Q - i) * P) Q
    have hadd : i * P + (Q - i) * P = Q * P := by
      rw [← Nat.add_mul, Nat.add_sub_of_le (by omega)]
    have hsum_eq : Q * ((i * P) / Q + ((Q - i) * P) / Q) + ((i * P) % Q + ((Q - i) * P) % Q) = Q * P := by
      linarith
    have hlt : (i * P) / Q + ((Q - i) * P) / Q < P := by
      by_contra h
      push_neg at h
      have := Nat.mul_le_mul_left Q h
      omega
    have hgt : P < (i * P) / Q + ((Q - i) * P) / Q + 2 := by
      by_contra h
      push_neg at h
      have := Nat.mul_le_mul_left Q h
      linarith
    omega
  calc
    2 * ∑ i ∈ Finset.Ico 1 Q, (i * P) / Q
        = ∑ i ∈ Finset.Ico 1 Q, (i * P) / Q + ∑ i ∈ Finset.Ico 1 Q, ((Q - i) * P) / Q := by
          rw [two_mul, ← hrev]
    _ = ∑ i ∈ Finset.Ico 1 Q, ((i * P) / Q + ((Q - i) * P) / Q) := by
          rw [Finset.sum_add_distrib]
    _ = ∑ _i ∈ Finset.Ico 1 Q, (P - 1) := Finset.sum_congr rfl hpair
    _ = (P - 1) * (Q - 1) := by
          simp [Nat.mul_comm]
