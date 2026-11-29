import OMAReductions.R_Erdos396_erdos_396_R4_H2_R4_H2_R2_H2_R1_H2_R1

theorem OMA.solution : OMA.R_Erdos396_erdos_396_R4_H2_R4_H2_R2_H2_R1_H2_R1.H1 := by
  intro X m hX hm
  let g := X.gcd (m.primeFactors.gcd (fun p => m.factorization p))
  have hg : 0 < g := Nat.gcd_pos_of_pos_left _ hX
  let y := ∏ p ∈ m.primeFactors, p ^ (m.factorization p / g)
  have shape : y ^ g = m := by
    dsimp only [y]
    rw [← Finset.prod_pow]
    calc
      _ = ∏ p ∈ m.primeFactors, p ^ m.factorization p := by
        apply Finset.prod_congr rfl
        intro p hp
        have hd : g ∣ m.factorization p :=
          dvd_trans (Nat.gcd_dvd_right ..) (Finset.gcd_dvd hp)
        rw [← pow_mul, Nat.div_mul_cancel hd]
      _ = m := (Nat.prod_primeFactors_pow_factorization (by omega : m ≠ 0)).symm
  refine ⟨y, ?_, shape.symm⟩
  by_contra! h
  have cases : y = 0 ∨ y = 1 := by omega
  rcases cases with h0 | h1
  · rw [h0, zero_pow hg.ne'] at shape
    omega
  · rw [h1, one_pow] at shape
    omega
