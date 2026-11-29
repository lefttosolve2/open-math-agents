import OMAReductions.R_Erdos1052_erdos_1052_R2_H1_R4_H2_R2_H3_R1_H2_R1

theorem OMA.solution : OMA.R_Erdos1052_erdos_1052_R2_H1_R4_H2_R2_H3_R1_H2_R1.H1 := by
  classical
  intro P
  let S := Finset.range (P + 1)
  let B : ℕ := ∏ p ∈ S, (p + 1) ^ 2
  refine ⟨Finset.Icc (-(B : ℤ)) (B : ℤ), ?_⟩
  intro n hn
  by_cases hz : n = 0
  · subst n
    exact ⟨0, by simp, 0, by simp⟩
  let m := n.natAbs
  let T := m.primeFactors
  let d := ∏ p ∈ T, p ^ (m.factorization p % 3)
  let y := ∏ p ∈ T, p ^ (m.factorization p / 3)
  have hsub : T ⊆ S := by
    intro p hp
    exact Finset.mem_range.mpr (Nat.lt_succ_of_le
      (hn p (Nat.prime_of_mem_primeFactors hp) (Nat.dvd_of_mem_primeFactors hp)))
  have hd : d ≤ B := by
    calc
      d ≤ ∏ p ∈ T, (p + 1) ^ 2 := by
        apply Finset.prod_le_prod'
        intro p hp
        exact (Nat.pow_le_pow_left (Nat.le_succ p) _).trans
          (Nat.pow_le_pow_right (Nat.succ_pos p) (by omega))
      _ ≤ B := Finset.prod_le_prod_of_subset_of_one_le' hsub (fun p _ _ => Nat.succ_le_of_lt (pow_pos (Nat.succ_pos p) 2))
  have he : m = d * y ^ 3 := by
    have hm : m ≠ 0 := by simpa [m] using hz
    calc
      m = ∏ p ∈ T, p ^ m.factorization p := (Nat.prod_factorization_pow_eq_self hm).symm
      _ = d * y ^ 3 := by
        dsimp only [d, y]
        rw [← Finset.prod_pow, ← Finset.prod_mul_distrib]
        apply Finset.prod_congr rfl
        intro p hp
        rw [← pow_mul, ← pow_add]
        congr 1
        omega
  have hh : (m : ℤ) = (d : ℤ) * (y : ℤ) ^ 3 := by exact_mod_cast he
  have hb : (d : ℤ) ≤ B := by exact_mod_cast hd
  have hab := Int.natCast_natAbs n
  change (m : ℤ) = |n| at hab
  by_cases h : 0 ≤ n
  · rw [abs_of_nonneg h] at hab
    exact ⟨d, Finset.mem_Icc.mpr ⟨by omega, hb⟩, y, hab.symm.trans hh⟩
  · rw [abs_of_neg (by omega : n < 0)] at hab
    exact ⟨-(d : ℤ), Finset.mem_Icc.mpr ⟨by omega, by omega⟩, y, by linarith⟩
