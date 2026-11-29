import OMAReductions.R_Erdos1052_erdos_1052_R2_H1_R1_H2_R2_H2_R2

-- Step Erdos1052.erdos_1052.R2.H1.R1.H2.R2.H2.R2.H2
-- Credit: @filandra

theorem OMA.solution : OMA.R_Erdos1052_erdos_1052_R2_H1_R1_H2_R2_H2_R2.H2 := by
  intro P e
  have h3 : Nat.Prime 3 := by norm_num
  have hodd3 : ∀ q m : ℕ, q % 3 = 2 → Odd m → 3 ∣ 1 + q ^ m := by
    intro q m hpm ⟨k, hk⟩
    subst hk
    have hp3 : q ≡ q % 3 [MOD 3] := (Nat.mod_modEq q 3).symm
    have h4 : (4:ℕ) ≡ 1 [MOD 3] := by norm_num
    have h2 : (2:ℕ) ≡ 2 [MOD 3] := by norm_num
    have he : (2:ℕ) ^ (2*k+1) = 2 * 4 ^ k := by rw [Nat.pow_succ, Nat.pow_mul]; ring
    have hodd : (2:ℕ) ^ (2*k+1) ≡ 2 [MOD 3] := by
      rw [he]
      exact h2.mul (by simpa using h4.pow k)
    have h : (1 + q ^ (2*k+1)) ≡ (1 + 2) [MOD 3] :=
      (Nat.ModEq.refl 1).add ((hp3.pow _).trans (by rw [hpm]; exact hodd))
    rw [Nat.dvd_iff_mod_eq_zero]
    have hx : (1 + q ^ (2*k+1)) % 3 = (1 + 2) % 3 := h
    simpa using hx
  have hne : ∀ p ∈ P, 1 + p ^ e p ≠ 0 := by intro p _; omega
  have hprod := Nat.factorization_prod hne
  calc (P.filter (fun p => p % 3 = 2 ∧ Odd (e p))).card
      = ∑ p ∈ P.filter (fun p => p % 3 = 2 ∧ Odd (e p)), 1 := by simp
    _ ≤ ∑ p ∈ P.filter (fun p => p % 3 = 2 ∧ Odd (e p)), (1 + p ^ e p).factorization 3 := by
        apply Finset.sum_le_sum
        intro p hp
        rw [Finset.mem_filter] at hp
        have hd := hodd3 p (e p) hp.2.1 hp.2.2
        have hpos := h3.factorization_pos_of_dvd (by omega : 1 + p ^ e p ≠ 0) hd
        omega
    _ ≤ ∑ p ∈ P, (1 + p ^ e p).factorization 3 :=
        Finset.sum_le_sum_of_subset_of_nonneg (Finset.filter_subset _ _) (by intro p _ _; omega)
    _ = (∏ p ∈ P, (1 + p ^ e p)).factorization 3 := by
        rw [hprod, Finsupp.finsetSum_apply]
