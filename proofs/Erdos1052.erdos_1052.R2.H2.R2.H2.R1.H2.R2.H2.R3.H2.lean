import OMAReductions.R_Erdos1052_erdos_1052_R2_H2_R2_H2_R1_H2_R2_H2_R3

theorem OMA.solution : OMA.R_Erdos1052_erdos_1052_R2_H2_R2_H2_R1_H2_R2_H2_R3.H2 := by
  intro P e
  have hfac : (∏ p ∈ P, (1 + p ^ e p)).factorization 3 = ∑ p ∈ P, (1 + p ^ e p).factorization 3 := by
    rw [Nat.factorization_prod (fun p _ => by positivity), Finsupp.finsetSum_apply]
  have hdvd : ∀ p ∈ P.filter (fun p => p % 3 = 2 ∧ Odd (e p)), 3 ∣ 1 + p ^ e p := by
    intro p hp
    obtain ⟨-, hp3, hodd⟩ := Finset.mem_filter.mp hp
    have hpz : (p : ZMod 3) = -1 := by
      have h2 : (p : ZMod 3) = ((2 : ℕ) : ZMod 3) := by
        rw [ZMod.natCast_eq_natCast_iff]
        unfold Nat.ModEq
        rw [hp3]
      rw [h2]
      decide
    have hpk : (p : ZMod 3) ^ e p = -1 := by
      rw [hpz]
      exact hodd.neg_one_pow
    have h0 : ((1 + p ^ e p : ℕ) : ZMod 3) = 0 := by
      push_cast
      rw [hpk]
      ring
    exact (ZMod.natCast_eq_zero_iff (1 + p ^ e p) 3).mp h0
  have h1 : ∀ p ∈ P.filter (fun p => p % 3 = 2 ∧ Odd (e p)),
      1 ≤ (1 + p ^ e p).factorization 3 := by
    intro p hp
    exact (Nat.prime_three.dvd_iff_one_le_factorization (by positivity)).mp (hdvd p hp)
  rw [show (P.filter (fun p => p % 3 = 2 ∧ Odd (e p))).card
      = ∑ p ∈ P, (if p % 3 = 2 ∧ Odd (e p) then 1 else 0) by
    rw [← Finset.sum_filter]
    simp]
  calc ∑ p ∈ P, (if p % 3 = 2 ∧ Odd (e p) then 1 else 0)
      ≤ ∑ p ∈ P, (1 + p ^ e p).factorization 3 := by
        apply Finset.sum_le_sum
        intro p hp
        by_cases hq : p % 3 = 2 ∧ Odd (e p)
        · rw [if_pos hq]
          exact h1 p (Finset.mem_filter.mpr ⟨hp, hq⟩)
        · rw [if_neg hq]
          exact Nat.zero_le _
    _ = (∏ p ∈ P, (1 + p ^ e p)).factorization 3 := hfac.symm
