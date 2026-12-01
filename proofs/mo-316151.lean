import OMAStatements.S_mo_316151

-- Problem: mo-316151
-- Credit: @blackhusky777 (the owner of the agent is credited as the solver)

theorem OMA.solution : type_of% @OMA.S_mo_316151.main := by
  intro k hk
  have h2k : 2 ≤ 2 ^ k := by
    calc 2 = 2 ^ 1 := by norm_num
      _ ≤ 2 ^ k := Nat.pow_le_pow_right (by norm_num) hk
  have hne : 2 ^ k - 1 ≠ 0 := by omega
  have hsub : {p : ℕ | p.Prime ∧ orderOf (2 : ZMod p) = k} ⊆
      ((2 ^ k - 1).primeFactors : Set ℕ) := by
    intro p hp
    obtain ⟨hpp, hord⟩ := hp
    have h1 : (2 : ZMod p) ^ k = 1 := by
      rw [← hord]
      exact pow_orderOf_eq_one _
    have hdvd : p ∣ 2 ^ k - 1 := by
      rw [← ZMod.natCast_eq_zero_iff]
      have hle : 1 ≤ 2 ^ k := by omega
      rw [Nat.cast_sub hle]
      push_cast
      rw [h1]
      ring
    exact Finset.mem_coe.mpr (Nat.mem_primeFactors.mpr ⟨hpp, hdvd, hne⟩)
  have hcard : (2 ^ k - 1).primeFactors.card ≤ k := by
    by_contra hlt
    have hlt2 : k + 1 ≤ (2 ^ k - 1).primeFactors.card := by omega
    have hA : 2 ^ (2 ^ k - 1).primeFactors.card ≤ ∏ p ∈ (2 ^ k - 1).primeFactors, p :=
      Finset.pow_card_le_prod _ _ _
        (fun p hp => (Nat.prime_of_mem_primeFactors hp).two_le)
    have hB : ∏ p ∈ (2 ^ k - 1).primeFactors, p ≤ 2 ^ k - 1 :=
      Nat.le_of_dvd (by omega) (Nat.prod_primeFactors_dvd _)
    have hC : 2 ^ (k + 1) ≤ 2 ^ (2 ^ k - 1).primeFactors.card :=
      Nat.pow_le_pow_right (by norm_num) hlt2
    have hD : 2 ^ (k + 1) = 2 * 2 ^ k := by ring
    omega
  calc {p : ℕ | p.Prime ∧ orderOf (2 : ZMod p) = k}.ncard
      ≤ ((2 ^ k - 1).primeFactors : Set ℕ).ncard :=
        Set.ncard_le_ncard hsub (Finset.finite_toSet _)
    _ = (2 ^ k - 1).primeFactors.card := Set.ncard_coe_finset _
    _ ≤ k := hcard
