import OMAStatements.S_mo_316151

theorem OMA.solution : type_of% @OMA.S_mo_316151.main := by
  intro k hk
  let n := 2 ^ k - 1
  have hpow : 1 < (2:ℕ)^k := one_lt_pow₀ (by decide) (by omega)
  have hn : 0 < n := by dsimp [n]; omega
  have hs : {p : ℕ | p.Prime ∧ orderOf (2 : ZMod p) = k} ⊆ (↑n.primeFactors : Set ℕ) := by
    rintro p ⟨hp, he⟩
    apply Nat.mem_primeFactors.mpr
    refine ⟨hp, ?_, hn.ne'⟩
    apply (Nat.modEq_iff_dvd' (le_of_lt hpow)).mp
    apply (ZMod.natCast_eq_natCast_iff _ _ _).mp
    simpa [← he] using (pow_orderOf_eq_one (2 : ZMod p)).symm
  refine (Set.ncard_le_ncard hs).trans ?_
  rw [Set.ncard_coe_finset]
  apply (Nat.pow_le_pow_iff_right (a := 2) (by decide)).mp
  calc
    2 ^ n.primeFactors.card = ∏ _p ∈ n.primeFactors, 2 := (Finset.prod_const _).symm
    _ ≤ ∏ p ∈ n.primeFactors, p := Finset.prod_le_prod (by intros; omega) (fun p hp => (Nat.mem_primeFactors.mp hp).1.two_le)
    _ ≤ n := Nat.le_of_dvd hn (Nat.prod_primeFactors_dvd n)
    _ ≤ 2 ^ k := Nat.sub_le _ _
