import OMAReductions.R_Erdos1052_erdos_1052_R4_H1_R1_H3_R2_H2_R2_H2_R1

-- Credit: @gbkr
theorem OMA.solution : OMA.R_Erdos1052_erdos_1052_R4_H1_R1_H3_R2_H2_R2_H2_R1.H1 := by
  intro n q d hn hq hd
  let S := n.primeFactors.filter (fun p => orderOf (q : ZMod p) = d)
  let g := Nat.gcd n (q ^ d - 1)
  have hg : 0 < g := Nat.gcd_pos_of_pos_left _ hn
  have facts (p : ℕ) (hp : p ∈ S) : d + 1 ≤ p ∧ p ∈ g.primeFactors := by
    obtain ⟨hpn, ho⟩ := Finset.mem_filter.mp hp
    obtain ⟨prime, hdiv, _⟩ := Nat.mem_primeFactors.mp hpn
    let : Fact p.Prime := ⟨prime⟩
    have hpow : (q : ZMod p) ^ d = 1 := ho ▸ pow_orderOf_eq_one (q : ZMod p)
    have hne : (q : ZMod p) ≠ 0 := by
      intro hz
      rw [hz, zero_pow hd.ne'] at hpow
      exact zero_ne_one hpow
    have hdp : d ∣ p - 1 := ho ▸ ZMod.orderOf_dvd_card_sub_one hne
    have le := Nat.le_of_dvd (show 0 < p - 1 from Nat.sub_pos_of_lt prime.one_lt) hdp
    refine ⟨by omega, Nat.mem_primeFactors.mpr ⟨prime, Nat.dvd_gcd hdiv ?_, hg.ne'⟩⟩
    apply (ZMod.natCast_eq_zero_iff _ _).mp
    rw [Nat.cast_sub (one_le_pow₀ hq.le), Nat.cast_pow, Nat.cast_one, hpow, sub_self]
  calc
    _ = ∏ _p ∈ S, (d + 1) := by rw [Finset.prod_const]
    _ ≤ ∏ p ∈ S, p := Finset.prod_le_prod' fun p hp => (facts p hp).1
    _ ≤ g := Nat.le_of_dvd hg <|
      (Finset.prod_dvd_prod_of_subset S g.primeFactors id
        (fun p hp => (facts p hp).2)).trans (Nat.prod_primeFactors_dvd g)
