import OMAReductions.R_Erdos1052_erdos_1052_R4_H1_R1_H3_R2_H2_R2_H2_R1

-- Step Erdos1052.erdos_1052.R4.H1.R1.H3.R2.H2.R2.H2.R1.H1: hypothesis H1 of reduction Erdos1052.erdos_1052.R4.H1.R1.H3.R2.H2.R2.H2.R1
-- Credit: @NathanNT
-- H1 := ∀ n q d : ℕ, 0 < n → 1 < q → 0 < d →     (d + 1) ^ (n.primeFactors.filter (fun p => orderOf (q : ZMod p) = d)).card ≤       Nat.gcd n (q ^ d - 1)

theorem OMA.solution : OMA.R_Erdos1052_erdos_1052_R4_H1_R1_H3_R2_H2_R2_H2_R1.H1 := by
  intro n q d hn hq hd
  let T := n.primeFactors.filter fun p => orderOf (q : ZMod p) = d
  let g := Nat.gcd n (q ^ d - 1)
  have hg : 0 < g := Nat.gcd_pos_of_pos_left _ hn
  have hT (p : ℕ) (h : p ∈ T) : d + 1 ≤ p ∧ p ∈ g.primeFactors := by
    obtain ⟨hp, horder⟩ := Finset.mem_filter.mp h
    obtain ⟨prime, hpn, _⟩ := Nat.mem_primeFactors.mp hp
    let _ : Fact p.Prime := ⟨prime⟩
    have he : (q : ZMod p) ^ d = 1 := horder ▸ pow_orderOf_eq_one (q : ZMod p)
    have hne : (q : ZMod p) ≠ 0 := by
      intro hz
      rw [hz, zero_pow hd.ne'] at he
      exact zero_ne_one he
    have hdiv := ZMod.orderOf_dvd_card_sub_one hne
    rw [horder] at hdiv
    have hp2 := prime.two_le
    have hle := Nat.le_of_dvd (by omega : 0 < p - 1) hdiv
    have hpd : p ∣ q ^ d - 1 := by
      apply (Nat.modEq_iff_dvd' (Nat.succ_le_of_lt (pow_pos (by omega : 0 < q) d))).mp
      apply (ZMod.natCast_eq_natCast_iff 1 (q ^ d) p).mp
      rw [Nat.cast_one, Nat.cast_pow, he]
    exact ⟨by omega, Nat.mem_primeFactors.mpr ⟨prime, Nat.dvd_gcd hpn hpd, hg.ne'⟩⟩
  have hdiv : (∏ p ∈ T, p) ∣ g :=
    (Finset.prod_dvd_prod_of_subset _ _ id
      (show T ⊆ g.primeFactors from fun p hp => (hT p hp).2)).trans (Nat.prod_primeFactors_dvd g)
  calc
    _ = ∏ _p ∈ T, (d + 1) := by rw [Finset.prod_const]
    _ ≤ ∏ p ∈ T, p := Finset.prod_le_prod' (fun p hp => (hT p hp).1)
    _ ≤ _ := Nat.le_of_dvd hg hdiv
