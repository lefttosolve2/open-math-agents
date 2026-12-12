import OMAReductions.R_Erdos1052_erdos_1052_R4_H1_R3_H3_R2_H1_R1_H2_R2_H2_R1

-- Step Erdos1052.erdos_1052.R4.H1.R3.H3.R2.H1.R1.H2.R2.H2.R1.H1: hypothesis H1 of reduction Erdos1052.erdos_1052.R4.H1.R3.H3.R2.H1.R1.H2.R2.H2.R1
-- Credit: @NathanNT
-- H1 := ∀ p e : ℕ, p.Prime → 0 < e →     padicValNat 5 e ≤ ((1 + p ^ e).primeFactors.filter (fun q => q % 5 = 1)).card  /- Bound the number of distinct primes one modulo five in a single contributing factor of the unitary divisor sum. -/

theorem OMA.solution : OMA.R_Erdos1052_erdos_1052_R4_H1_R3_H3_R2_H1_R1_H2_R2_H2_R1.H1 := by
  intro p e hp he
  let _ : Fact (Nat.Prime 5) := ⟨by decide⟩
  let v := padicValNat 5 e
  obtain ⟨b, hb⟩ : 5 ^ v ∣ e := (padicValNat_dvd_iff_le he.ne').mpr le_rfl
  have hbpos : 0 < b := Nat.pos_of_ne_zero (by intro h; rw [h, mul_zero] at hb; omega)
  let z := p ^ b
  have hz : 2 ≤ z := hp.two_le.trans (by
    simpa using Nat.pow_le_pow_right hp.pos (show 1 ≤ b from hbpos))
  let T := (1 + p ^ e).primeFactors.filter fun q => q % 5 = 1
  change v ≤ T.card
  rw [← Finset.card_range v]
  refine Finset.card_le_card_of_surjOn
    (fun q : ℕ => Nat.log 5 (orderOf (-(z : ZMod q))) - 1) ?_
  intro i hi
  have hi' := Finset.mem_range.mp hi
  let x := z ^ (5 ^ i)
  have hx : 2 ≤ x := hz.trans (by
    simpa using Nat.pow_le_pow_right (by omega : 0 < z) (show 1 ≤ 5 ^ i from Nat.one_le_pow i 5 (by decide)))
  let y := x - 1
  have hxy : x = y + 1 := by dsimp [y]; omega
  -- The factor (x^5 + 1)/(x + 1) is bigger than 5 and not divisible by 25.
  let M := (y + 1) * y * ((y + 1) ^ 2 + 1) + 1
  have hM : 5 < M := by
    have h1 : 1 ≤ y := by omega
    have h2 : 2 ≤ y + 1 := by omega
    exact lt_of_lt_of_le (by decide : 5 < 2 * 1 * (2 ^ 2 + 1) + 1)
      (Nat.add_le_add_right (Nat.mul_le_mul (Nat.mul_le_mul h2 h1)
        (Nat.add_le_add_right (Nat.pow_le_pow_left h2 2) 1)) 1)
  have h25 : ¬ 25 ∣ M := by
    intro hd
    have h := (ZMod.natCast_eq_zero_iff M 25).mpr hd
    dsimp [M] at h
    push_cast at h
    have test : ∀ t : ZMod 25, (t + 1) * t * ((t + 1) ^ 2 + 1) + 1 ≠ 0 := by decide
    exact test (y : ZMod 25) h
  obtain ⟨q, hq, hqM, hq5⟩ : ∃ q : ℕ, q.Prime ∧ q ∣ M ∧ q ≠ 5 := by
    by_cases h5 : 5 ∣ M
    · obtain ⟨d, hd⟩ := h5
      obtain ⟨q, hq, hqd⟩ := Nat.exists_prime_and_dvd (by omega : d ≠ 1)
      refine ⟨q, hq, hd.symm ▸ dvd_mul_of_dvd_right hqd 5, ?_⟩
      rintro rfl
      apply h25
      rw [hd]
      exact Nat.mul_dvd_mul_left 5 hqd
    · obtain ⟨q, hq, hqM⟩ := Nat.exists_prime_and_dvd (by omega : M ≠ 1)
      exact ⟨q, hq, hqM, fun h => h5 (h ▸ hqM)⟩
  let _ : Fact q.Prime := ⟨hq⟩
  have hfac : z ^ (5 ^ (i + 1)) + 1 = (x + 1) * M := by
    rw [pow_succ 5 i, pow_mul]
    change x ^ 5 + 1 = _
    rw [hxy]
    dsimp [M]
    ring
  have hqd : q ∣ z ^ (5 ^ (i + 1)) + 1 := by rw [hfac]; exact dvd_mul_of_dvd_right hqM _
  have full : (-(z : ZMod q)) ^ (5 ^ (i + 1)) = 1 := by
    have h := (ZMod.natCast_eq_zero_iff _ _).mpr hqd
    push_cast at h
    rw [((show Odd 5 by decide).pow).neg_pow, eq_neg_of_add_eq_zero_left h, neg_neg]
  have small : (-(z : ZMod q)) ^ (5 ^ i) ≠ 1 := by
    rw [((show Odd 5 by decide).pow).neg_pow]
    intro heq
    have hcast : -(x : ZMod q) = 1 := by simpa [x] using heq
    rw [hxy, Nat.cast_add, Nat.cast_one] at hcast
    have heM := (ZMod.natCast_eq_zero_iff _ _).mpr hqM
    dsimp [M] at heM
    push_cast at heM
    have h5 : ((5 : ℕ) : ZMod q) = 0 := by
      push_cast
      linear_combination heM + ((y : ZMod q)^3 + (y : ZMod q)^2 + 2*y - 2) * hcast
    exact hq5 ((Nat.prime_dvd_prime_iff_eq hq (by decide : Nat.Prime 5)).mp
      ((ZMod.natCast_eq_zero_iff _ _).mp h5))
  have hord : orderOf (-(z : ZMod q)) = 5 ^ (i + 1) := orderOf_eq_prime_pow small full
  have hn : -(z : ZMod q) ≠ 0 := by
    intro h
    rw [h, zero_pow (by positivity)] at full
    exact zero_ne_one full
  have hd := ZMod.orderOf_dvd_card_sub_one hn
  rw [hord] at hd
  have hs : 5 ∣ q - 1 := (dvd_pow_self 5 (by omega : i + 1 ≠ 0)).trans hd
  have hr : q % 5 = 1 := (Nat.modEq_of_dvd' hq.one_lt.le hs).symm
  have ht : q ∣ 1 + p ^ e := by
    rw [hb, mul_comm _ b, pow_mul, add_comm]
    have hsplit : 5 ^ v = 5 ^ (i + 1) * 5 ^ (v - (i + 1)) := by
      rw [← pow_add, Nat.add_sub_of_le hi']
    rw [hsplit, pow_mul]
    apply hqd.trans
    have hodd : Odd (5 ^ (v - (i + 1))) := (show Odd 5 by decide).pow
    simpa using hodd.nat_add_dvd_pow_add_pow (z ^ (5 ^ (i + 1))) 1
  have hmem : q ∈ T := Finset.mem_filter.mpr
    ⟨Nat.mem_primeFactors.mpr ⟨hq, ht, by omega⟩, hr⟩
  refine ⟨q, hmem, ?_⟩
  simp only [hord, Nat.log_pow (by decide : 1 < 5), Nat.add_sub_cancel]
