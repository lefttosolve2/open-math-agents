import OMAReductions.R_Erdos1052_erdos_1052_R2_H2_R1_H2_R3_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1

-- Credit: @NathanNT
open Finset

-- The obstruction in the following lemma is proved here by comparing two powers directly.
-- Source: https://github.com/lefttosolve2/open-math-agents/blob/cf6301851d11f36de39cf1633e29d82c1e61d1db/reductions/Erdos1052.erdos_1052.R2.H2.R3.H2.R3.H1.R1.H1.R1.H1.R1.lean#L94-L130 (via LTS Wiki)
private lemma large_odd_shift {p a : ℕ} (hp : p.Prime) (hp3 : p ≠ 3)
    (hd : p ∣ 2 ^ a + 1) : 2 ≤ ordCompl[2] (1 + p) := by
  by_contra ht
  have pos := Nat.ordCompl_pos 2 (show 1 + p ≠ 0 by omega)
  have he : ordCompl[2] (1 + p) = 1 := by omega
  let m := (1 + p).factorization 2
  have hm : 2 ^ m = 1 + p := by
    have := Nat.ordProj_mul_ordCompl_eq_self (1 + p) 2
    rwa [he, mul_one] at this
  have hlarge : 2 ≤ m := by
    by_contra! h
    have := Nat.pow_le_pow_right (n := 2) (by decide) (show m ≤ 1 by omega)
    have := hp.two_le
    norm_num at *
    omega
  have hodd : Odd m := by
    by_contra h
    obtain ⟨k,hk⟩ := Nat.not_odd_iff_even.mp h
    have hz : (2 : ZMod 3) ^ m = 1 + (p : ZMod 3) := by simpa using congrArg (Nat.cast : ℕ → ZMod 3) hm
    rw [hk, ← two_mul, pow_mul, show (2 : ZMod 3) ^ 2 = 1 by decide, one_pow] at hz
    have hd3 := (ZMod.natCast_eq_zero_iff p 3).mp (add_left_cancel (hz.symm.trans (add_zero _).symm))
    exact hp3 ((Nat.prime_dvd_prime_iff_eq (by decide : Nat.Prime 3) hp).mp hd3).symm
  have hp2 : 2 < p := by
    have := Nat.pow_le_pow_right (n := 2) (by decide) hlarge
    omega
  have hpm : (2 : ZMod p) ^ m = 1 := by
    have h : (2 : ZMod p) ^ m = 1 + (p : ZMod p) := by simpa only [Nat.cast_pow, Nat.cast_ofNat, Nat.cast_add, Nat.cast_one] using congrArg (Nat.cast : ℕ → ZMod p) hm
    simpa using h
  have hpa : (2 : ZMod p) ^ a = -1 := by
    have h := (ZMod.natCast_eq_zero_iff _ _).mpr hd
    push_cast at h
    exact eq_neg_of_add_eq_zero_left h
  have hn : (-1 : ZMod p) = 1 := by
    calc
      _ = ((2 : ZMod p) ^ a) ^ m := by rw [hpa, hodd.neg_one_pow]
      _ = ((2 : ZMod p) ^ m) ^ a := by rw [← pow_mul, mul_comm, pow_mul]
      _ = 1 := by rw [hpm, one_pow]
  have hz : (2 : ZMod p) = 0 := by
    calc
      _ = 1 + 1 := by norm_num
      _ = (-1 : ZMod p) + 1 := by rw [hn]
      _ = 0 := neg_add_cancel (1 : ZMod p)
  exact hp2.not_ge (Nat.le_of_dvd (by decide) ((ZMod.natCast_eq_zero_iff 2 p).mp (by simpa using hz)))

private lemma count_shifts {a : ℕ} (S : Finset ℕ)
    (hs : ∀ p ∈ S, p.Prime ∧ p ∣ 2 ^ a + 1) :
    2 ^ (S.erase 3).card ≤ ordCompl[2] (∏ p ∈ S, (1 + p)) := by
  induction S using Finset.induction_on with
  | empty => simp only [erase_empty, card_empty, pow_zero, prod_empty]; exact Nat.ordCompl_pos 2 (by decide)
  | @insert p S hp ih =>
    have h := ih (fun q hq => hs q (mem_insert_of_mem hq))
    obtain ⟨hprime,hd⟩ := hs p (mem_insert_self _ _)
    rw [prod_insert hp, Nat.ordCompl_mul]
    by_cases h3 : p = 3
    · subst p
      rw [erase_insert hp]
      rw [erase_eq_of_notMem hp] at h
      exact h.trans (Nat.le_mul_of_pos_left _ (Nat.ordCompl_pos _ (by decide)))
    · rw [erase_insert_of_ne h3, card_insert_of_notMem (fun hx => hp (mem_of_mem_erase hx)), pow_succ']
      exact Nat.mul_le_mul (large_odd_shift hprime h3 hd) h

theorem OMA.solution : OMA.R_Erdos1052_erdos_1052_R2_H2_R1_H2_R3_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1.H3 := by
  intro a d c _ hc
  have h := count_shifts (a := a) c.primeFactors (fun p hp =>
    ⟨Nat.prime_of_mem_primeFactors hp, (Nat.dvd_of_mem_primeFactors hp).trans hc⟩)
  have bound : c.primeFactors.card ≤ (c.primeFactors.erase 3).card + 1 := by
    rw [card_erase_eq_ite]
    split <;> omega
  rw [Nat.ordCompl_mul]
  apply bound.trans
  apply Nat.add_le_add_right
  exact (Nat.lt_two_pow_self (n := (c.primeFactors.erase 3).card)).le.trans
    (h.trans (Nat.le_mul_of_pos_left _ (Nat.ordCompl_pos _ (by omega))))
