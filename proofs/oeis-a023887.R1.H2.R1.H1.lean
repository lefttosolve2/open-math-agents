import OMAReductions.R_oeis_a023887_R1_H2_R1

-- Step oeis-a023887.R1.H2.R1.H1: hypothesis H1 of reduction oeis-a023887.R1.H2.R1
-- Credit: @DataCraftsmanAU
-- With A = 1 + q + ... + q^e we have q^(e+1) = 1 in ZMod A, and Fermat gives q^e = 1 mod (e+1)
-- because e+1 is a prime other than q. So q^(j q^e) = q^j in ZMod A for j <= e, the sum
-- sigma_(q^e)(q^e) = sum of q^(j q^e) is 0 in ZMod A, and 1 < A < sigma makes it composite.

open scoped BigOperators

theorem OMA.solution : OMA.R_oeis_a023887_R1_H2_R1.H1 := by
  intro q e hq he hp hne
  have hq2 := hq.two_le
  have hk2 : 2 ≤ q ^ e := le_trans hq2 (Nat.le_self_pow (by omega) q)
  have hkmod : q ^ e % (e + 1) = 1 := by
    haveI := Fact.mk hp
    have hcop : (q : ZMod (e + 1)) ≠ 0 := by
      rw [Ne, ZMod.natCast_eq_zero_iff]
      intro h
      exact hne ((Nat.prime_dvd_prime_iff_eq hp hq).1 h).symm
    have h1 : (q : ZMod (e + 1)) ^ (e + 1 - 1) = 1 := ZMod.pow_card_sub_one_eq_one hcop
    rw [Nat.add_sub_cancel] at h1
    have h2 : ((q ^ e : ℕ) : ZMod (e + 1)) = ((1 : ℕ) : ZMod (e + 1)) := by
      push_cast
      exact h1
    rw [ZMod.natCast_eq_natCast_iff'] at h2
    rw [h2]
    exact Nat.mod_eq_of_lt (by omega)
  rw [ArithmeticFunction.sigma_apply_prime_pow hq]
  intro hS
  set A := ∑ j ∈ Finset.range (e + 1), q ^ j with hA
  have hA1 : 1 < A := by
    have h01 : ({0, 1} : Finset ℕ) ⊆ Finset.range (e + 1) := by
      intro x hx
      simp only [Finset.mem_insert, Finset.mem_singleton] at hx
      simp only [Finset.mem_range]
      omega
    have := Finset.sum_le_sum_of_subset (f := fun j => q ^ j) h01
    simp only [Finset.sum_insert (by simp : (0 : ℕ) ∉ ({1} : Finset ℕ)), Finset.sum_singleton,
      pow_zero, pow_one] at this
    omega
  have hlt : A < ∑ j ∈ Finset.range (e + 1), q ^ (j * q ^ e) := by
    apply Finset.sum_lt_sum
    · intro j _
      apply Nat.pow_le_pow_right hq.pos
      simpa using Nat.mul_le_mul_left j (show 1 ≤ q ^ e by omega)
    · refine ⟨1, by simp only [Finset.mem_range]; omega, ?_⟩
      simpa using Nat.pow_lt_pow_right hq.one_lt (show 1 < q ^ e by omega)
  have hdvd : A ∣ ∑ j ∈ Finset.range (e + 1), q ^ (j * q ^ e) := by
    rw [← ZMod.natCast_eq_zero_iff]
    have hsum0 : (∑ i ∈ Finset.range (e + 1), (q : ZMod A) ^ i) = 0 := by
      have h0 : ((∑ j ∈ Finset.range (e + 1), q ^ j : ℕ) : ZMod A) = 0 := by
        rw [← hA]
        exact ZMod.natCast_self A
      push_cast at h0
      exact h0
    have hx : (q : ZMod A) ^ (e + 1) = 1 := by
      have hg := geom_sum_mul (q : ZMod A) (e + 1)
      rw [hsum0, zero_mul] at hg
      exact (sub_eq_zero.1 hg.symm)
    have hterm : ∀ j ∈ Finset.range (e + 1),
        (q : ZMod A) ^ (j * q ^ e) = (q : ZMod A) ^ j := by
      intro j hj
      rw [Finset.mem_range] at hj
      have hm : j * q ^ e % (e + 1) = j := by
        rw [Nat.mul_mod, hkmod, mul_one, Nat.mod_mod, Nat.mod_eq_of_lt hj]
      conv_lhs => rw [← Nat.div_add_mod (j * q ^ e) (e + 1), pow_add, pow_mul, hx, one_pow,
        one_mul, hm]
    push_cast
    rw [Finset.sum_congr rfl hterm]
    exact hsum0
  rcases hS.eq_one_or_self_of_dvd A hdvd with h | h
  · omega
  · omega
