import OMAReductions.R_Erdos1052_erdos_1052_R2_H2_R2_H1_R3_H2_R3
import Mathlib

-- Step Erdos1052.erdos_1052.R2.H2.R2.H1.R3.H2.R3.H1
-- Credit: @BobAlex1234

theorem OMA.solution : OMA.R_Erdos1052_erdos_1052_R2_H2_R2_H1_R3_H2_R3.H1 := by
  intro c hc a S b u ha hS hP hEq
  have hb : b = 2 ^ a * c := rfl
  rcases hc with ⟨k, hk⟩
  have hc0 : c ≠ 0 := by
    rw [hk]
    omega
  have hnot : ¬ 2 ∣ c := by
    rw [Nat.dvd_iff_mod_eq_zero, hk]
    have hmod : (1 + 2 * k) % 2 = 1 % 2 := Nat.add_mul_mod_self_left 1 2 k
    have : (2 * k + 1) % 2 = 1 := by
      simpa [Nat.add_comm, Nat.mod_eq_of_lt (by decide : (1 : ℕ) < 2)] using hmod
    rw [this]
    decide
  have hvb : b.factorization 2 = a := by
    have hmul := Nat.factorization_mul ((Nat.pow_pos (by decide : (0 : ℕ) < 2)).ne') hc0
    have happ : (2 ^ a * c).factorization 2 = (2 ^ a).factorization 2 + c.factorization 2 := by
      simpa [Finsupp.add_apply] using congrArg (fun f : ℕ →₀ ℕ => f 2) hmul
    have h2 : (2 ^ a).factorization 2 = a := by
      rw [Nat.factorization_pow, Finsupp.smul_apply, Nat.Prime.factorization_self Nat.prime_two]
      simp
    have hc2 : c.factorization 2 = 0 := Nat.factorization_eq_zero_of_not_dvd hnot
    rw [hb, happ, h2, hc2, Nat.add_zero]
  have hb0 : b ≠ 0 := by
    rw [hb]
    exact Nat.mul_ne_zero ((Nat.pow_pos (by decide : (0 : ℕ) < 2)).ne') hc0
  have hv2b : (2 * b).factorization 2 = a + 1 := by
    have hmul := Nat.factorization_mul (by decide : (2 : ℕ) ≠ 0) hb0
    have happ : (2 * b).factorization 2 = Nat.factorization 2 2 + b.factorization 2 := by
      simpa [Finsupp.add_apply] using congrArg (fun f : ℕ →₀ ℕ => f 2) hmul
    rw [happ, Nat.Prime.factorization_self Nat.prime_two, hvb]
    exact Nat.add_comm _ _
  have hSne : ∀ p ∈ S, p ≠ 0 := by
    intro p hp
    exact Nat.Prime.ne_zero (hP p hp).1
  have hprod0 : (∏ p ∈ S, p).factorization 2 = 0 := by
    rw [Nat.factorization_prod hSne, Finset.sum_apply']
    refine Finset.sum_eq_zero ?_
    intro p hp
    have hpr := (hP p hp).1
    have hne2 : p ≠ 2 := by
      have : 3 ≤ p := (Finset.mem_Icc.mp (hS hp)).1
      omega
    apply Nat.factorization_eq_zero_of_not_dvd
    intro hd
    exact hne2 (Eq.symm ((Nat.Prime.eq_one_or_self_of_dvd hpr 2 hd).resolve_left (by decide)))
  have hR0 : 2 * b ≠ 0 := by omega
  have hR1 : ∏ p ∈ S, p ≠ 0 := Finset.prod_ne_zero_iff.mpr hSne
  have hR : ((2 * b) * ∏ p ∈ S, p).factorization 2 = a + 1 := by
    have hmul := Nat.factorization_mul hR0 hR1
    have happ : ((2 * b) * ∏ p ∈ S, p).factorization 2 =
        (2 * b).factorization 2 + (∏ p ∈ S, p).factorization 2 := by
      simpa [Finsupp.add_apply] using congrArg (fun f : ℕ →₀ ℕ => f 2) hmul
    rw [happ, hv2b, hprod0]
  have hU : u ≠ 0 := by
    refine Finset.prod_ne_zero_iff.mpr ?_
    intro q hq
    omega
  have hOne : ∀ p ∈ S, 1 + p ≠ 0 := by
    intro p hp
    omega
  have hL : (u * ∏ p ∈ S, (1 + p)).factorization 2 =
      u.factorization 2 + ∑ p ∈ S, (1 + p).factorization 2 := by
    have hmul := Nat.factorization_mul hU (Finset.prod_ne_zero_iff.mpr hOne)
    have happ : (u * ∏ p ∈ S, (1 + p)).factorization 2 =
        u.factorization 2 + (∏ p ∈ S, (1 + p)).factorization 2 := by
      simpa [Finsupp.add_apply] using congrArg (fun f : ℕ →₀ ℕ => f 2) hmul
    have hsum : (∏ p ∈ S, (1 + p)).factorization 2 = ∑ p ∈ S, (1 + p).factorization 2 := by
      rw [Nat.factorization_prod hOne, Finset.sum_apply']
    rw [happ, hsum]
  have htot : ∑ p ∈ S, (1 + p).factorization 2 + u.factorization 2 = a + 1 := by
    have hsame : (u * ∏ p ∈ S, (1 + p)).factorization 2 =
        ((2 * b) * ∏ p ∈ S, p).factorization 2 := by
      rw [hEq]
    rw [Nat.add_comm, ← hL, hsame, hR]
  have hge : ∀ p ∈ S, 1 ≤ (1 + p).factorization 2 := by
    intro p hp
    have hpr := (hP p hp).1
    have hne2 : p ≠ 2 := by
      have : 3 ≤ p := (Finset.mem_Icc.mp (hS hp)).1
      omega
    have hmod : p % 2 = 1 := by
      have hlt : p % 2 < 2 := Nat.mod_lt _ (by decide)
      have hne0 : p % 2 ≠ 0 := by
        intro z
        have hd : 2 ∣ p := (Nat.dvd_iff_mod_eq_zero).mpr z
        exact hne2 (Eq.symm ((Nat.Prime.eq_one_or_self_of_dvd hpr 2 hd).resolve_left (by decide)))
      omega
    have hdvd : 2 ∣ 1 + p := by
      have h := Nat.div_add_mod p 2
      rw [hmod] at h
      exact ⟨p / 2 + 1, by omega⟩
    have hne0 : (1 + p).factorization 2 ≠ 0 := by
      intro h0
      rw [Nat.factorization_def _ Nat.prime_two, padicValNat.eq_zero_iff] at h0
      rcases h0 with h | h | h
      · cases h
      · omega
      · exact h hdvd
    omega
  refine ⟨?_, ?_⟩
  · omega
  · have hcard : S.card ≤ ∑ p ∈ S, (1 + p).factorization 2 := by
      rw [Finset.card_eq_sum_ones]
      exact Finset.sum_le_sum hge
    omega

