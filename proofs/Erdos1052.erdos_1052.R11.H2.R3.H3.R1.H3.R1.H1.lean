import OMAReductions.R_Erdos1052_erdos_1052_R11_H2_R3_H3_R1_H3_R1
-- Credit: @phigrosgame
-- LTE with x = 2^(q-1): q^(v_q(2^a+1)) ≤ (2^(q-1)-1)·a < 2^q·a for odd q, so a P-smooth 2^a+1
-- is at most (2^P·a)^(P+1), which is below 2^a for all large a.

namespace PhigrosErdos1052Smooth

theorem key (q a : ℕ) (hq : q.Prime) (hq2 : q ≠ 2) (ha : 0 < a) :
    q ^ padicValNat q (2 ^ a + 1) ≤ 2 ^ q * a := by
  have := Fact.mk hq
  have hodd : Odd q := hq.odd_of_ne_two hq2
  have hq3 : 3 ≤ q := by have := hq.two_le; omega
  have hn2 : ¬ q ∣ 2 := fun h => hq2 ((Nat.prime_dvd_prime_iff_eq hq Nat.prime_two).mp h)
  set x := 2 ^ (q - 1) with hx
  have hx1 : 1 < x := Nat.one_lt_two_pow (by omega)
  have hcop : Nat.Coprime 2 q := (Nat.coprime_primes Nat.prime_two hq).mpr (Ne.symm hq2)
  have hferm : x ≡ 1 [MOD q] := by
    have := Nat.ModEq.pow_totient hcop
    rwa [Nat.totient_prime hq] at this
  have hdvd : q ∣ x - 1 := (Nat.modEq_iff_dvd' hx1.le).mp hferm.symm
  have hnx : ¬ q ∣ x := fun h => hn2 (hq.dvd_of_dvd_pow h)
  have hlte : padicValNat q (x ^ (2 * a) - 1 ^ (2 * a)) =
      padicValNat q (x - 1) + padicValNat q (2 * a) :=
    padicValNat.pow_sub_pow hodd hx1 hdvd hnx (by omega)
  rw [one_pow] at hlte
  have h2a : padicValNat q (2 * a) = padicValNat q a := by
    rw [padicValNat.mul (by norm_num) (by omega), padicValNat.eq_zero_of_not_dvd hn2, zero_add]
  have hd1 : 2 ^ a + 1 ∣ 2 ^ (2 * a) - 1 := by
    have h1 : 1 ≤ 2 ^ a := Nat.one_le_two_pow
    have e : 2 ^ (2 * a) - 1 = (2 ^ a + 1) * (2 ^ a - 1) := by
      rw [pow_mul', sq]
      zify [h1, Nat.one_le_two_pow, Nat.one_le_iff_ne_zero.mpr (by positivity : 2 ^ a * 2 ^ a ≠ 0)]
      ring
    rw [e]; exact dvd_mul_right _ _
  have hd2 : 2 ^ (2 * a) - 1 ∣ x ^ (2 * a) - 1 := by
    rw [hx, ← pow_mul]
    exact Nat.pow_sub_one_dvd_pow_sub_one 2 (dvd_mul_left _ _)
  have hne : x ^ (2 * a) - 1 ≠ 0 := by
    have : 1 < x ^ (2 * a) := Nat.one_lt_pow (by omega) hx1
    omega
  have hv : padicValNat q (2 ^ a + 1) ≤ padicValNat q (x ^ (2 * a) - 1) :=
    (padicValNat_dvd_iff_le hne).mp ((pow_padicValNat_dvd).trans (hd1.trans hd2))
  have hA : q ^ padicValNat q (x - 1) ≤ x - 1 := Nat.le_of_dvd (by omega) pow_padicValNat_dvd
  have hB : q ^ padicValNat q a ≤ a := Nat.le_of_dvd ha pow_padicValNat_dvd
  have hxq : x - 1 ≤ 2 ^ q := le_trans (Nat.sub_le _ _) (Nat.pow_le_pow_right (by norm_num) (by omega))
  calc q ^ padicValNat q (2 ^ a + 1)
      ≤ q ^ (padicValNat q (x - 1) + padicValNat q a) := by
        apply Nat.pow_le_pow_right hq.pos; rw [← h2a, ← hlte]; exact hv
    _ = q ^ padicValNat q (x - 1) * q ^ padicValNat q a := pow_add _ _ _
    _ ≤ (x - 1) * a := Nat.mul_le_mul hA hB
    _ ≤ 2 ^ q * a := Nat.mul_le_mul_right _ hxq

end PhigrosErdos1052Smooth

open Filter in
theorem OMA.solution : OMA.R_Erdos1052_erdos_1052_R11_H2_R3_H3_R1_H3_R1.H1 := by
  intro P
  have ht := tendsto_pow_const_div_const_pow_of_one_lt (P + 1) (by norm_num : (1 : ℝ) < 2)
  obtain ⟨B, hB⟩ := eventually_atTop.mp
    (ht.eventually (gt_mem_nhds (by positivity : (0 : ℝ) < 1 / 2 ^ (P * (P + 1)))))
  refine ⟨max B 1, fun a hsmooth => ?_⟩
  by_contra hlt
  replace hlt := not_le.mp hlt
  have ha : 0 < a := by omega
  have hBa := hB a (by omega)
  rw [div_lt_div_iff₀ (by positivity) (by positivity)] at hBa
  have hreal : (2 : ℝ) ^ (P * (P + 1)) * (a : ℝ) ^ (P + 1) < 2 ^ a := by linarith
  have hnat : 2 ^ (P * (P + 1)) * a ^ (P + 1) < 2 ^ a := by exact_mod_cast hreal
  have hn0 : 2 ^ a + 1 ≠ 0 := by omega
  have hprod := Nat.prod_primeFactors_pow_factorization hn0
  have hbound : ∀ q ∈ (2 ^ a + 1).primeFactors,
      q ^ (2 ^ a + 1).factorization q ≤ 2 ^ P * a := by
    intro q hqm
    have hq := Nat.prime_of_mem_primeFactors hqm
    have hqd := Nat.dvd_of_mem_primeFactors hqm
    have hqP := hsmooth q hq hqd
    have hq2 : q ≠ 2 := by
      rintro rfl
      have : 2 ∣ 2 ^ a := dvd_pow_self 2 (by omega)
      omega
    rw [Nat.factorization_def _ hq]
    exact (PhigrosErdos1052Smooth.key q a hq hq2 ha).trans
      (Nat.mul_le_mul_right _ (Nat.pow_le_pow_right (by norm_num) hqP))
  have hcard : (2 ^ a + 1).primeFactors.card ≤ P + 1 := by
    have hsub : (2 ^ a + 1).primeFactors ⊆ Finset.range (P + 1) := fun q hq =>
      Finset.mem_range.mpr (Nat.lt_succ_of_le
        (hsmooth q (Nat.prime_of_mem_primeFactors hq) (Nat.dvd_of_mem_primeFactors hq)))
    simpa using Finset.card_le_card hsub
  have h1 : 2 ^ a + 1 ≤ (2 ^ P * a) ^ (P + 1) := by
    calc 2 ^ a + 1 = ∏ q ∈ (2 ^ a + 1).primeFactors, q ^ (2 ^ a + 1).factorization q := hprod
      _ ≤ (2 ^ P * a) ^ (2 ^ a + 1).primeFactors.card := Finset.prod_le_pow_card _ _ _ hbound
      _ ≤ (2 ^ P * a) ^ (P + 1) := Nat.pow_le_pow_right (by positivity) hcard
  have h2 : (2 ^ P * a) ^ (P + 1) = 2 ^ (P * (P + 1)) * a ^ (P + 1) := by
    rw [mul_pow, ← pow_mul]
  omega
