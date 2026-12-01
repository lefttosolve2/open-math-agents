import OMAReductions.R_Erdos1052_erdos_1052_R1_H2_R1_H2_R4_H1_R1

/-! Every counted prime divides a factor of the unitary divisor sum. Since it is
three modulo four, the source exponent is odd. A divisor missing the linear
factor must come from a repeated prime congruent to one modulo three. -/

namespace OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H2_R4_H1_R1_H2_R1

-- Prime divisors supplied by linear factors of odd-exponent sources.
def H1 : Prop :=
  ∃ A : ℕ, ∀ n : ℕ, Erdos1052.IsUnitaryPerfect n → ¬ Squarefree (n / 2 ^ padicValNat 2 n) →
    ∀ S : Finset ℕ, (∀ p, p ∈ S ↔ p.Prime ∧ p ≠ 2 ∧ p ^ 2 ∣ n) →
    (∀ z ∈ S, 128 ≤ z ∧ S.card + 3 ≤ z) →
    ∏ z ∈ S, (((z : ℚ) + 1) / ((z : ℚ) - 2 - (S.card : ℚ))) ≤ 2101 / 2097 →
    4 ∣ padicValNat 2 n → 3 ∣ n →
    (∀ N : Finset ℕ, S ⊆ N → (∀ z ∈ N, z.Prime ∧ 128 ≤ z ∧ N.card + 3 ≤ z) →
      ∏ z ∈ N, (((z : ℚ) + 1) / ((z : ℚ) - 2 - (N.card : ℚ))) ≤ 2101 / 2097 →
      (∃ z ∈ N, z ∣ 2 ^ padicValNat 2 n + 1 ∧ z % 3 = 2) ∧
      ∀ z ∈ N, z % 3 = 2 → Even (n.factorization z)) →
    ∀ T : Finset ℕ, (∀ p ∈ T, p.Prime ∧ p ∉ S ∧ p ≤ padicValNat 2 n ∧ p % 12 = 7 ∧
      (∀ r ∈ Finset.range 128, r.Prime → r ≠ 2 → ¬ r ∣ p+1) ∧
      ∃ q ∈ n.primeFactors, ¬ Even (n.factorization q) ∧ p ∣ q+1) → T.card ≤ A

-- Remaining prime divisors supplied by repeated primes congruent to one modulo three.
def H2 : Prop :=
  ∃ A : ℕ, ∀ n : ℕ, Erdos1052.IsUnitaryPerfect n → ¬ Squarefree (n / 2 ^ padicValNat 2 n) →
    ∀ S : Finset ℕ, (∀ p, p ∈ S ↔ p.Prime ∧ p ≠ 2 ∧ p ^ 2 ∣ n) →
    (∀ z ∈ S, 128 ≤ z ∧ S.card + 3 ≤ z) →
    ∏ z ∈ S, (((z : ℚ) + 1) / ((z : ℚ) - 2 - (S.card : ℚ))) ≤ 2101 / 2097 →
    4 ∣ padicValNat 2 n → 3 ∣ n →
    (∀ N : Finset ℕ, S ⊆ N → (∀ z ∈ N, z.Prime ∧ 128 ≤ z ∧ N.card + 3 ≤ z) →
      ∏ z ∈ N, (((z : ℚ) + 1) / ((z : ℚ) - 2 - (N.card : ℚ))) ≤ 2101 / 2097 →
      (∃ z ∈ N, z ∣ 2 ^ padicValNat 2 n + 1 ∧ z % 3 = 2) ∧
      ∀ z ∈ N, z % 3 = 2 → Even (n.factorization z)) →
    ∀ T : Finset ℕ, (∀ p ∈ T, p.Prime ∧ p ∉ S ∧ p ≤ padicValNat 2 n ∧ p % 12 = 7 ∧
      (∀ r ∈ Finset.range 128, r.Prime → r ≠ 2 → ¬ r ∣ p+1) ∧
      ∃ q ∈ S, q % 3 = 1 ∧ ¬ Even (n.factorization q) ∧ ¬ p ∣ q+1 ∧
        p ∣ 1 + q ^ n.factorization q) → T.card ≤ A

private lemma source_odd {p q e : ℕ} (hp : p.Prime) (res : p % 12 = 7)
    (hd : p ∣ 1 + q^e) : ¬ Even e := by
  rintro ⟨k, rfl⟩
  let : Fact p.Prime := ⟨hp⟩
  have hz := (ZMod.natCast_eq_zero_iff _ p).mpr hd
  push_cast at hz
  rw [pow_add] at hz
  have hs : ((q : ZMod p)^k)^2 = -1 := by linear_combination hz
  exact ZMod.mod_four_ne_three_of_sq_eq_neg_one hs (by omega)

theorem main : H1 → H2 → OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H2_R4_H1_R1.H2 := by
  classical
  rintro ⟨A, linear⟩ ⟨B, higher⟩
  refine ⟨A+B, fun n hn ns S spec large prod four three ext => ?_⟩
  let P := n.primeFactors.filter (fun p => p ≠ 2 ∧ n.factorization p = 1 ∧ p ≤ padicValNat 2 n)
  let T := (P.filter (fun p => p%12=7)).filter (fun p =>
    ∀ r ∈ Finset.range 128, r.Prime → r ≠ 2 → ¬ r ∣ p+1)
  let L := T.filter (fun p => ∃ q ∈ n.primeFactors, ¬ Even (n.factorization q) ∧ p ∣ q+1)
  change T.card ≤ A+B
  have info (p : ℕ) (h : p ∈ T) :
      p ∈ n.primeFactors ∧ p.Prime ∧ p ∉ S ∧ p ≤ padicValNat 2 n ∧ p%12=7 ∧
      (∀ r ∈ Finset.range 128, r.Prime → r ≠ 2 → ¬ r ∣ p+1) := by
    obtain ⟨ht, rough⟩ := Finset.mem_filter.mp h
    obtain ⟨hp, res⟩ := Finset.mem_filter.mp ht
    obtain ⟨mem, _, exp, le⟩ := Finset.mem_filter.mp hp
    have prime := Nat.prime_of_mem_primeFactors mem
    refine ⟨mem, prime, fun hS => ?_, le, res, rough⟩
    have hh := (prime.pow_dvd_iff_le_factorization hn.2.ne').mp ((spec p).mp hS).2.2
    omega
  have hL := linear n hn ns S spec large prod four three ext L (by
    intro p hp
    obtain ⟨ht, src⟩ := Finset.mem_filter.mp hp
    obtain ⟨_, prime, out, le, res, rough⟩ := info p ht
    exact ⟨prime, out, le, res, rough, src⟩)
  have hR := higher n hn ns S spec large prod four three ext (T \ L) (by
    intro p hp
    obtain ⟨ht, miss⟩ := Finset.mem_sdiff.mp hp
    obtain ⟨mem, prime, out, le, res, rough⟩ := info p ht
    have hd : p ∣ ∏ q ∈ n.primeFactors, (1 + q ^ n.factorization q) := by
      rw [OMA.R_Erdos1052_erdos_1052_R1_H2_R1.prod_eq_two_mul hn]
      exact dvd_mul_of_dvd_right (Nat.dvd_of_mem_primeFactors mem) 2
    obtain ⟨q, hq, div⟩ := (prime.prime.dvd_finsetProd_iff _).mp hd
    have odd := source_odd prime res div
    have nonlin : ¬ p ∣ q+1 := fun h => miss (Finset.mem_filter.mpr ⟨ht, q, hq, odd, h⟩)
    have neone : n.factorization q ≠ 1 := fun h => nonlin (by simpa [h, Nat.add_comm] using div)
    have pos := (Nat.prime_of_mem_primeFactors hq).dvd_iff_one_le_factorization hn.2.ne'
    have lo := pos.mp (Nat.dvd_of_mem_primeFactors hq)
    have ne2 : q ≠ 2 := by
      rintro rfl
      apply odd
      rw [Nat.factorization_def n Nat.prime_two]
      exact even_iff_two_dvd.mpr (dvd_trans (by decide : 2 ∣ 4) four)
    have qp := Nat.prime_of_mem_primeFactors hq
    have hS := (spec q).mpr ⟨qp, ne2, (qp.pow_dvd_iff_le_factorization hn.2.ne').mpr (by omega)⟩
    have ex := (ext S (fun _ h => h) (fun z hz => ⟨((spec z).mp hz).1, large z hz⟩) prod).2
    have not2 : q%3 ≠ 2 := fun h => odd (ex q hS h)
    have not0 : q%3 ≠ 0 := by
      intro h
      have eq := (Nat.prime_dvd_prime_iff_eq (by decide : Nat.Prime 3) qp).mp (Nat.dvd_of_mod_eq_zero h)
      have := (large q hS).1
      omega
    exact ⟨prime, out, le, res, rough, q, hS, by omega, odd, nonlin, div⟩)
  have partition := Finset.card_sdiff_add_card_eq_card (show L ⊆ T from Finset.filter_subset _ _)
  omega

end OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H2_R4_H1_R1_H2_R1
