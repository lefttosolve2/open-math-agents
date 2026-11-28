import OMAReductions.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H3_R1_H4_R1

/-!
For numbers prime to three, each prime congruent to two modulo three has even
exponent in the unitary perfect number. In contrast the factor from the prime
two is itself two modulo three. It therefore supplies an odd multiplicity of
some such prime z. Valuation balance forces another odd prime q to supply odd
multiplicity at z. The two remaining families distinguish a simple source,
necessarily satisfying q + 1 ≥ 4z, from a second repeated prime in S.
Since 8 divides the exponent of two, z must be at least 257: every smaller
candidate prime gives 256 odd multiplicative order modulo that prime.
-/

namespace OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H3_R1_H4_R1_H3_R1

def H1 : Prop :=
  ∃ A : ℕ, ∀ n : ℕ, Erdos1052.IsUnitaryPerfect n →
    ∀ S : Finset ℕ, (∀ p, p ∈ S ↔ p.Prime ∧ p ≠ 2 ∧ p ^ 2 ∣ n) → 2 ≤ S.card →
    ¬ ((∀ z ∈ S, 128 ≤ z ∧ S.card + 3 ≤ z) ∧
      ∏ z ∈ S, (((z : ℚ) + 1) / ((z : ℚ) - 2 - (S.card : ℚ))) ≤ 2101 / 2097) →
    ¬ 3 ∣ n → padicValNat 2 n % 2 = 0 → 125 ≤ padicValNat 2 n →
    (∀ p ∈ n.primeFactors, p ≠ 2 → n.factorization p = 1 → p % 3 = 1) →
    (∀ q ∈ n.primeFactors, q % 3 = 2 → n.factorization q % 2 = 0) →
    (∃ z ∈ S, z % 3 = 2 ∧ z ∣ 2 ^ padicValNat 2 n + 1) →
    n.primeFactors.card % 2 = 1 →
    (∀ z ∈ S, z ^ 2 ∣ 2 ^ padicValNat 2 n + 1 ∨
      ∃ q ∈ n.primeFactors, q ≠ 2 ∧ q ≠ z ∧ z ∣ 1 + q ^ n.factorization q) →
    padicValNat 2 n % 8 = 0 → (padicValNat 2 n % 16 = 8 → 257 ∈ S) →
    (padicValNat 2 n % 32 = 16 → 65537 ∈ S) →
    ∀ z ∈ S, 257 ≤ z → z % 3 = 2 → (1 + 2 ^ padicValNat 2 n : ℕ).factorization z % 2 = 1 →
    ∀ q ∈ n.primeFactors, q ≠ 2 → q ≠ z → (1 + q ^ n.factorization q).factorization z % 2 = 1 →
    n.factorization q = 1 → 4 * z ≤ 1 + q → padicValNat 2 n ≤ A

def H2 : Prop :=
  ∃ A : ℕ, ∀ n : ℕ, Erdos1052.IsUnitaryPerfect n →
    ∀ S : Finset ℕ, (∀ p, p ∈ S ↔ p.Prime ∧ p ≠ 2 ∧ p ^ 2 ∣ n) → 2 ≤ S.card →
    ¬ ((∀ z ∈ S, 128 ≤ z ∧ S.card + 3 ≤ z) ∧
      ∏ z ∈ S, (((z : ℚ) + 1) / ((z : ℚ) - 2 - (S.card : ℚ))) ≤ 2101 / 2097) →
    ¬ 3 ∣ n → padicValNat 2 n % 2 = 0 → 125 ≤ padicValNat 2 n →
    (∀ p ∈ n.primeFactors, p ≠ 2 → n.factorization p = 1 → p % 3 = 1) →
    (∀ q ∈ n.primeFactors, q % 3 = 2 → n.factorization q % 2 = 0) →
    (∃ z ∈ S, z % 3 = 2 ∧ z ∣ 2 ^ padicValNat 2 n + 1) →
    n.primeFactors.card % 2 = 1 →
    (∀ z ∈ S, z ^ 2 ∣ 2 ^ padicValNat 2 n + 1 ∨
      ∃ q ∈ n.primeFactors, q ≠ 2 ∧ q ≠ z ∧ z ∣ 1 + q ^ n.factorization q) →
    padicValNat 2 n % 8 = 0 → (padicValNat 2 n % 16 = 8 → 257 ∈ S) →
    (padicValNat 2 n % 32 = 16 → 65537 ∈ S) →
    ∀ z ∈ S, 257 ≤ z → z % 3 = 2 → (1 + 2 ^ padicValNat 2 n : ℕ).factorization z % 2 = 1 →
    ∀ q ∈ n.primeFactors, q ≠ 2 → q ≠ z → (1 + q ^ n.factorization q).factorization z % 2 = 1 →
    q ∈ S → padicValNat 2 n ≤ A

-- An odd valuation in the 2-primary balance factor must be paired with an
-- odd valuation in another factor, since its exponent on the right is even.

open OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1 (prod_eq_two_mul
  prod_primeFactors_pow_self two_dvd_of_isUnitaryPerfect)
open OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H3_R1 (pmod_one
  pmod_two_even fact_pos fact2_eq dvd_of_dvd_two_mul cop2 dvd_two_mul_of_src)

private theorem odd_factor {m : ℕ} (hm : m % 3 = 2) :
    ∃ z ∈ m.primeFactors, z % 3 = 2 ∧ m.factorization z % 2 = 1 := by
  by_contra! h
  have hn : m ≠ 0 := by omega
  have ones : ∀ z ∈ m.primeFactors, z ^ m.factorization z % 3 = 1 := by
    intro z hz
    have h0 : z % 3 ≠ 0 := by
      intro hd
      have := (Nat.dvd_of_mod_eq_zero hd).trans (Nat.dvd_of_mem_primeFactors hz)
      omega
    by_cases h1 : z % 3 = 1
    · exact pmod_one h1
    · have h2 : z % 3 = 2 := by omega
      have := h z hz h2
      exact pmod_two_even h2 (by omega)
  have : m % 3 = 1 := by
    conv_lhs => rw [← prod_primeFactors_pow_self hn]
    rw [Finset.prod_nat_mod, Finset.prod_congr rfl ones, Finset.prod_const_one]
    norm_num
  omega

-- For every candidate below 257, the order of 256 divides the odd part
-- of z - 1. Such a prime cannot divide one plus any power of 256.
set_option maxRecDepth 4096 in
private theorem large_prime {z a : ℕ} (hz : z.Prime) (hz2 : z ≠ 2)
    (hz3 : z % 3 = 2) (ha : 8 ∣ a) (hd : z ∣ 1 + 2 ^ a) : 257 ≤ z := by
  by_contra! small
  have certificate : ∀ p : Fin 257, Nat.Prime p.val → p.val % 3 = 2 → p.val ≠ 2 →
      let m := (p.val - 1) / Nat.gcd (p.val - 1) 256
      m % 2 = 1 ∧ 256 ^ m % p.val = 1 := by decide
  let m := (z - 1) / Nat.gcd (z - 1) 256
  obtain ⟨hodd, hpow⟩ := certificate ⟨z, small⟩ hz hz3 hz2
  change m % 2 = 1 at hodd
  change 256 ^ m % z = 1 at hpow
  have hm : Odd m := Nat.odd_iff.mpr hodd
  obtain ⟨k, rfl⟩ := ha
  rw [pow_mul, show (2 : ℕ)^8 = 256 by decide] at hd
  have hd' : z ∣ 1 + (256 ^ k) ^ m := hd.trans (by
    simpa only [one_pow] using hm.nat_add_dvd_pow_add_pow 1 (256 ^ k))
  have eqm : 256 ^ m ≡ 1 [MOD z] := by
    simpa only [Nat.ModEq, Nat.mod_eq_of_lt hz.one_lt] using hpow
  have eqk := (eqm.pow k).add_left 1
  rw [one_pow, ← pow_mul, mul_comm m k, pow_mul] at eqk
  have hd2 : z ∣ 2 := Nat.modEq_zero_iff_dvd.mp (eqk.symm.trans (Nat.modEq_zero_iff_dvd.mpr hd'))
  exact hz2 ((Nat.prime_dvd_prime_iff_eq hz Nat.prime_two).mp hd2)

private theorem odd_summand {T : Finset ℕ} {f : ℕ → ℕ}
    (h : (∑ q ∈ T, f q) % 2 = 1) : ∃ q ∈ T, f q % 2 = 1 := by
  classical
  induction T using Finset.induction_on with
  | empty => simp at h
  | insert x T hx ih =>
    rw [Finset.sum_insert hx] at h
    by_cases he : f x % 2 = 1
    · exact ⟨x, Finset.mem_insert_self .., he⟩
    · obtain ⟨q, hq, hv⟩ := ih (by omega)
      exact ⟨q, Finset.mem_insert_of_mem hq, hv⟩

theorem main : H1 → H2 → OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H3_R1_H4_R1.H3 := by
  rintro ⟨A, simple⟩ ⟨B, repeated⟩
  refine ⟨max A B, ?_⟩
  intro n h S hS hc hna h3 he hl hs hev hz hcard hsrc h8 h257 h65537
  let F := 1 + 2 ^ n.factorization 2
  have hpos : 0 < n.factorization 2 := by rw [fact2_eq]; omega
  have hFm : F % 3 = 2 := by
    have := pmod_two_even (q := 2) (e := n.factorization 2) (by decide) (by rwa [fact2_eq])
    dsimp [F]
    omega
  obtain ⟨z, hzF, hz3, hv⟩ := odd_factor hFm
  have hzp := Nat.prime_of_mem_primeFactors hzF
  have hzd := Nat.dvd_of_mem_primeFactors hzF
  have hz2 : z ≠ 2 := by
    rintro rfl
    have hd : 2 ∣ 2 ^ n.factorization 2 := dvd_pow_self _ hpos.ne'
    change 2 ∣ 1 + 2 ^ n.factorization 2 at hzd
    omega
  have hlarge := large_prime hzp hz2 hz3 (a := n.factorization 2)
    (by rw [fact2_eq]; exact Nat.dvd_of_mod_eq_zero h8) hzd
  have ht := Nat.mem_primeFactors.mpr ⟨Nat.prime_two, two_dvd_of_isUnitaryPerfect h, h.2.ne'⟩
  have hzn := dvd_of_dvd_two_mul (cop2 hzp hz2) (dvd_two_mul_of_src h ht hzd)
  have hzf := Nat.mem_primeFactors.mpr ⟨hzp, hzn, h.2.ne'⟩
  have hez := hev z hzf hz3
  have hpz := fact_pos hzf
  have hzs := (hS z).mpr ⟨hzp, hz2, (hzp.pow_dvd_iff_le_factorization h.2.ne').mpr (by omega)⟩
  let T := n.primeFactors.erase 2
  let g := fun q : ℕ => 1 + q ^ n.factorization q
  have E := prod_eq_two_mul h
  rw [← Finset.mul_prod_erase _ _ ht] at E
  change F * (∏ q ∈ T, g q) = 2 * n at E
  have val := congrArg (fun m : ℕ => m.factorization z) E
  have hnz : ∀ q ∈ T, g q ≠ 0 := fun q _ => by simp [g]
  have hznd : ¬ z ∣ 2 := fun hd => hz2 ((Nat.prime_dvd_prime_iff_eq hzp Nat.prime_two).mp hd)
  simp only [Nat.factorization_mul (show F ≠ 0 by simp [F]) (Finset.prod_ne_zero_iff.mpr hnz),
    Nat.factorization_mul (by decide : 2 ≠ 0) h.2.ne', Finsupp.add_apply,
    Nat.factorization_eq_zero_of_not_dvd hznd, zero_add,
    Nat.factorization_prod_apply hnz] at val
  obtain ⟨q, hqT, hqv⟩ := odd_summand (f := fun q => (g q).factorization z) (T := T) (by omega)
  have hq := Finset.mem_of_mem_erase hqT
  have hq2 := Finset.ne_of_mem_erase hqT
  have hdiv : z ∣ g q := by
    by_contra hd
    rw [Nat.factorization_eq_zero_of_not_dvd hd] at hqv
    contradiction
  have hqz : q ≠ z := by
    rintro rfl
    have hd : q ∣ q ^ n.factorization q := dvd_pow_self _ (by have := fact_pos hq; omega)
    have hone : q ∣ 1 := (Nat.dvd_add_left hd).mp hdiv
    exact hzp.one_lt.ne' (Nat.dvd_one.mp hone)
  rw [show F = 1 + 2 ^ padicValNat 2 n by rw [← fact2_eq]] at hv
  by_cases h1 : n.factorization q = 1
  · have hq3 := hs q hq hq2 h1
    change z ∣ 1 + q ^ n.factorization q at hdiv
    rw [h1, pow_one] at hdiv
    obtain ⟨d, hd⟩ := hdiv
    have hqo := (Nat.prime_of_mem_primeFactors hq).odd_of_ne_two hq2
    have hzo := hzp.odd_of_ne_two hz2
    obtain ⟨u, hu⟩ := hqo
    obtain ⟨v, hvz⟩ := hzo
    have hbig : 4 ≤ d := by
      by_contra! hlt
      interval_cases d <;> omega
    have bound : 4 * z ≤ 1 + q := by
      rw [hd, mul_comm 4 z]
      exact Nat.mul_le_mul_left z hbig
    apply le_trans _ (le_max_left A B)
    exact simple n h S hS hc hna h3 he hl hs hev hz hcard hsrc h8 h257 h65537
      z hzs hlarge hz3 hv q hq hq2 hqz hqv h1 bound
  · have hqs := (hS q).mpr ⟨Nat.prime_of_mem_primeFactors hq, hq2,
      ((Nat.prime_of_mem_primeFactors hq).pow_dvd_iff_le_factorization h.2.ne').mpr
        (by have := fact_pos hq; omega)⟩
    apply le_trans _ (le_max_right A B)
    exact repeated n h S hS hc hna h3 he hl hs hev hz hcard hsrc h8 h257 h65537
      z hzs hlarge hz3 hv q hq hq2 hqz hqv hqs

end OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H3_R1_H4_R1_H3_R1
