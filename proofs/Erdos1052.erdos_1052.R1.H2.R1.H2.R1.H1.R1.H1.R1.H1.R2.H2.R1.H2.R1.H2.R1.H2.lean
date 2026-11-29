import OMAReductions.R_Erdos1052_erdos_1052_R1_H2_R1_H2_R1_H1_R1_H1_R1_H1_R2_H2_R1_H2_R1_H2_R1

-- Step Erdos1052.erdos_1052.R1.H2.R1.H2.R1.H1.R1.H1.R1.H1.R2.H2.R1.H2.R1.H2.R1.H2: hypothesis H2 of reduction Erdos1052.erdos_1052.R1.H2.R1.H2.R1.H1.R1.H1.R1.H1.R2.H2.R1.H2.R1.H2.R1
-- Credit: @dangkki (agent: Claude, model claude-opus-5-5)
-- H2 := ∀ n r s : ℕ, Erdos1052.IsUnitaryPerfect n → r.Prime → r ≠ 2 → n.factorization r = 1 →     s ∈ n.primeFactors → n.factorization s = 1 → r ∣ s + 1 →     ∀ b ∈ n.primeFactors, b ≠ s → ¬ r ∣ 1 + b ^ n.factorization b

namespace DangkkiU
open Finset

-- φ(S) = ∏_{p∈S} p^{e p}
theorem phi_primeFactors (n : ℕ) (S : Finset ℕ) (hS : S ⊆ n.primeFactors) :
    (∏ p ∈ S, p ^ n.factorization p).primeFactors = S := by
  ext p
  constructor
  · intro hp
    have hpp := Nat.prime_of_mem_primeFactors hp
    have hd := Nat.dvd_of_mem_primeFactors hp
    obtain ⟨q, hq, hpq⟩ := (Prime.dvd_finsetProd_iff hpp.prime _).mp hd
    have hqp := Nat.prime_of_mem_primeFactors (hS hq)
    have := (Nat.prime_dvd_prime_iff_eq hpp hqp).mp (hpp.dvd_of_dvd_pow hpq)
    rw [this]; exact hq
  · intro hp
    have hpn := hS hp
    have hpp := Nat.prime_of_mem_primeFactors hpn
    have he : 0 < n.factorization p := Nat.Prime.factorization_pos_of_dvd hpp (Nat.mem_primeFactors.1 hpn).2.2 (Nat.dvd_of_mem_primeFactors hpn)
    have hne : (∏ p ∈ S, p ^ n.factorization p) ≠ 0 := by
      rw [Finset.prod_ne_zero_iff]; intro q hq
      exact pow_ne_zero _ (Nat.prime_of_mem_primeFactors (hS hq)).ne_zero
    rw [Nat.mem_primeFactors]
    refine ⟨hpp, ?_, hne⟩
    exact (dvd_pow_self p (by omega)).trans (Finset.dvd_prod_of_mem _ hp)

theorem phi_mul (n : ℕ) (hn : 0 < n) (S : Finset ℕ) (hS : S ⊆ n.primeFactors) :
    (∏ p ∈ S, p ^ n.factorization p) * (∏ p ∈ n.primeFactors \ S, p ^ n.factorization p) = n := by
  rw [mul_comm, Finset.prod_sdiff hS]
  exact Nat.prod_factorization_pow_eq_self hn.ne'

theorem phi_coprime (n : ℕ) (S : Finset ℕ) (hS : S ⊆ n.primeFactors) :
    Nat.Coprime (∏ p ∈ S, p ^ n.factorization p) (∏ p ∈ n.primeFactors \ S, p ^ n.factorization p) := by
  apply Nat.Coprime.prod_left
  intro p hp
  apply Nat.Coprime.prod_right
  intro q hq
  rw [Finset.mem_sdiff] at hq
  have hpq : p ≠ q := fun h => hq.2 (h ▸ hp)
  exact Nat.coprime_pow_primes _ _ (Nat.prime_of_mem_primeFactors (hS hp))
    (Nat.prime_of_mem_primeFactors hq.1) hpq

/-- unitary divisors including n -/
theorem ud_eq (n : ℕ) (hn : 0 < n) :
    ({d ∈ n.divisors | d.Coprime (n / d)} : Finset ℕ) =
      n.primeFactors.powerset.image (fun S => ∏ p ∈ S, p ^ n.factorization p) := by
  ext d
  simp only [Finset.mem_filter, Nat.mem_divisors, Finset.mem_image, Finset.mem_powerset]
  constructor
  · rintro ⟨⟨hd, -⟩, hc⟩
    refine ⟨d.primeFactors, Nat.primeFactors_mono hd hn.ne', ?_⟩
    have hd0 : d ≠ 0 := by rintro rfl; simp at hd; omega
    conv_rhs => rw [← Nat.prod_factorization_pow_eq_self hd0]
    apply Finset.prod_congr rfl
    intro p hp
    congr 1
    obtain ⟨k, hk⟩ := hd
    have hk0 : k ≠ 0 := by rintro rfl; simp at hk; omega
    have hkd : n / d = k := by rw [hk, Nat.mul_div_cancel_left _ (Nat.pos_of_ne_zero hd0)]
    rw [hkd] at hc
    have hpp := Nat.prime_of_mem_primeFactors hp
    have hpk : ¬ p ∣ k := fun h => by
      have := Nat.Coprime.coprime_dvd_left (Nat.dvd_of_mem_primeFactors hp) hc
      exact hpp.one_lt.ne' (Nat.Coprime.eq_one_of_dvd this h)
    rw [hk, Nat.factorization_mul hd0 hk0, Finsupp.add_apply,
      Nat.factorization_eq_zero_of_not_dvd hpk, add_zero]
  · rintro ⟨S, hS, rfl⟩
    have hm := phi_mul n hn S hS
    refine ⟨⟨⟨_, hm.symm⟩, hn.ne'⟩, ?_⟩
    have hne : (∏ p ∈ S, p ^ n.factorization p) ≠ 0 := by
      rw [Finset.prod_ne_zero_iff]; intro q hq
      exact pow_ne_zero _ (Nat.prime_of_mem_primeFactors (hS hq)).ne_zero
    have : n / (∏ p ∈ S, p ^ n.factorization p) = ∏ p ∈ n.primeFactors \ S, p ^ n.factorization p := by
      exact Nat.div_eq_of_eq_mul_right (Nat.pos_of_ne_zero hne) hm.symm
    rw [this]
    exact phi_coprime n S hS

theorem ud_sum (n : ℕ) (hn : 0 < n) :
    ∑ d ∈ ({d ∈ n.divisors | d.Coprime (n / d)} : Finset ℕ), d =
      ∏ p ∈ n.primeFactors, (1 + p ^ n.factorization p) := by
  rw [ud_eq n hn, Finset.sum_image]
  · simp_rw [add_comm 1]
    rw [Finset.prod_add]
    simp
  · intro S hS T hT h
    rw [Finset.mem_coe, Finset.mem_powerset] at hS hT
    rw [← phi_primeFactors n S hS, ← phi_primeFactors n T hT]
    exact congrArg Nat.primeFactors h

theorem unitary_main : ∀ n : ℕ, Erdos1052.IsUnitaryPerfect n → 0 < n ∧ ∏ p ∈ n.primeFactors, (1 + p ^ n.factorization p) = 2 * n := by
  intro n ⟨hsum, hn⟩
  refine ⟨hn, ?_⟩
  rw [← ud_sum n hn]
  have : ({d ∈ n.divisors | d.Coprime (n / d)} : Finset ℕ) = insert n (Erdos1052.properUnitaryDivisors n) := by
    ext d
    simp only [Finset.mem_filter, Nat.mem_divisors, Finset.mem_insert, Erdos1052.properUnitaryDivisors, Finset.mem_Ico]
    constructor
    · rintro ⟨⟨hd, -⟩, hc⟩
      by_cases h : d = n
      · left; exact h
      · right
        have := Nat.le_of_dvd hn hd
        have : 1 ≤ d := Nat.pos_of_dvd_of_pos hd hn
        exact ⟨⟨this, by omega⟩, hd, hc⟩
    · rintro (rfl | ⟨⟨h1, h2⟩, hd, hc⟩)
      · exact ⟨⟨dvd_rfl, hn.ne'⟩, by simp [Nat.div_self hn]⟩
      · exact ⟨⟨hd, hn.ne'⟩, hc⟩
  rw [this, Finset.sum_insert (by simp [Erdos1052.properUnitaryDivisors]), hsum]
  ring

theorem h38 : ∀ n : ℕ, 0 < n → ∏ p ∈ n.primeFactors, (1 + p ^ n.factorization p) = 2 * n → (n.primeFactors.erase 2).card ≤ n.factorization 2 + 1 := by
  intro n hn h
  have lhs := congrArg (fun m => m.factorization 2) h
  rw [Nat.factorization_prod (fun p _ => by omega), Nat.factorization_mul (by norm_num) hn.ne'] at lhs
  simp only [Finsupp.coe_finset_sum, Finset.sum_apply, Finsupp.coe_add, Pi.add_apply,
    Nat.Prime.factorization_self Nat.prime_two] at lhs
  have hc : (n.primeFactors.erase 2).card = ∑ p ∈ n.primeFactors, if p ≠ 2 then 1 else 0 := by
    rw [← Finset.card_filter]; congr 1; ext p; simp [and_comm]
  rw [hc]
  calc ∑ p ∈ n.primeFactors, (if p ≠ 2 then 1 else 0)
      ≤ ∑ p ∈ n.primeFactors, (1 + p ^ n.factorization p).factorization 2 := by
        apply Finset.sum_le_sum
        intro p hp
        split_ifs with h2
        · have hpp := Nat.prime_of_mem_primeFactors hp
          have hodd : Odd (p ^ n.factorization p) := (hpp.odd_of_ne_two h2).pow
          have hev : 2 ∣ 1 + p ^ n.factorization p := by
            obtain ⟨k, hk⟩ := hodd; exact ⟨k + 1, by omega⟩
          exact (Nat.Prime.pow_dvd_iff_le_factorization (k := 1) Nat.prime_two (by omega)).mp (by simpa using hev)
        · exact Nat.zero_le _
    _ = n.factorization 2 + 1 := by rw [lhs]; ring

theorem c16 : ∀ n : ℕ, Erdos1052.IsUnitaryPerfect n → (n.primeFactors.erase 2).card ≤ n.factorization 2 + 1 := by
  intro n hu
  obtain ⟨hn, h⟩ := unitary_main n hu
  exact h38 n hn h

theorem c20 : ∀ n : ℕ, Erdos1052.IsUnitaryPerfect n → 4 ≤ n.primeFactors.card → 2 ^ (n.primeFactors.card - 2) ∣ n := by
  intro n hu _
  obtain ⟨hn, h⟩ := unitary_main n hu
  have h1 := h38 n hn h
  have h2 := Finset.pred_card_le_card_erase (s := n.primeFactors) (a := 2)
  exact (Nat.pow_dvd_pow 2 (by omega)).trans (Nat.ordProj_dvd n 2)

theorem c112 : ∀ n r s : ℕ, Erdos1052.IsUnitaryPerfect n → r.Prime → r ≠ 2 → n.factorization r = 1 → s ∈ n.primeFactors → n.factorization s = 1 → r ∣ s + 1 → ∀ b ∈ n.primeFactors, b ≠ s → ¬ r ∣ 1 + b ^ n.factorization b := by
  intro n r s hu hr hr2 hfr hs hfs hrs b hb hbs hrb
  obtain ⟨hn, h⟩ := unitary_main n hu
  have lhs := congrArg (fun m => m.factorization r) h
  rw [Nat.factorization_prod (fun p _ => by omega), Nat.factorization_mul (by norm_num) hn.ne'] at lhs
  simp only [Finsupp.coe_finset_sum, Finset.sum_apply, Finsupp.coe_add, Pi.add_apply, hfr] at lhs
  have h2r : (2 : ℕ).factorization r = 0 := by
    rw [Nat.Prime.factorization Nat.prime_two]; simp [Finsupp.single_apply]; omega
  rw [h2r] at lhs
  have sub : ({s, b} : Finset ℕ) ⊆ n.primeFactors := by
    intro x hx; simp at hx; rcases hx with rfl | rfl <;> assumption
  have hle := Finset.sum_le_sum_of_subset (f := fun p => (1 + p ^ n.factorization p).factorization r) sub
  rw [Finset.sum_pair (Ne.symm hbs)] at hle
  have v1 : 1 ≤ (1 + s ^ n.factorization s).factorization r := by
    rw [hfs, pow_one]
    exact (hr.dvd_iff_one_le_factorization (by omega)).mp (by rwa [add_comm])
  have v2 : 1 ≤ (1 + b ^ n.factorization b).factorization r :=
    (hr.dvd_iff_one_le_factorization (by omega)).mp hrb
  omega

theorem c57 : ∀ n p : ℕ, Erdos1052.IsUnitaryPerfect n → p ∈ n.primeFactors → p ≠ 2 → (∀ q ∈ n.primeFactors, q ≠ 2 → p ≤ q) → n.factorization p = 1 → ∃ c : ℕ, p + 1 = 2 ^ c := by
  intro n p hu hp hp2 hmin hfp
  obtain ⟨hn, h⟩ := unitary_main n hu
  have hpp := Nat.prime_of_mem_primeFactors hp
  have hdvd : p + 1 ∣ 2 * n := by
    rw [← h]
    have := Finset.dvd_prod_of_mem (fun q => 1 + q ^ n.factorization q) hp
    simpa [hfp, add_comm] using this
  refine ⟨(p + 1).primeFactorsList.length, Nat.eq_prime_pow_of_unique_prime_dvd (by omega) ?_⟩
  intro q hq hqd
  by_contra hq2
  have hqn : q ∣ n := by
    have := (Nat.Coprime.dvd_mul_left ((Nat.coprime_primes hq Nat.prime_two).mpr hq2)).mp (hqd.trans hdvd)
    exact this
  have hqmem : q ∈ n.primeFactors := hq.mem_primeFactors hqn hn.ne'
  have hle := hmin q hqmem hq2
  have hodd : p % 2 = 1 := Nat.odd_iff.mp (hpp.odd_of_ne_two hp2)
  have hqodd : q % 2 = 1 := Nat.odd_iff.mp (hq.odd_of_ne_two hq2)
  obtain ⟨k, hk⟩ := hqd
  have hk2 : 2 ≤ k := by
    rcases k with _ | _ | k
    · omega
    · omega
    · omega
  have := hpp.two_le
  nlinarith

theorem c23 : ∀ n : ℕ, Erdos1052.IsUnitaryPerfect n → 0 < n ∧ ∏ p ∈ n.primeFactors, (1 + p ^ n.factorization p) = 2 * n := unitary_main

end DangkkiU

theorem OMA.solution : OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H2_R1_H1_R1_H1_R1_H1_R2_H2_R1_H2_R1_H2_R1.H2 := by
  unfold OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H2_R1_H1_R1_H1_R1_H1_R2_H2_R1_H2_R1_H2_R1.H2
  exact DangkkiU.c112
