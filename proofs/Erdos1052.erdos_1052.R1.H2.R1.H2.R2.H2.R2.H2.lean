import OMAReductions.R_Erdos1052_erdos_1052_R1_H2_R1_H2_R2_H2_R2

/-!
# Step Erdos1052.erdos_1052.R1.H2.R1.H2.R2.H2.R2.H2

As in the sibling step (identify `S` with the repeated odd primes; coprimality of `1 + 2 ^ a` with `2 ^ (a + 1)` and of `q ^ e_q` with `1 + q ^ e_q`). Finally, if `p + 1` is not a power of `2`, its odd part `m = ordCompl[2] (p + 1) ≠ 1`, and `m.minFac` is an odd prime dividing `p + 1`.
-/

-- Step Erdos1052.erdos_1052.R1.H2.R1.H2.R2.H2.R2.H2: hypothesis H2 of reduction Erdos1052.erdos_1052.R1.H2.R1.H2.R2.H2.R2
-- Credit: @SulkBash

namespace Erdos1052OddSplit

open Finset

/-- The odd prime factors split into exponent-one primes `S` and repeated primes `R`. -/
lemma split (n : ℕ) :
    n.primeFactors.erase 2 =
      n.primeFactors.filter (fun p => p ≠ 2 ∧ n.factorization p = 1) ∪
        n.primeFactors.filter (fun p => p ≠ 2 ∧ n.factorization p ≠ 1) := by
  ext p
  simp only [mem_erase, mem_union, mem_filter]
  tauto

lemma disj (n : ℕ) :
    Disjoint (n.primeFactors.filter (fun p => p ≠ 2 ∧ n.factorization p = 1))
      (n.primeFactors.filter (fun p => p ≠ 2 ∧ n.factorization p ≠ 1)) := by
  rw [disjoint_filter]
  intro p _ h1 h2
  exact h2.2 h1.2

lemma prod_split {M : Type*} [CommMonoid M] (n : ℕ) (f : ℕ → M) :
    ∏ p ∈ n.primeFactors.erase 2, f p =
      (∏ q ∈ n.primeFactors.filter (fun p => p ≠ 2 ∧ n.factorization p ≠ 1), f q) *
        ∏ p ∈ n.primeFactors.filter (fun p => p ≠ 2 ∧ n.factorization p = 1), f p := by
  rw [split n, prod_union (disj n), mul_comm]

lemma sum_split (n : ℕ) (f : ℕ → ℕ) :
    ∑ p ∈ n.primeFactors.erase 2, f p =
      (∑ q ∈ n.primeFactors.filter (fun p => p ≠ 2 ∧ n.factorization p ≠ 1), f q) +
        ∑ p ∈ n.primeFactors.filter (fun p => p ≠ 2 ∧ n.factorization p = 1), f p := by
  rw [split n, sum_union (disj n), add_comm]

lemma prod_S_pow (n : ℕ) :
    ∏ p ∈ n.primeFactors.filter (fun p => p ≠ 2 ∧ n.factorization p = 1), p ^ n.factorization p =
      ∏ p ∈ n.primeFactors.filter (fun p => p ≠ 2 ∧ n.factorization p = 1), p :=
  prod_congr rfl (fun p hp => by rw [(mem_filter.mp hp).2.2, pow_one])

lemma prod_S_one_add (n : ℕ) :
    ∏ p ∈ n.primeFactors.filter (fun p => p ≠ 2 ∧ n.factorization p = 1),
        (1 + p ^ n.factorization p) =
      ∏ p ∈ n.primeFactors.filter (fun p => p ≠ 2 ∧ n.factorization p = 1), (1 + p) :=
  prod_congr rfl (fun p hp => by rw [(mem_filter.mp hp).2.2, pow_one])

lemma two_mem {n : ℕ} (hn0 : n ≠ 0) (ha : 1 ≤ padicValNat 2 n) : 2 ∈ n.primeFactors := by
  refine Nat.mem_primeFactors.mpr ⟨Nat.prime_two, ?_, hn0⟩
  by_contra h
  rw [padicValNat.eq_zero_of_not_dvd h] at ha
  omega

/-- `n = 2 ^ a * ((∏_R q ^ e_q) * ∏_S p)` (via `prod_primeFactors_pow_self` of reduction R1). -/
lemma n_eq {n : ℕ} (hn0 : n ≠ 0) (h2 : 2 ∈ n.primeFactors) :
    n = 2 ^ padicValNat 2 n *
      ((∏ q ∈ n.primeFactors.filter (fun p => p ≠ 2 ∧ n.factorization p ≠ 1),
          q ^ n.factorization q) *
        ∏ p ∈ n.primeFactors.filter (fun p => p ≠ 2 ∧ n.factorization p = 1), p) := by
  have h := OMA.R_Erdos1052_erdos_1052_R1.prod_primeFactors_pow_self hn0
  rw [← mul_prod_erase _ _ h2, prod_split, prod_S_pow, Nat.factorization_def n Nat.prime_two] at h
  exact h.symm

/-- `∏_{p ∣ n} (1 + p ^ e_p) = (1 + 2 ^ a) * ∏_R (1 + q ^ e_q) * ∏_S (1 + p)`. -/
lemma prod_eq {n : ℕ} (h2 : 2 ∈ n.primeFactors) :
    ∏ p ∈ n.primeFactors, (1 + p ^ n.factorization p) =
      (1 + 2 ^ padicValNat 2 n) *
        (∏ q ∈ n.primeFactors.filter (fun p => p ≠ 2 ∧ n.factorization p ≠ 1),
          (1 + q ^ n.factorization q)) *
        ∏ p ∈ n.primeFactors.filter (fun p => p ≠ 2 ∧ n.factorization p = 1), (1 + p) := by
  rw [← mul_prod_erase _ _ h2, prod_split, prod_S_one_add, Nat.factorization_def n Nat.prime_two,
    mul_assoc]

end Erdos1052OddSplit

namespace Erdos1052OddSplit

open Finset

/-- The primes with `p ^ 2 ∣ n` (other than `2`) are exactly the repeated odd prime factors. -/
lemma S_eq {n : ℕ} (hn0 : n ≠ 0) {S : Finset ℕ} (hS : ∀ p, p ∈ S ↔ p.Prime ∧ p ≠ 2 ∧ p ^ 2 ∣ n) :
    S = n.primeFactors.filter (fun p => p ≠ 2 ∧ n.factorization p ≠ 1) := by
  ext p
  rw [hS p, mem_filter]
  constructor
  · rintro ⟨hp, hp2, hd⟩
    have he := (hp.pow_dvd_iff_le_factorization hn0).mp hd
    exact ⟨Nat.mem_primeFactors.mpr ⟨hp, (dvd_pow_self p (by norm_num)).trans hd, hn0⟩, hp2, by omega⟩
  · rintro ⟨hpf, hp2, he⟩
    have hp := Nat.prime_of_mem_primeFactors hpf
    have h1 := hp.factorization_pos_of_dvd hn0 (Nat.dvd_of_mem_primeFactors hpf)
    exact ⟨hp, hp2, (hp.pow_dvd_iff_le_factorization hn0).mpr (by omega)⟩

lemma sdiff_R (n : ℕ) : (n.primeFactors.erase 2) \ n.primeFactors.filter (fun p => p ≠ 2 ∧ n.factorization p ≠ 1) = n.primeFactors.filter (fun p => p ≠ 2 ∧ n.factorization p = 1) := by
  ext p
  simp only [mem_sdiff, mem_erase, mem_filter]
  tauto

/-- A unitary perfect number is even. -/
lemma even_n {n : ℕ} (hn : Erdos1052.IsUnitaryPerfect n) : 1 ≤ padicValNat 2 n := by
  have hn0 : n ≠ 0 := hn.2.ne'
  have hprod := OMA.R_Erdos1052_erdos_1052_R1.prod_eq_two_mul hn
  rw [← Nat.factorization_def n Nat.prime_two]
  by_contra ha
  push_neg at ha
  have ha0 : n.factorization 2 = 0 := by omega
  have h2 : 2 ∉ n.primeFactors := by
    intro h
    have := Nat.Prime.factorization_pos_of_dvd Nat.prime_two hn0 (Nat.dvd_of_mem_primeFactors h)
    omega
  have hne : ∀ p ∈ n.primeFactors, 1 + p ^ n.factorization p ≠ 0 := fun p _ => by positivity
  have hfac : (∏ p ∈ n.primeFactors, (1 + p ^ n.factorization p)).factorization 2 =
      (2 * n).factorization 2 := by rw [hprod]
  rw [Nat.factorization_prod hne, Finset.sum_apply', Nat.factorization_mul (by norm_num) hn0,
    Finsupp.add_apply, Nat.prime_two.factorization_self, ha0] at hfac
  have hge : n.primeFactors.card ≤
      ∑ p ∈ n.primeFactors, (1 + p ^ n.factorization p).factorization 2 := by
    rw [card_eq_sum_ones]
    refine sum_le_sum (fun p hp => ?_)
    have hp2 : p ≠ 2 := fun h => h2 (h ▸ hp)
    have hpp := Nat.prime_of_mem_primeFactors hp
    have hodd : Odd (p ^ n.factorization p) := (hpp.odd_of_ne_two hp2).pow
    have hev : 2 ∣ 1 + p ^ n.factorization p := (odd_one.add_odd hodd).two_dvd
    exact (Nat.prime_two.dvd_iff_one_le_factorization (by positivity)).mp hev
  have hcard : n.primeFactors.card ≤ 1 := by omega
  have hpp := OMA.R_Erdos1052_erdos_1052_R1.prod_primeFactors_pow_self hn0
  rcases n.primeFactors.eq_empty_or_nonempty with h | ⟨p, hp⟩
  · rw [h, prod_empty] at hprod
    omega
  · have hs : n.primeFactors = {p} :=
      Finset.eq_singleton_iff_unique_mem.mpr ⟨hp, fun q hq => Finset.card_le_one.mp hcard q hq p hp⟩
    rw [hs, prod_singleton] at hprod hpp
    have h1 : n = 1 := by omega
    rw [h1, Nat.primeFactors_one] at hs
    exact absurd hs (Finset.singleton_ne_empty p).symm

end Erdos1052OddSplit

open Finset Erdos1052OddSplit in
theorem OMA.solution : OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H2_R2_H2_R2.H2 := by
  intro n hn ha S hS
  dsimp only
  intro h
  have hn0 : n ≠ 0 := hn.2.ne'
  have h2 := two_mem hn0 (by omega)
  obtain rfl := S_eq hn0 hS
  rw [sdiff_R] at h ⊢
  constructor
  · have hX : n / 2 ^ padicValNat 2 n =
        (∏ q ∈ n.primeFactors.filter (fun p => p ≠ 2 ∧ n.factorization p ≠ 1), q ^ n.factorization q) * ∏ p ∈ n.primeFactors.filter (fun p => p ≠ 2 ∧ n.factorization p = 1), p := by
      nth_rw 1 [n_eq hn0 h2]
      exact Nat.mul_div_cancel_left _ (by positivity)
    rw [hX, add_comm]
    have hodd : ¬ 2 ∣ 1 + 2 ^ padicValNat 2 n := by
      have h2d : 2 ∣ 2 ^ padicValNat 2 n := dvd_pow_self 2 (by omega)
      generalize 2 ^ padicValNat 2 n = w at h2d ⊢
      omega
    have hcop : Nat.Coprime (1 + 2 ^ padicValNat 2 n) (2 ^ (padicValNat 2 n + 1)) :=
      Nat.Coprime.pow_right _
        (Nat.coprime_comm.mp ((Nat.Prime.coprime_iff_not_dvd Nat.prime_two).mpr hodd))
    apply hcop.dvd_of_dvd_mul_left
    rw [← mul_assoc, ← h, mul_assoc]
    exact dvd_mul_right _ _
  · refine ⟨?_, ?_⟩
    · intro q hq
      have hqe : q ^ n.factorization q ∣
          (1 + 2 ^ padicValNat 2 n) * (∏ r ∈ n.primeFactors.filter (fun p => p ≠ 2 ∧ n.factorization p ≠ 1), (1 + r ^ n.factorization r)) *
            ∏ p ∈ n.primeFactors.filter (fun p => p ≠ 2 ∧ n.factorization p = 1), (1 + p) := by
        rw [h]
        exact (Dvd.dvd.mul_left (dvd_prod_of_mem (fun q => q ^ n.factorization q) hq) _).mul_right _
      rw [← mul_prod_erase _ (fun r => 1 + r ^ n.factorization r) hq] at hqe
      have hre : (1 + 2 ^ padicValNat 2 n) *
          ((1 + q ^ n.factorization q) *
            ∏ r ∈ (n.primeFactors.filter (fun p => p ≠ 2 ∧ n.factorization p ≠ 1)).erase q, (1 + r ^ n.factorization r)) * ∏ p ∈ n.primeFactors.filter (fun p => p ≠ 2 ∧ n.factorization p = 1), (1 + p) =
          (1 + q ^ n.factorization q) * ((1 + 2 ^ padicValNat 2 n) *
            (∏ r ∈ (n.primeFactors.filter (fun p => p ≠ 2 ∧ n.factorization p ≠ 1)).erase q, (1 + r ^ n.factorization r)) * ∏ p ∈ n.primeFactors.filter (fun p => p ≠ 2 ∧ n.factorization p = 1), (1 + p)) := by
        ring
      rw [hre] at hqe
      have hcop : Nat.Coprime (q ^ n.factorization q) (1 + q ^ n.factorization q) :=
        Nat.coprime_comm.mp (Nat.coprime_add_self_left.mpr (Nat.coprime_one_left _))
      exact hcop.dvd_of_dvd_mul_left hqe
    · intro p hp
      obtain ⟨-, hnp⟩ := mem_filter.mp hp
      have hp0 : p + 1 ≠ 0 := by omega
      have hdec : 2 ^ (p + 1).factorization 2 * ordCompl[2] (p + 1) = p + 1 :=
        Nat.ordProj_mul_ordCompl_eq_self (p + 1) 2
      have hm1 : ordCompl[2] (p + 1) ≠ 1 := by
        intro h1
        rw [h1, mul_one] at hdec
        exact hnp hdec.symm
      have hcop := Nat.coprime_ordCompl Nat.prime_two hp0
      refine ⟨(ordCompl[2] (p + 1)).minFac, Nat.minFac_prime hm1, ?_, ?_⟩
      · intro h2
        have h2d : (ordCompl[2] (p + 1)).minFac ∣ ordCompl[2] (p + 1) := Nat.minFac_dvd _
        rw [h2] at h2d
        have := Nat.Coprime.eq_one_of_dvd hcop h2d
        omega
      · exact (Nat.minFac_dvd _).trans (Nat.ordCompl_dvd (p + 1) 2)
