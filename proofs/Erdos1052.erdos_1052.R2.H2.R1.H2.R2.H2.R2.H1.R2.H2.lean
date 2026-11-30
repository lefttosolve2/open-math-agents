import OMAReductions.R_Erdos1052_erdos_1052_R2_H2_R1_H2_R2_H2_R2_H1_R2
import Mathlib

/-! The unitary divisors of `n ≠ 0` are exactly the numbers `∏ p ∈ t, p ^ vₚ(n)` for
`t ⊆ primeFactors n` (the inverse map is `d ↦ primeFactors d`, using that `vₚ(d) = vₚ(n)` for
`p ∣ d` when `d` is coprime to `n / d`). Hence their sum is `∏ p ∣ n, (1 + p ^ vₚ(n))`
(`Finset.prod_one_add`). The unitary divisors are the proper ones together with `n` itself, so
`n` is unitary perfect iff that product equals `2n`. -/

namespace E1052Unitary

/-- The part of `n` supported on the primes in `t`. -/
def part (n : ℕ) (t : Finset ℕ) : ℕ := ∏ p ∈ t, p ^ n.factorization p

theorem part_pos (n : ℕ) (t : Finset ℕ) (ht : t ⊆ n.primeFactors) : 0 < part n t :=
  Finset.prod_pos fun _p hp => pow_pos (Nat.prime_of_mem_primeFactors (ht hp)).pos _

theorem part_all (n : ℕ) (hn : n ≠ 0) : part n n.primeFactors = n := by
  unfold part
  rw [← Nat.prod_factorization_eq_prod_primeFactors]
  exact Nat.prod_factorization_pow_eq_self hn

theorem coprime_part (n : ℕ) (s t : Finset ℕ) (hs : s ⊆ n.primeFactors) (ht : t ⊆ n.primeFactors)
    (hst : Disjoint s t) : Nat.Coprime (part n s) (part n t) := by
  unfold part
  apply Nat.Coprime.prod_left
  intro p hp
  apply Nat.Coprime.prod_right
  intro q hq
  apply Nat.Coprime.pow
  have hpq : p ≠ q := fun h => Finset.disjoint_left.1 hst hp (h ▸ hq)
  exact (Nat.coprime_primes (Nat.prime_of_mem_primeFactors (hs hp))
    (Nat.prime_of_mem_primeFactors (ht hq))).2 hpq

theorem part_mul_sdiff (n : ℕ) (t : Finset ℕ) (ht : t ⊆ n.primeFactors) :
    part n t * part n (n.primeFactors \ t) = part n n.primeFactors := by
  unfold part
  rw [mul_comm]
  exact Finset.prod_sdiff ht

theorem primeFactors_part (n : ℕ) (t : Finset ℕ) (ht : t ⊆ n.primeFactors) :
    (part n t).primeFactors = t := by
  ext q
  rw [Nat.mem_primeFactors]
  constructor
  · rintro ⟨hq, hdvd, _⟩
    unfold part at hdvd
    obtain ⟨p, hp, hqp⟩ := (Prime.dvd_finsetProd_iff hq.prime _).1 hdvd
    have hpp := Nat.prime_of_mem_primeFactors (ht hp)
    have := (Nat.prime_dvd_prime_iff_eq hq hpp).1 (hq.dvd_of_dvd_pow hqp)
    exact this ▸ hp
  · intro hq
    have hqp := Nat.prime_of_mem_primeFactors (ht hq)
    refine ⟨hqp, ?_, (part_pos n t ht).ne'⟩
    unfold part
    refine dvd_trans ?_ (Finset.dvd_prod_of_mem _ hq)
    have hne : n.factorization q ≠ 0 :=
      (hqp.factorization_pos_of_dvd (Nat.mem_primeFactors.1 (ht hq)).2.2
        (Nat.dvd_of_mem_primeFactors (ht hq))).ne'
    exact dvd_pow_self q hne

theorem mem_unitary_part (n : ℕ) (hn : n ≠ 0) (t : Finset ℕ) (ht : t ⊆ n.primeFactors) :
    part n t ∈ n.divisors.filter (fun d => Nat.Coprime d (n / d)) := by
  have hmul := part_mul_sdiff n t ht
  rw [part_all n hn] at hmul
  have hpos := part_pos n t ht
  have hdiv : n / part n t = part n (n.primeFactors \ t) := by
    exact Nat.div_eq_of_eq_mul_left hpos (by rw [mul_comm]; exact hmul.symm)
  rw [Finset.mem_filter, Nat.mem_divisors, hdiv]
  exact ⟨⟨Dvd.intro _ hmul, hn⟩,
    coprime_part n _ _ ht Finset.sdiff_subset Finset.disjoint_sdiff⟩

theorem part_of_unitary (n : ℕ) (d : ℕ)
    (hd : d ∈ n.divisors.filter (fun d => Nat.Coprime d (n / d))) :
    d.primeFactors ⊆ n.primeFactors ∧ part n d.primeFactors = d := by
  rw [Finset.mem_filter, Nat.mem_divisors] at hd
  obtain ⟨⟨hdvd, hn⟩, hcop⟩ := hd
  have hd0 : d ≠ 0 := fun h => hn (Nat.eq_zero_of_zero_dvd (h ▸ hdvd))
  refine ⟨Nat.primeFactors_mono hdvd hn, ?_⟩
  obtain ⟨c, hc⟩ := hdvd
  have hc0 : c ≠ 0 := fun h => hn (by rw [hc, h, mul_zero])
  have hnd : n / d = c := by rw [hc, Nat.mul_div_cancel_left _ (Nat.pos_of_ne_zero hd0)]
  rw [hnd] at hcop
  have key : ∀ p ∈ d.primeFactors, n.factorization p = d.factorization p := by
    intro p hp
    have hpp := Nat.prime_of_mem_primeFactors hp
    have hpc : ¬ p ∣ c := fun h =>
      hpp.one_lt.ne' (Nat.dvd_one.1 (hcop.gcd_eq_one ▸ Nat.dvd_gcd (Nat.dvd_of_mem_primeFactors hp) h))
    rw [hc, Nat.factorization_mul hd0 hc0, Finsupp.add_apply,
      Nat.factorization_eq_zero_of_not_dvd hpc, add_zero]
  unfold part
  rw [Finset.prod_congr rfl (fun p hp => by rw [key p hp]),
    ← Nat.prod_factorization_eq_prod_primeFactors]
  exact Nat.prod_factorization_pow_eq_self hd0

theorem unitary_sum (n : ℕ) (hn : n ≠ 0) :
    ∑ d ∈ n.divisors.filter (fun d => Nat.Coprime d (n / d)), d =
      ∏ p ∈ n.primeFactors, (1 + p ^ n.factorization p) := by
  rw [Finset.prod_one_add]
  symm
  apply Finset.sum_nbij' (fun t => part n t) (fun d => d.primeFactors)
  · intro t ht
    exact mem_unitary_part n hn t (Finset.mem_powerset.1 ht)
  · intro d hd
    exact Finset.mem_powerset.2 (part_of_unitary n d hd).1
  · intro t ht
    exact primeFactors_part n t (Finset.mem_powerset.1 ht)
  · intro d hd
    exact (part_of_unitary n d hd).2
  · intro t _
    rfl

theorem split (n : ℕ) (hn : n ≠ 0) :
    ∑ d ∈ n.divisors.filter (fun d => Nat.Coprime d (n / d)), d =
      ∑ d ∈ Erdos1052.properUnitaryDivisors n, d + n := by
  have hset : n.divisors.filter (fun d => Nat.Coprime d (n / d)) =
      insert n (Erdos1052.properUnitaryDivisors n) := by
    ext d
    simp only [Finset.mem_filter, Nat.mem_divisors, Finset.mem_insert,
      Erdos1052.properUnitaryDivisors, Finset.mem_Ico]
    constructor
    · rintro ⟨⟨hd, -⟩, hc⟩
      by_cases h : d = n
      · exact Or.inl h
      · exact Or.inr ⟨⟨Nat.pos_of_dvd_of_pos hd (Nat.pos_of_ne_zero hn),
          lt_of_le_of_ne (Nat.le_of_dvd (Nat.pos_of_ne_zero hn) hd) h⟩, hd, hc⟩
    · rintro (rfl | ⟨-, hd, hc⟩)
      · exact ⟨⟨dvd_rfl, hn⟩, by
          rw [Nat.div_self (Nat.pos_of_ne_zero hn)]; exact Nat.coprime_one_right _⟩
      · exact ⟨⟨hd, hn⟩, hc⟩
  rw [hset, Finset.sum_insert, add_comm]
  simp [Erdos1052.properUnitaryDivisors]

theorem iff_prod (n : ℕ) : Erdos1052.IsUnitaryPerfect n ↔
    0 < n ∧ ∏ p ∈ n.primeFactors, (1 + p ^ n.factorization p) = 2 * n := by
  unfold Erdos1052.IsUnitaryPerfect
  constructor
  · rintro ⟨hsum, hpos⟩
    refine ⟨hpos, ?_⟩
    rw [← unitary_sum n hpos.ne', split n hpos.ne']
    omega
  · rintro ⟨hpos, hprod⟩
    have h := split n hpos.ne'
    rw [unitary_sum n hpos.ne', hprod] at h
    exact ⟨by omega, hpos⟩

end E1052Unitary

theorem OMA.solution : OMA.R_Erdos1052_erdos_1052_R2_H2_R1_H2_R2_H2_R2_H1_R2.H2 :=
  fun n hn => (E1052Unitary.iff_prod n).1 hn
