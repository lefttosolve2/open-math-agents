import OMAReductions.R_GoldbachConjecture_goldbach_R2_H3_R1_H2_R1
import Mathlib

/-!
# Unconditional Proof of `GoldbachConjecture.goldbach.R2.H3.R1.H2.R1.H1` (`0 sorryAx`)

Proves that all prime factors `q > D` in the Buchstab–Vaughan divisor sum collapse via
`ArithmeticFunction.moebius_mul_coe_zeta` to `0` on non-prime-powers and `log(m.minFac)` on prime powers.
-/

namespace AuxParityLargePrimeCollapse

open Finset ArithmeticFunction
open scoped BigOperators

lemma coprime_prime_div_of_squarefree {d q : ℕ} (hd : Squarefree d) (hqp : q.Prime) (hq : q ∣ d) :
    Nat.Coprime q (d / q) := by
  have hmul : q * (d / q) = d := Nat.mul_div_cancel' hq
  refine hqp.coprime_iff_not_dvd.mpr fun h2 => ?_
  obtain ⟨c, hc⟩ := h2
  have hsq_dvd : q * q ∣ d := ⟨c, by rw [← hmul, hc]; ring⟩
  exact hqp.ne_one (Nat.isUnit_iff.mp (hd q hsq_dvd))

lemma squarefree_div_of_dvd {d q : ℕ} (hd : Squarefree d) (hq : q ∣ d) :
    Squarefree (d / q) := by
  have hmul : q * (d / q) = d := Nat.mul_div_cancel' hq
  rw [← hmul] at hd
  exact hd.of_mul_right

lemma large_prime_sum_of_primePow {m D : ℕ} (hpp : IsPrimePow m) :
    (∑ d ∈ m.divisors.filter (fun d => D < d ∧ Squarefree d),
      ∑ q ∈ d.primeFactors.filter (fun q => D < q), (moebius (d / q) : ℝ) * Real.log (q : ℝ)) =
    if D < m.minFac then Real.log (m.minFac : ℝ) else 0 := by
  obtain ⟨p, k, hp, hk, rfl⟩ := (isPrimePow_nat_iff m).mp hpp
  have hmf : (p ^ k).minFac = p := by
    rw [Nat.pow_minFac (by omega), hp.minFac_eq]
  rw [hmf]
  have hdivs : ∀ d ∈ (p ^ k).divisors.filter (fun d => D < d ∧ Squarefree d),
      d = 1 ∨ d = p := by
    intro d hd
    simp only [Finset.mem_filter, Nat.mem_divisors] at hd
    obtain ⟨j, hj, rfl⟩ := (Nat.dvd_prime_pow hp).mp hd.1.1
    by_cases hj2 : 2 ≤ j
    · exfalso
      have hsq_dvd : p * p ∣ p ^ j := by
        rw [← sq]
        exact Nat.pow_dvd_pow p hj2
      exact hp.ne_one (Nat.isUnit_iff.mp (hd.2.2 p hsq_dvd))
    · interval_cases j
      · exact Or.inl rfl
      · exact Or.inr (pow_one p)
  split_ifs with hDp
  · have hp_mem : p ∈ (p ^ k).divisors.filter (fun d => D < d ∧ Squarefree d) := by
      simp only [Finset.mem_filter, Nat.mem_divisors]
      exact ⟨⟨dvd_pow_self p (by omega), (pow_ne_zero k hp.ne_zero)⟩, hDp, hp.squarefree⟩
    rw [Finset.sum_eq_single p]
    · rw [hp.primeFactors, Finset.filter_singleton, if_pos hDp, Finset.sum_singleton,
        Nat.div_self hp.pos, moebius_apply_one, Int.cast_one, one_mul]
    · intro d hd hne
      rcases hdivs d hd with rfl | rfl
      · simp
      · exact absurd rfl hne
    · intro hnot
      exact absurd hp_mem hnot
  · refine Finset.sum_eq_zero fun d hd => ?_
    rcases hdivs d hd with rfl | rfl
    · simp
    · simp only [Finset.mem_filter] at hd
      omega

lemma large_prime_sum_of_not_primePow {m D : ℕ} (hm1 : 1 ≤ m) (hnpp : ¬ IsPrimePow m) :
    (∑ d ∈ m.divisors.filter (fun d => D < d ∧ Squarefree d),
      ∑ q ∈ d.primeFactors.filter (fun q => D < q), (moebius (d / q) : ℝ) * Real.log (q : ℝ)) = 0 := by
  have hm0 : m ≠ 0 := by omega
  set S_d := m.divisors.filter (fun d => D < d ∧ Squarefree d)
  set Q_hi := m.primeFactors.filter (fun q => D < q)
  have hrew : ∀ d ∈ S_d,
      (∑ q ∈ d.primeFactors.filter (fun q => D < q), (moebius (d / q) : ℝ) * Real.log (q : ℝ)) =
      ∑ q ∈ Q_hi, if q ∣ d then (moebius (d / q) : ℝ) * Real.log (q : ℝ) else 0 := by
    intro d hd
    simp only [S_d, Finset.mem_filter, Nat.mem_divisors] at hd
    have hpf : d.primeFactors.filter (fun q => D < q) = Q_hi.filter (fun q => q ∣ d) := by
      ext q
      simp only [Q_hi, Finset.mem_filter, Nat.mem_primeFactors]
      constructor
      · rintro ⟨⟨hqp, hqd, _⟩, hDq⟩
        exact ⟨⟨⟨hqp, hqd.trans hd.1.1, hm0⟩, hDq⟩, hqd⟩
      · rintro ⟨⟨⟨hqp, _, _⟩, hDq⟩, hqd⟩
        exact ⟨⟨hqp, hqd, hd.2.2.ne_zero⟩, hDq⟩
    rw [hpf, Finset.sum_filter (s := Q_hi)]
  rw [Finset.sum_congr rfl hrew, Finset.sum_comm]
  refine Finset.sum_eq_zero fun q hq => ?_
  simp only [Q_hi, Finset.mem_filter, Nat.mem_primeFactors] at hq
  rcases hq with ⟨⟨hqp, hqm, _⟩, hDq⟩
  rw [← Finset.sum_filter, ← Finset.sum_mul]
  suffices hmu_zero : (∑ d ∈ S_d.filter (fun d => q ∣ d), (moebius (d / q) : ℝ)) = 0 by
    rw [hmu_zero, zero_mul]
  set u := ordCompl[q] m
  have hmul_ord : ordProj[q] m * u = m := Nat.ordProj_mul_ordCompl_eq_self m q
  have hcop_qu : Nat.Coprime q u := Nat.coprime_ordCompl hqp hm0
  have hk_pos : 1 ≤ m.factorization q := (hqp.dvd_iff_one_le_factorization hm0).mp hqm
  have hu0 : u ≠ 0 := by
    intro hz
    rw [hz, mul_zero] at hmul_ord
    exact hm0 hmul_ord.symm
  have hu_ne1 : u ≠ 1 := by
    intro hu1
    rw [hu1, mul_one] at hmul_ord
    have hpp_m : IsPrimePow m := by
      rw [← hmul_ord]
      exact hqp.isPrimePow.pow (by omega)
    exact hnpp hpp_m
  have hbij :
      (∑ d ∈ S_d.filter (fun d => q ∣ d), (moebius (d / q) : ℝ)) =
      ∑ r ∈ u.divisors.filter Squarefree, (moebius r : ℝ) := by
    refine Finset.sum_nbij' (fun d => d / q) (fun r => q * r) ?_ ?_ ?_ ?_ ?_
    · intro d hd
      simp only [S_d, Finset.mem_filter, Nat.mem_divisors] at hd ⊢
      rcases hd with ⟨⟨⟨hdm, _⟩, _, hsq_d⟩, hqd⟩
      have hmul_d : q * (d / q) = d := Nat.mul_div_cancel' hqd
      have hcop_qr : Nat.Coprime q (d / q) := coprime_prime_div_of_squarefree hsq_d hqp hqd
      have hcop_ord : Nat.Coprime (d / q) (ordProj[q] m) := hcop_qr.symm.pow_right _
      have hr_dvd_m : (d / q) ∣ ordProj[q] m * u := by
        rw [hmul_ord]
        have hr_d : (d / q) ∣ d := ⟨q, by rw [mul_comm, hmul_d]⟩
        exact hr_d.trans hdm
      have hr_dvd_u : (d / q) ∣ u := hcop_ord.dvd_of_dvd_mul_left hr_dvd_m
      exact ⟨⟨hr_dvd_u, hu0⟩, squarefree_div_of_dvd hsq_d hqd⟩
    · intro r hr
      simp only [S_d, Finset.mem_filter, Nat.mem_divisors] at hr ⊢
      rcases hr with ⟨⟨hr_u, _⟩, hsq_r⟩
      have hr_pos : 1 ≤ r := Nat.pos_of_dvd_of_pos hr_u (Nat.pos_of_ne_zero hu0)
      have hq_ord : q ∣ ordProj[q] m := dvd_pow_self q (by omega)
      have hqr_m : q * r ∣ m := by
        rw [← hmul_ord]
        exact mul_dvd_mul hq_ord hr_u
      have hD_lt : D < q * r := lt_of_lt_of_le hDq (Nat.le_mul_of_pos_right q hr_pos)
      have hcop_qr : Nat.Coprime q r := hcop_qu.coprime_dvd_right hr_u
      have hsq_qr : Squarefree (q * r) :=
        (Nat.squarefree_mul hcop_qr).mpr ⟨hqp.squarefree, hsq_r⟩
      exact ⟨⟨⟨hqr_m, hm0⟩, hD_lt, hsq_qr⟩, dvd_mul_right q r⟩
    · intro d hd
      simp only [Finset.mem_filter] at hd
      exact Nat.mul_div_cancel' hd.2
    · intro r _
      exact Nat.mul_div_right r hqp.pos
    · intro _ _; rfl
  rw [hbij]
  have hfull :
      (∑ r ∈ u.divisors.filter Squarefree, (moebius r : ℝ)) =
      ((∑ r ∈ u.divisors, moebius r : ℤ) : ℝ) := by
    rw [Finset.sum_filter, Int.cast_sum]
    refine Finset.sum_congr rfl fun r _ => ?_
    split_ifs with hsq
    · rfl
    · simp [moebius_eq_zero_of_not_squarefree hsq]
  rw [hfull]
  have hzeta : (∑ r ∈ u.divisors, moebius r) = (moebius * (ArithmeticFunction.zeta : ArithmeticFunction ℤ)) u := by
    rw [coe_mul_zeta_apply]
  rw [hzeta, moebius_mul_coe_zeta, one_apply_ne hu_ne1, Int.cast_zero]

end AuxParityLargePrimeCollapse

open Finset ArithmeticFunction AuxParityLargePrimeCollapse in
open scoped BigOperators in
theorem OMA.solution : OMA.R_GoldbachConjecture_goldbach_R2_H3_R1_H2_R1.H1 := by
  intro m D hm1
  have hpart : ∀ d ∈ m.divisors.filter (fun d => D < d ∧ Squarefree d),
      (∑ q ∈ d.primeFactors, (moebius (d / q) : ℝ) * Real.log (q : ℝ)) =
      (∑ q ∈ d.primeFactors.filter (fun q => q ≤ D), (moebius (d / q) : ℝ) * Real.log (q : ℝ)) +
      (∑ q ∈ d.primeFactors.filter (fun q => D < q), (moebius (d / q) : ℝ) * Real.log (q : ℝ)) := by
    intro d _
    have hs := Finset.sum_filter_add_sum_filter_not d.primeFactors (fun q => q ≤ D)
      (fun q => (moebius (d / q) : ℝ) * Real.log (q : ℝ))
    have hnot : d.primeFactors.filter (fun q => ¬ q ≤ D) = d.primeFactors.filter (fun q => D < q) := by
      ext q; simp [not_le]
    rw [hnot] at hs
    exact hs.symm
  rw [Finset.sum_congr rfl hpart, Finset.sum_add_distrib]
  congr 1
  by_cases hpp : IsPrimePow m
  · rw [large_prime_sum_of_primePow hpp]
    split_ifs with h1 h2 <;> tauto
  · rw [large_prime_sum_of_not_primePow hm1 hpp]
    simp [hpp]
