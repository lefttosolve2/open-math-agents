import OMAReductions.R_GoldbachConjecture_goldbach_R2_H3_R1_H2_R1_H2_R1_H2_R1_H2_R1
import Mathlib

/-!
# Unconditional Proof of `GoldbachConjecture.goldbach.R2.H3.R1.H2.R1.H2.R1.H2.R1.H2.R1.H1` (`0 sorryAx`)

Proves the exact recombination of `1 <= r <= D / q` into the Hardy–Littlewood singular series
`- ∑_{3 <= d <= D} μ(d) (log d / φ(d))`.
-/

namespace AuxSingularSeriesRecombination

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

lemma prod_primeFactors_eq_of_squarefree :
    ∀ d : ℕ, 1 ≤ d → Squarefree d → (∏ q ∈ d.primeFactors, q) = d := by
  intro d
  induction d using Nat.strong_induction_on with
  | h d ih =>
    intro hd1 hsq
    have hd_ne0 : d ≠ 0 := Nat.ne_of_gt hd1
    by_cases hd_eq1 : d = 1
    · subst hd_eq1; simp
    · set p := d.minFac
      have hp : p.Prime := Nat.minFac_prime (by omega)
      have hpd : p ∣ d := Nat.minFac_dvd d
      set r := d / p
      have hmul : p * r = d := Nat.mul_div_cancel' hpd
      have hr_lt : r < d := Nat.div_lt_self hd1 hp.one_lt
      have hr1 : 1 ≤ r := Nat.div_pos (Nat.le_of_dvd hd1 hpd) hp.pos
      have hcop : Nat.Coprime p r := coprime_prime_div_of_squarefree hsq hp hpd
      have hsq_r : Squarefree r := squarefree_div_of_dvd hsq hpd
      have ih_r := ih r hr_lt hr1 hsq_r
      have hpf_eq : d.primeFactors = insert p r.primeFactors := by
        ext q
        simp only [Finset.mem_insert, Nat.mem_primeFactors]
        constructor
        · rintro ⟨hqp, hqd, _⟩
          rw [← hmul] at hqd
          rcases hqp.dvd_mul.mp hqd with hqp_p | hqr
          · exact Or.inl ((Nat.prime_dvd_prime_iff_eq hqp hp).mp hqp_p)
          · exact Or.inr ⟨hqp, hqr, Nat.ne_of_gt hr1⟩
        · rintro (rfl | ⟨hqp, hqr, _⟩)
          · exact ⟨hp, hpd, hd_ne0⟩
          · exact ⟨hqp, hqr.trans ⟨p, by rw [mul_comm, hmul]⟩, hd_ne0⟩
      have hp_not_mem : p ∉ r.primeFactors := by
        simp only [Nat.mem_primeFactors]
        rintro ⟨_, hpr, _⟩
        have hg : p ∣ Nat.gcd p r := Nat.dvd_gcd (dvd_refl p) hpr
        rw [hcop.gcd_eq_one] at hg
        exact hp.not_dvd_one hg
      rw [hpf_eq, Finset.prod_insert hp_not_mem, ih_r, hmul]

lemma log_eq_sum_primeFactors {d : ℕ} (hd1 : 1 ≤ d) (hsq : Squarefree d) :
    Real.log (d : ℝ) = ∑ q ∈ d.primeFactors, Real.log (q : ℝ) := by
  have hp := prod_primeFactors_eq_of_squarefree d hd1 hsq
  have hcast : (d : ℝ) = ∏ q ∈ d.primeFactors, (q : ℝ) := by
    conv_lhs => rw [← hp]
    rw [Nat.cast_prod]
  rw [hcast, Real.log_prod]
  intro q hq
  exact Nat.cast_ne_zero.mpr (Nat.mem_primeFactors.mp hq).1.ne_zero

lemma short_qr_eq_neg_singular {n D : ℕ} (he : Even n) :
    (∑ q ∈ (Finset.Icc 3 D).filter (fun q => Nat.Prime q ∧ ¬ q ∣ n),
      (Real.log (q : ℝ) / ((q : ℝ) - 1)) *
        ∑ r ∈ (Finset.Icc 1 (D / q)).filter
            (fun r => Squarefree r ∧ Nat.Coprime q r ∧ Nat.Coprime r n),
          (moebius r : ℝ) / (Nat.totient r : ℝ)) =
    - ∑ d ∈ (Finset.Icc 3 D).filter (fun d => Squarefree d ∧ Nat.Coprime d n),
        (moebius d : ℝ) * (Real.log (d : ℝ) / (Nat.totient d : ℝ)) := by
  set Q := (Finset.Icc 3 D).filter (fun q => Nat.Prime q ∧ ¬ q ∣ n)
  let Rlo (q : ℕ) := (Finset.Icc 1 (D / q)).filter
    (fun r => Squarefree r ∧ Nat.Coprime q r ∧ Nat.Coprime r n)
  set S_sg := (Finset.Icc 3 D).filter (fun d => Squarefree d ∧ Nat.Coprime d n)
  have hlhs :
      (∑ q ∈ Q, (Real.log (q : ℝ) / ((q : ℝ) - 1)) *
        ∑ r ∈ Rlo q, (moebius r : ℝ) / (Nat.totient r : ℝ)) =
      ∑ p ∈ Q.sigma Rlo,
        (Real.log (p.1 : ℝ) / ((p.1 : ℝ) - 1)) * ((moebius p.2 : ℝ) / (Nat.totient p.2 : ℝ)) := by
    rw [Finset.sum_sigma]
    refine Finset.sum_congr rfl fun q _ => ?_
    rw [Finset.mul_sum]
  have hrhs_term : ∀ d ∈ S_sg,
      - ((moebius d : ℝ) * (Real.log (d : ℝ) / (Nat.totient d : ℝ))) =
      ∑ q ∈ d.primeFactors,
        (Real.log (q : ℝ) / ((q : ℝ) - 1)) * ((moebius (d / q) : ℝ) / (Nat.totient (d / q) : ℝ)) := by
    intro d hd
    simp only [S_sg, Finset.mem_filter, Finset.mem_Icc] at hd
    rcases hd with ⟨⟨hd3, hdD⟩, hsq_d, hcop_dn⟩
    rw [log_eq_sum_primeFactors (by omega) hsq_d, Finset.sum_div, Finset.mul_sum,
      ← Finset.sum_neg_distrib]
    refine Finset.sum_congr rfl fun q hq => ?_
    simp only [Nat.mem_primeFactors] at hq
    rcases hq with ⟨hqp, hqd, _⟩
    have hmul : q * (d / q) = d := Nat.mul_div_cancel' hqd
    have hcop_qr : Nat.Coprime q (d / q) := coprime_prime_div_of_squarefree hsq_d hqp hqd
    have hmu : moebius d = - moebius (d / q) := by
      conv_lhs => rw [← hmul]
      rw [IsMultiplicative.map_mul_of_coprime isMultiplicative_moebius hcop_qr,
        moebius_apply_prime hqp]
      ring
    have htot : (Nat.totient d : ℝ) = ((q : ℝ) - 1) * (Nat.totient (d / q) : ℝ) := by
      conv_lhs => rw [← hmul]
      rw [Nat.totient_mul hcop_qr, Nat.totient_prime hqp, Nat.cast_mul,
        Nat.cast_sub hqp.one_le, Nat.cast_one]
    have hqm1_pos : (0 : ℝ) < (q : ℝ) - 1 := by
      have : (2 : ℝ) ≤ (q : ℝ) := by exact_mod_cast hqp.two_le
      linarith
    have hr_pos : 0 < d / q := Nat.div_pos (Nat.le_of_dvd (by omega) hqd) hqp.pos
    have hphir_pos : (0 : ℝ) < (Nat.totient (d / q) : ℝ) := by
      exact_mod_cast Nat.totient_pos.mpr hr_pos
    rw [hmu, Int.cast_neg, htot]
    field_simp [hqm1_pos.ne', hphir_pos.ne']
  rw [hlhs, ← Finset.sum_neg_distrib, Finset.sum_congr rfl hrhs_term]
  have hrhs_sig :
      (∑ d ∈ S_sg, ∑ q ∈ d.primeFactors,
        (Real.log (q : ℝ) / ((q : ℝ) - 1)) * ((moebius (d / q) : ℝ) / (Nat.totient (d / q) : ℝ))) =
      ∑ p ∈ S_sg.sigma Nat.primeFactors,
        (Real.log (p.2 : ℝ) / ((p.2 : ℝ) - 1)) * ((moebius (p.1 / p.2) : ℝ) / (Nat.totient (p.1 / p.2) : ℝ)) := by
    symm
    rw [Finset.sum_sigma]
  rw [hrhs_sig]
  refine Finset.sum_nbij'
    (fun p => ⟨p.1 * p.2, p.1⟩)
    (fun p => ⟨p.2, p.1 / p.2⟩)
    ?_ ?_ ?_ ?_ ?_
  · rintro ⟨q, r⟩ hp
    simp only [Q, Rlo, S_sg, Finset.mem_sigma, Finset.mem_filter, Finset.mem_Icc,
      Nat.mem_primeFactors] at hp ⊢
    rcases hp with ⟨⟨⟨hq3, hqD⟩, hqp, hq_not_n⟩, ⟨hr1, hrD⟩, hsq_r, hcop_qr, hcop_rn⟩
    have hqr3 : 3 ≤ q * r := by
      have : 3 * 1 ≤ q * r := Nat.mul_le_mul hq3 hr1
      omega
    have hqrD : q * r ≤ D := by
      have h1 := (Nat.le_div_iff_mul_le hqp.pos).mp hrD
      rwa [mul_comm] at h1
    have hsq_qr : Squarefree (q * r) :=
      (Nat.squarefree_mul hcop_qr).mpr ⟨hqp.squarefree, hsq_r⟩
    have hcop_qn : Nat.Coprime q n := hqp.coprime_iff_not_dvd.mpr hq_not_n
    have hcop_qrn : Nat.Coprime (q * r) n := hcop_qn.mul_left hcop_rn
    exact ⟨⟨⟨hqr3, hqrD⟩, hsq_qr, hcop_qrn⟩, hqp, dvd_mul_right q r, by omega⟩
  · rintro ⟨d, q⟩ hp
    simp only [Q, Rlo, S_sg, Finset.mem_sigma, Finset.mem_filter, Finset.mem_Icc,
      Nat.mem_primeFactors] at hp ⊢
    rcases hp with ⟨⟨⟨hd3, hdD⟩, hsq_d, hcop_dn⟩, hqp, hqd, _⟩
    have hmul : q * (d / q) = d := Nat.mul_div_cancel' hqd
    have hq_not_n : ¬ q ∣ n := by
      intro hqn
      have hg : q ∣ Nat.gcd d n := Nat.dvd_gcd hqd hqn
      rw [hcop_dn.gcd_eq_one] at hg
      exact hqp.not_dvd_one hg
    have hq3 : 3 ≤ q := by
      have hq2 := hqp.two_le
      by_contra hlt3
      have hq_eq2 : q = 2 := by omega
      rcases he with ⟨k, hk⟩
      exact hq_not_n ⟨k, by rw [hq_eq2]; omega⟩
    have hqD : q ≤ D := (Nat.le_of_dvd (by omega) hqd).trans hdD
    have hr1 : 1 ≤ d / q := Nat.div_pos (Nat.le_of_dvd (by omega) hqd) hqp.pos
    have hrD : d / q ≤ D / q := Nat.div_le_div_right hdD
    have hsq_r : Squarefree (d / q) := squarefree_div_of_dvd hsq_d hqd
    have hcop_qr : Nat.Coprime q (d / q) := coprime_prime_div_of_squarefree hsq_d hqp hqd
    have hr_dvd_d : (d / q) ∣ d := ⟨q, by rw [mul_comm, hmul]⟩
    have hcop_rn : Nat.Coprime (d / q) n := hcop_dn.coprime_dvd_left hr_dvd_d
    exact ⟨⟨⟨hq3, hqD⟩, hqp, hq_not_n⟩, ⟨hr1, hrD⟩, hsq_r, hcop_qr, hcop_rn⟩
  · rintro ⟨q, r⟩ hp
    simp only [Q, Finset.mem_sigma, Finset.mem_filter] at hp
    rw [Nat.mul_div_right r hp.1.2.1.pos]
  · rintro ⟨d, q⟩ hp
    simp only [Finset.mem_sigma, Nat.mem_primeFactors] at hp
    rw [Nat.mul_div_cancel' hp.2.2.1]
  · rintro ⟨q, r⟩ hp
    simp only [Q, Finset.mem_sigma, Finset.mem_filter] at hp
    rw [Nat.mul_div_right r hp.1.2.1.pos]

end AuxSingularSeriesRecombination

open Finset ArithmeticFunction AuxSingularSeriesRecombination in
open scoped BigOperators in
theorem OMA.solution : OMA.R_GoldbachConjecture_goldbach_R2_H3_R1_H2_R1_H2_R1_H2_R1_H2_R1.H1 := by
  intro n hn he
  set D := Nat.sqrt (n / Nat.sqrt (Nat.sqrt n))
  have hD_le_n : D ≤ n := by
    have h1 : D ≤ Nat.sqrt n := Nat.sqrt_le_sqrt (Nat.div_le_self _ _)
    exact h1.trans (Nat.sqrt_le_self n)
  set Q := (Finset.Icc 3 D).filter (fun q => Nat.Prime q ∧ ¬ q ∣ n)
  have hsplit_q : ∀ q ∈ Q,
      (∑ r ∈ (Finset.Icc (D / q + 1) (n / q)).filter
          (fun r => Squarefree r ∧ Nat.Coprime q r ∧ Nat.Coprime r n),
        (moebius r : ℝ) / (Nat.totient r : ℝ)) =
      (∑ r ∈ (Finset.Icc 1 (n / q)).filter
          (fun r => Squarefree r ∧ Nat.Coprime q r ∧ Nat.Coprime r n),
        (moebius r : ℝ) / (Nat.totient r : ℝ)) -
      (∑ r ∈ (Finset.Icc 1 (D / q)).filter
          (fun r => Squarefree r ∧ Nat.Coprime q r ∧ Nat.Coprime r n),
        (moebius r : ℝ) / (Nat.totient r : ℝ)) := by
    intro q _
    set Rfull := (Finset.Icc 1 (n / q)).filter
      (fun r => Squarefree r ∧ Nat.Coprime q r ∧ Nat.Coprime r n)
    have hDq_le : D / q ≤ n / q := Nat.div_le_div_right hD_le_n
    have hpart := Finset.sum_filter_add_sum_filter_not Rfull (fun r => r ≤ D / q)
      (fun r => (moebius r : ℝ) / (Nat.totient r : ℝ))
    have hlo_eq :
        Rfull.filter (fun r => r ≤ D / q) =
        (Finset.Icc 1 (D / q)).filter
          (fun r => Squarefree r ∧ Nat.Coprime q r ∧ Nat.Coprime r n) := by
      ext r
      simp only [Rfull, Finset.mem_filter, Finset.mem_Icc]
      constructor
      · rintro ⟨⟨⟨hr1, _⟩, hrest⟩, hrD⟩
        exact ⟨⟨hr1, hrD⟩, hrest⟩
      · rintro ⟨⟨hr1, hrD⟩, hrest⟩
        exact ⟨⟨⟨hr1, hrD.trans hDq_le⟩, hrest⟩, hrD⟩
    have hhi_eq :
        Rfull.filter (fun r => ¬ r ≤ D / q) =
        (Finset.Icc (D / q + 1) (n / q)).filter
          (fun r => Squarefree r ∧ Nat.Coprime q r ∧ Nat.Coprime r n) := by
      ext r
      simp only [Rfull, Finset.mem_filter, Finset.mem_Icc, not_le]
      constructor
      · rintro ⟨⟨⟨_, hrn⟩, hrest⟩, hrD⟩
        exact ⟨⟨by omega, hrn⟩, hrest⟩
      · rintro ⟨⟨hrD, hrn⟩, hrest⟩
        have hr_pos : 1 ≤ r := Nat.pos_of_ne_zero hrest.1.ne_zero
        exact ⟨⟨⟨hr_pos, hrn⟩, hrest⟩, by omega⟩
    rw [hlo_eq, hhi_eq] at hpart
    linarith
  have h1 :
      (∑ q ∈ Q, (Real.log (q : ℝ) / ((q : ℝ) - 1)) *
        ∑ r ∈ (Finset.Icc (D / q + 1) (n / q)).filter
            (fun r => Squarefree r ∧ Nat.Coprime q r ∧ Nat.Coprime r n),
          (moebius r : ℝ) / (Nat.totient r : ℝ)) =
      (∑ q ∈ Q, (Real.log (q : ℝ) / ((q : ℝ) - 1)) *
        ∑ r ∈ (Finset.Icc 1 (n / q)).filter
            (fun r => Squarefree r ∧ Nat.Coprime q r ∧ Nat.Coprime r n),
          (moebius r : ℝ) / (Nat.totient r : ℝ)) -
      (∑ q ∈ Q, (Real.log (q : ℝ) / ((q : ℝ) - 1)) *
        ∑ r ∈ (Finset.Icc 1 (D / q)).filter
            (fun r => Squarefree r ∧ Nat.Coprime q r ∧ Nat.Coprime r n),
          (moebius r : ℝ) / (Nat.totient r : ℝ)) := by
    rw [← Finset.sum_sub_distrib]
    refine Finset.sum_congr rfl fun q hq => ?_
    rw [hsplit_q q hq, mul_sub]
  rw [h1, short_qr_eq_neg_singular he]
  ring
