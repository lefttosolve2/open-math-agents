import OMAReductions.R_GoldbachConjecture_goldbach_R2_H2_R1_H1_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1
import Mathlib

/-!
# Unconditional Proof of `GoldbachConjecture.goldbach...H4.R1.H2.R1.H2.R1.H1` (`0 sorryAx`)

Proves Landau's prime-factorization swap identity for `-∑_{d ≤ D} μ(d) (log d / φ(d))`.
-/

namespace AuxLandauPrimeFactorSwap

open Finset ArithmeticFunction
open scoped BigOperators

lemma squarefree_div_of_dvd {d p : ℕ} (hd : Squarefree d) (hp : p ∣ d) :
    Squarefree (d / p) := by
  have hmul : p * (d / p) = d := Nat.mul_div_cancel' hp
  rw [← hmul] at hd
  exact hd.of_mul_right

lemma coprime_prime_div_of_squarefree {d p : ℕ} (hd : Squarefree d) (hpp : p.Prime) (hp : p ∣ d) :
    Nat.Coprime p (d / p) := by
  have hmul : p * (d / p) = d := Nat.mul_div_cancel' hp
  refine hpp.coprime_iff_not_dvd.mpr fun h2 => ?_
  obtain ⟨c, hc⟩ := h2
  have hsq_dvd : p * p ∣ d := ⟨c, by rw [← hmul, hc]; ring⟩
  exact hpp.ne_one (Nat.isUnit_iff.mp (hd p hsq_dvd))

end AuxLandauPrimeFactorSwap

open Finset ArithmeticFunction AuxLandauPrimeFactorSwap in
open scoped BigOperators in
theorem OMA.solution : OMA.R_GoldbachConjecture_goldbach_R2_H2_R1_H1_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1.H1 := by
  intro m D _hm _hD
  set P := ((Nat.primesLE D).erase 2).filter (fun p => ¬ p ∣ m)
  set S := (Finset.Icc 1 D).filter (fun d => Odd d ∧ Nat.Coprime d m ∧ Squarefree d)
  have hsq_only :
      - (∑ d ∈ (Finset.Icc 1 D).filter (fun d => Odd d ∧ Nat.Coprime d m),
          (moebius d : ℝ) * (Real.log (d : ℝ) / (Nat.totient d : ℝ))) =
      ∑ d ∈ S, -(moebius d : ℝ) * (Real.log (d : ℝ) / (Nat.totient d : ℝ)) := by
    have hf : S = ((Finset.Icc 1 D).filter (fun d => Odd d ∧ Nat.Coprime d m)).filter Squarefree := by
      ext d; simp only [S, Finset.mem_filter, and_assoc]
    rw [← Finset.sum_neg_distrib, hf, Finset.sum_filter (s := (Finset.Icc 1 D).filter (fun d => Odd d ∧ Nat.Coprime d m))]
    refine Finset.sum_congr rfl fun d _ => ?_
    split_ifs with hsq
    · ring
    · simp [moebius_eq_zero_of_not_squarefree hsq]
  rw [hsq_only]
  have hexpand : ∀ d ∈ S,
      -(moebius d : ℝ) * (Real.log (d : ℝ) / (Nat.totient d : ℝ)) =
      ∑ p ∈ P, if p ∣ d then
        -(moebius d : ℝ) * (Real.log (p : ℝ) / (Nat.totient d : ℝ))
      else 0 := by
    intro d hd
    simp only [S, Finset.mem_filter, Finset.mem_Icc] at hd
    rcases hd with ⟨⟨hd1, hdD⟩, hodd, hcop_m, hsq⟩
    have hprod : ∏ p ∈ d.primeFactors, p = d := Nat.prod_primeFactors_of_squarefree hsq
    have hpos : ∀ p ∈ d.primeFactors, (0 : ℝ) < (p : ℝ) := fun p hp =>
      by exact_mod_cast (Nat.prime_of_mem_primeFactors hp).pos
    have hlog : Real.log (d : ℝ) = ∑ p ∈ d.primeFactors, Real.log (p : ℝ) := by
      conv_lhs => rw [← hprod, Nat.cast_prod]
      exact Real.log_prod fun p hp => (hpos p hp).ne'
    have hpf_eq : d.primeFactors = P.filter (fun p => p ∣ d) := by
      ext p
      simp only [P, Finset.mem_filter, Finset.mem_erase, Nat.mem_primesLE, Nat.mem_primeFactors]
      constructor
      · rintro ⟨hpp, hpd, _⟩
        have hp_ne2 : p ≠ 2 := by
          rintro rfl
          rw [Nat.odd_iff] at hodd
          rw [Nat.dvd_iff_mod_eq_zero] at hpd
          omega
        have hp_leD : p ≤ D := (Nat.le_of_dvd (by omega) hpd).trans hdD
        have hp_nm : ¬ p ∣ m := fun hpm => by
          have hg : p ∣ Nat.gcd d m := Nat.dvd_gcd hpd hpm
          rw [hcop_m] at hg
          exact Nat.not_lt.mpr (Nat.le_of_dvd zero_lt_one hg) hpp.one_lt
        exact ⟨⟨⟨hp_ne2, hp_leD, hpp⟩, hp_nm⟩, hpd⟩
      · rintro ⟨⟨⟨_, _, hpp⟩, _⟩, hpd⟩
        exact ⟨hpp, hpd, by omega⟩
    rw [hlog, hpf_eq, Finset.sum_filter (s := P)]
    have hdist : -(moebius d : ℝ) * ((∑ p ∈ P, if p ∣ d then Real.log (p : ℝ) else 0) / (Nat.totient d : ℝ)) =
        ∑ p ∈ P, -(moebius d : ℝ) * ((if p ∣ d then Real.log (p : ℝ) else 0) / (Nat.totient d : ℝ)) := by
      rw [Finset.sum_div, Finset.mul_sum]
    rw [hdist]
    refine Finset.sum_congr rfl fun p _ => ?_
    split_ifs <;> ring
  rw [Finset.sum_congr rfl hexpand, Finset.sum_comm]
  refine Finset.sum_congr rfl fun p hp => ?_
  simp only [P, Finset.mem_filter, Finset.mem_erase, Nat.mem_primesLE] at hp
  rcases hp with ⟨⟨hp_ne2, hp_leD, hpp⟩, hp_nm⟩
  have hp_odd : Odd p := by
    rcases hpp.eq_two_or_odd with h2 | ho
    · exact absurd h2 hp_ne2
    · rwa [Nat.odd_iff]
  rw [← Finset.sum_filter]
  set E_sq := (Finset.Icc 1 (D / p)).filter (fun e => Odd e ∧ Nat.Coprime e (p * m) ∧ Squarefree e)
  have hbij :
      (∑ d ∈ S.filter (fun d => p ∣ d), -(moebius d : ℝ) * (Real.log (p : ℝ) / (Nat.totient d : ℝ))) =
      ∑ e ∈ E_sq, (Real.log (p : ℝ) / ((p : ℝ) - 1)) * ((moebius e : ℝ) / (Nat.totient e : ℝ)) := by
    refine Finset.sum_nbij' (fun d => d / p) (fun e => p * e) ?_ ?_ ?_ ?_ ?_
    · intro d hd
      simp only [S, E_sq, Finset.mem_filter, Finset.mem_Icc] at hd ⊢
      rcases hd with ⟨⟨⟨hd1, hdD⟩, hodd_d, hcop_dm, hsq_d⟩, hpd⟩
      have hmul : p * (d / p) = d := Nat.mul_div_cancel' hpd
      have he1 : 1 ≤ d / p := Nat.div_pos (Nat.le_of_dvd hd1 hpd) hpp.pos
      have heD : d / p ≤ D / p := Nat.div_le_div_right hdD
      have hodd_e : Odd (d / p) := by
        rw [← hmul, Nat.odd_mul] at hodd_d
        exact hodd_d.2
      have hcop_ep : Nat.Coprime (d / p) p := (coprime_prime_div_of_squarefree hsq_d hpp hpd).symm
      have hcop_em : Nat.Coprime (d / p) m :=
        hcop_dm.coprime_dvd_left ⟨p, by rw [mul_comm, hmul]⟩
      have hsq_e : Squarefree (d / p) := squarefree_div_of_dvd hsq_d hpd
      exact ⟨⟨he1, heD⟩, hodd_e, Nat.Coprime.mul_right hcop_ep hcop_em, hsq_e⟩
    · intro e he
      simp only [S, E_sq, Finset.mem_filter, Finset.mem_Icc] at he ⊢
      rcases he with ⟨⟨he1, heD⟩, hodd_e, hcop_epm, hsq_e⟩
      rw [Nat.coprime_mul_iff_right] at hcop_epm
      have hpe1 : 1 ≤ p * e := Nat.mul_pos hpp.pos he1
      have hpeD : p * e ≤ D := (Nat.mul_le_mul_left p heD).trans (Nat.mul_div_le D p)
      have hodd_pe : Odd (p * e) := hp_odd.mul hodd_e
      have hcop_pm : Nat.Coprime p m := hpp.coprime_iff_not_dvd.mpr hp_nm
      have hcop_pem : Nat.Coprime (p * e) m := Nat.Coprime.mul_left hcop_pm hcop_epm.2
      have hsq_pe : Squarefree (p * e) :=
        (Nat.squarefree_mul hcop_epm.1.symm).mpr ⟨hpp.squarefree, hsq_e⟩
      exact ⟨⟨⟨hpe1, hpeD⟩, hodd_pe, hcop_pem, hsq_pe⟩, dvd_mul_right p e⟩
    · intro d hd
      simp only [Finset.mem_filter] at hd
      exact Nat.mul_div_cancel' hd.2
    · intro e _
      exact Nat.mul_div_right e hpp.pos
    · intro d hd
      simp only [S, Finset.mem_filter] at hd
      rcases hd with ⟨⟨_, _, _, hsq_d⟩, hpd⟩
      set e := d / p
      have hmul : p * e = d := Nat.mul_div_cancel' hpd
      have hcop_pe : Nat.Coprime p e := coprime_prime_div_of_squarefree hsq_d hpp hpd
      have hmu : moebius d = - moebius e := by
        rw [← hmul, isMultiplicative_moebius.map_mul_of_coprime hcop_pe, moebius_apply_prime hpp]
        ring
      have htot : (Nat.totient d : ℝ) = ((p : ℝ) - 1) * (Nat.totient e : ℝ) := by
        rw [← hmul, Nat.totient_mul hcop_pe, Nat.totient_prime hpp, Nat.cast_mul,
          Nat.cast_sub hpp.one_lt.le, Nat.cast_one]
      have hpm1_ne : ((p : ℝ) - 1) ≠ 0 := by
        have : (2 : ℝ) ≤ p := by exact_mod_cast hpp.two_le
        linarith
      have hphie_ne : (Nat.totient e : ℝ) ≠ 0 := by
        have he_pos : 0 < e := by
          by_contra he0
          have hez : e = 0 := Nat.eq_zero_of_le_zero (Nat.not_lt.mp he0)
          rw [hez, mul_zero] at hmul
          exact hsq_d.ne_zero hmul.symm
        exact_mod_cast (Nat.totient_pos.mpr he_pos).ne'
      rw [hmu, htot]
      push_cast
      field_simp [hpm1_ne, hphie_ne]
  rw [hbij, ← Finset.mul_sum]
  congr 1
  have hf_e : E_sq = ((Finset.Icc 1 (D / p)).filter (fun e => Odd e ∧ Nat.Coprime e (p * m))).filter Squarefree := by
    ext e; simp only [E_sq, Finset.mem_filter, and_assoc]
  rw [hf_e, Finset.sum_filter (s := (Finset.Icc 1 (D / p)).filter (fun e => Odd e ∧ Nat.Coprime e (p * m)))]
  refine Finset.sum_congr rfl fun e _ => ?_
  split_ifs with hsq
  · rfl
  · simp [moebius_eq_zero_of_not_squarefree hsq]
