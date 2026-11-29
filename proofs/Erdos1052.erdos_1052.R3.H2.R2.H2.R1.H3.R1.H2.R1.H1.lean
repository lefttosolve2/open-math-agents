import OMAReductions.R_Erdos1052_erdos_1052_R3_H2_R2_H2_R1_H3_R1_H2_R1
import Mathlib

/-! Proof of the exact two-adic valuation balance. -/

namespace OMA.Helpers

theorem upd1052_sum_all (n : ℕ) (hn : 0 < n) :
    ∑ d ∈ n.divisors.filter (fun d => d.Coprime (n / d)), d
      = (∑ i ∈ Erdos1052.properUnitaryDivisors n, i) + n := by
  have hset : n.divisors.filter (fun d => d.Coprime (n / d))
      = insert n (Erdos1052.properUnitaryDivisors n) := by
    ext d
    simp only [Finset.mem_filter, Nat.mem_divisors, Finset.mem_insert,
      Erdos1052.properUnitaryDivisors, Finset.mem_Ico]
    constructor
    · rintro ⟨⟨hd, -⟩, hc⟩
      rcases (Nat.le_of_dvd hn hd).lt_or_eq with h | h
      · right; exact ⟨⟨Nat.pos_of_dvd_of_pos hd hn, h⟩, hd, hc⟩
      · left; exact h
    · rintro (rfl | ⟨⟨_, _⟩, hd, hc⟩)
      · refine ⟨⟨dvd_rfl, hn.ne'⟩, ?_⟩
        rw [Nat.div_self hn]; exact Nat.coprime_one_right _
      · exact ⟨⟨hd, hn.ne'⟩, hc⟩
  rw [hset, Finset.sum_insert, add_comm]
  simp [Erdos1052.properUnitaryDivisors]

theorem upd1052_prod_ne_zero (n : ℕ) (T : Finset ℕ) (hT : T ⊆ n.primeFactors) :
    (∏ p ∈ T, p ^ n.factorization p) ≠ 0 :=
  Finset.prod_ne_zero_iff.2 fun _ hp =>
    pow_ne_zero _ (Nat.mem_primeFactors.1 (hT hp)).1.ne_zero

theorem upd1052_sub_mem (n : ℕ) (hn : 0 < n) (T : Finset ℕ) (hT : T ⊆ n.primeFactors) :
    (∏ p ∈ T, p ^ n.factorization p) ∈ n.divisors.filter (fun d => d.Coprime (n / d)) := by
  have hn' : (∏ p ∈ n.primeFactors \ T, p ^ n.factorization p)
      * (∏ p ∈ T, p ^ n.factorization p) = n := by
    rw [Finset.prod_sdiff hT]
    exact (Nat.prod_primeFactors_pow_factorization hn.ne').symm
  have hd0 : 0 < ∏ p ∈ T, p ^ n.factorization p :=
    Nat.pos_of_ne_zero (upd1052_prod_ne_zero n T hT)
  have hdiv : n / (∏ p ∈ T, p ^ n.factorization p)
      = ∏ p ∈ n.primeFactors \ T, p ^ n.factorization p := by
    exact Nat.div_eq_of_eq_mul_left hd0 hn'.symm
  simp only [Finset.mem_filter, Nat.mem_divisors]
  refine ⟨⟨Dvd.intro_left _ hn', hn.ne'⟩, ?_⟩
  rw [hdiv]
  apply Nat.Coprime.prod_left
  intro p hp
  apply Nat.Coprime.prod_right
  intro q hq
  rw [Finset.mem_sdiff] at hq
  have hpP := (Nat.mem_primeFactors.1 (hT hp)).1
  have hqP := (Nat.mem_primeFactors.1 hq.1).1
  apply Nat.Coprime.pow
  rw [Nat.coprime_primes hpP hqP]
  rintro rfl
  exact hq.2 hp

theorem upd1052_fact_ne (n p : ℕ) (hp : p ∈ n.primeFactors) : n.factorization p ≠ 0 := by
  have h := Nat.mem_primeFactors.1 hp
  exact (Nat.Prime.factorization_pos_of_dvd h.1 h.2.2 h.2.1).ne'

theorem upd1052_pf_prod (n : ℕ) (T : Finset ℕ) (hT : T ⊆ n.primeFactors) :
    (∏ p ∈ T, p ^ n.factorization p).primeFactors = T := by
  ext p
  rw [Nat.mem_primeFactors]
  constructor
  · rintro ⟨hp, hdvd, -⟩
    obtain ⟨q, hq, hpq⟩ := (Prime.dvd_finsetProd_iff hp.prime _).1 hdvd
    have hqP := (Nat.mem_primeFactors.1 (hT hq)).1
    rw [(Nat.prime_dvd_prime_iff_eq hp hqP).1 (hp.dvd_of_dvd_pow hpq)]
    exact hq
  · intro hp
    have hpP := Nat.mem_primeFactors.1 (hT hp)
    refine ⟨hpP.1, ?_, upd1052_prod_ne_zero n T hT⟩
    exact dvd_trans (dvd_pow_self p (upd1052_fact_ne n p (hT hp)))
      (Finset.dvd_prod_of_mem _ hp)

theorem upd1052_right_inv (n : ℕ) (hn : 0 < n) (d : ℕ)
    (hd : d ∈ n.divisors.filter (fun d => d.Coprime (n / d))) :
    ∏ p ∈ d.primeFactors, p ^ n.factorization p = d := by
  simp only [Finset.mem_filter, Nat.mem_divisors] at hd
  obtain ⟨⟨hd, -⟩, hc⟩ := hd
  have hd0 : d ≠ 0 := ne_zero_of_dvd_ne_zero hn.ne' hd
  have hq0 : n / d ≠ 0 := (Nat.div_pos (Nat.le_of_dvd hn hd) (Nat.pos_of_ne_zero hd0)).ne'
  conv_rhs => rw [Nat.prod_primeFactors_pow_factorization hd0]
  apply Finset.prod_congr rfl
  intro p hp
  have hp' := Nat.mem_primeFactors.1 hp
  have hnd : n = d * (n / d) := (Nat.mul_div_cancel' hd).symm
  have hz : (n / d).factorization p = 0 := by
    apply Nat.factorization_eq_zero_of_not_dvd
    intro h
    have := Nat.dvd_gcd hp'.2.1 h
    rw [Nat.Coprime.gcd_eq_one hc] at this
    exact hp'.1.not_dvd_one this
  have h2 : n.factorization p = d.factorization p := by
    conv_lhs => rw [hnd]
    rw [Nat.factorization_mul hd0 hq0, Finsupp.add_apply, hz, add_zero]
  rw [h2]

theorem upd1052_sum_eq_prod (n : ℕ) (hn : 0 < n) :
    ∑ d ∈ n.divisors.filter (fun d => d.Coprime (n / d)), d
      = ∏ p ∈ n.primeFactors, (1 + p ^ n.factorization p) := by
  rw [Finset.prod_one_add]
  symm
  apply Finset.sum_nbij' (fun T => ∏ p ∈ T, p ^ n.factorization p) (fun d => d.primeFactors)
  · intro T hT
    rw [Finset.mem_powerset] at hT
    exact upd1052_sub_mem n hn T hT
  · intro d hd
    simp only [Finset.mem_filter, Nat.mem_divisors] at hd
    rw [Finset.mem_powerset]
    exact Nat.primeFactors_mono hd.1.1 hn.ne'
  · intro T hT
    rw [Finset.mem_powerset] at hT
    exact upd1052_pf_prod n T hT
  · intro d hd
    exact upd1052_right_inv n hn d hd
  · intro T _
    rfl

theorem upd1052_formula (n : ℕ) (h : Erdos1052.IsUnitaryPerfect n) :
    ∏ p ∈ n.primeFactors, (1 + p ^ n.factorization p) = 2 * n := by
  rw [← upd1052_sum_eq_prod n h.2, upd1052_sum_all n h.2, h.1]
  ring

end OMA.Helpers

namespace ProofR3H2R2H2R1H3R1H2R1H1

lemma two_factorization_one_add_two_pow {e : ℕ} (he : 1 ≤ e) :
    (1 + 2 ^ e).factorization 2 = 0 := by
  apply Nat.factorization_eq_zero_of_not_dvd
  intro hdvd
  have hpow : 2 ∣ 2 ^ e := dvd_pow_self 2 (by omega)
  have h1 : 2 ∣ (1 + 2 ^ e) - 2 ^ e := Nat.dvd_sub hdvd hpow
  simp at h1

theorem h1 : OMA.R_Erdos1052_erdos_1052_R3_H2_R2_H2_R1_H3_R1_H2_R1.H1 := by
  intro n hn
  have hn0 : n ≠ 0 := hn.2.ne'
  have hprod : ∏ p ∈ n.primeFactors, (1 + p ^ n.factorization p) = 2 * n :=
    OMA.Helpers.upd1052_formula n hn
  have h2n_val : (2 * n).factorization 2 = 1 + padicValNat 2 n := by
    rw [Nat.factorization_mul (by norm_num) hn0, Finsupp.add_apply,
      Nat.Prime.factorization_self Nat.prime_two, Nat.factorization_def n Nat.prime_two]
  have hlhs_val : (∏ p ∈ n.primeFactors, (1 + p ^ n.factorization p)).factorization 2 =
      ∑ p ∈ n.primeFactors, (1 + p ^ n.factorization p).factorization 2 := by
    rw [Nat.factorization_prod (fun p _ => by positivity), Finsupp.finsetSum_apply]
  have hdrop2 : ∑ p ∈ n.primeFactors, (1 + p ^ n.factorization p).factorization 2 =
      ∑ p ∈ n.primeFactors.filter (fun p => p ≠ 2),
        (1 + p ^ n.factorization p).factorization 2 := by
    rw [← Finset.sum_filter_add_sum_filter_not n.primeFactors (fun p => p ≠ 2)]
    suffices h0 : ∑ p ∈ n.primeFactors.filter (fun p => ¬ p ≠ 2),
        (1 + p ^ n.factorization p).factorization 2 = 0 by omega
    apply Finset.sum_eq_zero
    intro p hp
    rw [Finset.mem_filter] at hp
    have hp2 : p = 2 := by omega
    subst hp2
    have he1 : 1 ≤ n.factorization 2 :=
      Nat.prime_two.factorization_pos_of_dvd hn0 (Nat.dvd_of_mem_primeFactors hp.1)
    exact two_factorization_one_add_two_pow he1
  have heq_tot : 1 + padicValNat 2 n =
      ∑ p ∈ n.primeFactors.filter (fun p => p ≠ 2),
        (1 + p ^ n.factorization p).factorization 2 := by
    calc
      1 + padicValNat 2 n = (2 * n).factorization 2 := h2n_val.symm
      _ = (∏ p ∈ n.primeFactors, (1 + p ^ n.factorization p)).factorization 2 := by rw [hprod]
      _ = ∑ p ∈ n.primeFactors, (1 + p ^ n.factorization p).factorization 2 := hlhs_val
      _ = _ := hdrop2
  have hset : n.primeFactors.erase 2 = n.primeFactors.filter (fun p => p ≠ 2) := by
    ext p
    simp [Finset.mem_erase, and_comm]
  have hfac : n.factorization 2 = padicValNat 2 n := Nat.factorization_def n Nat.prime_two
  have htotal : n.factorization 2 + 1 =
      ∑ p ∈ n.primeFactors.erase 2, (1 + p ^ n.factorization p).factorization 2 := by
    rw [hset]
    omega
  let val : ℕ → ℕ := fun p => (1 + p ^ n.factorization p).factorization 2
  let A := (n.primeFactors.erase 2).filter (fun p => p ^ n.factorization p % 4 = 1)
  let C := (n.primeFactors.erase 2).filter (fun p => ¬ p ^ n.factorization p % 4 = 1)
  have hsplitAC : ∑ p ∈ A, val p + ∑ p ∈ C, val p =
      ∑ p ∈ n.primeFactors.erase 2, val p := by
    simpa [A, C] using Finset.sum_filter_add_sum_filter_not (n.primeFactors.erase 2)
      (fun p => p ^ n.factorization p % 4 = 1) val
  have hAval : ∀ p ∈ A, val p = 1 := by
    intro p hp
    obtain ⟨hpA, hmod⟩ := Finset.mem_filter.mp hp
    have hne : 1 + p ^ n.factorization p ≠ 0 := by positivity
    have hdvd2 : 2 ∣ 1 + p ^ n.factorization p := by omega
    have hnot4 : ¬ 2 ^ 2 ∣ 1 + p ^ n.factorization p := by omega
    have hge1 : 1 ≤ val p := (Nat.prime_two.dvd_iff_one_le_factorization hne).mp hdvd2
    have hle1 : val p ≤ 1 := by
      by_contra hlt
      have hge2 : 2 ≤ val p := by omega
      have hd4 : 2 ^ 2 ∣ 1 + p ^ n.factorization p :=
        (Nat.prime_two.pow_dvd_iff_le_factorization hne).mpr (by simpa [val] using hge2)
      exact hnot4 hd4
    omega
  have hAsum : ∑ p ∈ A, val p = A.card := by
    calc ∑ p ∈ A, val p = ∑ _p ∈ A, 1 := Finset.sum_congr rfl hAval
      _ = A.card := by simp
  have hCeq : C = n.primeFactors.filter (fun p => p ^ n.factorization p % 4 = 3) := by
    ext p
    constructor
    · intro hp
      have hpC0 : p ∈ (n.primeFactors.erase 2).filter (fun p => ¬ p ^ n.factorization p % 4 = 1) := hp
      obtain ⟨hpC, hnot1⟩ := Finset.mem_filter.mp hpC0
      obtain ⟨hp2, hpm⟩ := Finset.mem_erase.mp hpC
      have hpr : p.Prime := Nat.prime_of_mem_primeFactors hpm
      have hodd : Odd (p ^ n.factorization p) := (hpr.odd_of_ne_two hp2).pow
      have hcases : p ^ n.factorization p % 4 = 1 ∨ p ^ n.factorization p % 4 = 3 := by
        obtain ⟨k, hk⟩ := hodd
        omega
      rcases hcases with h1 | h3
      · exact False.elim (hnot1 h1)
      · exact Finset.mem_filter.mpr ⟨hpm, h3⟩
    · intro hp
      obtain ⟨hpm, h3⟩ := Finset.mem_filter.mp hp
      have hp2 : p ≠ 2 := by
        intro hp2
        subst hp2
        have hepos : 0 < n.factorization 2 :=
          Nat.prime_two.factorization_pos_of_dvd hn0 (Nat.dvd_of_mem_primeFactors hpm)
        by_cases h1e : n.factorization 2 = 1
        · rw [h1e] at h3
          norm_num at h3
        · have he2 : 2 ≤ n.factorization 2 := by omega
          have hd4 : 2 ^ 2 ∣ 2 ^ n.factorization 2 := pow_dvd_pow 2 he2
          have h0 : (2 ^ n.factorization 2) % 4 = 0 :=
            Nat.mod_eq_zero_of_dvd (by simpa using hd4)
          omega
      have hodd : Odd (p ^ n.factorization p) := by
        have hpr : p.Prime := Nat.prime_of_mem_primeFactors hpm
        exact (hpr.odd_of_ne_two hp2).pow
      have hnot1 : ¬ p ^ n.factorization p % 4 = 1 := by omega
      exact Finset.mem_filter.mpr ⟨Finset.mem_erase.mpr ⟨hp2, hpm⟩, hnot1⟩
  rw [hCeq, hAsum] at hsplitAC
  change n.factorization 2 + 1 = A.card +
    ∑ p ∈ n.primeFactors.filter (fun p => p ^ n.factorization p % 4 = 3),
      (1 + p ^ n.factorization p).factorization 2
  simp only [val] at hsplitAC
  omega

end ProofR3H2R2H2R1H3R1H2R1H1

theorem OMA.solution : OMA.R_Erdos1052_erdos_1052_R3_H2_R2_H2_R1_H3_R1_H2_R1.H1 :=
  ProofR3H2R2H2R1H3R1H2R1H1.h1
