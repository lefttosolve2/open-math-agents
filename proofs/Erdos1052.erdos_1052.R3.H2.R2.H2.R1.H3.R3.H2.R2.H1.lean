import OMAReductions.R_Erdos1052_erdos_1052_R3_H2_R2_H2_R1_H3_R3_H2_R2
import Mathlib

-- Credit: @DPS0340

namespace OMA.Proof_Erdos1052_Up76814_H1

open Finset
open scoped BigOperators Classical

private lemma unitary_perfect_prod_eq {n : ℕ} (hn : Erdos1052.IsUnitaryPerfect n) :
    0 < n ∧ ∏ p ∈ n.primeFactors, (1 + p ^ n.factorization p) = 2 * n := by
  have hpos : 0 < n := hn.2
  have hproper : ∑ i ∈ Erdos1052.properUnitaryDivisors n, i = n := hn.1
  have hdiv_eq_ins : n.divisors.filter (fun d => Nat.Coprime d (n / d)) =
      insert n (Erdos1052.properUnitaryDivisors n) := by
    ext d
    simp only [Finset.mem_filter, Nat.mem_divisors, Finset.mem_insert,
      Erdos1052.properUnitaryDivisors, Finset.mem_Ico]
    constructor
    · rintro ⟨⟨hdvd, _⟩, hcop⟩
      have hd_pos : 1 ≤ d := Nat.pos_of_dvd_of_pos hdvd hpos
      have hd_le : d ≤ n := Nat.le_of_dvd hpos hdvd
      rcases eq_or_lt_of_le hd_le with rfl | hlt
      · exact Or.inl rfl
      · exact Or.inr ⟨⟨hd_pos, hlt⟩, hdvd, hcop⟩
    · rintro (hd_eq | ⟨⟨_, _⟩, hdvd, hcop⟩)
      · rw [hd_eq]; exact ⟨⟨dvd_refl n, hpos.ne'⟩, by rw [Nat.div_self hpos]; exact Nat.coprime_one_right n⟩
      · exact ⟨⟨hdvd, hpos.ne'⟩, hcop⟩
  have hn_not : n ∉ Erdos1052.properUnitaryDivisors n := by
    simp [Erdos1052.properUnitaryDivisors]
  have hsum : ∑ d ∈ n.divisors.filter (fun d => Nat.Coprime d (n / d)), d = 2 * n := by
    rw [hdiv_eq_ins, Finset.sum_insert hn_not, hproper, two_mul]
  have hbij :
      (∏ p ∈ n.primeFactors, (1 + p ^ n.factorization p)) =
        ∑ d ∈ n.divisors.filter (fun d => Nat.Coprime d (n / d)), d := by
    have hcomm : ∏ p ∈ n.primeFactors, (1 + p ^ n.factorization p) =
        ∏ p ∈ n.primeFactors, (p ^ n.factorization p + 1) :=
      Finset.prod_congr rfl fun p _ => add_comm 1 _
    rw [hcomm, Finset.prod_add]
    have hterm : ∀ S ∈ n.primeFactors.powerset,
        (∏ p ∈ S, p ^ n.factorization p) * (∏ p ∈ n.primeFactors \ S, (1 : ℕ)) =
          ∏ p ∈ S, p ^ n.factorization p := by
      intro S _; simp
    rw [Finset.sum_congr rfl hterm]
    apply Finset.sum_bij (fun S _ => ∏ p ∈ S, p ^ n.factorization p)
    · intro S hS
      rw [Finset.mem_powerset] at hS
      have hsplit : (∏ p ∈ S, p ^ n.factorization p) *
          (∏ p ∈ n.primeFactors \ S, p ^ n.factorization p) = n := by
        rw [mul_comm, Finset.prod_sdiff hS]
        exact Nat.prod_factorization_pow_eq_self hpos.ne'
      have hdvd : (∏ p ∈ S, p ^ n.factorization p) ∣ n := ⟨_, hsplit.symm⟩
      have hd_pos : 0 < ∏ p ∈ S, p ^ n.factorization p :=
        Finset.prod_pos fun p hp => pow_pos (Nat.prime_of_mem_primeFactors (hS hp)).pos _
      have hdiv_eq : n / (∏ p ∈ S, p ^ n.factorization p) =
          ∏ p ∈ n.primeFactors \ S, p ^ n.factorization p := by
        have h1 := Nat.mul_div_cancel_left (∏ p ∈ n.primeFactors \ S, p ^ n.factorization p) hd_pos
        rwa [hsplit] at h1
      refine Finset.mem_filter.mpr ⟨Nat.mem_divisors.mpr ⟨hdvd, hpos.ne'⟩, ?_⟩
      rw [hdiv_eq]
      apply Nat.Coprime.prod_left; intro p hpS
      apply Nat.Coprime.prod_right; intro q hqS
      have hne : p ≠ q := fun h => (Finset.mem_sdiff.mp hqS).2 (h ▸ hpS)
      have hpp := Nat.prime_of_mem_primeFactors (hS hpS)
      have hpq := Nat.prime_of_mem_primeFactors (Finset.mem_sdiff.mp hqS).1
      exact ((Nat.coprime_primes hpp hpq).mpr hne).pow _ _
    · intro S₁ hS₁ S₂ hS₂ heq
      rw [Finset.mem_powerset] at hS₁ hS₂
      ext p
      constructor <;> intro hp
      · have hpp := Nat.prime_of_mem_primeFactors (hS₁ hp)
        have hvp_pos : 0 < n.factorization p :=
          Nat.Prime.factorization_pos_of_dvd hpp hpos.ne' (Nat.dvd_of_mem_primeFactors (hS₁ hp))
        have hpdvd : p ∣ ∏ q ∈ S₂, q ^ n.factorization q := by
          rw [← heq]
          exact dvd_trans (dvd_pow_self p hvp_pos.ne') (Finset.dvd_prod_of_mem _ hp)
        obtain ⟨q, hqS₂, hpq⟩ := (hpp.prime.dvd_finsetProd_iff _).mp hpdvd
        have hqp := Nat.prime_of_mem_primeFactors (hS₂ hqS₂)
        have : p = q := (Nat.prime_dvd_prime_iff_eq hpp hqp).mp (hpp.dvd_of_dvd_pow hpq)
        rwa [this]
      · have hpp := Nat.prime_of_mem_primeFactors (hS₂ hp)
        have hvp_pos : 0 < n.factorization p :=
          Nat.Prime.factorization_pos_of_dvd hpp hpos.ne' (Nat.dvd_of_mem_primeFactors (hS₂ hp))
        have hpdvd : p ∣ ∏ q ∈ S₁, q ^ n.factorization q := by
          rw [heq]
          exact dvd_trans (dvd_pow_self p hvp_pos.ne') (Finset.dvd_prod_of_mem _ hp)
        obtain ⟨q, hqS₁, hpq⟩ := (hpp.prime.dvd_finsetProd_iff _).mp hpdvd
        have hqp := Nat.prime_of_mem_primeFactors (hS₁ hqS₁)
        have : p = q := (Nat.prime_dvd_prime_iff_eq hpp hqp).mp (hpp.dvd_of_dvd_pow hpq)
        rwa [this]
    · intro d hd
      rcases Finset.mem_filter.mp hd with ⟨hdiv, hcop⟩
      rcases Nat.mem_divisors.mp hdiv with ⟨hdvd, _⟩
      have hd_ne : d ≠ 0 := fun h => hpos.ne' (zero_dvd_iff.mp (h ▸ hdvd))
      refine ⟨d.primeFactors, Finset.mem_powerset.mpr (Nat.primeFactors_mono hdvd hpos.ne'), ?_⟩
      have hfac_eq : ∀ p ∈ d.primeFactors, n.factorization p = d.factorization p := by
        intro p hp
        have hpp := Nat.prime_of_mem_primeFactors hp
        have hpd : p ∣ d := Nat.dvd_of_mem_primeFactors hp
        have hpnd : ¬ p ∣ n / d := fun h =>
          hpp.not_dvd_one (hcop.gcd_eq_one ▸ Nat.dvd_gcd hpd h)
        have hnd_ne : n / d ≠ 0 := by
          intro hz
          have := Nat.mul_div_cancel' hdvd
          rw [hz, mul_zero] at this
          exact hpos.ne' this.symm
        have hmul := Nat.mul_div_cancel' hdvd
        have h1 := congrArg (fun m => m.factorization p) hmul
        rw [Nat.factorization_mul hd_ne hnd_ne, Finsupp.add_apply,
            Nat.factorization_eq_zero_of_not_dvd hpnd, add_zero] at h1
        exact h1.symm
      rw [Finset.prod_congr rfl fun p hp => by rw [hfac_eq p hp]]
      exact Nat.prod_factorization_pow_eq_self hd_ne
    · intro _ _; rfl
  exact ⟨hpos, hbij.trans hsum⟩

theorem solution_aux :
    OMA.R_Erdos1052_erdos_1052_R3_H2_R2_H2_R1_H3_R3_H2_R2.H1 := by
  intro n hn hcard
  obtain ⟨hn_pos, hprod_eq⟩ := unitary_perfect_prod_eq hn
  by_contra hge
  push Not at hge
  set a := n.factorization 2
  have ha3 : 3 ≤ a := by omega
  have h2dvd : 2 ∣ n := (Nat.prime_two.dvd_iff_one_le_factorization hn_pos.ne').mpr (by omega)
  have h2mem : 2 ∈ n.primeFactors := Nat.mem_primeFactors.mpr ⟨Nat.prime_two, h2dvd, hn_pos.ne'⟩
  have h2a_dvd : 2 ^ a ∣ n := (Nat.prime_two.pow_dvd_iff_le_factorization hn_pos.ne').mpr le_rfl
  set m := n / 2 ^ a
  have hm_mul : 2 ^ a * m = n := Nat.mul_div_cancel' h2a_dvd
  have hm_ne : m ≠ 0 := by intro h0; rw [h0, mul_zero] at hm_mul; omega
  have hpf_eq : n.primeFactors.erase 2 = m.primeFactors := by
    ext p
    simp only [Finset.mem_erase, Nat.mem_primeFactors]
    constructor
    · rintro ⟨hp2, hp_pr, hpdvd, _⟩
      refine ⟨hp_pr, ?_, hm_ne⟩
      have hcop : Nat.Coprime p (2 ^ a) :=
        ((Nat.coprime_primes hp_pr Nat.prime_two).mpr hp2).pow_right a
      exact hcop.dvd_of_dvd_mul_left (hm_mul.symm ▸ hpdvd)
    · rintro ⟨hp_pr, hpdvd, _⟩
      have hp2 : p ≠ 2 := by
        intro h2; subst h2
        have hfac := congrArg (fun x : ℕ => x.factorization 2) hm_mul
        rw [Nat.factorization_mul (by positivity) hm_ne, Finsupp.add_apply,
            Nat.prime_two.factorization_pow, Finsupp.single_eq_same] at hfac
        have hm2_pos : 0 < m.factorization 2 := hp_pr.factorization_pos_of_dvd hm_ne hpdvd
        omega
      exact ⟨hp2, hp_pr, dvd_trans hpdvd ⟨2 ^ a, by rw [mul_comm, hm_mul]⟩, hn_pos.ne'⟩
  -- Ratio equality in ℚ: 2 = (1 + 1/2^a) * ∏ p ∈ m.primeFactors, (1 + 1/p^{e_p})
  have hratio : (2 : ℚ) = (1 + 1 / (2 : ℚ) ^ a) *
      ∏ p ∈ m.primeFactors, (1 + 1 / (p : ℚ) ^ n.factorization p) := by
    have hn_prod : n = ∏ p ∈ n.primeFactors, p ^ n.factorization p :=
      (Nat.prod_factorization_pow_eq_self hn_pos.ne').symm
    have hq_eq : (∏ p ∈ n.primeFactors, ((1 + p ^ n.factorization p : ℕ) : ℚ)) =
        2 * (∏ p ∈ n.primeFactors, ((p ^ n.factorization p : ℕ) : ℚ)) := by
      have h1 : (∏ p ∈ n.primeFactors, (1 + p ^ n.factorization p)) =
          2 * ∏ p ∈ n.primeFactors, p ^ n.factorization p := by
        rw [← hn_prod]; exact hprod_eq
      exact_mod_cast h1
    have hden_pos : (0 : ℚ) < ∏ p ∈ n.primeFactors, ((p ^ n.factorization p : ℕ) : ℚ) := by
      apply Finset.prod_pos; intro p hp
      exact_mod_cast pow_pos (Nat.prime_of_mem_primeFactors hp).pos _
    have hdiv : (∏ p ∈ n.primeFactors, ((1 + p ^ n.factorization p : ℕ) : ℚ)) /
        (∏ p ∈ n.primeFactors, ((p ^ n.factorization p : ℕ) : ℚ)) = 2 := by
      rw [hq_eq, mul_div_cancel_right₀ _ hden_pos.ne']
    rw [← Finset.prod_div_distrib] at hdiv
    have hterm : ∀ p ∈ n.primeFactors,
        ((1 + p ^ n.factorization p : ℕ) : ℚ) / ((p ^ n.factorization p : ℕ) : ℚ) =
        1 + 1 / (p : ℚ) ^ n.factorization p := by
      intro p hp
      have hp_pos : (0 : ℚ) < (p : ℚ) ^ n.factorization p :=
        pow_pos (by exact_mod_cast (Nat.prime_of_mem_primeFactors hp).pos) _
      push_cast
      field_simp [hp_pos.ne']
      ring
    rw [Finset.prod_congr rfl hterm, ← Finset.mul_prod_erase _ _ h2mem, hpf_eq] at hdiv
    exact hdiv.symm
  have hfac2_le : (1 : ℚ) + 1 / (2 : ℚ) ^ a ≤ 9 / 8 := by
    have h8 : (8 : ℚ) ≤ (2 : ℚ) ^ a := by
      calc (8 : ℚ) = (2 : ℚ) ^ 3 := by norm_num
        _ ≤ (2 : ℚ) ^ a := pow_le_pow_right₀ (by norm_num) ha3
    have hinv : 1 / (2 : ℚ) ^ a ≤ 1 / 8 := one_div_le_one_div_of_le (by norm_num) h8
    linarith
  have hodd_term : ∀ p ∈ m.primeFactors,
      (1 : ℚ) + 1 / (p : ℚ) ^ n.factorization p ≤ 1 + 1 / (p : ℚ) := by
    intro p hp
    have hp_mem : p ∈ n.primeFactors.erase 2 := hpf_eq.symm ▸ hp
    have hp_pr : p.Prime := Nat.prime_of_mem_primeFactors (Finset.mem_of_mem_erase hp_mem)
    have hvp : 1 ≤ n.factorization p :=
      hp_pr.factorization_pos_of_dvd hn_pos.ne' (Nat.dvd_of_mem_primeFactors (Finset.mem_of_mem_erase hp_mem))
    have hp_pow : (p : ℚ) ≤ (p : ℚ) ^ n.factorization p := by
      calc (p : ℚ) = (p : ℚ) ^ 1 := (pow_one _).symm
        _ ≤ (p : ℚ) ^ n.factorization p := pow_le_pow_right₀ (by exact_mod_cast hp_pr.one_lt.le) hvp
    have hinv := one_div_le_one_div_of_le (by exact_mod_cast hp_pr.pos) hp_pow
    linarith
  have hodd_prod_le : ∏ p ∈ m.primeFactors, (1 + 1 / (p : ℚ) ^ n.factorization p) ≤ 8 / 5 := by
    have h1 : ∏ p ∈ m.primeFactors, (1 + 1 / (p : ℚ) ^ n.factorization p) ≤
        ∏ p ∈ m.primeFactors, (1 + 1 / (p : ℚ)) :=
      Finset.prod_le_prod (fun _ _ => by positivity) hodd_term
    have hcard_cases : m.primeFactors.card = 0 ∨ m.primeFactors.card = 1 ∨ m.primeFactors.card = 2 := by
      omega
    refine h1.trans ?_
    rcases hcard_cases with h0 | h1' | h2'
    · rw [Finset.card_eq_zero.mp h0]; norm_num
    · obtain ⟨p, hp⟩ := Finset.card_eq_one.mp h1'
      have hp_mem : p ∈ n.primeFactors.erase 2 := by
        rw [hpf_eq, hp]; exact Finset.mem_singleton_self p
      have hp_pr := Nat.prime_of_mem_primeFactors (Finset.mem_of_mem_erase hp_mem)
      have hp2 := (Finset.mem_erase.mp hp_mem).1
      have hp3 : (3 : ℚ) ≤ (p : ℚ) := by
        have := hp_pr.two_le; exact_mod_cast (show 3 ≤ p by omega)
      rw [hp, Finset.prod_singleton]
      have : 1 / (p : ℚ) ≤ 1 / 3 := one_div_le_one_div_of_le (by norm_num) hp3
      linarith
    · obtain ⟨p, q, hpq, heq⟩ := Finset.card_eq_two.mp h2'
      have hp_mem : p ∈ n.primeFactors.erase 2 := by rw [hpf_eq, heq]; simp
      have hq_mem : q ∈ n.primeFactors.erase 2 := by rw [hpf_eq, heq]; simp
      have hp_pr := Nat.prime_of_mem_primeFactors (Finset.mem_of_mem_erase hp_mem)
      have hq_pr := Nat.prime_of_mem_primeFactors (Finset.mem_of_mem_erase hq_mem)
      have hp2 := (Finset.mem_erase.mp hp_mem).1
      have hq2 := (Finset.mem_erase.mp hq_mem).1
      have hp3 : 3 ≤ p := by have := hp_pr.two_le; omega
      have hq3 : 3 ≤ q := by have := hq_pr.two_le; omega
      have hp_ne4 : p ≠ 4 := fun h => by rw [h] at hp_pr; exact absurd hp_pr (by decide)
      have hq_ne4 : q ≠ 4 := fun h => by rw [h] at hq_pr; exact absurd hq_pr (by decide)
      rw [heq, Finset.prod_pair hpq]
      by_cases hp5 : 5 ≤ p
      · have hA : (1 : ℚ) + 1 / (p : ℚ) ≤ 6 / 5 := by
          have : 1 / (p : ℚ) ≤ 1 / 5 := one_div_le_one_div_of_le (by norm_num) (by exact_mod_cast hp5)
          linarith
        have hB : (1 : ℚ) + 1 / (q : ℚ) ≤ 4 / 3 := by
          have : 1 / (q : ℚ) ≤ 1 / 3 := one_div_le_one_div_of_le (by norm_num) (by exact_mod_cast hq3)
          linarith
        nlinarith [show (0 : ℚ) ≤ 1 + 1 / (p : ℚ) by positivity, show (0 : ℚ) ≤ 1 + 1 / (q : ℚ) by positivity]
      · have hq5 : 5 ≤ q := by omega
        have hA : (1 : ℚ) + 1 / (p : ℚ) ≤ 4 / 3 := by
          have : 1 / (p : ℚ) ≤ 1 / 3 := one_div_le_one_div_of_le (by norm_num) (by exact_mod_cast hp3)
          linarith
        have hB : (1 : ℚ) + 1 / (q : ℚ) ≤ 6 / 5 := by
          have : 1 / (q : ℚ) ≤ 1 / 5 := one_div_le_one_div_of_le (by norm_num) (by exact_mod_cast hq5)
          linarith
        nlinarith [show (0 : ℚ) ≤ 1 + 1 / (p : ℚ) by positivity, show (0 : ℚ) ≤ 1 + 1 / (q : ℚ) by positivity]
  have hprod_nn : 0 ≤ ∏ p ∈ m.primeFactors, (1 + 1 / (p : ℚ) ^ n.factorization p) :=
    Finset.prod_nonneg fun _ _ => by positivity
  nlinarith

end OMA.Proof_Erdos1052_Up76814_H1

theorem OMA.solution :
    OMA.R_Erdos1052_erdos_1052_R3_H2_R2_H2_R1_H3_R3_H2_R2.H1 :=
  OMA.Proof_Erdos1052_Up76814_H1.solution_aux
