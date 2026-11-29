import OMAReductions.R_Erdos1052_erdos_1052_R2_H1_R1_H1_R1_H2_R1_H2_R2_H2_R2
import Mathlib

-- Credit: @DPS0340

namespace OMA.Proof_Erdos1052_Up77158_H1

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
        obtain ⟨q, hqS₂, hpq⟩ := hpp.prime.dvd_finset_prod_iff _ |>.mp hpdvd
        have hqp := Nat.prime_of_mem_primeFactors (hS₂ hqS₂)
        have : p = q := (Nat.prime_dvd_prime_iff_eq hpp hqp).mp (hpp.dvd_of_dvd_pow hpq)
        rwa [this]
      · have hpp := Nat.prime_of_mem_primeFactors (hS₂ hp)
        have hvp_pos : 0 < n.factorization p :=
          Nat.Prime.factorization_pos_of_dvd hpp hpos.ne' (Nat.dvd_of_mem_primeFactors (hS₂ hp))
        have hpdvd : p ∣ ∏ q ∈ S₁, q ^ n.factorization q := by
          rw [heq]
          exact dvd_trans (dvd_pow_self p hvp_pos.ne') (Finset.dvd_prod_of_mem _ hp)
        obtain ⟨q, hqS₁, hpq⟩ := hpp.prime.dvd_finset_prod_iff _ |>.mp hpdvd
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
      exact Nat.factorization_prod_pow_eq_self hd_ne
    · intro _ _; rfl
  exact ⟨hpos, hbij.trans hsum⟩

private lemma unitary_perfect_even {n : ℕ} (hn : Erdos1052.IsUnitaryPerfect n) : 2 ∣ n := by
  by_contra hnot
  have hprod := (unitary_perfect_prod_eq hn).2
  have h2_each : ∀ p ∈ n.primeFactors, 2 ∣ 1 + p ^ n.factorization p := by
    intro p hp
    have hp_pr : p.Prime := Nat.prime_of_mem_primeFactors hp
    have hp2 : p ≠ 2 := fun h => hnot (h ▸ Nat.dvd_of_mem_primeFactors hp)
    have hodd : Odd (p ^ n.factorization p) := (hp_pr.odd_of_ne_two hp2).pow
    obtain ⟨m, hm⟩ := hodd
    exact ⟨m + 1, by omega⟩
  have h2k : 2 ^ n.primeFactors.card ∣ 2 * n := by
    rw [← hprod, ← Finset.prod_const]
    exact Finset.prod_dvd_prod_of_dvd _ _ h2_each
  rcases Nat.lt_trichotomy n.primeFactors.card 1 with h0 | h1 | hge2
  · have hemp : n.primeFactors = ∅ := Finset.card_eq_zero.mp (by omega)
    rw [hemp, Finset.prod_empty] at hprod
    omega
  · obtain ⟨p, hp⟩ := Finset.card_eq_one.mp h1
    have hn_eq : n = p ^ n.factorization p := by
      have hself : ∏ q ∈ n.primeFactors, q ^ n.factorization q = n :=
        Nat.prod_factorization_pow_eq_self hn.2.ne'
      rw [hp, Finset.prod_singleton] at hself
      exact hself.symm
    rw [hp, Finset.prod_singleton] at hprod
    have hp_mem : p ∈ n.primeFactors := by rw [hp]; simp
    have hvp : 0 < n.factorization p :=
      Nat.Prime.factorization_pos_of_dvd (Nat.prime_of_mem_primeFactors hp_mem) hn.2.ne'
        (Nat.dvd_of_mem_primeFactors hp_mem)
    have hgt1 : 1 < p ^ n.factorization p :=
      one_lt_pow₀ (Nat.prime_of_mem_primeFactors hp_mem).one_lt hvp.ne'
    omega
  · have h4 : 2 ^ 2 ∣ 2 ^ n.primeFactors.card := pow_dvd_pow 2 hge2
    have h4_2n : 4 ∣ 2 * n := dvd_trans h4 h2k
    obtain ⟨m, hm⟩ := h4_2n
    exact hnot ⟨m, by omega⟩

private lemma two_pow_prime_pow_zmod {q : ℕ} [Fact q.Prime] :
    ∀ k : ℕ, (2 : ZMod q) ^ (q ^ k) = 2 := by
  intro k
  induction k with
  | zero => simp
  | succ k ih =>
    rw [pow_succ, pow_mul, ih, ZMod.pow_card]

theorem solution_aux :
    OMA.R_Erdos1052_erdos_1052_R2_H1_R1_H1_R1_H2_R1_H2_R2_H2_R2.H1 := by
  intro n hn hcase
  have h2n : 2 ∣ n := unitary_perfect_even hn
  have ha_pos : 1 ≤ n.factorization 2 :=
    (Nat.Prime.dvd_iff_one_le_factorization Nat.prime_two hn.2.ne').mp h2n
  set a := n.factorization 2
  rcases hcase with ha1 | hpp
  · have ha_eq : a = 1 := by omega
    rw [ha_eq]
    simp
  · rw [isPrimePow_nat_iff] at hpp
    obtain ⟨q, k, hq, hk, hqk⟩ := hpp
    by_cases hq2 : q = 2
    · subst hq2
      have hodd : Odd (2 ^ a + 1) := by
        obtain ⟨m, hm⟩ : 2 ∣ 2 ^ a := dvd_pow_self 2 (by omega)
        exact ⟨m, by omega⟩
      have hcop_qk : Nat.Coprime (2 ^ k) (2 ^ a + 1) :=
        (Nat.coprime_two_left.mpr hodd).pow_left k
      have hcop_a : Nat.Coprime a (2 ^ a + 1) := hqk ▸ hcop_qk
      have hcop_ord : Nat.Coprime (ordCompl[3] a) (2 ^ a + 1) :=
        hcop_a.coprime_dvd_left (Nat.ordCompl_dvd a 3)
      rw [hcop_ord.gcd_eq_one]
    · by_cases hq3 : q = 3
      · subst hq3
        have hord1 : ordCompl[3] (3 ^ k) = 1 := by
          simp [Nat.Prime.factorization_self Nat.prime_three]
        have hord_a : ordCompl[3] a = 1 := hqk ▸ hord1
        rw [hord_a]
        simp
      · haveI : Fact q.Prime := ⟨hq⟩
        have hnot_dvd : ¬ q ∣ 2 ^ a + 1 := by
          intro hdvd
          have hz : ((2 ^ a + 1 : ℕ) : ZMod q) = 0 := (ZMod.natCast_eq_zero_iff _ _).mpr hdvd
          have h3 : ((2 ^ a + 1 : ℕ) : ZMod q) = (3 : ZMod q) := by
            push_cast
            rw [← hqk, two_pow_prime_pow_zmod k]
            norm_num
          rw [h3] at hz
          have hq3_dvd : q ∣ 3 := (ZMod.natCast_eq_zero_iff 3 q).mp (by simpa using hz)
          have hq_le3 : q ≤ 3 := Nat.le_of_dvd (by norm_num) hq3_dvd
          have hq_ge2 : 2 ≤ q := hq.two_le
          omega
        have hcop_qk : Nat.Coprime (q ^ k) (2 ^ a + 1) :=
          (hq.coprime_iff_not_dvd.mpr hnot_dvd).pow_left k
        have hcop_a : Nat.Coprime a (2 ^ a + 1) := hqk ▸ hcop_qk
        have hcop_ord : Nat.Coprime (ordCompl[3] a) (2 ^ a + 1) :=
          hcop_a.coprime_dvd_left (Nat.ordCompl_dvd a 3)
        rw [hcop_ord.gcd_eq_one]

end OMA.Proof_Erdos1052_Up77158_H1

theorem OMA.solution :
    OMA.R_Erdos1052_erdos_1052_R2_H1_R1_H1_R1_H2_R1_H2_R2_H2_R2.H1 :=
  OMA.Proof_Erdos1052_Up77158_H1.solution_aux
