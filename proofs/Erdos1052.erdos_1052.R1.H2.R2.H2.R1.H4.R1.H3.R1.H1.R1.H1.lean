import OMAReductions.R_Erdos1052_erdos_1052_R1_H2_R2_H2_R1_H4_R1_H3_R1_H1_R1
import Mathlib

open scoped BigOperators

private lemma prod_one_add_eq_sum_powerset (s : Finset ℕ) (g : ℕ → ℕ) :
    ∏ x ∈ s, (1 + g x) = ∑ t ∈ s.powerset, ∏ x ∈ t, g x := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | @insert a s ha ih =>
    have hdisj : Disjoint s.powerset (s.powerset.image (insert a)) := by
      rw [Finset.disjoint_left]
      intro t ht₁ ht₂
      rw [Finset.mem_powerset] at ht₁
      rcases Finset.mem_image.mp ht₂ with ⟨u, _, rfl⟩
      exact ha (ht₁ (Finset.mem_insert_self a u))
    have hinj : Set.InjOn (insert a) (s.powerset : Set (Finset ℕ)) := by
      intro t₁ ht₁ t₂ ht₂ heq
      have ha₁ : a ∉ t₁ := fun h => ha (Finset.mem_powerset.mp ht₁ h)
      have ha₂ : a ∉ t₂ := fun h => ha (Finset.mem_powerset.mp ht₂ h)
      have := congrArg (fun u => u.erase a) heq
      simpa [Finset.erase_insert ha₁, Finset.erase_insert ha₂] using this
    rw [Finset.prod_insert ha, ih, Finset.powerset_insert, Finset.sum_union hdisj,
      Finset.sum_image hinj]
    have hsum_ins :
        ∑ t ∈ s.powerset, ∏ x ∈ insert a t, g x =
          g a * ∑ t ∈ s.powerset, ∏ x ∈ t, g x := by
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun t ht => ?_
      have hat : a ∉ t := fun h => ha (Finset.mem_powerset.mp ht h)
      exact Finset.prod_insert hat
    rw [hsum_ins, add_mul, one_mul]

private lemma unitary_prod_eq_sum_add_self {n : ℕ} (hn : 0 < n) :
    ∏ p ∈ n.primeFactors, (1 + p ^ n.factorization p) =
      (∑ d ∈ Erdos1052.properUnitaryDivisors n, d) + n := by
  classical
  let U : Finset ℕ := n.divisors.filter (fun d => d.Coprime (n / d))
  have hU_eq : U = insert n (Erdos1052.properUnitaryDivisors n) := by
    ext d
    simp only [U, Erdos1052.properUnitaryDivisors, Finset.mem_filter, Nat.mem_divisors,
      Finset.mem_insert, Finset.mem_Ico]
    constructor
    · rintro ⟨⟨hd, _⟩, hcop⟩
      have hd1 : 1 ≤ d := Nat.pos_of_dvd_of_pos hd hn
      have hdn : d ≤ n := Nat.le_of_dvd hn hd
      rcases eq_or_lt_of_le hdn with rfl | hlt
      · left; rfl
      · right; exact ⟨⟨hd1, hlt⟩, hd, hcop⟩
    · rintro (rfl | ⟨_, hd, hcop⟩)
      · exact ⟨⟨dvd_rfl, hn.ne'⟩, by rw [Nat.div_self hn]; exact Nat.coprime_one_right _⟩
      · exact ⟨⟨hd, hn.ne'⟩, hcop⟩
  have hn_not_mem : n ∉ Erdos1052.properUnitaryDivisors n := by
    simp [Erdos1052.properUnitaryDivisors]
  have hU_sum : ∑ d ∈ U, d = (∑ d ∈ Erdos1052.properUnitaryDivisors n, d) + n := by
    rw [hU_eq, Finset.sum_insert hn_not_mem, add_comm]
  rw [prod_one_add_eq_sum_powerset, ← hU_sum]
  have hprod_n : ∏ p ∈ n.primeFactors, p ^ n.factorization p = n := by
    simpa [Finsupp.prod, Nat.support_factorization] using
      Nat.prod_factorization_pow_eq_self hn.ne'
  have sub_of_dvd : ∀ {u₁ u₂ : Finset ℕ},
      u₁ ⊆ n.primeFactors → u₂ ⊆ n.primeFactors →
      (∏ p ∈ u₁, p ^ n.factorization p) ∣ (∏ p ∈ u₂, p ^ n.factorization p) →
      u₁ ⊆ u₂ := by
    intro u₁ u₂ hu₁ hu₂ hdvd p hp
    have hp_mem := hu₁ hp
    have hp_pr : p.Prime := Nat.prime_of_mem_primeFactors hp_mem
    have hne : n.factorization p ≠ 0 :=
      Finsupp.mem_support_iff.mp (by rwa [Nat.support_factorization])
    have hd1 : p ∣ p ^ n.factorization p := dvd_pow_self p hne
    have hd2 : p ^ n.factorization p ∣ ∏ q ∈ u₁, q ^ n.factorization q :=
      Finset.dvd_prod_of_mem _ hp
    have hd3 : p ∣ ∏ q ∈ u₂, q ^ n.factorization q := hd1.trans (hd2.trans hdvd)
    rw [hp_pr.prime.dvd_finsetProd_iff] at hd3
    obtain ⟨q, hq, hpq⟩ := hd3
    have hq_pr : q.Prime := Nat.prime_of_mem_primeFactors (hu₂ hq)
    have hp_eq_q : p = q :=
      (Nat.prime_dvd_prime_iff_eq hp_pr hq_pr).mp (hp_pr.dvd_of_dvd_pow hpq)
    exact hp_eq_q ▸ hq
  refine Finset.sum_bij (fun t _ => ∏ p ∈ t, p ^ n.factorization p) ?_ ?_ ?_ (fun _ _ => rfl)
  · intro t ht
    rw [Finset.mem_powerset] at ht
    let a := ∏ p ∈ t, p ^ n.factorization p
    let b := ∏ p ∈ n.primeFactors \ t, p ^ n.factorization p
    have hab : a * b = n := by
      dsimp [a, b]
      rw [mul_comm, Finset.prod_sdiff ht, hprod_n]
    have ha_pos : 0 < a :=
      Finset.prod_pos fun p hp => pow_pos (Nat.prime_of_mem_primeFactors (ht hp)).pos _
    have hdvd : a ∣ n := ⟨b, hab.symm⟩
    have hdiv : n / a = b := by rw [← hab, Nat.mul_div_cancel_left b ha_pos]
    have hcop : a.Coprime b := by
      dsimp [a, b]
      rw [Nat.coprime_prod_left_iff]
      intro p hp
      rw [Nat.coprime_prod_right_iff]
      intro q hq
      obtain ⟨hq1, hq2⟩ := Finset.mem_sdiff.mp hq
      have hp_pr : p.Prime := Nat.prime_of_mem_primeFactors (ht hp)
      have hq_pr : q.Prime := Nat.prime_of_mem_primeFactors hq1
      have hpq : p ≠ q := fun h => hq2 (h ▸ hp)
      exact ((Nat.coprime_primes hp_pr hq_pr).mpr hpq).pow _ _
    simp only [U, Finset.mem_filter, Nat.mem_divisors]
    exact ⟨⟨hdvd, hn.ne'⟩, hdiv ▸ hcop⟩
  · intro t₁ ht₁ t₂ ht₂ heq
    rw [Finset.mem_powerset] at ht₁ ht₂
    exact Finset.Subset.antisymm
      (sub_of_dvd ht₁ ht₂ (heq ▸ dvd_rfl))
      (sub_of_dvd ht₂ ht₁ (heq.symm ▸ dvd_rfl))
  · intro d hd
    simp only [U, Finset.mem_filter, Nat.mem_divisors] at hd
    obtain ⟨⟨hd_dvd, _⟩, hcop⟩ := hd
    have hd_pos : 0 < d := Nat.pos_of_dvd_of_pos hd_dvd hn
    refine ⟨d.primeFactors, Finset.mem_powerset.mpr (Nat.primeFactors_mono hd_dvd hn.ne'), ?_⟩
    have hmul : d * (n / d) = n := Nat.mul_div_cancel' hd_dvd
    have hq_ne : n / d ≠ 0 := by
      intro h0; rw [h0, mul_zero] at hmul; omega
    have hcongr :
        ∏ p ∈ d.primeFactors, p ^ n.factorization p =
          ∏ p ∈ d.primeFactors, p ^ d.factorization p := by
      refine Finset.prod_congr rfl fun p hp => ?_
      have hp_pr : p.Prime := Nat.prime_of_mem_primeFactors hp
      have hp_dvd_d : p ∣ d := Nat.dvd_of_mem_primeFactors hp
      have hp_not_dvd_q : ¬ p ∣ n / d := fun h =>
        hp_pr.not_dvd_one (hcop.gcd_eq_one ▸ Nat.dvd_gcd hp_dvd_d h)
      have hfm := congrArg (fun f => f p) (Nat.factorization_mul hd_pos.ne' hq_ne)
      simp only [Finsupp.add_apply, hmul,
        Nat.factorization_eq_zero_of_not_dvd hp_not_dvd_q, add_zero] at hfm
      rw [← hfm]
    rw [hcongr]
    simpa [Finsupp.prod, Nat.support_factorization] using
      Nat.prod_factorization_pow_eq_self hd_pos.ne'

theorem OMA.solution : OMA.R_Erdos1052_erdos_1052_R1_H2_R2_H2_R1_H4_R1_H3_R1_H1_R1.H1 := by
  intro n
  rcases Nat.eq_zero_or_pos n with rfl | hn
  · simp [Erdos1052.IsUnitaryPerfect]
  · simp only [Erdos1052.IsUnitaryPerfect, hn, and_true, true_and,
      unitary_prod_eq_sum_add_self hn]
    omega
