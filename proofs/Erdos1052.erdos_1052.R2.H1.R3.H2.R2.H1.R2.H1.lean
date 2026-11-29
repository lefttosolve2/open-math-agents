import OMAReductions.R_Erdos1052_erdos_1052_R2_H1_R3_H2_R2_H1_R2
import Mathlib

/-!
A simple odd prime factor r of a unitary perfect number cannot divide q + 1 and s + 1
for two distinct simple odd prime factors q and s, because r ^ 2 would divide 2 * n
and hence n, contradicting factorization r = 1.
-/

private def unitaryDivisors (n : ℕ) : Finset ℕ :=
  (Finset.Icc 1 n).filter (fun d => d ∣ n ∧ d.Coprime (n / d))

private lemma sum_unitaryDivisors_eq_two_mul {n : ℕ} (hn : Erdos1052.IsUnitaryPerfect n) :
    ∑ d ∈ unitaryDivisors n, d = 2 * n := by
  rcases hn with ⟨hsum, hpos⟩
  have hnotmem_n : n ∉ Erdos1052.properUnitaryDivisors n := by
    simp [Erdos1052.properUnitaryDivisors]
  have heq : unitaryDivisors n = insert n (Erdos1052.properUnitaryDivisors n) := by
    ext d
    simp only [unitaryDivisors, Erdos1052.properUnitaryDivisors, Finset.mem_insert,
      Finset.mem_filter, Finset.mem_Icc, Finset.mem_Ico]
    constructor
    · rintro ⟨⟨h1, hle⟩, hdvd, hcop⟩
      rcases lt_or_eq_of_le hle with hlt | rfl
      · right; exact ⟨⟨h1, hlt⟩, hdvd, hcop⟩
      · left; rfl
    · rintro (rfl | ⟨⟨h1, hlt⟩, hdvd, hcop⟩)
      · exact ⟨⟨hpos, le_rfl⟩, dvd_rfl, by simp [Nat.div_self hpos]⟩
      · exact ⟨⟨h1, le_of_lt hlt⟩, hdvd, hcop⟩
  rw [heq, Finset.sum_insert hnotmem_n, hsum]
  ring

private lemma prod_one_add_primeFactors_eq_two_mul {n : ℕ} (hn : Erdos1052.IsUnitaryPerfect n) :
    ∏ p ∈ n.primeFactors, (1 + p ^ n.factorization p) = 2 * n := by
  have hpos : 0 < n := hn.2
  have hn0 : n ≠ 0 := hpos.ne'
  rw [← sum_unitaryDivisors_eq_two_mul hn, Finset.prod_one_add]
  refine Finset.sum_bij (fun s _ => ∏ p ∈ s, p ^ n.factorization p) ?hi ?hinj ?hsurj (fun _ _ => rfl)
  · intro s hs
    have hs_sub : s ⊆ n.primeFactors := Finset.mem_powerset.mp hs
    set d := ∏ p ∈ s, p ^ n.factorization p
    set e := ∏ p ∈ n.primeFactors \ s, p ^ n.factorization p
    have hmul : d * e = n := by
      rw [mul_comm, Finset.prod_sdiff hs_sub]
      exact Nat.prod_factorization_pow_eq_self hn0
    have hd_pos : 0 < d := by
      by_contra h
      have hd0 : d = 0 := by omega
      rw [hd0, zero_mul] at hmul
      exact hn0 hmul.symm
    have hd_le : d ≤ n := by
      have he_pos : 0 < e := by
        by_contra h
        have he0 : e = 0 := by omega
        rw [he0, mul_zero] at hmul
        exact hn0 hmul.symm
      calc d = d * 1 := (mul_one d).symm
        _ ≤ d * e := Nat.mul_le_mul_left d he_pos
        _ = n := hmul
    have hdiv : n / d = e := by
      rw [← hmul, Nat.mul_div_cancel_left e hd_pos]
    have hcop : d.Coprime e := by
      rw [Nat.coprime_prod_left_iff]
      intro p hp
      rw [Nat.coprime_prod_right_iff]
      intro q hq
      have hp_prime : p.Prime := Nat.prime_of_mem_primeFactors (hs_sub hp)
      have hq_mem : q ∈ n.primeFactors ∧ q ∉ s := Finset.mem_sdiff.mp hq
      have hq_prime : q.Prime := Nat.prime_of_mem_primeFactors hq_mem.1
      have hpq : p ≠ q := fun h => hq_mem.2 (h ▸ hp)
      exact ((hp_prime.coprime_iff_not_dvd.mpr fun h => hpq ((hq_prime.dvd_iff_eq hp_prime.ne_one).mp h).symm).pow_left _).pow_right _
    simp only [unitaryDivisors, Finset.mem_filter, Finset.mem_Icc]
    exact ⟨⟨hd_pos, hd_le⟩, ⟨e, hmul.symm⟩, hdiv ▸ hcop⟩
  · intro s₁ hs₁ s₂ hs₂ hEq
    have hs₁_sub : s₁ ⊆ n.primeFactors := Finset.mem_powerset.mp hs₁
    have hs₂_sub : s₂ ⊆ n.primeFactors := Finset.mem_powerset.mp hs₂
    have hsub : ∀ a b : Finset ℕ, a ⊆ n.primeFactors → b ⊆ n.primeFactors →
        (∏ p ∈ a, p ^ n.factorization p) = (∏ p ∈ b, p ^ n.factorization p) → a ⊆ b := by
      intro a b ha hb heq p hp
      have hp_mem : p ∈ n.primeFactors := ha hp
      have hp_prime : p.Prime := Nat.prime_of_mem_primeFactors hp_mem
      have hexp : 1 ≤ n.factorization p := by
        have hpos_f : 0 < n.factorization p := Nat.Prime.factorization_pos_of_dvd hp_prime hn0 (Nat.dvd_of_mem_primeFactors hp_mem)
        omega
      have hdvd_a : p ∣ ∏ q ∈ a, q ^ n.factorization q :=
        dvd_trans (dvd_pow_self p (by omega)) (Finset.dvd_prod_of_mem _ hp)
      rw [heq] at hdvd_a
      obtain ⟨q, hq, hdvd_q⟩ := (hp_prime.prime.dvd_finsetProd_iff _).mp hdvd_a
      have hq_prime : q.Prime := Nat.prime_of_mem_primeFactors (hb hq)
      have hpq : p ∣ q := hp_prime.dvd_of_dvd_pow hdvd_q
      have heq_pq : p = q := ((hq_prime.dvd_iff_eq hp_prime.ne_one).mp hpq).symm
      exact heq_pq ▸ hq
    exact Finset.Subset.antisymm (hsub s₁ s₂ hs₁_sub hs₂_sub hEq) (hsub s₂ s₁ hs₂_sub hs₁_sub hEq.symm)
  · intro d hd
    simp only [unitaryDivisors, Finset.mem_filter, Finset.mem_Icc] at hd
    rcases hd with ⟨⟨hd_pos, _⟩, hdvd, hcop⟩
    have hd0 : d ≠ 0 := by omega
    have hmul : d * (n / d) = n := Nat.mul_div_cancel' hdvd
    have hq0 : n / d ≠ 0 := by
      intro h
      rw [h, mul_zero] at hmul
      exact hn0 hmul.symm
    refine ⟨d.primeFactors, Finset.mem_powerset.mpr (Nat.primeFactors_mono hdvd hn0), ?_⟩
    have hfac : ∀ p ∈ d.primeFactors, n.factorization p = d.factorization p := by
      intro p hp
      have hp_prime : p.Prime := Nat.prime_of_mem_primeFactors hp
      have hp_dvd_d : p ∣ d := Nat.dvd_of_mem_primeFactors hp
      have hp_not_dvd_q : ¬ (p ∣ n / d) := by
        intro hq
        have hdvd_gcd : p ∣ Nat.gcd d (n / d) := Nat.dvd_gcd hp_dvd_d hq
        rw [hcop.gcd_eq_one] at hdvd_gcd
        exact hp_prime.not_dvd_one hdvd_gcd
      have hfq : (n / d).factorization p = 0 := Nat.factorization_eq_zero_of_not_dvd hp_not_dvd_q
      rw [← hmul, Nat.factorization_mul hd0 hq0, Finsupp.add_apply, hfq, add_zero]
    rw [Finset.prod_congr rfl (fun p hp => by rw [hfac p hp])]
    exact Nat.prod_factorization_pow_eq_self hd0

theorem OMA.solution : OMA.R_Erdos1052_erdos_1052_R2_H1_R3_H2_R2_H1_R2.H1 := by
  intro n hn P q hq s hs r hr hrq hrs
  by_contra hqs
  simp only [P, Finset.mem_filter] at hq hs hr
  rcases hq with ⟨hq_pf, _, hq1⟩
  rcases hs with ⟨hs_pf, _, hs1⟩
  rcases hr with ⟨hr_pf, hr_ne2, hr1⟩
  have hn0 : n ≠ 0 := hn.2.ne'
  have hr_prime : r.Prime := Nat.prime_of_mem_primeFactors hr_pf
  have hsub : ({q, s} : Finset ℕ) ⊆ n.primeFactors := by
    intro x hx
    simp only [Finset.mem_insert, Finset.mem_singleton] at hx
    rcases hx with rfl | rfl
    · exact hq_pf
    · exact hs_pf
  have hprod_dvd : (∏ p ∈ ({q, s} : Finset ℕ), (1 + p ^ n.factorization p)) ∣
      ∏ p ∈ n.primeFactors, (1 + p ^ n.factorization p) :=
    Finset.prod_dvd_prod_of_subset _ _ _ hsub
  rw [Finset.prod_pair hqs, hq1, hs1, pow_one, pow_one, prod_one_add_primeFactors_eq_two_mul hn] at hprod_dvd
  have hmul_dvd : r ^ 2 ∣ (1 + q) * (1 + s) := by
    rw [sq, add_comm 1 q, add_comm 1 s]
    exact mul_dvd_mul hrq hrs
  have hr2_dvd_2n : r ^ 2 ∣ 2 * n := dvd_trans hmul_dvd hprod_dvd
  have hcop2 : (r ^ 2).Coprime 2 := by
    have hcopr2 : r.Coprime 2 :=
      (Nat.prime_two.coprime_iff_not_dvd.mpr fun h =>
        hr_ne2 ((hr_prime.dvd_iff_eq Nat.prime_two.ne_one).mp h)).symm
    exact hcopr2.pow_left 2
  have hr2_dvd_n : r ^ 2 ∣ n := hcop2.dvd_of_dvd_mul_left hr2_dvd_2n
  have hle2 : 2 ≤ n.factorization r := (hr_prime.pow_dvd_iff_le_factorization hn0).mp hr2_dvd_n
  omega
