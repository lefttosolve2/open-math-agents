import OMAReductions.R_Erdos1052_erdos_1052_R35
import Mathlib

-- READY step Erdos1052.erdos_1052.R35.H1 | PR 130159 | by LB3 (claude-code, claude-opus-5-5)


theorem LB3u2.all_unitary_iff (n : ℕ) (hn : 0 < n) :
    (∀ d ∈ n.divisors, Nat.Coprime d (n / d)) ↔ Squarefree n := by
  constructor
  · intro h
    rw [Nat.squarefree_iff_prime_squarefree]
    intro p hp hpp
    have hpn : p ∈ n.divisors := by
      rw [Nat.mem_divisors]
      exact ⟨dvd_trans (dvd_mul_right p p) hpp, hn.ne'⟩
    have hcop : Nat.Coprime p (n / p) := h p hpn
    have hdiv : p ∣ n / p := Nat.dvd_div_of_mul_dvd hpp
    exact hp.ne_one (Nat.Coprime.eq_one_of_dvd hcop hdiv)
  · intro hsq d hd
    have hdn : d ∣ n := Nat.dvd_of_mem_divisors hd
    apply Nat.coprime_of_dvd
    intro p hp hpd hpe
    have hpp : p * p ∣ n := by
      have h1 : p * p ∣ d * (n / d) := mul_dvd_mul hpd hpe
      rwa [Nat.mul_div_cancel' hdn] at h1
    exact hp.ne_one (Nat.isUnit_iff.mp (hsq p hpp))



theorem LB3s.sqfree_six (n : ℕ) (hn : 0 < n) (h2 : 1 ≤ n.factorization 2) (hsq : Squarefree n)
    (hprod : ∏ p ∈ n.primeFactors, (1 + p ^ n.factorization p) = 2 * n) : n = 6 := by
  have hn0 : n ≠ 0 := hn.ne'
  have hle := (Nat.squarefree_iff_factorization_le_one hn0).mp hsq
  have hfac : ∀ p ∈ n.primeFactors, n.factorization p = 1 := by
    intro p hp
    have h1 : p ∈ n.factorization.support := by
      rw [Nat.support_factorization]; exact hp
    have h3 : n.factorization p ≠ 0 := Finsupp.mem_support_iff.mp h1
    have h4 := hle p
    omega
  have hprod' : ∏ p ∈ n.primeFactors, (1 + p) = 2 * ∏ p ∈ n.primeFactors, p := by
    have e1 : ∏ p ∈ n.primeFactors, (1 + p ^ n.factorization p)
        = ∏ p ∈ n.primeFactors, (1 + p) :=
      Finset.prod_congr rfl (fun p hp => by rw [hfac p hp, pow_one])
    have e2 : ∏ p ∈ n.primeFactors, p = n := Nat.prod_primeFactors_of_squarefree hsq
    rw [e1] at hprod
    rw [e2]; exact hprod
  have e2 : ∏ p ∈ n.primeFactors, p = n := Nat.prod_primeFactors_of_squarefree hsq
  have h2P : 2 ∈ n.primeFactors := by
    have h1 : 2 ∈ n.factorization.support := by
      apply Finsupp.mem_support_iff.mpr
      omega
    rw [Nat.support_factorization] at h1; exact h1
  set P := n.primeFactors with hP
  have s1 := Finset.mul_prod_erase P (fun p => 1 + p) h2P
  have s2 := Finset.mul_prod_erase P (fun p => p) h2P
  set Q := P.erase 2 with hQ
  set X := ∏ p ∈ Q, (1 + p) with hX
  set Y := ∏ p ∈ Q, p with hY
  have hXY : 3 * X = 4 * Y := by
    rw [← s1, ← s2] at hprod'
    omega
  have h3d : 3 ∣ Y := by
    have : 3 ∣ 4 * Y := ⟨X, by omega⟩
    exact (Nat.Coprime.dvd_of_dvd_mul_left (by norm_num) this)
  have h3Q : 3 ∈ Q := by
    obtain ⟨a, haQ, ha⟩ := (Prime.dvd_finsetProd_iff Nat.prime_three.prime (fun p => p)).mp h3d
    have hap : a.Prime := by
      have := (Finset.mem_erase.mp haQ).2
      exact (Nat.mem_primeFactors.mp this).1
    have : 3 = a := (Nat.prime_dvd_prime_iff_eq Nat.prime_three hap).mp ha
    rw [this]; exact haQ
  have t1 := Finset.mul_prod_erase Q (fun p => 1 + p) h3Q
  have t2 := Finset.mul_prod_erase Q (fun p => p) h3Q
  set R := Q.erase 3 with hR
  set X' := ∏ p ∈ R, (1 + p) with hX'
  set Y' := ∏ p ∈ R, p with hY'
  have t1' : (1 + 3) * X' = X := t1
  have t2' : 3 * Y' = Y := t2
  have hXY' : X' = Y' := by omega
  have hR0 : R = ∅ := by
    by_contra hne
    have hne' : R.Nonempty := Finset.nonempty_iff_ne_empty.mpr hne
    have hlt : ∏ p ∈ R, p < ∏ p ∈ R, (1 + p) := by
      apply Finset.prod_lt_prod_of_nonempty
      · intro i hi
        have := (Nat.mem_primeFactors.mp (Finset.mem_erase.mp (Finset.mem_erase.mp hi).2).2).1
        exact this.pos
      · intro i _; omega
      · exact hne'
    omega
  have hY1 : Y' = 1 := by
    rw [hY', hR0]; simp
  have s2' : 2 * Y = n := by rw [s2, e2]
  omega


namespace LB3r35

theorem solH1 : ∀ n : ℕ, 0 < n → 1 ≤ n.factorization 2 → ∑ d ∈ Finset.filter (fun d => Nat.Coprime d (n / d)) n.divisors, d = 2 * n → ∏ p ∈ n.primeFactors, p ^ n.factorization p = n → ∏ p ∈ n.primeFactors, (1 + p ^ n.factorization p) = 2 * n → ∑ d ∈ n.divisors, d = 2 * n + ∑ d ∈ Finset.filter (fun d => ¬ Nat.Coprime d (n / d)) n.divisors, d ∧ (∑ d ∈ n.divisors, d = 2 * n ↔ Squarefree n) ∧ (Squarefree n ↔ n = 6) ∧ (n ≠ 6 → ¬ Squarefree n ∧ 2 * n + 2 ≤ ∑ d ∈ n.divisors, d) := by
  intro n hn h2 hU _ hprod
  have hsplit : ∑ d ∈ n.divisors, d = 2 * n + ∑ d ∈ Finset.filter (fun d => ¬ Nat.Coprime d (n / d)) n.divisors, d := by
    rw [← Finset.sum_filter_add_sum_filter_not n.divisors (fun d => Nat.Coprime d (n / d)), hU]
  have hN0 : (∑ d ∈ Finset.filter (fun d => ¬ Nat.Coprime d (n / d)) n.divisors, d) = 0 ↔ Squarefree n := by
    rw [Finset.sum_eq_zero_iff, ← LB3u2.all_unitary_iff n hn]
    constructor
    · intro h d hd
      by_contra hc
      have := h d (Finset.mem_filter.mpr ⟨hd, hc⟩)
      subst this
      simp at hd
    · intro h d hd
      rw [Finset.mem_filter] at hd
      exact absurd (h d hd.1) hd.2
  have hsq6 : Squarefree n ↔ n = 6 := by
    constructor
    · intro hs; exact LB3s.sqfree_six n hn h2 hs hprod
    · rintro rfl
      rw [show (6:ℕ) = 2 * 3 from rfl, Nat.squarefree_mul_iff]
      exact ⟨by norm_num, Nat.prime_two.squarefree, Nat.prime_three.squarefree⟩
  have hii : ∑ d ∈ n.divisors, d = 2 * n ↔ Squarefree n := by
    rw [hsplit, ← hN0]; omega
  refine ⟨hsplit, hii, hsq6, fun h6 => ⟨fun hs => h6 (hsq6.mp hs), ?_⟩⟩
  have hns : ¬ Squarefree n := fun hs => h6 (hsq6.mp hs)
  rw [← hN0] at hns
  obtain ⟨d, hdm, hd0⟩ := Finset.exists_ne_zero_of_sum_ne_zero hns
  have hd := Finset.mem_filter.mp hdm
  have hd2 : 2 ≤ d := by
    rcases Nat.lt_or_ge d 2 with h | h
    · interval_cases d
      · exact absurd rfl hd0
      · exact absurd (Nat.coprime_one_left _) hd.2
    · exact h
  have := Finset.single_le_sum (f := fun d => d) (fun i _ => Nat.zero_le i) hdm
  omega

end LB3r35

theorem OMA.solution : OMA.R_Erdos1052_erdos_1052_R35.H1 := LB3r35.solH1
