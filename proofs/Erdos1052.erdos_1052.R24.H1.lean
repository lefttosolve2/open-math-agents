import OMAReductions.R_Erdos1052_erdos_1052_R24

namespace A8Erdos1052R24

lemma two_pow_mod_three (e : ℕ) : 2 ^ e % 3 = if Even e then 1 else 2 := by
  induction e with
  | zero => simp
  | succ e ih =>
    rw [pow_succ, Nat.mul_mod, ih]
    by_cases he : Even e
    · have : ¬ Even (e + 1) := by rw [Nat.even_add_one]; exact not_not.2 he
      simp [he, this]
    · have : Even (e + 1) := by rw [Nat.even_add_one]; exact he
      simp [he, this]

lemma mod_three (q e : ℕ) (hq : q.Prime) (he : 1 ≤ e) :
    ((q % 3 = 2 ∧ Odd e) → 3 ∣ 1 + q ^ e) ∧ (¬ (q % 3 = 2 ∧ Odd e) → ¬ 3 ∣ 1 + q ^ e) := by
  have hpm : (1 + q ^ e) % 3 = (1 + (q % 3) ^ e % 3) % 3 := by
    rw [Nat.add_mod, Nat.pow_mod]
  constructor
  · rintro ⟨h2, ho⟩
    apply Nat.dvd_of_mod_eq_zero
    rw [hpm, h2, two_pow_mod_three]
    simp [Nat.not_even_iff_odd.2 ho]
  · intro hn hd
    have h0 := Nat.mod_eq_zero_of_dvd hd
    rw [hpm] at h0
    have hlt : q % 3 < 3 := Nat.mod_lt _ (by norm_num)
    interval_cases hr : q % 3
    · have h3 : 3 ∣ q := Nat.dvd_of_mod_eq_zero hr
      have hq3 : q = 3 := ((Nat.prime_dvd_prime_iff_eq Nat.prime_three hq).1 h3).symm
      subst hq3
      rw [zero_pow (by omega)] at h0
      simp at h0
    · simp at h0
    · have he' : Even e := by
        by_contra hne
        exact hn ⟨rfl, Nat.not_even_iff_odd.1 hne⟩
      rw [two_pow_mod_three] at h0
      simp [he'] at h0

lemma fac3 (q e : ℕ) (hq : q.Prime) (he : 1 ≤ e) :
    ((q % 3 = 2 ∧ Odd e) → 1 ≤ (1 + q ^ e).factorization 3) ∧
    (¬ (q % 3 = 2 ∧ Odd e) → (1 + q ^ e).factorization 3 = 0) := by
  obtain ⟨h1, h2⟩ := mod_three q e hq he
  constructor
  · intro h
    exact (Nat.prime_three.dvd_iff_one_le_factorization (by positivity)).1 (h1 h)
  · intro h
    exact Nat.factorization_eq_zero_of_not_dvd (h2 h)

end A8Erdos1052R24

theorem OMA.solution : OMA.R_Erdos1052_erdos_1052_R24.H1 := by
  refine ⟨A8Erdos1052R24.fac3, ?_⟩
  intro n hn hprod D₃
  have hpos : ∀ q ∈ n.primeFactors, 1 ≤ n.factorization q := by
    intro q hq
    have := (Nat.mem_primeFactors.1 hq)
    exact (this.1.dvd_iff_one_le_factorization hn.ne').1 this.2.1
  have hsum : n.factorization 3 = ∑ q ∈ D₃, (1 + q ^ n.factorization q).factorization 3 := by
    have h2n : (2 * n).factorization 3 = n.factorization 3 := by
      rw [Nat.factorization_mul (by norm_num) hn.ne', Finsupp.add_apply,
        Nat.factorization_eq_zero_of_not_dvd (by norm_num : ¬ 3 ∣ 2), zero_add]
    rw [← h2n, ← hprod, Nat.factorization_prod (fun q _ => by positivity),
      Finsupp.finsetSum_apply]
    simp only [D₃]
    rw [Finset.sum_filter]
    refine Finset.sum_congr rfl (fun q hq => ?_)
    split_ifs with hP
    · rfl
    · exact (A8Erdos1052R24.fac3 q _ (Nat.prime_of_mem_primeFactors hq) (hpos q hq)).2 hP
  have hcard : D₃.card ≤ n.factorization 3 := by
    rw [hsum, Finset.card_eq_sum_ones]
    refine Finset.sum_le_sum (fun q hq => ?_)
    have hq' := Finset.mem_filter.1 hq
    exact (A8Erdos1052R24.fac3 q _ (Nat.prime_of_mem_primeFactors hq'.1) (hpos q hq'.1)).1 hq'.2
  refine ⟨hsum, hcard, ?_⟩
  have hiff : ¬ 3 ∣ n ↔ n.factorization 3 = 0 := by
    constructor
    · exact Nat.factorization_eq_zero_of_not_dvd
    · intro h hd
      have := (Nat.prime_three.dvd_iff_one_le_factorization hn.ne').1 hd
      omega
  rw [hiff]
  constructor
  · intro h0
    rw [h0] at hcard
    exact Finset.card_eq_zero.1 (Nat.le_zero.1 hcard)
  · intro hD
    rw [hsum, hD, Finset.sum_empty]
