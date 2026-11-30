import OMAReductions.R_Erdos1052_erdos_1052_R23

namespace A7E1052R23

lemma pow_mod8 (p e : ℕ) (hp : p % 2 = 1) : p ^ e % 8 = if e % 2 = 0 then 1 else p % 8 := by
  induction e with
  | zero => simp
  | succ e ih =>
    rw [pow_succ, Nat.mul_mod, ih]
    have h8 : p % 8 = 1 ∨ p % 8 = 3 ∨ p % 8 = 5 ∨ p % 8 = 7 := by omega
    by_cases he : e % 2 = 0
    · have : ¬ (e + 1) % 2 = 0 := by omega
      simp only [he, this, if_true, if_false]
      rcases h8 with h | h | h | h <;> simp [h]
    · have : (e + 1) % 2 = 0 := by omega
      simp only [he, this, if_true, if_false]
      rcases h8 with h | h | h | h <;> simp [h]

lemma v2_eq (x k y : ℕ) (hx : x = 2 ^ k * y) (hy : y % 2 = 1) : x.factorization 2 = k := by
  subst hx
  have hy0 : y ≠ 0 := by omega
  rw [Nat.factorization_mul (pow_ne_zero _ two_ne_zero) hy0, Finsupp.add_apply,
    Nat.prime_two.factorization_pow, Finsupp.single_eq_same,
    Nat.factorization_eq_zero_of_not_dvd (by omega : ¬ 2 ∣ y), add_zero]

lemma v2_even (p e : ℕ) (hp : p % 2 = 1) (he : e % 2 = 0) :
    (1 + p ^ e).factorization 2 = 1 := by
  have hm := pow_mod8 p e hp
  rw [if_pos he] at hm
  apply v2_eq (1 + p ^ e) 1 ((1 + p ^ e) / 2) (by omega) (by omega)

lemma odd_case (p e : ℕ) (hp : p % 2 = 1) (he : Odd e) :
    1 + p ∣ 1 + p ^ e ∧ (1 + p ^ e).factorization 2 = (1 + p).factorization 2 := by
  have hd : 1 + p ∣ 1 + p ^ e := by
    have := Odd.nat_add_dvd_pow_add_pow 1 p he
    simpa using this
  refine ⟨hd, ?_⟩
  obtain ⟨k, rfl⟩ := he
  obtain ⟨q, hq⟩ := hd
  obtain ⟨t, ht⟩ : ∃ t, p = 2 * t + 1 := ⟨p / 2, by omega⟩
  have hqodd : q % 2 = 1 := by
    by_contra hq2
    have hq2' : q % 2 = 0 := by omega
    set M : ℕ := 2 * (1 + p) with hM
    have hMpos : 0 < M := by omega
    have hMdvd : M ∣ 1 + p ^ (2 * k + 1) := by
      rw [hq]
      obtain ⟨r, hr⟩ : ∃ r, q = 2 * r := ⟨q / 2, by omega⟩
      exact ⟨r, by rw [hr, hM]; ring⟩
    have hp2 : p ^ 2 % M = 1 := by
      have : p ^ 2 = M * t + 1 := by rw [hM, ht]; ring
      rw [this, Nat.mul_add_mod]
      exact Nat.mod_eq_of_lt (by omega)
    have hpe : p ^ (2 * k + 1) % M = p := by
      rw [pow_succ, pow_mul, Nat.mul_mod, Nat.pow_mod, hp2, one_pow,
        Nat.mod_eq_of_lt (show 1 < M by omega), one_mul, Nat.mod_mod,
        Nat.mod_eq_of_lt (show p < M by omega)]
    have h1 : (1 + p ^ (2 * k + 1)) % M = 1 + p := by
      rw [Nat.add_mod, hpe, Nat.mod_eq_of_lt (show 1 < M by omega)]
      exact Nat.mod_eq_of_lt (by omega)
    have h0 : (1 + p ^ (2 * k + 1)) % M = 0 := Nat.mod_eq_zero_of_dvd hMdvd
    omega
  rw [hq, Nat.factorization_mul (by omega) (by omega), Finsupp.add_apply,
    Nat.factorization_eq_zero_of_not_dvd (by omega : ¬ 2 ∣ q), add_zero]

end A7E1052R23

open A7E1052R23 in
theorem OMA.solution : OMA.R_Erdos1052_erdos_1052_R23.H1 := by
  refine ⟨fun p e hp hp2 _ => ⟨fun ho => ?_, fun hev => ?_⟩, ?_⟩
  · exact odd_case p e (Nat.odd_iff.1 (hp.odd_of_ne_two hp2)) ho
  · exact v2_even p e (Nat.odd_iff.1 (hp.odd_of_ne_two hp2)) (Nat.even_iff.1 hev)
  · intro n hn hprod hbal S_odd S_even S_oddExp
    have hO : ∀ p ∈ S_odd, p % 2 = 1 := by
      intro p hp
      have hp' := Finset.mem_erase.1 hp
      have hpr := Nat.prime_of_mem_primeFactors hp'.2
      exact Nat.odd_iff.1 (hpr.odd_of_ne_two hp'.1)
    have hsplit : S_oddExp = S_odd.filter (fun p => ¬ Even (n.factorization p)) := by
      apply Finset.filter_congr
      intro p _
      rw [Nat.not_even_iff_odd]
    refine ⟨?_, ?_⟩
    · rw [hbal, ← Finset.sum_filter_add_sum_filter_not S_odd (fun p => Even (n.factorization p)),
        ← hsplit]
      have he1 : ∑ p ∈ S_even, (1 + p ^ n.factorization p).factorization 2 = S_even.card := by
        rw [Finset.card_eq_sum_ones]
        apply Finset.sum_congr rfl
        intro p hp
        have hp' := Finset.mem_filter.1 hp
        exact v2_even p _ (hO p hp'.1) (Nat.even_iff.1 hp'.2)
      have he2 : ∑ p ∈ S_oddExp, (1 + p ^ n.factorization p).factorization 2 =
          ∑ p ∈ S_oddExp, (1 + p).factorization 2 := by
        apply Finset.sum_congr rfl
        intro p hp
        have hp' := Finset.mem_filter.1 hp
        exact (odd_case p _ (hO p hp'.1) hp'.2).2
      rw [he1, he2]
    · intro p hp
      have hp' := Finset.mem_filter.1 hp
      have hpf : p ∈ n.primeFactors := (Finset.mem_erase.1 hp'.1).2
      rw [← hprod]
      exact dvd_trans (odd_case p _ (hO p hp'.1) hp'.2).1
        (Finset.dvd_prod_of_mem (fun q => 1 + q ^ n.factorization q) hpf)
