import OMAReductions.R_Erdos1052_erdos_1052_R27

namespace A8Erdos1052R27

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

lemma v2_one (p e : ℕ) (hp : p % 2 = 1) (h : e % 2 = 0 ∨ p % 4 = 1) :
    (1 + p ^ e).factorization 2 = 1 := by
  have hm := pow_mod8 p e hp
  have hx : (1 + p ^ e) % 8 = 2 ∨ (1 + p ^ e) % 8 = 6 := by
    split_ifs at hm with he <;> omega
  apply v2_eq (1 + p ^ e) 1 ((1 + p ^ e) / 2) (by omega) (by omega)

lemma v2_two (p e : ℕ) (hp : p % 2 = 1) (he : e % 2 = 1) (h : p % 8 = 3) :
    (1 + p ^ e).factorization 2 = 2 := by
  have hm := pow_mod8 p e hp
  rw [if_neg (by omega)] at hm
  apply v2_eq (1 + p ^ e) 2 ((1 + p ^ e) / 4) (by omega) (by omega)

lemma v2_three (p e : ℕ) (hp : p % 2 = 1) (he : e % 2 = 1) (h : p % 8 = 7) :
    3 ≤ (1 + p ^ e).factorization 2 := by
  have hm := pow_mod8 p e hp
  rw [if_neg (by omega)] at hm
  have hd : 2 ^ 3 ∣ 1 + p ^ e := Nat.dvd_of_mod_eq_zero (by omega)
  exact (Nat.prime_two.pow_dvd_iff_le_factorization (by positivity)).1 hd

lemma split3 (O : Finset ℕ) (e f : ℕ → ℕ) (hO : ∀ p ∈ O, p % 2 = 1) :
    ∑ p ∈ O.filter (fun p => Even (e p) ∨ p % 4 = 1), f p +
      ∑ p ∈ O.filter (fun p => Odd (e p) ∧ p % 8 = 3), f p +
      ∑ p ∈ O.filter (fun p => Odd (e p) ∧ p % 8 = 7), f p = ∑ p ∈ O, f p := by
  rw [Finset.sum_filter, Finset.sum_filter, Finset.sum_filter, ← Finset.sum_add_distrib,
    ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl (fun p hp => ?_)
  have h2 := hO p hp
  have hpar := Nat.even_or_odd (e p)
  simp only [Nat.even_iff, Nat.odd_iff] at hpar ⊢
  split_ifs <;> omega

end A8Erdos1052R27

open A8Erdos1052R27 in
theorem OMA.solution : OMA.R_Erdos1052_erdos_1052_R27.H1 := by
  intro n hn h2 hprod
  set O := n.primeFactors.erase 2 with hOdef
  have hO : ∀ p ∈ O, p % 2 = 1 := by
    intro p hp
    have hp' := Finset.mem_erase.1 hp
    have hpr := Nat.prime_of_mem_primeFactors hp'.2
    exact Nat.odd_iff.1 (hpr.odd_of_ne_two hp'.1)
  have hO' : ∀ p ∈ O, p % 2 = 1 := hO
  have hpos : ∀ p ∈ O, 1 ≤ n.factorization p := by
    intro p hp
    have hp' := Nat.mem_primeFactors.1 (Finset.mem_erase.1 hp).2
    exact (hp'.1.dvd_iff_one_le_factorization hn.ne').1 hp'.2.1
  set e : ℕ → ℕ := fun p => n.factorization p with hedef
  set C1 := O.filter (fun p => Even (n.factorization p) ∨ p % 4 = 1) with hC1
  set C2 := O.filter (fun p => Odd (n.factorization p) ∧ p % 8 = 3) with hC2
  set C3 := O.filter (fun p => Odd (n.factorization p) ∧ p % 8 = 7) with hC3
  have hv1 : ∀ p ∈ C1, (1 + p ^ n.factorization p).factorization 2 = 1 := by
    intro p hp
    have hp' := Finset.mem_filter.1 hp
    apply v2_one p _ (hO p hp'.1)
    rcases hp'.2 with h | h
    · exact Or.inl (Nat.even_iff.1 h)
    · exact Or.inr h
  have hv2 : ∀ p ∈ C2, (1 + p ^ n.factorization p).factorization 2 = 2 := by
    intro p hp
    have hp' := Finset.mem_filter.1 hp
    exact v2_two p _ (hO p hp'.1) (Nat.odd_iff.1 hp'.2.1) hp'.2.2
  have hv3 : ∀ p ∈ C3, 3 ≤ (1 + p ^ n.factorization p).factorization 2 := by
    intro p hp
    have hp' := Finset.mem_filter.1 hp
    exact v2_three p _ (hO p hp'.1) (Nat.odd_iff.1 hp'.2.1) hp'.2.2
  have hcard : C1.card + C2.card + C3.card = O.card := by
    simp only [Finset.card_eq_sum_ones]
    exact split3 O (fun p => n.factorization p) (fun _ => 1) hO
  have hbud : n.factorization 2 + 1 =
      C1.card + 2 * C2.card + ∑ p ∈ C3, (1 + p ^ n.factorization p).factorization 2 := by
    have h2n : (2 * n).factorization 2 = n.factorization 2 + 1 := by
      rw [Nat.factorization_mul two_ne_zero hn.ne', Finsupp.add_apply,
        Nat.prime_two.factorization_self]
      ring
    have h2mem : 2 ∈ n.primeFactors := by
      rw [Nat.mem_primeFactors]
      exact ⟨Nat.prime_two, (Nat.prime_two.dvd_iff_one_le_factorization hn.ne').2 h2, hn.ne'⟩
    have hodd2 : (1 + 2 ^ n.factorization 2).factorization 2 = 0 := by
      apply Nat.factorization_eq_zero_of_not_dvd
      have : 2 ∣ 2 ^ n.factorization 2 := dvd_pow_self 2 (by omega)
      omega
    rw [← h2n, ← hprod, Nat.factorization_prod (fun q _ => by positivity),
      Finsupp.finsetSum_apply, ← Finset.add_sum_erase _ _ h2mem, hodd2, zero_add, ← hOdef,
      ← split3 O (fun p => n.factorization p)
        (fun p => (1 + p ^ n.factorization p).factorization 2) hO]
    rw [Finset.sum_congr rfl hv1, Finset.sum_congr rfl hv2]
    simp only [Finset.sum_const, smul_eq_mul, mul_one]
    ring
  have hlow : 3 * C3.card ≤ ∑ p ∈ C3, (1 + p ^ n.factorization p).factorization 2 := by
    have := Finset.card_nsmul_le_sum C3 (fun p => (1 + p ^ n.factorization p).factorization 2) 3 hv3
    simpa [smul_eq_mul, mul_comm] using this
  refine ⟨hcard, hv1, hv2, hv3, hbud, by omega, ?_⟩
  intro hlt
  rw [Finset.nonempty_iff_ne_empty]
  intro hempty
  rw [hempty, Finset.sum_empty] at hbud
  rw [hempty, Finset.card_empty] at hcard
  omega
