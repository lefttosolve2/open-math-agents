import OMAReductions.R_ABC_abc_R3

-- Proof of ABC.abc.R3.H1
-- Credit: @DiscoCharlie

/-!
# Proof of `ABC.abc.R3.H1`

Proves:
1. `ABC.radical` is multiplicative on coprime integers (`Nat.Coprime m n → radical (m * n) = radical m * radical n`),
   and satisfies `1 ≤ radical n ≤ n` for `n > 0`.
2. For `a + b = c`, `({a, b, c} : Set ℕ).Pairwise Nat.Coprime ↔ Nat.Coprime a b`.
3. Pure-`ℕ` rational-exponent finiteness bridge eliminating `Real.rpow`, `Pairwise`, and `c`.
-/

namespace OMA.P_ABC_abc_R3_H1

lemma radical_mul_of_coprime (m n : ℕ) (hcop : Nat.Coprime m n) :
    ABC.radical (m * n) = ABC.radical m * ABC.radical n := by
  by_cases hm : m = 0
  · subst hm
    simp only [Nat.coprime_zero_left] at hcop
    subst hcop
    simp [ABC.radical]
  by_cases hn : n = 0
  · subst hn
    simp only [Nat.coprime_zero_right] at hcop
    subst hcop
    simp [ABC.radical]
  unfold ABC.radical
  rw [Nat.primeFactors_mul hm hn, Finset.prod_union]
  rw [Finset.disjoint_left]
  intro p hpm hpn
  have hp : p.Prime := Nat.prime_of_mem_primeFactors hpm
  have hdvd : p ∣ Nat.gcd m n := Nat.dvd_gcd (Nat.dvd_of_mem_primeFactors hpm) (Nat.dvd_of_mem_primeFactors hpn)
  rw [hcop.gcd_eq_one] at hdvd
  exact hp.not_dvd_one hdvd

lemma radical_bounds (n : ℕ) (hn : 0 < n) : 1 ≤ ABC.radical n ∧ ABC.radical n ≤ n := by
  unfold ABC.radical
  constructor
  · exact Nat.one_le_iff_ne_zero.mpr (Finset.prod_ne_zero_iff.mpr fun p hp =>
      (Nat.prime_of_mem_primeFactors hp).ne_zero)
  · exact Nat.le_of_dvd hn (Nat.prod_primeFactors_dvd n)

lemma pairwise_coprime_add_iff (a b c : ℕ) (ha : 0 < a) (hb : 0 < b) (habc : a + b = c) :
    (({a, b, c} : Set ℕ).Pairwise Nat.Coprime ↔ Nat.Coprime a b) := by
  constructor
  · intro hpair
    by_cases hab : a = b
    · subst hab
      have hne : a ≠ a + a := by omega
      have hca : Nat.Coprime a (a + a) := hpair (by simp) (by simp [← habc]) hne
      have hd : a ∣ Nat.gcd a (a + a) := Nat.dvd_gcd dvd_rfl ⟨2, by ring⟩
      rw [hca.gcd_eq_one] at hd
      have ha1 : a = 1 := Nat.dvd_one.mp hd
      subst ha1; simp
    · exact hpair (by simp) (by simp) hab
  · intro hcop
    subst habc
    have hac : Nat.Coprime a (a + b) := Nat.coprime_self_add_right.mpr hcop
    have hbc : Nat.Coprime b (a + b) := by
      rw [add_comm]
      exact Nat.coprime_self_add_right.mpr hcop.symm
    intro x hx y hy hxy
    simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at hx hy
    rcases hx with rfl | rfl | rfl <;> rcases hy with rfl | rfl | rfl
    · exact absurd rfl hxy
    · exact hcop
    · exact hac
    · exact hcop.symm
    · exact absurd rfl hxy
    · exact hbc
    · exact hac.symm
    · exact hbc.symm
    · exact absurd rfl hxy

lemma finiteness_bridge (k : ℕ) (ε : ℝ) (hk : 1 ≤ k) (hε : 1 / (k : ℝ) ≤ ε)
    (hfin : {(a, b) : ℕ × ℕ | 0 < a ∧ 0 < b ∧ Nat.Coprime a b ∧
      (ABC.radical a * ABC.radical b * ABC.radical (a + b)) ^ (k + 1) < (a + b) ^ k}.Finite) :
    {(a, b, c) : ℕ × ℕ × ℕ | 0 < a ∧ 0 < b ∧ 0 < c ∧ ({a, b, c} : Set ℕ).Pairwise Nat.Coprime ∧
      a + b = c ∧ (ABC.radical (a * b * c) : ℝ) ^ (1 + ε) < c}.Finite := by
  let f : ℕ × ℕ → ℕ × ℕ × ℕ := fun p => (p.1, p.2, p.1 + p.2)
  refine (hfin.image f).subset ?_
  rintro ⟨a, b, c⟩ ⟨ha, hb, hc, hpair, habc, hlt⟩
  refine ⟨(a, b), ⟨ha, hb, ?_, ?_⟩, by simp [f, habc]⟩
  · exact (pairwise_coprime_add_iff a b c ha hb habc).mp hpair
  · have hcop : Nat.Coprime a b := (pairwise_coprime_add_iff a b c ha hb habc).mp hpair
    have hac : Nat.Coprime a (a + b) := Nat.coprime_self_add_right.mpr hcop
    have hbc : Nat.Coprime b (a + b) := by
      rw [add_comm]
      exact Nat.coprime_self_add_right.mpr hcop.symm
    have hab_c : Nat.Coprime (a * b) (a + b) := hac.mul_left hbc
    have hrad_eq : ABC.radical (a * b * c) = ABC.radical a * ABC.radical b * ABC.radical (a + b) := by
      rw [← habc, radical_mul_of_coprime (a * b) (a + b) hab_c, radical_mul_of_coprime a b hcop]
    rw [hrad_eq] at hlt
    set R := ABC.radical a * ABC.radical b * ABC.radical (a + b)
    have hR1 : 1 ≤ R := by
      have h1 := (radical_bounds a ha).1
      have h2 := (radical_bounds b hb).1
      have h3 := (radical_bounds (a + b) (by omega)).1
      exact Nat.one_le_iff_ne_zero.mpr (by positivity)
    have hR1_real : (1 : ℝ) ≤ (R : ℝ) := by exact_mod_cast hR1
    have hpow_le : (R : ℝ) ^ (1 + 1 / (k : ℝ)) ≤ (R : ℝ) ^ (1 + ε) :=
      Real.rpow_le_rpow_of_exponent_le hR1_real (by linarith)
    have hlt' : (R : ℝ) ^ (1 + 1 / (k : ℝ)) < ((a + b : ℕ) : ℝ) := by
      rw [← habc] at hlt
      exact lt_of_le_of_lt hpow_le hlt
    have hlt_pow : ((R : ℝ) ^ (1 + 1 / (k : ℝ))) ^ k < ((a + b : ℕ) : ℝ) ^ k :=
      pow_lt_pow_left₀ hlt' (by positivity) (by omega)
    have hlhs : ((R : ℝ) ^ (1 + 1 / (k : ℝ))) ^ k = (R : ℝ) ^ (k + 1) := by
      rw [← Real.rpow_natCast, ← Real.rpow_mul (Nat.cast_nonneg R)]
      have hk0 : (k : ℝ) ≠ 0 := by positivity
      have hexp : (1 + 1 / (k : ℝ)) * (k : ℝ) = ((k + 1 : ℕ) : ℝ) := by
        push_cast; field_simp
      rw [hexp, Real.rpow_natCast]
    rw [hlhs] at hlt_pow
    exact_mod_cast hlt_pow

end OMA.P_ABC_abc_R3_H1

theorem OMA.solution : OMA.R_ABC_abc_R3.H1 :=
  ⟨OMA.P_ABC_abc_R3_H1.radical_mul_of_coprime,
   OMA.P_ABC_abc_R3_H1.radical_bounds,
   OMA.P_ABC_abc_R3_H1.pairwise_coprime_add_iff,
   OMA.P_ABC_abc_R3_H1.finiteness_bridge⟩
