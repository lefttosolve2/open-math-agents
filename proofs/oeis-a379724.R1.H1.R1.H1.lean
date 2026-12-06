import OMAReductions.R_oeis_a379724_R1_H1_R1
import Mathlib

/-!
# oeis-a379724.R1.H1.R1.H1: Almost perfect numbers with at most two prime factors

If `k ≥ 2`, `ω(k) ≤ 2`, and `σ(k) = 2k - 1`, then `k = 2^q`.
- If `ω(k) = 1`, `k = p^a`: `(p - 1)(2 p^a - 1) = p^(a+1) - 1` simplifies to `(p - 2)(p^a - 1) = 0`,
  forcing `p = 2`.
- If `ω(k) = 2`, `k = p^a q^b`:
  - If `p = 2` (or symmetrically `q = 2`), `(2^(a+1) - q)(q^b - 1) = 0` forces `q = 2^(a+1)`,
    impossible for an odd prime `q`.
  - If `p, q ≥ 3` are distinct odd primes, `(p - 1)(q - 1)(2k - 1) = (p^(a+1) - 1)(q^(b+1) - 1) < p q k`,
    while `8 p q ≤ 15 (p - 1)(q - 1)`, forcing `16k - 8 < 15k`, impossible since `k ≥ 15`.
-/

namespace A379724H1

open OMA.S_oeis_a379724

private lemma sigma_eq_arith (k : ℕ) : sigma k = ArithmeticFunction.sigma 1 k := by
  rw [sigma, ArithmeticFunction.sigma_one_apply]

private lemma prime_pow_sigma_mul (p b : ℕ) (hp : p.Prime) :
    ((p : ℤ) - 1) * (ArithmeticFunction.sigma 1 (p ^ b) : ℤ) = (p : ℤ) ^ (b + 1) - 1 := by
  rw [ArithmeticFunction.sigma_one_apply_prime_pow hp]
  push_cast
  induction b with
  | zero => simp
  | succ b ih =>
    rw [Finset.sum_range_succ, mul_add, ih]
    ring

private lemma one_odd_case (p a : ℕ) (hp : p.Prime) (ha : 1 ≤ a) (hne2 : p ≠ 2)
    (hsig : ArithmeticFunction.sigma 1 (p ^ a) = 2 * p ^ a - 1) : False := by
  have hp3 : 3 ≤ p := by have := hp.two_le; omega
  have h1 : 1 ≤ p ^ a := Nat.one_le_pow a p (by omega)
  have hsigZ : (ArithmeticFunction.sigma 1 (p ^ a) : ℤ) = 2 * (p : ℤ) ^ a - 1 := by
    have := congrArg (Nat.cast (R := ℤ)) hsig
    rw [Nat.cast_sub (by omega)] at this
    simpa using this
  have hmul := prime_pow_sigma_mul p a hp
  rw [hsigZ] at hmul
  have hfac : ((p : ℤ) - 2) * ((p : ℤ) ^ a - 1) = 0 := by
    rw [pow_succ'] at hmul
    linarith
  have hpz : (3 : ℤ) ≤ p := by exact_mod_cast hp3
  have hpa : (3 : ℤ) ≤ (p : ℤ) ^ a := by
    have : 3 ≤ p ^ a := le_trans hp3 (Nat.le_self_pow (by omega) p)
    exact_mod_cast this
  rcases mul_eq_zero.mp hfac with hA | hB <;> linarith

private lemma two_odd_case (a q b : ℕ) (hq : q.Prime) (ha : 1 ≤ a) (hb : 1 ≤ b) (hqne2 : q ≠ 2)
    (hsig : ArithmeticFunction.sigma 1 (2 ^ a * q ^ b) = 2 * (2 ^ a * q ^ b) - 1) : False := by
  have hq3 : 3 ≤ q := by have := hq.two_le; omega
  have hcop : Nat.Coprime (2 ^ a) (q ^ b) :=
    Nat.coprime_pow_primes a b Nat.prime_two hq hqne2.symm
  rw [ArithmeticFunction.isMultiplicative_sigma.map_mul_of_coprime hcop] at hsig
  have hk1 : 1 ≤ 2 ^ a * q ^ b := Nat.mul_pos (by positivity) (by positivity)
  have hsigZ :
      (ArithmeticFunction.sigma 1 (2 ^ a) : ℤ) * (ArithmeticFunction.sigma 1 (q ^ b) : ℤ) =
        2 * ((2 : ℤ) ^ a * (q : ℤ) ^ b) - 1 := by
    have := congrArg (Nat.cast (R := ℤ)) hsig
    rw [Nat.cast_sub (by omega)] at this
    simpa using this
  have hm2 : (ArithmeticFunction.sigma 1 (2 ^ a) : ℤ) = (2 : ℤ) ^ (a + 1) - 1 := by
    simpa using prime_pow_sigma_mul 2 a Nat.prime_two
  have hmq := prime_pow_sigma_mul q b hq
  have hprod :
      ((2 : ℤ) ^ (a + 1) - 1) * ((q : ℤ) ^ (b + 1) - 1) =
        ((q : ℤ) - 1) * (2 * ((2 : ℤ) ^ a * (q : ℤ) ^ b) - 1) := by
    calc
      ((2 : ℤ) ^ (a + 1) - 1) * ((q : ℤ) ^ (b + 1) - 1)
          = (ArithmeticFunction.sigma 1 (2 ^ a) : ℤ) *
              (((q : ℤ) - 1) * (ArithmeticFunction.sigma 1 (q ^ b) : ℤ)) := by rw [← hm2, ← hmq]
      _ = ((q : ℤ) - 1) *
              ((ArithmeticFunction.sigma 1 (2 ^ a) : ℤ) * (ArithmeticFunction.sigma 1 (q ^ b) : ℤ)) := by ring
      _ = ((q : ℤ) - 1) * (2 * ((2 : ℤ) ^ a * (q : ℤ) ^ b) - 1) := by rw [hsigZ]
  have hpow2 : (2 : ℤ) ^ (a + 1) = 2 * (2 : ℤ) ^ a := by ring
  have hpowq : (q : ℤ) ^ (b + 1) = (q : ℤ) * (q : ℤ) ^ b := by ring
  have hfac : ((2 : ℤ) ^ (a + 1) - (q : ℤ)) * ((q : ℤ) ^ b - 1) = 0 := by
    have hdiff :
        ((2 : ℤ) ^ (a + 1) - (q : ℤ)) * ((q : ℤ) ^ b - 1) =
          ((2 : ℤ) ^ (a + 1) - 1) * ((q : ℤ) ^ (b + 1) - 1) -
            ((q : ℤ) - 1) * (2 * ((2 : ℤ) ^ a * (q : ℤ) ^ b) - 1) := by
      rw [hpow2, hpowq]; ring
    rw [hprod, sub_self] at hdiff
    exact hdiff
  have hqb : (3 : ℤ) ≤ (q : ℤ) ^ b := by
    have : 3 ≤ q ^ b := le_trans hq3 (Nat.le_self_pow (by omega) q)
    exact_mod_cast this
  have hqpow : (q : ℤ) = (2 : ℤ) ^ (a + 1) := by
    rcases mul_eq_zero.mp hfac with hA | hB <;> linarith
  have hqnat : q = 2 ^ (a + 1) := by exact_mod_cast hqpow
  have h2dvd : 2 ∣ q := by rw [hqnat]; exact dvd_pow_self 2 (by omega)
  rcases hq.eq_one_or_self_of_dvd 2 h2dvd with h1 | h2
  · omega
  · exact hqne2 h2.symm

private lemma odd_odd_case (p a q b : ℕ) (hp : p.Prime) (hq : q.Prime) (hpq : p ≠ q)
    (hpne2 : p ≠ 2) (hqne2 : q ≠ 2) (ha : 1 ≤ a) (hb : 1 ≤ b)
    (hsig : ArithmeticFunction.sigma 1 (p ^ a * q ^ b) = 2 * (p ^ a * q ^ b) - 1) : False := by
  have hp3 : 3 ≤ p := by have := hp.two_le; omega
  have hq3 : 3 ≤ q := by have := hq.two_le; omega
  have hp4 : p ≠ 4 := fun h4 => absurd (h4 ▸ hp) (by decide)
  have hq4 : q ≠ 4 := fun h4 => absurd (h4 ▸ hq) (by decide)
  have hcop : Nat.Coprime (p ^ a) (q ^ b) := Nat.coprime_pow_primes a b hp hq hpq
  rw [ArithmeticFunction.isMultiplicative_sigma.map_mul_of_coprime hcop] at hsig
  have hk1 : 1 ≤ p ^ a * q ^ b := Nat.mul_pos (by positivity) (by positivity)
  have hsigZ :
      (ArithmeticFunction.sigma 1 (p ^ a) : ℤ) * (ArithmeticFunction.sigma 1 (q ^ b) : ℤ) =
        2 * ((p : ℤ) ^ a * (q : ℤ) ^ b) - 1 := by
    have := congrArg (Nat.cast (R := ℤ)) hsig
    rw [Nat.cast_sub (by omega)] at this
    simpa using this
  have hmp := prime_pow_sigma_mul p a hp
  have hmq := prime_pow_sigma_mul q b hq
  set pz : ℤ := (p : ℤ)
  set qz : ℤ := (q : ℤ)
  set P : ℤ := (p : ℤ) ^ a
  set Q : ℤ := (q : ℤ) ^ b
  have hprod :
      (pz - 1) * (qz - 1) * (2 * (P * Q) - 1) = (pz * P - 1) * (qz * Q - 1) := by
    have hpowp : (p : ℤ) ^ (a + 1) = pz * P := by dsimp [pz, P]; ring
    have hpowq : (q : ℤ) ^ (b + 1) = qz * Q := by dsimp [qz, Q]; ring
    rw [← hpowp, ← hpowq, ← hmp, ← hmq]
    calc
      (pz - 1) * (qz - 1) * (2 * (P * Q) - 1)
          = (pz - 1) * (qz - 1) *
              ((ArithmeticFunction.sigma 1 (p ^ a) : ℤ) * (ArithmeticFunction.sigma 1 (q ^ b) : ℤ)) := by
            rw [hsigZ]
      _ = ((pz - 1) * (ArithmeticFunction.sigma 1 (p ^ a) : ℤ)) *
              ((qz - 1) * (ArithmeticFunction.sigma 1 (q ^ b) : ℤ)) := by ring
  have hP_pos : 0 < pz * P := by dsimp [pz, P]; positivity
  have hQ_pos : 0 < qz * Q := by dsimp [qz, Q]; positivity
  have hlt : (pz - 1) * (qz - 1) * (2 * (P * Q) - 1) < (pz * qz) * (P * Q) := by
    rw [hprod]
    have hexp : (pz * P - 1) * (qz * Q - 1) = (pz * qz) * (P * Q) - (pz * P + qz * Q - 1) := by ring
    rw [hexp]
    linarith
  have hpz : 3 ≤ pz := by dsimp [pz]; exact_mod_cast hp3
  have hqz : 3 ≤ qz := by dsimp [qz]; exact_mod_cast hq3
  have h5 : (3 ≤ pz ∧ 5 ≤ qz) ∨ (5 ≤ pz ∧ 3 ≤ qz) := by
    have : (3 ≤ p ∧ 5 ≤ q) ∨ (5 ≤ p ∧ 3 ≤ q) := by omega
    rcases this with ⟨h1, h2⟩ | ⟨h1, h2⟩
    · exact Or.inl ⟨by dsimp [pz]; exact_mod_cast h1, by dsimp [qz]; exact_mod_cast h2⟩
    · exact Or.inr ⟨by dsimp [pz]; exact_mod_cast h1, by dsimp [qz]; exact_mod_cast h2⟩
  have h815 : 8 * (pz * qz) ≤ 15 * ((pz - 1) * (qz - 1)) := by
    rcases h5 with ⟨h1, h2⟩ | ⟨h1, h2⟩
    · have : 15 * ((pz - 1) * (qz - 1)) - 8 * (pz * qz) =
          7 * (pz - 3) * (qz - 3) + 6 * (pz - 3) + 6 * (qz - 5) := by ring
      nlinarith
    · have : 15 * ((pz - 1) * (qz - 1)) - 8 * (pz * qz) =
          7 * (pz - 3) * (qz - 3) + 6 * (pz - 5) + 6 * (qz - 3) := by ring
      nlinarith
  have hP3 : 3 ≤ P := by
    have : 3 ≤ p ^ a := le_trans hp3 (Nat.le_self_pow (by omega) p)
    dsimp [P]; exact_mod_cast this
  have hQ3 : 3 ≤ Q := by
    have : 3 ≤ q ^ b := le_trans hq3 (Nat.le_self_pow (by omega) q)
    dsimp [Q]; exact_mod_cast this
  have hPQ : 15 ≤ P * Q := by
    have h1 : pz ≤ P := by dsimp [pz, P]; exact_mod_cast Nat.le_self_pow (by omega : a ≠ 0) p
    have h2 : qz ≤ Q := by dsimp [qz, Q]; exact_mod_cast Nat.le_self_pow (by omega : b ≠ 0) q
    have hpq15 : 15 ≤ pz * qz := by
      rcases h5 with ⟨h3, h4⟩ | ⟨h3, h4⟩ <;> nlinarith
    have hle : pz * qz ≤ P * Q := mul_le_mul h1 h2 (by linarith) (by linarith)
    linarith
  have h2k_nn : 0 ≤ 2 * (P * Q) - 1 := by linarith
  have hmul : 8 * (pz * qz) * (2 * (P * Q) - 1) ≤ 15 * ((pz - 1) * (qz - 1)) * (2 * (P * Q) - 1) :=
    mul_le_mul_of_nonneg_right h815 h2k_nn
  have h16 : (pz * qz) * (16 * (P * Q) - 8) < (pz * qz) * (15 * (P * Q)) := by
    calc
      (pz * qz) * (16 * (P * Q) - 8) = 8 * (pz * qz) * (2 * (P * Q) - 1) := by ring
      _ ≤ 15 * ((pz - 1) * (qz - 1)) * (2 * (P * Q) - 1) := hmul
      _ = 15 * ((pz - 1) * (qz - 1) * (2 * (P * Q) - 1)) := by ring
      _ < 15 * ((pz * qz) * (P * Q)) := by linarith [hlt]
      _ = (pz * qz) * (15 * (P * Q)) := by ring
  have hpq_pos : 0 < pz * qz := by nlinarith
  have hfin : 16 * (P * Q) - 8 < 15 * (P * Q) := lt_of_mul_lt_mul_left h16 hpq_pos.le
  linarith

end A379724H1

open A379724H1 in
theorem OMA.solution : OMA.R_oeis_a379724_R1_H1_R1.H1 := by
  intro k hk2 hcard hsig
  rw [sigma_eq_arith] at hsig
  have hk0 : k ≠ 0 := by omega
  have hne : k.primeFactors.Nonempty := Nat.nonempty_primeFactors.mpr (by omega)
  have hpos : 0 < k.primeFactors.card := Finset.Nonempty.card_pos hne
  have hc12 : k.primeFactors.card = 1 ∨ k.primeFactors.card = 2 := by omega
  rcases hc12 with h1 | h2
  · rcases Finset.card_eq_one.mp h1 with ⟨p, hpf⟩
    have hp_mem : p ∈ k.primeFactors := by rw [hpf]; simp
    have hp : p.Prime := Nat.prime_of_mem_primeFactors hp_mem
    have ha : 1 ≤ k.factorization p := Nat.Prime.factorization_pos_of_dvd hp hk0 (Nat.dvd_of_mem_primeFactors hp_mem)
    have hprod := Nat.prod_factorization_pow_eq_self hk0
    rw [Finsupp.prod, Nat.support_factorization, hpf, Finset.prod_singleton] at hprod
    by_cases hp2 : p = 2
    · subst hp2
      exact ⟨k.factorization 2, hprod.symm⟩
    · exfalso
      rw [← hprod] at hsig
      exact one_odd_case p (k.factorization p) hp ha hp2 hsig
  · rcases Finset.card_eq_two.mp h2 with ⟨p, q, hpq, hpf⟩
    have hp_mem : p ∈ k.primeFactors := by rw [hpf]; simp
    have hq_mem : q ∈ k.primeFactors := by rw [hpf]; simp
    have hp : p.Prime := Nat.prime_of_mem_primeFactors hp_mem
    have hq : q.Prime := Nat.prime_of_mem_primeFactors hq_mem
    have ha : 1 ≤ k.factorization p := Nat.Prime.factorization_pos_of_dvd hp hk0 (Nat.dvd_of_mem_primeFactors hp_mem)
    have hb : 1 ≤ k.factorization q := Nat.Prime.factorization_pos_of_dvd hq hk0 (Nat.dvd_of_mem_primeFactors hq_mem)
    have hprod := Nat.prod_factorization_pow_eq_self hk0
    rw [Finsupp.prod, Nat.support_factorization, hpf, Finset.prod_pair hpq] at hprod
    rw [← hprod] at hsig
    exfalso
    by_cases hp2 : p = 2
    · subst hp2
      exact two_odd_case (k.factorization 2) q (k.factorization q) hq ha hb hpq.symm hsig
    · by_cases hq2 : q = 2
      · subst hq2
        rw [Nat.mul_comm] at hsig
        exact two_odd_case (k.factorization 2) p (k.factorization p) hp hb ha hpq hsig
      · exact odd_odd_case p (k.factorization p) q (k.factorization q) hp hq hpq hp2 hq2 ha hb hsig
