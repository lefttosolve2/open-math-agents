import OMAReductions.R_Erdos1052_erdos_1052_R2_H1_R3_H2_R2_H1_R1
import Mathlib

-- Reduction Erdos1052.erdos_1052.R2.H1.R3.H2.R2.H1.R1.H2.R1 of step Erdos1052.erdos_1052.R2.H1.R3.H2.R2.H1.R1.H2
-- Credit: @usjpin

/-!
# Dyadic simple primes: the Mersenne rows and their suppliers

The step counts the simple odd primes `q` of a unitary perfect number `n` with `4 ∣ q + 1`
and odd part of `q + 1` equal to `1` (Mersenne rows, `q + 1 = 2^k`) or a simple prime of `n`.

`main` proves unconditionally that a Mersenne row `q ≥ 7` is supplied, inside
`2 n = ∏_{p ∣ n} (1 + p^(v_p n))`, by an odd prime of `n` that is either a simple prime or a
non-simple prime outside the retained set `U`:
* (order argument) `q = 2^k - 1` with `k ≥ 3` never divides `1 + 2^a`: modulo `q`,
  `2^a ≡ 2^(a mod k)` and `0 < 1 + 2^(a mod k) ≤ 1 + 2^(k-1) < q`;
* a supplier `p ∈ U` forces `q ≤ 1 + p^(v_p n) ≤ 1 + c`, so those rows are bounded by `c`.

What remains:
* `H1`: the rows whose odd part of `q + 1` is a simple prime (the matching rows);
* `H2`: the Mersenne rows `q ≥ 7` supplied by a large non-simple prime power `r^(v_r n)`, `r ∈ R \ U`;
* `H3`: the Mersenne rows `q ≥ 7` supplied by `1 + s` for a simple prime `s` of `n`.
Each counts a subset of the rows counted by the step.
-/

namespace OMA.R_Erdos1052_erdos_1052_R2_H1_R3_H2_R2_H1_R1_H2_R1

open Finset

/-- The matching rows: odd part of `q + 1` is a simple odd prime. -/
def H1 : Prop :=
  ∀ c : ℕ, ∃ A : ℕ, ∀ n : ℕ, Erdos1052.IsUnitaryPerfect n →
    A + (n.primeFactors.filter (fun p => p ≠ 2)).card < n.factorization 2 + 1 →
    let P := n.primeFactors.filter (fun q => q ≠ 2 ∧ n.factorization q = 1)
    let R := n.primeFactors.filter (fun r => r ≠ 2 ∧ n.factorization r ≠ 1)
    4 ≤ P.card → ∀ U : Finset ℕ, U ⊆ R → (∏ r ∈ U, r ^ n.factorization r) = c →
      (∀ i ∈ U, ∀ j ∈ R \ U, i ^ n.factorization i ≤ j ^ n.factorization j) →
      (R \ U).Nonempty → (∀ r ∈ R \ U, A < r ^ n.factorization r) →
      (P.filter (fun q => 4 ∣ q+1 ∧ ordCompl[2] (q+1) ∈ P)).card ≤ A

/-- Mersenne rows `q ≥ 7` supplied by a large non-simple prime power outside `U`. -/
def H2 : Prop :=
  ∀ c : ℕ, ∃ A : ℕ, ∀ n : ℕ, Erdos1052.IsUnitaryPerfect n →
    A + (n.primeFactors.filter (fun p => p ≠ 2)).card < n.factorization 2 + 1 →
    let P := n.primeFactors.filter (fun q => q ≠ 2 ∧ n.factorization q = 1)
    let R := n.primeFactors.filter (fun r => r ≠ 2 ∧ n.factorization r ≠ 1)
    4 ≤ P.card → ∀ U : Finset ℕ, U ⊆ R → (∏ r ∈ U, r ^ n.factorization r) = c →
      (∀ i ∈ U, ∀ j ∈ R \ U, i ^ n.factorization i ≤ j ^ n.factorization j) →
      (R \ U).Nonempty → (∀ r ∈ R \ U, A < r ^ n.factorization r) →
      (P.filter (fun q => ordCompl[2] (q+1) = 1 ∧ 7 ≤ q ∧
        ∃ r ∈ R \ U, q ∣ 1 + r ^ n.factorization r)).card ≤ A

/-- Mersenne rows `q ≥ 7` supplied by `1 + s` for a simple odd prime `s`. -/
def H3 : Prop :=
  ∀ c : ℕ, ∃ A : ℕ, ∀ n : ℕ, Erdos1052.IsUnitaryPerfect n →
    A + (n.primeFactors.filter (fun p => p ≠ 2)).card < n.factorization 2 + 1 →
    let P := n.primeFactors.filter (fun q => q ≠ 2 ∧ n.factorization q = 1)
    let R := n.primeFactors.filter (fun r => r ≠ 2 ∧ n.factorization r ≠ 1)
    4 ≤ P.card → ∀ U : Finset ℕ, U ⊆ R → (∏ r ∈ U, r ^ n.factorization r) = c →
      (∀ i ∈ U, ∀ j ∈ R \ U, i ^ n.factorization i ≤ j ^ n.factorization j) →
      (R \ U).Nonempty → (∀ r ∈ R \ U, A < r ^ n.factorization r) →
      (P.filter (fun q => ordCompl[2] (q+1) = 1 ∧ 7 ≤ q ∧
        ∃ s ∈ P, q ∣ 1 + s)).card ≤ A

/-- Order argument: `2^k - 1` never divides `1 + 2^a` when `k ≥ 3`. -/
theorem mersenne_not_dvd (k a : ℕ) (hk : 3 ≤ k) : ¬ (2 ^ k - 1) ∣ 1 + 2 ^ a := by
  intro h
  have hk1 : 1 ≤ 2 ^ k := Nat.one_le_two_pow
  have hmod : 2 ^ k ≡ 1 [MOD 2 ^ k - 1] :=
    ((Nat.modEq_iff_dvd' hk1).mpr dvd_rfl).symm
  have hpow : 2 ^ a ≡ 2 ^ (a % k) [MOD 2 ^ k - 1] := by
    have e : 2 ^ a = (2 ^ k) ^ (a / k) * 2 ^ (a % k) := by
      rw [← pow_mul, ← pow_add, Nat.div_add_mod]
    rw [e]
    have := (hmod.pow (a / k)).mul_right (2 ^ (a % k))
    simpa using this
  have h2 : (2 ^ k - 1) ∣ 1 + 2 ^ (a % k) := by
    have hm : 1 + 2 ^ a ≡ 1 + 2 ^ (a % k) [MOD 2 ^ k - 1] := hpow.add_left 1
    exact (Nat.ModEq.dvd_iff hm dvd_rfl).mp h
  have hlt : a % k < k := Nat.mod_lt _ (by omega)
  have hle : 2 ^ (a % k) ≤ 2 ^ (k - 1) := Nat.pow_le_pow_right (by norm_num) (by omega)
  have hk2 : 2 ^ k = 2 * 2 ^ (k - 1) := by
    rw [← pow_succ']; congr 1; omega
  have h4 : 4 ≤ 2 ^ (k - 1) := by
    calc 4 = 2 ^ 2 := by norm_num
      _ ≤ 2 ^ (k - 1) := Nat.pow_le_pow_right (by norm_num) (by omega)
  have hpos : 0 < 1 + 2 ^ (a % k) := by positivity
  have := Nat.le_of_dvd hpos h2
  omega

theorem main : H1 → H2 → H3 → OMA.R_Erdos1052_erdos_1052_R2_H1_R3_H2_R2_H1_R1.H2 := by
  classical
  intro hH1 hH2 hH3 c
  obtain ⟨A1, hA1⟩ := hH1 c
  obtain ⟨A2, hA2⟩ := hH2 c
  obtain ⟨A3, hA3⟩ := hH3 c
  refine ⟨A1 + A2 + A3 + (c + 8), ?_⟩
  intro n hn hE P R hP4 U hU hprod hord hne hbig
  have e1 : (P.filter (fun q => 4 ∣ q+1 ∧ ordCompl[2] (q+1) ∈ P)).card ≤ A1 := hA1 n hn (by omega) hP4 U hU hprod hord hne (fun r hr => by have := hbig r hr; omega)
  have e2 : (P.filter (fun q => ordCompl[2] (q+1) = 1 ∧ 7 ≤ q ∧
        ∃ r ∈ R \ U, q ∣ 1 + r ^ n.factorization r)).card ≤ A2 := hA2 n hn (by omega) hP4 U hU hprod hord hne (fun r hr => by have := hbig r hr; omega)
  have e3 : (P.filter (fun q => ordCompl[2] (q+1) = 1 ∧ 7 ≤ q ∧ ∃ s ∈ P, q ∣ 1 + s)).card ≤ A3 := hA3 n hn (by omega) hP4 U hU hprod hord hne (fun r hr => by have := hbig r hr; omega)
  obtain ⟨hpos, hsum⟩ := OMA.R_Erdos1052_erdos_1052_R2.sum_udiv_of_isUnitaryPerfect hn
  rw [OMA.R_Erdos1052_erdos_1052_R2.sum_udiv_eq_prod hpos.ne'] at hsum
  have hc0 : 0 < c := by
    rw [← hprod]
    exact Finset.prod_pos (fun r hr => pow_pos
      (Nat.prime_of_mem_primeFactors (Finset.mem_filter.mp (hU hr)).1).pos _)
  have hsub : P.filter (fun q => 4 ∣ q+1 ∧ (ordCompl[2] (q+1) = 1 ∨ ordCompl[2] (q+1) ∈ P)) ⊆
      ((P.filter (fun q => 4 ∣ q+1 ∧ ordCompl[2] (q+1) ∈ P) ∪
        P.filter (fun q => ordCompl[2] (q+1) = 1 ∧ 7 ≤ q ∧
          ∃ r ∈ R \ U, q ∣ 1 + r ^ n.factorization r)) ∪
        P.filter (fun q => ordCompl[2] (q+1) = 1 ∧ 7 ≤ q ∧ ∃ s ∈ P, q ∣ 1 + s)) ∪
        Finset.range (c + 8) := by
    intro q hq
    obtain ⟨hqP, h4, hcase⟩ := Finset.mem_filter.mp hq
    have hqP' := hqP
    obtain ⟨hqn, hq2, hq1⟩ := Finset.mem_filter.mp hqP'
    have hqp : q.Prime := Nat.prime_of_mem_primeFactors hqn
    rcases hcase with hoc | hoc
    swap
    · simp [Finset.mem_union, Finset.mem_filter, hqP, h4, hoc]
    by_cases hsmall : q < c + 8
    · simp [hsmall]
    push Not at hsmall
    have h7 : 7 ≤ q := by omega
    -- q ∣ 2 n = ∏ (1 + p ^ v_p n)
    have hqdvd : q ∣ ∏ p ∈ n.primeFactors, (1 + p ^ n.factorization p) := by
      rw [hsum]; exact dvd_mul_of_dvd_right (Nat.dvd_of_mem_primeFactors hqn) _
    obtain ⟨p, hp, hqp'⟩ := (Prime.dvd_finsetProd_iff hqp.prime _).mp hqdvd
    have hpp : p.Prime := Nat.prime_of_mem_primeFactors hp
    -- q + 1 = 2 ^ k
    have hpow2 : q + 1 = 2 ^ (q + 1).factorization 2 := by
      have := Nat.ordProj_mul_ordCompl_eq_self (q + 1) 2
      rw [hoc, mul_one] at this
      exact this.symm
    by_cases hp2 : p = 2
    · exfalso
      subst hp2
      have hk : 3 ≤ (q + 1).factorization 2 := by
        by_contra hlt
        push Not at hlt
        have : 2 ^ (q + 1).factorization 2 ≤ 2 ^ 2 :=
          Nat.pow_le_pow_right (by norm_num) (by omega)
        omega
      have hqe : q = 2 ^ (q + 1).factorization 2 - 1 := by omega
      rw [hqe] at hqp'
      exact mersenne_not_dvd _ _ hk hqp'
    by_cases hp1 : n.factorization p = 1
    · have hpP : p ∈ P := Finset.mem_filter.mpr ⟨hp, hp2, hp1⟩
      rw [hp1, pow_one] at hqp'
      refine Finset.mem_union_left _ (Finset.mem_union_right _ ?_)
      exact Finset.mem_filter.mpr ⟨hqP, hoc, h7, p, hpP, hqp'⟩
    have hpR : p ∈ R := Finset.mem_filter.mpr ⟨hp, hp2, hp1⟩
    by_cases hpU : p ∈ U
    · exfalso
      have hdc : p ^ n.factorization p ∣ c := by
        rw [← hprod]; exact Finset.dvd_prod_of_mem _ hpU
      have hle1 := Nat.le_of_dvd hc0 hdc
      have hle2 := Nat.le_of_dvd (by positivity) hqp'
      omega
    · refine Finset.mem_union_left _ (Finset.mem_union_left _ (Finset.mem_union_right _ ?_))
      exact Finset.mem_filter.mpr ⟨hqP, hoc, h7, p, Finset.mem_sdiff.mpr ⟨hpR, hpU⟩, hqp'⟩
  calc _ ≤ _ := Finset.card_le_card hsub
    _ ≤ _ := Finset.card_union_le _ _
    _ ≤ A1 + A2 + A3 + (c + 8) := by
        have := Finset.card_union_le
          (P.filter (fun q => 4 ∣ q+1 ∧ ordCompl[2] (q+1) ∈ P) ∪
            P.filter (fun q => ordCompl[2] (q+1) = 1 ∧ 7 ≤ q ∧
              ∃ r ∈ R \ U, q ∣ 1 + r ^ n.factorization r))
          (P.filter (fun q => ordCompl[2] (q+1) = 1 ∧ 7 ≤ q ∧ ∃ s ∈ P, q ∣ 1 + s))
        have := Finset.card_union_le
          (P.filter (fun q => 4 ∣ q+1 ∧ ordCompl[2] (q+1) ∈ P))
          (P.filter (fun q => ordCompl[2] (q+1) = 1 ∧ 7 ≤ q ∧
              ∃ r ∈ R \ U, q ∣ 1 + r ^ n.factorization r))
        simp only [Finset.card_range]
        omega

end OMA.R_Erdos1052_erdos_1052_R2_H1_R3_H2_R2_H1_R1_H2_R1
