import OMAStatements.S_oeis_a054979
import Mathlib

-- Reduction oeis-a054979.R1: Perry's conjecture (every e-perfect number is divisible by 36)
-- follows from
--   H1: every e-perfect number is even (Straus–Subbarao 1974: there are no odd e-perfect numbers),
--   H2: every e-perfect number is divisible by 3 (open; studied by Fabrykowski–Subbarao 1986,
--       "On e-perfect numbers not divisible by 3").
-- main: sigmaE (q^1) = q, so if a prime q divides k exactly once, k = q·o with q ∤ o and
-- sigmaE k = q·sigmaE o. Then o is again e-perfect but not divisible by q. Hence H1 forces
-- 2² ∣ k and H2 forces 3² ∣ k, so 36 ∣ k.

namespace OMA.R_oeis_a054979_R1

open OMA.S_oeis_a054979

/-- Every e-perfect number is even (Straus–Subbarao). -/
def H1 : Prop := ∀ k : ℕ, IsEPerfect k → 2 ∣ k

/-- Every e-perfect number is divisible by 3 (open). -/
def H2 : Prop := ∀ k : ℕ, IsEPerfect k → 3 ∣ k

/-- Stripping a prime that divides exactly once. -/
lemma sigmaE_prime_mul {q o : ℕ} (hq : q.Prime) (ho : o ≠ 0) (hqo : ¬ q ∣ o) :
    sigmaE (q * o) = q * sigmaE o := by
  have hnot : q ∉ o.primeFactors := fun h => hqo (Nat.dvd_of_mem_primeFactors h)
  have hpf : (q * o).primeFactors = insert q o.primeFactors := by
    rw [Nat.primeFactors_mul hq.ne_zero ho, hq.primeFactors]
    rfl
  unfold sigmaE
  rw [hpf, Finset.prod_insert hnot]
  congr 1
  · rw [Nat.factorization_mul hq.ne_zero ho, Finsupp.add_apply, hq.factorization_self,
      Nat.factorization_eq_zero_of_not_dvd hqo]
    simp
  · apply Finset.prod_congr rfl
    intro p hp
    have hpq : p ≠ q := fun h => hnot (h ▸ hp)
    rw [Nat.factorization_mul hq.ne_zero ho, Finsupp.add_apply,
      Nat.factorization_eq_zero_of_not_dvd (fun h => hpq ((Nat.prime_dvd_prime_iff_eq
        (Nat.prime_of_mem_primeFactors hp) hq).mp h)), zero_add]

/-- If every e-perfect number is divisible by the prime q, then q² divides every one. -/
lemma sq_dvd {q : ℕ} (hq : q.Prime) (H : ∀ k : ℕ, IsEPerfect k → q ∣ k) :
    ∀ k : ℕ, IsEPerfect k → q ^ 2 ∣ k := by
  intro k hk
  have hk0 : k ≠ 0 := hk.1.ne'
  rw [hq.pow_dvd_iff_le_factorization hk0]
  by_contra hlt
  push_neg at hlt
  set o := k / q ^ k.factorization q with ho_def
  have hsplit : q ^ k.factorization q * o = k := Nat.ordProj_mul_ordCompl_eq_self k q
  have hqo : ¬ q ∣ o := Nat.not_dvd_ordCompl hq hk0
  have ho0 : o ≠ 0 := by
    intro h
    rw [h, mul_zero] at hsplit
    exact hk0 hsplit.symm
  have ho_pos : 0 < o := Nat.pos_of_ne_zero ho0
  interval_cases hf : k.factorization q
  · -- q does not divide k at all
    have : k = o := by simpa using hsplit.symm
    exact hqo (this ▸ H k hk)
  · -- q divides k exactly once: o is e-perfect and not divisible by q
    rw [pow_one] at hsplit
    have hE : sigmaE o = 2 * o := by
      have h2 := hk.2
      rw [← hsplit, sigmaE_prime_mul hq ho0 hqo] at h2
      have : q * sigmaE o = q * (2 * o) := by rw [h2]; ring
      exact Nat.eq_of_mul_eq_mul_left hq.pos this
    exact hqo (H o ⟨ho_pos, hE⟩)

theorem main : H1 → H2 → type_of% @OMA.S_oeis_a054979.main := by
  intro h1 h2 k hk
  have h4 : 2 ^ 2 ∣ k := sq_dvd Nat.prime_two h1 k hk
  have h9 : 3 ^ 2 ∣ k := sq_dvd Nat.prime_three h2 k hk
  have hcop : Nat.Coprime (2 ^ 2) (3 ^ 2) := by norm_num
  have := Nat.Coprime.mul_dvd_of_dvd_of_dvd hcop h4 h9
  norm_num at this
  exact this

end OMA.R_oeis_a054979_R1
