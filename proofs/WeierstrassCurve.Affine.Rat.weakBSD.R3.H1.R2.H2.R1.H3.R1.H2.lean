import OMAReductions.R_WeierstrassCurve_Affine_Rat_weakBSD_R3_H1_R2_H2_R1_H3_R1
import Mathlib

/-!
Step `WeierstrassCurve.Affine.Rat.weakBSD.R3.H1.R2.H2.R1.H3.R1.H2`: specialize the weight-two
Hecke product formula
`a m * a n = ∑ d ∈ gcd m n .divisors, (if d.Coprime N then d * a (m * n / d^2) else 0)`
at coprime indices and at successive prime powers.

At `Coprime m n` the divisor set is `{1}` and the formula is multiplicativity.
At `(m, n) = (p, p^(r+1))` one has `gcd = p` and `divisors p = {1, p}`: the `d = 1`
term is `a (p^(r+2))`, and the `d = p` term is `p * a (p^r)` exactly when `p.Coprime N`
(i.e. `¬ p ∣ N`) and `0` otherwise — the two recursions.
-/

theorem OMA.solution : OMA.R_WeierstrassCurve_Affine_Rat_weakBSD_R3_H1_R2_H2_R1_H3_R1.H2 := by
  intro a N ha1 h
  refine ⟨?_, ?_, ?_⟩
  · -- multiplicativity at coprime indices: the divisor set is {1}
    intro m n hmn
    have := h m n
    rw [hmn, Nat.divisors_one, Finset.sum_singleton, if_pos (Nat.coprime_one_left N)] at this
    simp only [Nat.cast_one, one_mul, one_pow, Nat.div_one] at this
    exact this.symm
  · -- recursion at good primes: apply the formula to (p, p^(r+1))
    intro p r hp hpdN
    have hrec := h p (p ^ (r + 1))
    have hgcd : p.gcd (p ^ (r + 1)) = p :=
      Nat.gcd_eq_left ⟨p ^ r, by rw [Nat.pow_succ]; ring⟩
    have hp2 : p * p ^ (r + 1) = p ^ (r + 2) := by
      rw [Nat.pow_succ]; ring
    have hdiv : p * p ^ (r + 1) / p ^ 2 = p ^ r := by
      rw [hp2, Nat.pow_div (by omega) (Nat.Prime.pos hp), Nat.add_sub_cancel]
    have hdv : Nat.divisors p = ({1, p} : Finset ℕ) := by
      ext d
      rw [Nat.mem_divisors, Finset.mem_insert, Finset.mem_singleton, Nat.dvd_prime hp]
      exact ⟨fun ⟨hd, _⟩ => hd, fun hd => ⟨hd, hp.ne_zero⟩⟩
    rw [hgcd, hdv, Finset.sum_pair (Ne.symm hp.ne_one),
      if_pos (Nat.coprime_one_left N),
      if_pos ((Nat.Prime.coprime_iff_not_dvd hp).mpr hpdN),
      hdiv, hp2, one_pow, Nat.div_one, Nat.cast_one, one_mul] at hrec
    rw [hrec, add_sub_cancel_right]
  · -- recursion at bad primes: the `d = p` term vanishes
    intro p r hp hdN
    have hrec := h p (p ^ (r + 1))
    have hgcd : p.gcd (p ^ (r + 1)) = p :=
      Nat.gcd_eq_left ⟨p ^ r, by rw [Nat.pow_succ]; ring⟩
    have hp2 : p * p ^ (r + 1) = p ^ (r + 2) := by
      rw [Nat.pow_succ]; ring
    have hdv : Nat.divisors p = ({1, p} : Finset ℕ) := by
      ext d
      rw [Nat.mem_divisors, Finset.mem_insert, Finset.mem_singleton, Nat.dvd_prime hp]
      exact ⟨fun ⟨hd, _⟩ => hd, fun hd => ⟨hd, hp.ne_zero⟩⟩
    rw [hgcd, hdv, Finset.sum_pair (Ne.symm hp.ne_one),
      if_pos (Nat.coprime_one_left N),
      if_neg (fun hc => ((Nat.Prime.coprime_iff_not_dvd hp).mp hc) hdN),
      hp2, one_pow, Nat.div_one, Nat.cast_one, one_mul, add_zero] at hrec
    exact hrec.symm
