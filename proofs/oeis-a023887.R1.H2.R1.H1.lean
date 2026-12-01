import OMAReductions.R_oeis_a023887_R1_H2_R1
import Mathlib.RingTheory.Polynomial.Cyclotomic.Expand

/-!
Cyclotomic expansion gives a divisor by replacing the geometric base `b ^ q`
with `b`. The two geometric sums have the same length and the divisor is smaller.
-/

open Finset Polynomial OMA.R_oeis_a023887_R1_H2_R1

private theorem eval_prime_geom {p b : ℕ} (hp : p.Prime) :
    eval (b : ℤ) (cyclotomic p ℤ) = ((∑ i ∈ range p, b ^ i : ℕ) : ℤ) := by
  letI : Fact p.Prime := ⟨hp⟩
  rw [cyclotomic_prime ℤ p]
  push_cast
  simp

private theorem geom_expand_dvd {p q b : ℕ} (hp : p.Prime) (hq : q.Prime) (hqp : ¬ q ∣ p) :
    (∑ i ∈ range p, b ^ i) ∣ ∑ i ∈ range p, (b ^ q) ^ i := by
  apply Int.natCast_dvd_natCast.mp
  refine ⟨eval (b : ℤ) (cyclotomic (p * q) ℤ), ?_⟩
  rw [← eval_prime_geom hp, ← eval_prime_geom hp, Nat.cast_pow, ← expand_eval]
  rw [cyclotomic_expand_eq_cyclotomic_mul hq hqp, eval_mul, mul_comm]

theorem OMA.solution : OMA.R_oeis_a023887_R1_H2_R1.H1 := by
  intro q e hq he hp hne
  have hn : ¬ q ∣ e + 1 := fun h => hne ((Nat.prime_dvd_prime_iff_eq hq hp).mp h)
  let b := q ^ (q ^ (e - 1))
  have hb : 1 < b := one_lt_pow₀ hq.one_lt (pow_ne_zero _ hq.ne_zero)
  have hpow : q ^ (q ^ e) = b ^ q := by
    dsimp [b]
    rw [← pow_mul, ← pow_succ, Nat.sub_add_cancel (by omega : 1 ≤ e)]
  rw [sigma_eq_geom q e hq, hpow]
  have hlt : b < b^q := by
    simpa using (pow_lt_pow_right₀ hb hq.one_lt : b^1 < b^q)
  apply Nat.not_prime_of_dvd_of_lt (geom_expand_dvd hp hq hn)
  · exact (show 2 ≤ e + 1 by omega).trans (length_le_geom hb.le)
  · apply sum_lt_sum (fun i _ => pow_le_pow_left₀ (Nat.zero_le _) hlt.le i)
    exact ⟨1, mem_range.mpr (by omega), by simpa only [pow_one] using hlt⟩
