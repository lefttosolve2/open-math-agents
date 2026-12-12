import OMAReductions.R_Erdos1052_erdos_1052_R2_H1_R4_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1
import Mathlib

/-!
Lifting the exponent for `1 + p ^ a` at an odd prime `q`.

Write `a = q ^ e * m` with `e = v_q(a)` and `q ∤ m`, and put `x = p ^ m`, so `p ^ a = x ^ (q ^ e)`.
* If `q ∣ 1 + x`, the odd-prime lifting-the-exponent lemma (`padicValNat.pow_add_pow`) gives
  `v_q(x ^ (q ^ e) + 1) = v_q(x + 1) + e`: the bound holds with equality.
* If `q ∤ 1 + x`, then `x ^ (q ^ e) ≡ x (mod q)` (Fermat), so `q ∤ 1 + x ^ (q ^ e)` and the
  left side is `0`.
-/

namespace OMA.Erdos1052LiftExponent

/-- Fermat in `ZMod q` for prime-power exponents: `q` divides `1 + x ^ (q ^ e)`
exactly when it divides `1 + x`. -/
theorem dvd_one_add_pow_iff {q : ℕ} (hq : q.Prime) (x e : ℕ) :
    q ∣ 1 + x ^ (q ^ e) ↔ q ∣ 1 + x := by
  have := Fact.mk hq
  rw [← ZMod.natCast_eq_zero_iff, ← ZMod.natCast_eq_zero_iff]
  push_cast
  rw [ZMod.pow_card_pow]

end OMA.Erdos1052LiftExponent

open OMA.Erdos1052LiftExponent in
theorem OMA.solution :
    OMA.R_Erdos1052_erdos_1052_R2_H1_R4_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1.H3 := by
  intro q p a hq hq2 _ha
  have := Fact.mk hq
  have hqodd : Odd q := hq.odd_of_ne_two hq2
  set e := a.factorization q with he
  set m := a / q ^ e with hm
  have hdecomp : q ^ e * m = a := Nat.ordProj_mul_ordCompl_eq_self a q
  have hpa : p ^ a = (p ^ m) ^ (q ^ e) := by
    rw [← pow_mul, Nat.mul_comm, hdecomp]
  rw [hpa]
  by_cases hdiv : q ∣ 1 + p ^ m
  · -- lifting the exponent: equality
    have hnd : ¬ q ∣ p ^ m := by
      intro h
      have h1 : q ∣ 1 := (Nat.dvd_add_right h).mp (by rwa [Nat.add_comm] at hdiv)
      exact hq.one_lt.ne' (Nat.dvd_one.mp h1)
    have hlte := padicValNat.pow_add_pow (p := q) (x := p ^ m) (y := 1) hqodd
      (by rwa [Nat.add_comm] at hdiv) hnd (n := q ^ e) hqodd.pow
    rw [one_pow] at hlte
    rw [Nat.factorization_def _ hq, Nat.factorization_def _ hq, Nat.add_comm 1, Nat.add_comm 1,
      hlte, padicValNat.prime_pow]
  · -- Fermat: the left side vanishes
    have hnd : ¬ q ∣ 1 + (p ^ m) ^ (q ^ e) := by
      rwa [dvd_one_add_pow_iff hq]
    rw [Nat.factorization_eq_zero_of_not_dvd hnd]
    exact Nat.zero_le _
