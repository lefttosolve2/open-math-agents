import OMAReductions.R_oeis_a087485_R2
import Mathlib

-- Credit: @sunidhiashtekar
open OMA.S_oeis_a087485 OMA.R_oeis_a087485_R2

private def primePairSlope (b p q : ℕ) : ℤ :=
  (sigma b : ℤ)*p*q - 2*b*((p:ℤ)-1)*((q:ℤ)-1)

private def primePairProduct (b p q : ℕ) : ℤ :=
  (sigma b : ℤ)^2*p*q - primePairSlope b p q*((sigma b : ℤ)+6*((p:ℤ)-1)*((q:ℤ)-1))

private lemma divisorSum_mul {b k : ℕ} (h : b.Coprime k) : sigma (b*k)=sigma b*sigma k := by
  simpa only [sigma, ← ArithmeticFunction.sigma_one_apply] using
    (ArithmeticFunction.isMultiplicative_sigma (k := 1)).map_mul_of_coprime h

private lemma geometricSigma {p : ℕ} (hp : p.Prime) (a : ℕ) :
    (sigma (p^a) : ℤ)*((p:ℤ)-1)=(p:ℤ)*(p:ℤ)^a-1 := by
  have h : sigma (p^a) = ∑ j ∈ Finset.range (a+1), p^j := by
    rw [sigma, ← ArithmeticFunction.sigma_one_apply, ArithmeticFunction.sigma_one_apply_prime_pow hp]
  rw [h]
  push_cast
  rw [geom_sum_mul]
  ring

theorem OMA.solution : OMA.R_oeis_a087485_R2.H1 := by
  intro b p q a e pp pq hlt bp bq
  change (2*(b*p^a*q^e) = sigma (b*p^a*q^e)+6 ↔
    (primePairSlope b p q*(p:ℤ)^a-(sigma b : ℤ)*q)*
    (primePairSlope b p q*(q:ℤ)^e-(sigma b : ℤ)*p) = primePairProduct b p q)
  have cpq := (Nat.coprime_primes pp pq).mpr hlt.ne
  have mp := divisorSum_mul (bp.pow_right a)
  have mq := divisorSum_mul ((bq.mul_left (cpq.pow_left a)).pow_right e)
  have gp := geometricSigma pp a
  have gq := geometricSigma pq e
  have pn := pp.one_lt
  have qn := pq.one_lt
  have dp : (p:ℤ)-1 ≠ 0 := by omega
  have dq : (q:ℤ)-1 ≠ 0 := by omega
  have delta : primePairSlope b p q ≠ 0 := by
    intro hz
    have eqZ : (sigma b : ℤ)*p*q = 2*b*((p:ℤ)-1)*((q:ℤ)-1) := sub_eq_zero.mp hz
    have eqN : sigma b*p*q = 2*b*(p-1)*(q-1) := by
      exact_mod_cast (by simpa only [Nat.cast_sub pp.one_lt.le, Nat.cast_sub pq.one_lt.le,
        Nat.cast_one] using eqZ : (sigma b : ℤ)*p*q=2*b*((p-1:ℕ):ℤ)*((q-1:ℕ):ℤ))
    have dvd : q ∣ 2*b*(p-1)*(q-1) := eqN ▸ dvd_mul_left q _
    rcases pq.dvd_mul.mp dvd with h | h
    · rcases pq.dvd_mul.mp h with h | h
      · rcases pq.dvd_mul.mp h with h | h
        · have := Nat.le_of_dvd (by decide : 0<2) h; omega
        · exact (pq.coprime_iff_not_dvd.mp bq.symm) h
      · have := Nat.le_of_dvd (by omega : 0<p-1) h; omega
    · have := Nat.le_of_dvd (by omega : 0<q-1) h; omega
  rw [mq,mp]
  set X : ℤ := (p:ℤ)^a
  set Y : ℤ := (q:ℤ)^e
  set S : ℤ := (sigma b : ℤ)
  set P : ℤ := (sigma (p^a) : ℤ)
  set Q : ℤ := (sigma (q^e) : ℤ)
  have clear : (2*(b:ℤ)*X*Y-S*P*Q-6)*((p:ℤ)-1)*((q:ℤ)-1) =
      -(primePairSlope b p q*X*Y-S*p*X-S*q*Y+S+6*((p:ℤ)-1)*((q:ℤ)-1)) := by
    change P*((p:ℤ)-1)=(p:ℤ)*X-1 at gp
    change Q*((q:ℤ)-1)=(q:ℤ)*Y-1 at gq
    unfold primePairSlope
    change (2*(b:ℤ)*X*Y-S*P*Q-6)*((p:ℤ)-1)*((q:ℤ)-1)=
      -((S*p*q-2*b*((p:ℤ)-1)*((q:ℤ)-1))*X*Y-S*p*X-S*q*Y+S+6*((p:ℤ)-1)*((q:ℤ)-1))
    linear_combination -S*(Q*((q:ℤ)-1))*gp - S*((p:ℤ)*X-1)*gq
  have factor :
      (primePairSlope b p q*X-S*q)*(primePairSlope b p q*Y-S*p)-primePairProduct b p q =
      primePairSlope b p q*(primePairSlope b p q*X*Y-S*p*X-S*q*Y+S+6*((p:ℤ)-1)*((q:ℤ)-1)) := by
    unfold primePairProduct
    dsimp only [S]
    ring
  constructor
  · intro h
    have hz : 2*(b:ℤ)*X*Y-S*P*Q-6=0 := by
      have H : (2:ℤ)*((b:ℤ)*X*Y)=S*P*Q+6 := by
        dsimp only [X,Y,S,P,Q]
        exact_mod_cast h
      linarith only [H]
    rw [hz] at clear
    have z := neg_eq_zero.mp (clear.symm.trans (by simp))
    rw [z,mul_zero] at factor
    exact sub_eq_zero.mp factor
  · intro h
    change (primePairSlope b p q*X-S*q)*(primePairSlope b p q*Y-S*p)=primePairProduct b p q at h
    rw [h,sub_self] at factor
    have z := (mul_eq_zero.mp factor.symm).resolve_left delta
    rw [z,neg_zero] at clear
    have z1 := (mul_eq_zero.mp clear).resolve_right dq
    have z2 := (mul_eq_zero.mp z1).resolve_right dp
    have H : (2:ℤ)*((b:ℤ)*X*Y)=S*P*Q+6 := by linarith only [z2]
    dsimp only [X,Y,S,P,Q] at H
    exact_mod_cast H
