import OMAReductions.R_OeisA63880_unique_primitive_108_R1_H1_R1

-- Step OeisA63880.unique_primitive_108.R1.H1.R1.H1: hypothesis H1 of reduction
-- OeisA63880.unique_primitive_108.R1.H1.R1 (both exponents odd).
/-!
No solution of s(2^a) s(q^b) s(r^c) = 2 (2^a+1)(q^b+1)(r^c+1) with primes 5 <= q < r,
a >= 2 and b, c odd >= 3, where s is the sum of divisors.

Write M = s(2^a) = 2^(a+1) - 1, q^b + 1 = (q+1) N, r^c + 1 = (r+1) N'. Since
(q-1) s(q^b) = (q+1)(q N - 1), the equation becomes
  (*)  M (q N - 1)(r N' - 1) = (M+3)(q-1)(r-1) N N'.
* (*) and N >= q^2 - q + 1 give M <= 3q - 3.
* c >= 5: with D = (M+3)(q+r-1) - 3qr, X = D N' - q M, Y = D N - r M one has
  N X = M (r N' - 1), N' Y = M (q N - 1), (q-1) | Y and X Y = M (M+3)(q-1)(r-1), so
  N' <= q M + M (M+3)(r-1) < r^4 - r^3 + r^2 - r + 1 <= N'.
* b = c = 3: (*) is M (q^2+1)(r^2+1) = (M+3)(q^2-q+1)(r^2-r+1); the left side is
  divisible by 4, the right side is twice an odd number.
* c = 3, b >= 5: with t = 3q-3-M >= 1, K = (q-1)(M+3) and G = K r - t (r^2+1) one has
  N G = M (r^2+1), so t r < K and N (r - t) <= M (r^2+1) with N >= q^4-q^3+q^2-q+1.
  For q >= 17 this contradicts N > 2 M K; for q in {5, 7, 11, 13} we have
  M in {7, 15, 31} and each pair is excluded directly.
-/

open OeisA63880
open scoped ArithmeticFunction.sigma

namespace OeisA63880ThreeOdd

theorem oddpow (q : ℤ) (k : ℕ) :
    ∃ N E : ℤ, q^(2*k+1) + 1 = (q+1)*N ∧ q*N - 1 = (q-1)*E := by
  induction k with
  | zero => exact ⟨1, 1, by ring, by ring⟩
  | succ k ih =>
    obtain ⟨N, E, h1, h2⟩ := ih
    exact ⟨q^2*N - (q-1), q^2*E + 1, by linear_combination q^2 * h1,
      by linear_combination q^2 * h2⟩

theorem nlow {q N P : ℤ} {n m : ℕ} (hq : 1 ≤ q) (h : q^n + 1 = (q+1)*N) (hm : m ≤ n)
    (hP : (q+1)*P = q^m + 1) : P ≤ N := by
  have hpow : q^m ≤ q^n := pow_le_pow_right₀ hq hm
  exact le_of_mul_le_mul_left (by linarith : (q+1)*P ≤ (q+1)*N) (by linarith)

theorem polyA {r : ℤ} (hr : 6 ≤ r) : 3*(r-1)*(r-2)*(3*r-2) < r^4 - r^3 + r^2 - r + 1 := by
  obtain ⟨x, rfl⟩ : ∃ x, r = x + 6 := ⟨r - 6, by ring⟩
  have hx : 0 ≤ x := by linarith
  nlinarith [pow_nonneg hx 2, pow_nonneg hx 3, pow_nonneg hx 4]

theorem polyB {q : ℤ} (hq : 17 ≤ q) :
    2*((3*q-4)*((q-1)*(3*q-1))) < q^4 - q^3 + q^2 - q + 1 := by
  obtain ⟨x, rfl⟩ : ∃ x, q = x + 17 := ⟨q - 17, by ring⟩
  have hx : 0 ≤ x := by linarith
  nlinarith [pow_nonneg hx 2, pow_nonneg hx 3, pow_nonneg hx 4]

theorem star {q r s S S' A Q R N N' : ℤ} (hq : 0 < q+1) (hr : 0 < r+1)
    (S0 : s*2+1 = s + 2*A) (S1 : S*q+1 = S + q*Q) (S2 : S'*r+1 = S' + r*R)
    (h1 : Q + 1 = (q+1)*N) (h1' : R + 1 = (r+1)*N')
    (eqn : s*S*S' = 2*((A+1)*(Q+1)*(R+1))) :
    s*(q*N-1)*(r*N'-1) = (s+3)*(q-1)*(r-1)*N*N' := by
  have hS : (q-1)*S = (q+1)*(q*N-1) := by linear_combination S1 + q*h1
  have hS' : (r-1)*S' = (r+1)*(r*N'-1) := by linear_combination S2 + r*h1'
  have eqn' : s*S*S' = (s+3)*((q+1)*N)*((r+1)*N') := by
    rw [← h1, ← h1']; linear_combination eqn - (Q+1)*(R+1)*S0
  have key : ((q+1)*(r+1)) * (s*(q*N-1)*(r*N'-1))
      = ((q+1)*(r+1)) * ((s+3)*(q-1)*(r-1)*N*N') := by
    linear_combination (q-1)*(r-1)*eqn' - s*((q+1)*(q*N-1))*hS' - s*((r-1)*S')*hS
  exact mul_left_cancel₀ (mul_pos hq hr).ne' key

theorem mbound {q r s N N' : ℤ} (hq : 5 ≤ q) (hr : 2 ≤ r) (hs : 0 ≤ s)
    (hN : q^2 - q + 1 ≤ N) (hN' : 1 ≤ N')
    (st : s*(q*N-1)*(r*N'-1) = (s+3)*(q-1)*(r-1)*N*N') : s ≤ 3*q - 3 := by
  by_contra hc
  have hc' : 3*q - 2 ≤ s := by omega
  have hN0 : 1 ≤ N := by nlinarith [mul_nonneg (sub_nonneg.2 hq) (sub_nonneg.2 hq)]
  have hqN : 0 ≤ q*N - 1 := by nlinarith [mul_nonneg (sub_nonneg.2 hq) (sub_nonneg.2 hN0)]
  have h3 : (s*(q*N-1)) * ((r-1)*N') ≤ ((s+3)*(q-1)*N) * ((r-1)*N') := by
    have : (s*(q*N-1)) * ((r-1)*N') ≤ (s*(q*N-1)) * (r*N'-1) :=
      mul_le_mul_of_nonneg_left (by linarith) (mul_nonneg hs hqN)
    linarith
  have h5 : s*(q*N-1) ≤ (s+3)*(q-1)*N :=
    le_of_mul_le_mul_right h3 (mul_pos (by linarith) (by linarith))
  nlinarith [mul_nonneg (sub_nonneg.2 hc') (sub_nonneg.2 hN0),
    mul_nonneg (sub_nonneg.2 hq) (sub_nonneg.2 hq)]

theorem caseA {q r s N N' E : ℤ} (hq : 5 ≤ q) (hqr : q < r) (hs : 0 < s)
    (hsle : s ≤ 3*q - 3) (hN : 1 ≤ N) (hN' : r^4 - r^3 + r^2 - r + 1 ≤ N')
    (h2 : q*N - 1 = (q-1)*E)
    (st : s*(q*N-1)*(r*N'-1) = (s+3)*(q-1)*(r-1)*N*N') : False := by
  have hP := polyA (r := r) (by linarith)
  have hP0 : 0 ≤ 3*(r-1)*(r-2)*(3*r-2) :=
    mul_nonneg (mul_nonneg (mul_nonneg (by norm_num) (by linarith)) (by linarith)) (by linarith)
  have hN'1 : 1 ≤ N' := by linarith
  obtain ⟨D, hD⟩ : ∃ D, D = (s+3)*(q+r-1) - 3*q*r := ⟨_, rfl⟩
  obtain ⟨Γ, hΓ⟩ : ∃ Γ, Γ = D*N' - q*s := ⟨_, rfl⟩
  obtain ⟨G', hG'⟩ : ∃ G', G' = r*s*E - (s+3)*(r-1)*N := ⟨_, rfl⟩
  have e3 : (q-1)*G' = D*N - r*s := by rw [hG', hD]; linear_combination (-(r*s)) * h2
  have e1 : N * Γ = s*(r*N'-1) := by rw [hΓ, hD]; linear_combination st
  have e2 : N' * ((q-1)*G') = s*(q*N-1) := by rw [e3, hD]; linear_combination st
  have e4 : Γ * ((q-1)*G') = s*(s+3)*(q-1)*(r-1) := by
    rw [e3, hΓ, hD]; linear_combination ((s+3)*(q+r-1) - 3*q*r) * st
  have hrN' : 0 < r*N' - 1 := by nlinarith [mul_nonneg (sub_nonneg.2 hqr.le) (sub_nonneg.2 hN'1)]
  have hqN : 0 < q*N - 1 := by nlinarith [mul_nonneg (sub_nonneg.2 hq) (sub_nonneg.2 hN)]
  have hΓpos : 0 < Γ :=
    (pos_iff_pos_of_mul_pos (by rw [e1]; exact mul_pos hs hrN')).1 (by linarith)
  have hG'pos : 0 < G' := by
    have h' : 0 < (q-1)*G' :=
      (pos_iff_pos_of_mul_pos (by rw [e2]; exact mul_pos hs hqN)).1 (by linarith)
    exact (pos_iff_pos_of_mul_pos h').1 (by linarith)
  have hΓle : Γ ≤ s*(s+3)*(r-1) := by
    have h : Γ * (q-1) ≤ (s*(s+3)*(r-1)) * (q-1) := by
      have h0 : q - 1 ≤ (q-1)*G' := by
        nlinarith [mul_nonneg (by linarith : (0:ℤ) ≤ q - 1) (by linarith : (0:ℤ) ≤ G' - 1)]
      have := mul_le_mul_of_nonneg_left h0 hΓpos.le
      linarith [e4]
    exact le_of_mul_le_mul_right h (by linarith)
  have hDN : D * N' = q*s + Γ := by rw [hΓ]; ring
  have hDpos : 0 < D :=
    (pos_iff_pos_of_mul_pos (by rw [hDN]; nlinarith [mul_pos (by linarith : (0:ℤ) < q) hs])).2
      (by linarith)
  have h6 : N' ≤ q*s + s*(s+3)*(r-1) := by
    have : N' ≤ D * N' := by
      nlinarith [mul_nonneg (by linarith : (0:ℤ) ≤ D - 1) (by linarith : (0:ℤ) ≤ N')]
    linarith
  have h7 : s*(s+3) ≤ (3*q-3)*(3*q) := mul_le_mul hsle (by linarith) (by linarith) (by linarith)
  have h8 : q*s ≤ q*(3*q-3) := mul_le_mul_of_nonneg_left hsle (by linarith)
  have h9 : s*(s+3)*(r-1) ≤ (3*q-3)*(3*q)*(r-1) := mul_le_mul_of_nonneg_right h7 (by linarith)
  have h10 : q*(q-1) ≤ (r-1)*(r-2) :=
    mul_le_mul (by linarith) (by linarith) (by linarith) (by linarith)
  have h11 : (q*(q-1))*(3*(3*r-2)) ≤ ((r-1)*(r-2))*(3*(3*r-2)) :=
    mul_le_mul_of_nonneg_right h10 (by linarith)
  linarith

theorem caseP {q r s A u v : ℤ} {a : ℕ} (ha : 1 ≤ a) (hA : A = 2^a) (hu : q = 2*u+1)
    (hv : r = 2*v+1) (S0 : s*2+1 = s + 2*A)
    (e1 : s*(q^2+1)*(r^2+1) = (s+3)*(q^2-q+1)*(r^2-r+1)) : False := by
  have hodd : Odd ((A+1) * (q*(q-1)+1) * (r*(r-1)+1)) := by
    have hA' : Odd (A+1) := by
      rw [hA]; exact (Int.even_pow.2 ⟨even_two, by omega⟩).add_one
    exact (hA'.mul (Int.even_mul_pred_self q).add_one).mul (Int.even_mul_pred_self r).add_one
  have e2' : 2 * ((A+1) * (q*(q-1)+1) * (r*(r-1)+1))
      = 2 * (2 * (s*(2*u^2+2*u+1)*(2*v^2+2*v+1))) := by
    subst hu hv
    linear_combination (-1 : ℤ) * e1
      - ((2*u+1)*((2*u+1)-1)+1)*((2*v+1)*((2*v+1)-1)+1) * S0
  rw [mul_left_cancel₀ two_ne_zero e2'] at hodd
  exact Int.not_odd_iff_even.2 (even_two_mul _) hodd

theorem caseB {q r s N : ℤ} (hq : 5 ≤ q) (hqr : q < r) (hs : 7 ≤ s) (hsle : s ≤ 3*q - 3)
    (hpar : s ≠ 3*q - 3) (hN : q^4 - q^3 + q^2 - q + 1 ≤ N)
    (hsmall : q < 17 → q = 5 ∨ q = 7 ∨ q = 11 ∨ q = 13)
    (hs3 : s ≤ 36 → s = 7 ∨ s = 15 ∨ s = 31)
    (club : s*(q*N-1)*(r^2+1) = (s+3)*(q-1)*N*(r^2-r+1)) : False := by
  have ht : 1 ≤ 3*q - 3 - s := by omega
  have hN5 : 1 ≤ q^4 - q^3 + q^2 - q + 1 := by
    nlinarith [mul_nonneg (pow_nonneg (by linarith : (0:ℤ) ≤ q) 3) (by linarith : (0:ℤ) ≤ q - 1),
      mul_nonneg (by linarith : (0:ℤ) ≤ q) (by linarith : (0:ℤ) ≤ q - 1)]
  have hN50 : 0 ≤ q^4 - q^3 + q^2 - q + 1 := by linarith
  have hN0 : 0 < N := by linarith
  have hr0 : 0 < r := by linarith
  have hsr : 0 ≤ s*(r^2+1) := by positivity
  obtain ⟨G, hG⟩ : ∃ G, G = (q-1)*(s+3)*r - (3*q-3-s)*(r^2+1) := ⟨_, rfl⟩
  have hNG : N * G = s*(r^2+1) := by rw [hG]; linear_combination club
  have hGpos : 0 < G :=
    (pos_iff_pos_of_mul_pos (by rw [hNG]; positivity)).1 hN0
  have F1 : (3*q-3-s)*r + 1 ≤ (q-1)*(s+3) := by
    by_contra h
    have h' : (q-1)*(s+3) ≤ (3*q-3-s)*r := Int.lt_add_one_iff.1 (not_le.1 h)
    nlinarith [mul_nonneg hr0.le (sub_nonneg.2 h')]
  have F3 : q^4 - q^3 + q^2 - q + 1 ≤ s*(r^2+1) := by
    have : N ≤ N * G := by
      nlinarith [mul_nonneg hN0.le (by linarith : (0:ℤ) ≤ G - 1)]
    linarith
  have F2 : (q^4 - q^3 + q^2 - q + 1)*(r - (3*q-3-s)) ≤ s*(r^2+1) := by
    rcases le_or_gt r (3*q-3-s) with h | h
    · nlinarith [mul_nonneg hN50 (sub_nonneg.2 h)]
    · have a1 : (q^4 - q^3 + q^2 - q + 1)*(r - (3*q-3-s)) ≤ N*(r - (3*q-3-s)) :=
        mul_le_mul_of_nonneg_right hN (by linarith)
      have a2 : r - (3*q-3-s) ≤ G := by
        nlinarith [mul_nonneg hr0.le (sub_nonneg.2 F1)]
      have a3 := mul_le_mul_of_nonneg_left a2 hN0.le
      linarith
  rcases lt_or_ge q 17 with hlt | hge
  · have hprod : 0 ≤ (r - (q+1)) * ((q-1)*(s+3) - 1 - (3*q-3-s)*r) :=
      mul_nonneg (by linarith) (by linarith)
    rcases hsmall hlt with rfl | rfl | rfl | rfl <;>
      (rcases hs3 (by linarith) with rfl | rfl | rfl <;> nlinarith [F1, F2, hprod])
  · have hP := polyB hge
    have hs4 : s ≤ 3*q - 4 := by omega
    have hK0 : 0 ≤ (q-1)*(s+3) := mul_nonneg (by linarith) (by linarith)
    have hK : (q-1)*(s+3) ≤ (q-1)*(3*q-1) :=
      mul_le_mul_of_nonneg_left (by linarith) (by linarith)
    have hsK : s*((q-1)*(s+3)) ≤ (3*q-4)*((q-1)*(3*q-1)) :=
      mul_le_mul hs4 hK hK0 (by linarith)
    rcases lt_or_ge r (2*(3*q-3-s)) with h | h
    · have b1 : r^2 + 1 ≤ 2*((q-1)*(s+3)) := by
        nlinarith [mul_nonneg hr0.le (by linarith : (0:ℤ) ≤ 2*(3*q-3-s) - 1 - r)]
      have b2 := mul_le_mul_of_nonneg_left b1 (by linarith : (0:ℤ) ≤ s)
      linarith
    · have c0 : r ≤ (3*q-3-s)*r := by
        nlinarith [mul_nonneg (by linarith : (0:ℤ) ≤ 3*q-3-s - 1) hr0.le]
      have c1 : r^2 + 1 ≤ r*((q-1)*(s+3)) := by
        linarith [mul_nonneg hr0.le (by linarith : (0:ℤ) ≤ (q-1)*(s+3) - 1 - r)]
      have c2 : (q^4 - q^3 + q^2 - q + 1) * r ≤ 2*(s*(r^2+1)) := by
        linarith [mul_nonneg hN50 (sub_nonneg.2 h)]
      have c3 := mul_le_mul_of_nonneg_left c1 (by linarith : (0:ℤ) ≤ s)
      have c4 : (2*(s*((q-1)*(s+3))))*r < (q^4 - q^3 + q^2 - q + 1)*r :=
        mul_lt_mul_of_pos_right (by linarith) hr0
      linarith

theorem core {a k l : ℕ} {q r s S S' : ℤ} (hq5 : 5 ≤ q) (hqr : q < r) (ha : 2 ≤ a)
    (hk : 1 ≤ k) (hl : 1 ≤ l) (hqodd : ∃ u, q = 2*u+1) (hrodd : ∃ v, r = 2*v+1)
    (hsmall : q < 17 → q = 5 ∨ q = 7 ∨ q = 11 ∨ q = 13)
    (S0 : s*2+1 = s + 2*2^a) (S1 : S*q+1 = S + q*q^(2*k+1))
    (S2 : S'*r+1 = S' + r*r^(2*l+1))
    (eqn : s*S*S' = 2*((2^a+1)*(q^(2*k+1)+1)*(r^(2*l+1)+1))) : False := by
  obtain ⟨N, E, h1, h2⟩ := oddpow q k
  obtain ⟨N', E', h1', -⟩ := oddpow r l
  have hA4 : (4:ℤ) ≤ 2^a := by
    have := pow_le_pow_right₀ (by norm_num : (1:ℤ) ≤ 2) ha
    norm_num at this
    exact this
  have hs7 : 7 ≤ s := by linarith
  have st := star (by linarith) (by linarith) S0 S1 S2 h1 h1' eqn
  have hNl : q^2 - q + 1 ≤ N :=
    nlow (by linarith) h1 (show 3 ≤ 2*k+1 by omega) (by ring)
  have hN'l : r^2 - r + 1 ≤ N' :=
    nlow (by linarith) h1' (show 3 ≤ 2*l+1 by omega) (by ring)
  have hN1 : 1 ≤ N := by
    nlinarith [mul_nonneg (by linarith : (0:ℤ) ≤ q) (by linarith : (0:ℤ) ≤ q - 1)]
  have hN'1 : 1 ≤ N' := by
    nlinarith [mul_nonneg (by linarith : (0:ℤ) ≤ r) (by linarith : (0:ℤ) ≤ r - 1)]
  have hsle := mbound hq5 (by linarith) (by linarith) hNl hN'1 st
  rcases Nat.lt_or_ge l 2 with hl2 | hl2
  · obtain rfl : l = 1 := by omega
    have hN'e : N' = r^2 - r + 1 := by
      have : (r+1)*N' = (r+1)*(r^2-r+1) := by linear_combination (-1 : ℤ) * h1'
      exact mul_left_cancel₀ (by linarith) this
    subst hN'e
    have club : s*(q*N-1)*(r^2+1) = (s+3)*(q-1)*N*(r^2-r+1) := by
      have : (r-1) * (s*(q*N-1)*(r^2+1)) = (r-1) * ((s+3)*(q-1)*N*(r^2-r+1)) := by
        linear_combination st
      exact mul_left_cancel₀ (by linarith) this
    rcases Nat.lt_or_ge k 2 with hk2 | hk2
    · obtain rfl : k = 1 := by omega
      have hNe : N = q^2 - q + 1 := by
        have : (q+1)*N = (q+1)*(q^2-q+1) := by linear_combination (-1 : ℤ) * h1
        exact mul_left_cancel₀ (by linarith) this
      subst hNe
      have e1 : s*(q^2+1)*(r^2+1) = (s+3)*(q^2-q+1)*(r^2-r+1) := by
        have : (q-1) * (s*(q^2+1)*(r^2+1)) = (q-1) * ((s+3)*(q^2-q+1)*(r^2-r+1)) := by
          linear_combination club
        exact mul_left_cancel₀ (by linarith) this
      obtain ⟨u, hu⟩ := hqodd
      obtain ⟨v, hv⟩ := hrodd
      exact caseP (by omega : 1 ≤ a) rfl hu hv S0 e1
    · have hN5 : q^4 - q^3 + q^2 - q + 1 ≤ N :=
        nlow (by linarith) h1 (show 5 ≤ 2*k+1 by omega) (by ring)
      refine caseB hq5 hqr hs7 hsle ?_ hN5 hsmall ?_ club
      · obtain ⟨u, hu⟩ := hqodd
        intro h
        omega
      · intro h36
        rcases Nat.lt_or_ge a 5 with h5 | h5
        · interval_cases a <;> norm_num at S0 <;> omega
        · have := pow_le_pow_right₀ (by norm_num : (1:ℤ) ≤ 2) h5
          norm_num at this
          linarith
  · have hN'5 : r^4 - r^3 + r^2 - r + 1 ≤ N' :=
      nlow (by linarith) h1' (show 5 ≤ 2*l+1 by omega) (by ring)
    exact caseA hq5 hqr (by linarith) hsle hN1 hN'5 h2 st

end OeisA63880ThreeOdd

theorem OMA.solution : OMA.R_OeisA63880_unique_primitive_108_R1_H1_R1.H1 := by
  intro a b c q r hq hr hq5 hqr ha hb hc hbo hco eqn
  obtain ⟨k, rfl⟩ := hbo
  obtain ⟨l, rfl⟩ := hco
  have S0 := OMA.R_OeisA63880_unique_primitive_108_R1.sigma_geom (a := a) Nat.prime_two
  have S1 := OMA.R_OeisA63880_unique_primitive_108_R1.sigma_geom (a := 2*k+1) hq
  have S2 := OMA.R_OeisA63880_unique_primitive_108_R1.sigma_geom (a := 2*l+1) hr
  have hqo : ∃ u : ℤ, (q:ℤ) = 2*u+1 := by
    obtain ⟨u, hu⟩ := hq.odd_of_ne_two (by omega)
    exact ⟨u, by omega⟩
  have hro : ∃ v : ℤ, (r:ℤ) = 2*v+1 := by
    obtain ⟨v, hv⟩ := hr.odd_of_ne_two (by omega)
    exact ⟨v, by omega⟩
  have hsm : (q:ℤ) < 17 → (q:ℤ) = 5 ∨ (q:ℤ) = 7 ∨ (q:ℤ) = 11 ∨ (q:ℤ) = 13 := by
    intro h
    have h' : q < 17 := by omega
    have : q = 5 ∨ q = 7 ∨ q = 11 ∨ q = 13 := by
      interval_cases q <;> first | omega | exact absurd hq (by norm_num)
    omega
  generalize σ 1 (2^a) = s at *
  generalize σ 1 (q^(2*k+1)) = S at *
  generalize σ 1 (r^(2*l+1)) = S' at *
  zify at S0 S1 S2 eqn
  exact OeisA63880ThreeOdd.core (by omega) (by omega) ha (by omega) (by omega) hqo hro hsm
    S0 S1 S2 eqn
