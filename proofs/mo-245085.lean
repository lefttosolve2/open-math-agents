import OMAStatements.S_mo_245085
import Mathlib

open Polynomial

private theorem refl_mono {k : Type} [Field k] (N e : ℕ) (c : k) (h : e ≤ N) :
    reflect N (C c * X ^ e) = C c * X ^ (N - e) := by
  rw [reflect_C_mul_X_pow, revAt_le h]

theorem OMA.solution : type_of% @OMA.S_mo_245085.main := by
  intro p m n k _ _ hp hm hn h2n b hb0 hb1 hbm1 ⟨g, hg⟩
  obtain ⟨j, rfl⟩ : ∃ j, n = j + 1 := ⟨n - 1, by omega⟩
  have hj : (2 * (j : k) + 1) = 0 := by
    have : ((2 * (j + 1) : ℕ) : k) = ((p ^ m + 1 : ℕ) : k) := by rw [hn]
    push_cast at this
    rw [CharP.cast_eq_zero k p, zero_pow (by omega), zero_add] at this
    linear_combination this
  have h2 : (2 : k) ≠ 0 := by
    intro h
    have : ((2 : ℕ) : k) = 0 := by exact_mod_cast h
    rw [CharP.cast_eq_zero_iff k p] at this
    have hp2 : p = 2 := (Nat.prime_dvd_prime_iff_eq hp Nat.prime_two).1 this
    subst hp2
    have : (2 : ℕ) ∣ 2 ^ m := dvd_pow_self 2 (by omega)
    omega
  set T : ℕ → k → k[X] := fun e c => C c * X ^ e with hT
  clear_value T
  set P : k[X] := T 0 1 + T 1 (-1) + T (j + 1) (2 * b) + T (j + 2) (-(2 * b)) + T (2 * j + 1) (-(b ^ 2))
    + T (2 * j + 2) (2 * b ^ 2) + T (2 * j + 3) (-(b ^ 2)) + T (3 * j + 2) (-(2 * b))
    + T (3 * j + 3) (2 * b) + T (4 * j + 3) (-1) + T (4 * j + 4) 1 with hP
  have hFP : (1 - X + C (2 * b) * X ^ (j + 1) - C (2 * b) * X ^ (j + 1 + 1) - C (b ^ 2) * X ^ (2 * (j + 1) - 1)
      + C (2 * b ^ 2) * X ^ (2 * (j + 1)) - C (b ^ 2) * X ^ (2 * (j + 1) + 1) - C (2 * b) * X ^ (3 * (j + 1) - 1)
      + C (2 * b) * X ^ (3 * (j + 1)) - X ^ (4 * (j + 1) - 1) + X ^ (4 * (j + 1)) : k[X]) = P := by
    have e1 : 2 * (j + 1) - 1 = 2 * j + 1 := by omega
    have e2 : 3 * (j + 1) - 1 = 3 * j + 2 := by omega
    have e3 : 4 * (j + 1) - 1 = 4 * j + 3 := by omega
    rw [e1, e2, e3]
    simp only [hP, hT, map_neg, map_one, pow_zero, pow_one, mul_one]
    ring
  rw [hFP] at hg
  have hPdeg : P.natDegree ≤ 4 * j + 4 := by
    have hTd : ∀ e (c : k), e ≤ 4 * j + 4 → (T e c).natDegree ≤ 4 * j + 4 :=
      fun e c he => by rw [hT]; exact (natDegree_C_mul_X_pow_le c e).trans he
    have hadd : ∀ p q : k[X], p.natDegree ≤ 4 * j + 4 → q.natDegree ≤ 4 * j + 4 →
        (p + q).natDegree ≤ 4 * j + 4 :=
      fun p q hp hq => (natDegree_add_le p q).trans (max_le hp hq)
    rw [hP]
    refine hadd _ _ (hadd _ _ (hadd _ _ (hadd _ _ (hadd _ _ (hadd _ _ (hadd _ _ (hadd _ _ (hadd _ _ (hadd _ _ (hTd _ _ ?_) (hTd _ _ ?_)) (hTd _ _ ?_)) (hTd _ _ ?_)) (hTd _ _ ?_)) (hTd _ _ ?_)) (hTd _ _ ?_)) (hTd _ _ ?_)) (hTd _ _ ?_)) (hTd _ _ ?_)) (hTd _ _ ?_)
    all_goals omega
  have hPrefl : reflect (4 * j + 4) P = P := by
    have r : ∀ e (c : k), e ≤ 4 * j + 4 → reflect (4 * j + 4) (T e c) = T (4 * j + 4 - e) c :=
      fun e c he => by rw [hT]; exact refl_mono _ _ _ he
    rw [hP]
    simp only [reflect_add]
    rw [r _ _ (by omega), r _ _ (by omega), r _ _ (by omega), r _ _ (by omega), r _ _ (by omega),
      r _ _ (by omega), r _ _ (by omega), r _ _ (by omega), r _ _ (by omega), r _ _ (by omega),
      r _ _ (by omega)]
    rw [show 4 * j + 4 - 0 = 4 * j + 4 by omega, show 4 * j + 4 - 1 = 4 * j + 3 by omega,
      show 4 * j + 4 - (j + 1) = 3 * j + 3 by omega, show 4 * j + 4 - (j + 2) = 3 * j + 2 by omega,
      show 4 * j + 4 - (2 * j + 1) = 2 * j + 3 by omega, show 4 * j + 4 - (2 * j + 2) = 2 * j + 2 by omega,
      show 4 * j + 4 - (2 * j + 3) = 2 * j + 1 by omega, show 4 * j + 4 - (3 * j + 2) = j + 2 by omega,
      show 4 * j + 4 - (3 * j + 3) = j + 1 by omega, show 4 * j + 4 - (4 * j + 3) = 1 by omega,
      show 4 * j + 4 - (4 * j + 4) = 0 by omega]
    abel
  have hgdeg : g.natDegree ≤ 2 * j + 2 := by
    have := hg ▸ hPdeg
    rw [natDegree_pow] at this; omega
  have hrefl : reflect (4 * j + 4) (g ^ 2) = reflect (2 * j + 2) g ^ 2 := by
    rw [sq, sq, show 4 * j + 4 = (2 * j + 2) + (2 * j + 2) by ring]
    exact reflect_mul g g hgdeg hgdeg
  have hGG : reflect (2 * j + 2) g ^ 2 = g ^ 2 := by rw [← hrefl, ← hg, hPrefl]
  have hP1 : P.eval 1 = 0 := by
    simp only [hP, hT, eval_add, eval_mul, eval_C, eval_pow, eval_X, one_pow, mul_one]; ring
  have hg1 : g.eval 1 = 0 := by
    have : g.eval 1 ^ 2 = 0 := by rw [← eval_pow, ← hg, hP1]
    exact pow_eq_zero_iff (by norm_num) |>.1 this
  rcases sq_eq_sq_iff_eq_or_eq_neg.1 hGG with hpal | hanti
  · -- palindromic case: `(X - 1)^2 ∣ g`, so `P''(1) = 0`
    have hroot : IsRoot g 1 := hg1
    set h := g /ₘ (X - C 1) with hh
    have hgh : (X - C 1) * h = g := mul_divByMonic_eq_iff_isRoot.2 hroot
    have hhdeg : h.natDegree ≤ 2 * j + 1 := by
      rw [hh, natDegree_divByMonic g (monic_X_sub_C 1), natDegree_X_sub_C]; omega
    have hXdeg : (X - C (1 : k)).natDegree ≤ 1 := by rw [natDegree_X_sub_C]
    have hrX : reflect 1 (X - C (1 : k)) = 1 - X := by
      have : (X - C (1 : k)) = C 1 * X ^ 1 - C 1 * X ^ 0 := by simp
      rw [this, reflect_sub, refl_mono _ _ _ (by norm_num), refl_mono _ _ _ (by norm_num)]
      simp
    have hrg : reflect (2 * j + 2) g = (1 - X) * reflect (2 * j + 1) h := by
      rw [← hgh, show 2 * j + 2 = 1 + (2 * j + 1) by ring, reflect_mul _ _ hXdeg hhdeg, hrX]
    have hH : reflect (2 * j + 1) h = -h := by
      have h0 : (X - C (1 : k)) * (reflect (2 * j + 1) h + h) = 0 := by
        have := hpal; rw [hrg, ← hgh, C_1] at this
        rw [C_1]
        linear_combination (-1 : k[X]) * this
      rcases mul_eq_zero.1 h0 with h0 | h0
      · exact absurd h0 (X_sub_C_ne_zero 1)
      · exact eq_neg_of_add_eq_zero_left h0
    have hh1 : h.eval 1 = 0 := by
      have := @eval₂_reflect_mul_pow k _ k _ (RingHom.id k) (1 : k) invertibleOne (2 * j + 1) h hhdeg
      simp only [hH, invOf_eq_inv, inv_one, one_pow, mul_one] at this
      change eval 1 (-h) = eval 1 h at this
      rw [eval_neg] at this
      have : 2 * h.eval 1 = 0 := by linear_combination -this
      exact (mul_eq_zero.1 this).resolve_left h2
    set h₂ := h /ₘ (X - C 1) with hh₂
    have hhh : (X - C 1) * h₂ = h := mul_divByMonic_eq_iff_isRoot.2 hh1
    have hPw : P = (X - C 1) ^ 2 * ((X - C 1) ^ 2 * h₂ ^ 2) := by
      rw [hg, ← hgh, ← hhh]; ring
    have hD0 : (derivative (derivative P)).eval 1 = 0 := by
      rw [hPw]
      simp [derivative_mul, derivative_pow]
    have hD : (derivative (derivative P)).eval 1 = 2 - 2 * b ^ 2 := by
      simp only [hP, hT, derivative_add, derivative_C_mul_X_pow, eval_add, eval_C, eval_mul,
        eval_pow, eval_X, one_pow, mul_one]
      simp only [show j + 1 - 1 = j by omega, show j + 2 - 1 = j + 1 by omega,
        show 2 * j + 1 - 1 = 2 * j by omega, show 2 * j + 2 - 1 = 2 * j + 1 by omega,
        show 2 * j + 3 - 1 = 2 * j + 2 by omega, show 3 * j + 2 - 1 = 3 * j + 1 by omega,
        show 3 * j + 3 - 1 = 3 * j + 2 by omega, show 4 * j + 3 - 1 = 4 * j + 2 by omega,
        show 4 * j + 4 - 1 = 4 * j + 3 by omega, show 0 - 1 = 0 by omega, show 1 - 1 = 0 by omega]
      push_cast
      linear_combination (4 * b + 4) * hj
    rw [hD] at hD0
    have : 2 * ((1 - b) * (1 + b)) = 0 := by linear_combination hD0
    rcases mul_eq_zero.1 ((mul_eq_zero.1 this).resolve_left h2) with h' | h'
    · exact hb1 (by linear_combination -h')
    · exact hbm1 (by linear_combination h')
  · -- anti-palindromic case: `g(-1) = 0`, but `P(-1) = 4(1 - (-1)^j b)^2 ≠ 0`
    have hgm1 : g.eval (-1) = 0 := by
      have := @eval₂_reflect_mul_pow k _ k _ (RingHom.id k) (-1 : k)
        (invertibleOfNonzero (by norm_num)) (2 * j + 2) g hgdeg
      simp only [hanti, invOf_eq_inv, inv_neg, inv_one,
        (Even.neg_one_pow ⟨j + 1, by ring⟩ : (-1 : k) ^ (2 * j + 2) = 1), mul_one] at this
      change eval (-1) (-g) = eval (-1) g at this
      rw [eval_neg] at this
      have : 2 * g.eval (-1) = 0 := by linear_combination -this
      exact (mul_eq_zero.1 this).resolve_left h2
    have hPm1 : P.eval (-1) = 0 := by rw [hg, eval_pow, hgm1]; ring
    rcases neg_one_pow_eq_or k j with hε | hε
    · have : P.eval (-1) = 4 * (1 - b) ^ 2 := by
        simp only [hP, hT, eval_add, eval_mul, eval_C, eval_pow, eval_X, pow_add, pow_mul', hε]
        ring
      rw [this] at hPm1
      have : (2 * (1 - b)) ^ 2 = 0 := by linear_combination hPm1
      have := pow_eq_zero_iff (n := 2) (by norm_num) |>.1 this
      exact hb1 (by linear_combination -((mul_eq_zero.1 this).resolve_left h2))
    · have : P.eval (-1) = 4 * (1 + b) ^ 2 := by
        simp only [hP, hT, eval_add, eval_mul, eval_C, eval_pow, eval_X, pow_add, pow_mul', hε]
        ring
      rw [this] at hPm1
      have : (2 * (1 + b)) ^ 2 = 0 := by linear_combination hPm1
      have := pow_eq_zero_iff (n := 2) (by norm_num) |>.1 this
      exact hbm1 (by linear_combination ((mul_eq_zero.1 this).resolve_left h2))
