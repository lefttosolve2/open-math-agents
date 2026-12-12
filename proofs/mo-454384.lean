import OMAStatements.S_mo_454384
import Mathlib

/-!
Part 1 is a comparison of maxima.  Part 2 uses the factorisation
`Δ₀(-3, 2 + p^m) = 27 p^m (4 + p^m)` and Euclid's lemma (the hypothesis
`isPrime p`) to see that `p ≥ 5` divides neither `27 (4 + p^m)` nor `2^8 3^6`.
Part 3 is the ultrametric principle: if `p^M ∣ y - x` with `M > v_p(x)` then
`v_p(y) = v_p(x)`; the differences are explicit multiples of `p^M`.
Part 4 consists of polynomial identities and inequalities, plus an induction
for the product bound.
-/

open OMA.S_mo_454384 in
theorem OMA.solution : type_of% @OMA.S_mo_454384.main := by
  have L : ∀ (p : ℕ) (x y : ℤ) (d M : ℕ), hasPadicVal p x d → d + 1 ≤ M →
      (p : ℤ) ^ M ∣ y - x → hasPadicVal p y d := by
    intro p x y d M hx hM hdiv
    obtain ⟨hx1, hx2⟩ := hx
    have h1 : (p : ℤ) ^ (d + 1) ∣ y - x := dvd_trans (pow_dvd_pow _ hM) hdiv
    have h0 : (p : ℤ) ^ d ∣ y - x := dvd_trans (pow_dvd_pow _ (Nat.le_succ d)) h1
    refine ⟨?_, ?_⟩
    · have e : x + (y - x) = y := by ring
      rw [← e]
      exact dvd_add hx1 h0
    · intro h
      apply hx2
      have e : y - (y - x) = x := by ring
      rw [← e]
      exact dvd_sub h h1
  refine ⟨?_, ?_, ?_, ⟨?_, ?_, ?_, ?_⟩⟩
  · intro i vN vD h
    exact ⟨max_le (le_max_of_le_left (by omega)) (le_max_of_le_right (by norm_num)),
      fun c hc => le_max_of_le_right hc⟩
  · intro p hpr h5 m hm
    obtain ⟨hp2, hE⟩ := hpr
    have hp0 : (0 : ℤ) < (p : ℤ) := by exact_mod_cast (by omega : 0 < p)
    have hP : (0 : ℤ) < (p : ℤ) ^ m := pow_pos hp0 m
    have hpow : ∀ (a n : ℕ), p ∣ a ^ n → p ∣ a := by
      intro a n
      induction n with
      | zero =>
        intro h
        exfalso
        rw [pow_zero] at h
        have := Nat.le_of_dvd Nat.one_pos h
        omega
      | succ n ih =>
        intro h
        rw [pow_succ] at h
        rcases hE _ _ h with h1 | h1
        · exact ih h1
        · exact h1
    have h3 : ¬ p ∣ 3 := by
      intro h
      have := Nat.le_of_dvd (by norm_num) h
      omega
    have h2' : ¬ p ∣ 2 := by
      intro h
      have := Nat.le_of_dvd (by norm_num) h
      omega
    have e1 : weierstrassDisc (-3) (2 + (p : ℤ) ^ m) =
        27 * (p : ℤ) ^ m * (4 + (p : ℤ) ^ m) := by
      unfold weierstrassDisc
      ring
    refine ⟨e1, ?_, ?_, ?_, ?_⟩
    · rw [e1]
      exact ne_of_gt (mul_pos (mul_pos (by norm_num) hP) (by linarith))
    · rw [e1]
      refine ⟨⟨27 * (4 + (p : ℤ) ^ m), by ring⟩, ?_⟩
      intro h
      have e2 : (27 : ℤ) * (p : ℤ) ^ m * (4 + (p : ℤ) ^ m) =
          (p : ℤ) ^ m * (((27 * (4 + p ^ m) : ℕ)) : ℤ) := by
        push_cast
        ring
      rw [e2, pow_succ] at h
      have h' := (mul_dvd_mul_iff_left (ne_of_gt hP)).mp h
      have h'' : p ∣ 27 * (4 + p ^ m) := by exact_mod_cast h'
      rcases hE _ _ h'' with h4 | h4
      · have e3 : (3 : ℕ) ^ 3 = 27 := by norm_num
        exact h3 (hpow 3 3 (by rw [e3]; exact h4))
      · have h4z : (p : ℤ) ∣ 4 + (p : ℤ) ^ m := by exact_mod_cast h4
        have h4' : (p : ℤ) ∣ 4 :=
          (dvd_add_left (dvd_pow_self (p : ℤ) (by omega))).mp h4z
        have := Int.le_of_dvd (by norm_num) h4'
        omega
    · refine ⟨by rw [pow_zero]; exact one_dvd _, ?_⟩
      intro h
      have e4 : jNum (-3) = -(((2 ^ 8 * 3 ^ 6 : ℕ)) : ℤ) := by
        unfold jNum
        norm_num
      rw [e4, dvd_neg, zero_add, pow_one] at h
      have h'' : p ∣ 2 ^ 8 * 3 ^ 6 := by exact_mod_cast h
      rcases hE _ _ h'' with h4 | h4
      · exact h2' (hpow 2 8 h4)
      · exact h3 (hpow 3 6 h4)
    · show max ((m : ℤ) - ((0 : ℕ) : ℤ)) 1 = (m : ℤ)
      rw [Nat.cast_zero, sub_zero]
      exact max_eq_left (by exact_mod_cast hm)
  · intro p a0 b0 u v d r M
    refine ⟨?_, ?_⟩
    · intro hd hr hdM hrM
      exact ⟨L p _ _ d M hd hdM
          ⟨4 * (3 * a0 ^ 2 * u + 3 * a0 * (p : ℤ) ^ M * u ^ 2 + ((p : ℤ) ^ M) ^ 2 * u ^ 3) +
            27 * (2 * b0 * v + (p : ℤ) ^ M * v ^ 2), by unfold weierstrassDisc; ring⟩,
        L p _ _ r M hr hrM
          ⟨6912 * (3 * a0 ^ 2 * u + 3 * a0 * (p : ℤ) ^ M * u ^ 2 + ((p : ℤ) ^ M) ^ 2 * u ^ 3),
            by unfold jNum; ring⟩⟩
    · intro hd hdM
      refine ⟨L p _ _ d M hd hdM
          ⟨4 * ((p : ℤ) ^ M) ^ 2 * u ^ 3 + 27 * (2 * b0 * v + (p : ℤ) ^ M * v ^ 2),
            by unfold weierstrassDisc; ring⟩, ?_, by omega⟩
      rw [pow_mul']
      exact ⟨6912 * u ^ 3, by unfold jNum; ring⟩
  · intro m11 m12 m22 h11 hdet
    unfold monodromyDet2 at hdet
    unfold monodromyDet2
    have h22 : 0 < m22 := by
      by_contra h
      rw [not_lt] at h
      nlinarith [sq_nonneg m12, mul_nonneg (le_of_lt h11) (neg_nonneg.mpr h)]
    refine ⟨h22, by linarith, by linarith [sq_nonneg m12], ?_, ?_⟩
    · constructor
      · intro h
        have h0 : m12 ^ 2 = 0 := by linarith
        exact (pow_eq_zero_iff two_ne_zero).mp h0
      · intro h
        rw [h]
        ring
    · intro B h1 h2
      nlinarith [sq_nonneg m12,
        mul_le_mul h1 h2 (le_of_lt h22) (by linarith : (0 : ℤ) ≤ B)]
  · intro m11 m12 m22 u11 u12 u21 u22 h
    unfold monodromyDet2 cong11 cong12 cong22
    rcases h with h | h
    · linear_combination ((u11 * u22 - u12 * u21) + 1) * (m11 * m22 - m12 ^ 2) * h
    · linear_combination ((u11 * u22 - u12 * u21) - 1) * (m11 * m22 - m12 ^ 2) * h
  · intro m hm
    have hmm : 0 < m * m := mul_pos (by linarith) (by linarith)
    simp only [monodromyDet2]
    refine ⟨by ring, by ring, by linarith, by linarith, fun h => ?_⟩
    nlinarith [mul_pos (by linarith : (0 : ℤ) < m - 1) (by linarith : (0 : ℤ) < m - 1)]
  · intro g B f hB
    induction g with
    | zero =>
      intro _
      exact ⟨le_refl 1, by rw [pow_zero]; exact le_refl 1, by rw [pow_zero]; rfl⟩
    | succ g ih =>
      intro hf
      obtain ⟨a, b, c⟩ := ih (fun k hk => hf k (Nat.lt_succ_of_lt hk))
      obtain ⟨f1, f2⟩ := hf g (Nat.lt_succ_self g)
      show 1 ≤ prodNat f g * f g ∧ prodNat f g * f g ≤ B ^ (g + 1) ∧
        prodNat (fun _ => B) g * B = B ^ (g + 1)
      rw [pow_succ, c]
      exact ⟨Nat.mul_pos a f1, Nat.mul_le_mul b f2, rfl⟩
