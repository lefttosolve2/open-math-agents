import OMAStatements.S_oeis_a283507
import Mathlib

/-!
# Proof of OEIS A283507

We prove the generating function, closed form, and linear recurrence for A283507 by showing that
the two-dimensional von Neumann outer-totalistic cellular automaton with Wolfram code 641
becomes an exact period-2 oscillator from step 2 onward, alternating between two patterns that
differ only at the origin and are uniformly ON outside the 3x3 box around the origin.
-/

namespace OMA.A283507Proof

open OMA.S_oeis_a283507

private def step641 (f : ℤ → ℤ → Bool) (i j : ℤ) : Bool :=
  (641 : ℕ).testBit ((f i j).toNat + 2 * ((f (i + 1) j).toNat +
    (f (i - 1) j).toNat + (f i (j + 1)).toNat + (f i (j - 1)).toNat))

private def pat1 (i j : ℤ) : Bool :=
  !decide (-1 ≤ i + j ∧ i + j ≤ 1 ∧ -1 ≤ i - j ∧ i - j ≤ 1)

private def evenPat (i j : ℤ) : Bool :=
  !decide (-1 ≤ i ∧ i ≤ 1 ∧ -1 ≤ j ∧ j ≤ 1 ∧ ¬ (i = 0 ∧ j = 0))

private def oddPat (i j : ℤ) : Bool :=
  !decide (-1 ≤ i ∧ i ≤ 1 ∧ -1 ≤ j ∧ j ≤ 1)

private lemma pat1_eq_true {i j : ℤ} (h : i ≤ -2 ∨ 2 ≤ i ∨ j ≤ -2 ∨ 2 ≤ j) :
    pat1 i j = true := by
  unfold pat1
  simp only [Bool.not_eq_true', decide_eq_false_iff_not]
  omega

private lemma evenPat_eq_true {i j : ℤ} (h : i ≤ -2 ∨ 2 ≤ i ∨ j ≤ -2 ∨ 2 ≤ j) :
    evenPat i j = true := by
  unfold evenPat
  simp only [Bool.not_eq_true', decide_eq_false_iff_not]
  omega

private lemma oddPat_eq_true {i j : ℤ} (h : i ≤ -2 ∨ 2 ≤ i ∨ j ≤ -2 ∨ 2 ≤ j) :
    oddPat i j = true := by
  unfold oddPat
  simp only [Bool.not_eq_true', decide_eq_false_iff_not]
  omega

private lemma cell_one (i j : ℤ) : cell 641 1 i j = pat1 i j := by
  by_cases h : -2 ≤ i ∧ i ≤ 2 ∧ -2 ≤ j ∧ j ≤ 2
  · have hi : i = -2 ∨ i = -1 ∨ i = 0 ∨ i = 1 ∨ i = 2 := by omega
    have hj : j = -2 ∨ j = -1 ∨ j = 0 ∨ j = 1 ∨ j = 2 := by omega
    rcases hi with rfl | rfl | rfl | rfl | rfl <;>
      rcases hj with rfl | rfl | rfl | rfl | rfl <;> decide
  · have hstep : cell 641 1 i j = step641 (cell 641 0) i j := rfl
    have h0 : cell 641 0 i j = false := by simp [cell]; omega
    have h1 : cell 641 0 (i + 1) j = false := by simp [cell]; omega
    have h2 : cell 641 0 (i - 1) j = false := by simp [cell]; omega
    have h3 : cell 641 0 i (j + 1) = false := by simp [cell]; omega
    have h4 : cell 641 0 i (j - 1) = false := by simp [cell]; omega
    have hp : pat1 i j = true := pat1_eq_true (by omega)
    rw [hstep, step641, h0, h1, h2, h3, h4, hp]
    decide

private lemma step_pat1 (i j : ℤ) : step641 pat1 i j = evenPat i j := by
  by_cases h : -2 ≤ i ∧ i ≤ 2 ∧ -2 ≤ j ∧ j ≤ 2
  · have hi : i = -2 ∨ i = -1 ∨ i = 0 ∨ i = 1 ∨ i = 2 := by omega
    have hj : j = -2 ∨ j = -1 ∨ j = 0 ∨ j = 1 ∨ j = 2 := by omega
    rcases hi with rfl | rfl | rfl | rfl | rfl <;>
      rcases hj with rfl | rfl | rfl | rfl | rfl <;> decide
  · have h0 : pat1 i j = true := pat1_eq_true (by omega)
    have h1 : pat1 (i + 1) j = true := pat1_eq_true (by omega)
    have h2 : pat1 (i - 1) j = true := pat1_eq_true (by omega)
    have h3 : pat1 i (j + 1) = true := pat1_eq_true (by omega)
    have h4 : pat1 i (j - 1) = true := pat1_eq_true (by omega)
    have hp : evenPat i j = true := evenPat_eq_true (by omega)
    rw [step641, h0, h1, h2, h3, h4, hp]
    decide

private lemma step_evenPat (i j : ℤ) : step641 evenPat i j = oddPat i j := by
  by_cases h : -2 ≤ i ∧ i ≤ 2 ∧ -2 ≤ j ∧ j ≤ 2
  · have hi : i = -2 ∨ i = -1 ∨ i = 0 ∨ i = 1 ∨ i = 2 := by omega
    have hj : j = -2 ∨ j = -1 ∨ j = 0 ∨ j = 1 ∨ j = 2 := by omega
    rcases hi with rfl | rfl | rfl | rfl | rfl <;>
      rcases hj with rfl | rfl | rfl | rfl | rfl <;> decide
  · have h0 : evenPat i j = true := evenPat_eq_true (by omega)
    have h1 : evenPat (i + 1) j = true := evenPat_eq_true (by omega)
    have h2 : evenPat (i - 1) j = true := evenPat_eq_true (by omega)
    have h3 : evenPat i (j + 1) = true := evenPat_eq_true (by omega)
    have h4 : evenPat i (j - 1) = true := evenPat_eq_true (by omega)
    have hp : oddPat i j = true := oddPat_eq_true (by omega)
    rw [step641, h0, h1, h2, h3, h4, hp]
    decide

private lemma step_oddPat (i j : ℤ) : step641 oddPat i j = evenPat i j := by
  by_cases h : -2 ≤ i ∧ i ≤ 2 ∧ -2 ≤ j ∧ j ≤ 2
  · have hi : i = -2 ∨ i = -1 ∨ i = 0 ∨ i = 1 ∨ i = 2 := by omega
    have hj : j = -2 ∨ j = -1 ∨ j = 0 ∨ j = 1 ∨ j = 2 := by omega
    rcases hi with rfl | rfl | rfl | rfl | rfl <;>
      rcases hj with rfl | rfl | rfl | rfl | rfl <;> decide
  · have h0 : oddPat i j = true := oddPat_eq_true (by omega)
    have h1 : oddPat (i + 1) j = true := oddPat_eq_true (by omega)
    have h2 : oddPat (i - 1) j = true := oddPat_eq_true (by omega)
    have h3 : oddPat i (j + 1) = true := oddPat_eq_true (by omega)
    have h4 : oddPat i (j - 1) = true := oddPat_eq_true (by omega)
    have hp : evenPat i j = true := evenPat_eq_true (by omega)
    rw [step641, h0, h1, h2, h3, h4, hp]
    decide

private lemma cell_add_two (k : ℕ) :
    ∀ i j : ℤ, cell 641 (k + 2) i j = if Even k then evenPat i j else oddPat i j := by
  induction k with
  | zero =>
    intro i j
    have hstep : cell 641 2 i j = step641 (cell 641 1) i j := rfl
    have hfun : cell 641 1 = pat1 := funext₂ cell_one
    rw [hstep, hfun, step_pat1]
    simp
  | succ k ih =>
    intro i j
    have hstep : cell 641 (k + 1 + 2) i j = step641 (cell 641 (k + 2)) i j := rfl
    rw [hstep]
    by_cases hk : Even k
    · have hfun : cell 641 (k + 2) = evenPat := by
        funext x y
        rw [ih x y, if_pos hk]
      have hk1 : ¬ Even (k + 1) := by
        rw [Nat.even_add_one]
        exact not_not.mpr hk
      rw [hfun, step_evenPat, if_neg hk1]
    · have hfun : cell 641 (k + 2) = oddPat := by
        funext x y
        rw [ih x y, if_neg hk]
      have hk1 : Even (k + 1) := by
        rw [Nat.even_add_one]
        exact hk
      rw [hfun, step_oddPat, if_pos hk1]

private lemma sum_pow_two_sub (m : ℕ) :
    ∑ k ∈ Finset.range (m + 1), (2 : ℤ) ^ (m - k) = 2 ^ (m + 1) - 1 := by
  induction m with
  | zero => norm_num
  | succ m ih =>
    rw [Finset.sum_range_succ, Nat.sub_self, pow_zero]
    have h : ∑ k ∈ Finset.range (m + 1), (2 : ℤ) ^ (m + 1 - k) =
        2 * ∑ k ∈ Finset.range (m + 1), (2 : ℤ) ^ (m - k) := by
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun k hk => ?_
      have hk' : k ≤ m := Nat.lt_succ_iff.mp (Finset.mem_range.mp hk)
      rw [show m + 1 - k = (m - k) + 1 by omega, pow_succ']
    rw [h, ih]
    ring

private lemma a_zero : a 0 = 1 := by decide

private lemma a_one : a 1 = 0 := by decide

private lemma a_add_two (m : ℕ) :
    a (m + 2) = (if Even m then (2 : ℤ) ^ (m + 2) else 0) + (2 ^ (m + 1) - 1) := by
  unfold a
  rw [Finset.sum_range_succ', Finset.sum_range_succ']
  have h0 : cell 641 (m + 2) 0 0 = decide (Even m) := by
    rw [cell_add_two]
    by_cases hm : Even m <;> simp [hm, evenPat, oddPat]
  have h1 : cell 641 (m + 2) 1 0 = false := by
    rw [cell_add_two]
    by_cases hm : Even m <;> simp [hm, evenPat, oddPat]
  have hge : ∀ k ∈ Finset.range (m + 1),
      (if cell 641 (m + 2) (↑(k + 1 + 1)) 0 then (2 : ℤ) ^ (m + 2 - (k + 1 + 1)) else 0) =
        (2 : ℤ) ^ (m - k) := by
    intro k _
    have hc : cell 641 (m + 2) (↑(k + 1 + 1)) 0 = true := by
      rw [cell_add_two]
      by_cases hm : Even m
      · rw [if_pos hm]
        exact evenPat_eq_true (Or.inr (Or.inl (by omega)))
      · rw [if_neg hm]
        exact oddPat_eq_true (Or.inr (Or.inl (by omega)))
    rw [hc, if_pos rfl]
    congr 1
    omega
  rw [Finset.sum_congr rfl hge, sum_pow_two_sub]
  simp only [Nat.zero_add, Nat.cast_zero, Nat.cast_one, Nat.sub_zero, h0, h1, Bool.false_eq_true,
    ↓reduceIte, add_zero, decide_eq_true_eq]
  ring

private lemma a_closed_form (n : ℕ) (hn : 1 ≤ n) :
    (a n : ℚ) = (-2 + (-2 : ℚ) ^ n + (2 : ℚ) ^ (1 + n)) / 2 := by
  rcases n with _ | _ | m
  · omega
  · rw [a_one]
    norm_num
  · rw [a_add_two]
    by_cases hm : Even m
    · have hm2 : Even (m + 2) := by
        rcases hm with ⟨r, rfl⟩
        exact ⟨r + 1, by omega⟩
      have hneg : (-2 : ℚ) ^ (m + 2) = (2 : ℚ) ^ (m + 2) := by
        rw [show (-2 : ℚ) = -1 * 2 by ring, mul_pow, hm2.neg_one_pow, one_mul]
      simp only [if_pos hm]
      push_cast
      rw [hneg, show 1 + (m + 2) = (m + 1) + 2 by omega, show m + 2 = (m + 1) + 1 by omega]
      ring
    · have hm2 : Odd (m + 2) := by
        rw [Nat.odd_iff]
        rw [Nat.even_iff] at hm
        omega
      have hneg : (-2 : ℚ) ^ (m + 2) = -((2 : ℚ) ^ (m + 2)) := by
        rw [show (-2 : ℚ) = -1 * 2 by ring, mul_pow, hm2.neg_one_pow, neg_one_mul]
      simp only [if_neg hm]
      push_cast
      rw [hneg, show 1 + (m + 2) = (m + 1) + 2 by omega, show m + 2 = (m + 1) + 1 by omega]
      ring

private lemma a_recurrence (n : ℕ) (hn : 4 ≤ n) :
    (a n : ℚ) = a (n - 1) + 4 * a (n - 2) - 4 * a (n - 3) := by
  obtain ⟨m, rfl⟩ : ∃ m, n = m + 4 := ⟨n - 4, by omega⟩
  have h4 := a_closed_form (m + 4) (by omega)
  have h3 := a_closed_form (m + 3) (by omega)
  have h2 := a_closed_form (m + 2) (by omega)
  have h1 := a_closed_form (m + 1) (by omega)
  simp only [show m + 4 - 1 = m + 3 by omega, show m + 4 - 2 = m + 2 by omega,
    show m + 4 - 3 = m + 1 by omega]
  rw [h4, h3, h2, h1]
  rw [show 1 + (m + 4) = (m + 2) + 3 by omega,
      show 1 + (m + 3) = (m + 2) + 2 by omega,
      show 1 + (m + 2) = (m + 2) + 1 by omega,
      show 1 + (m + 1) = m + 2 by omega]
  ring

open PowerSeries in
private lemma coeff_mul_X_pow_eq (g : PowerSeries ℚ) (d k : ℕ) :
    coeff k (g * X ^ d) = if d ≤ k then coeff (k - d) g else 0 := by
  rw [coeff_mul]
  by_cases h : d ≤ k
  · rw [if_pos h, Finset.sum_eq_single (k - d, d)]
    · simp [coeff_X_pow]
    · intro p hp hne
      have hsum : p.1 + p.2 = k := Finset.HasAntidiagonal.mem_antidiagonal.mp hp
      have hp2 : p.2 ≠ d := by
        intro heq
        apply hne
        ext
        · omega
        · exact heq
      simp [coeff_X_pow, hp2]
    · intro hmem
      exfalso
      apply hmem
      rw [Finset.HasAntidiagonal.mem_antidiagonal]
      omega
  · rw [if_neg h, Finset.sum_eq_zero]
    intro p hp
    have hsum : p.1 + p.2 = k := Finset.HasAntidiagonal.mem_antidiagonal.mp hp
    have hp2 : p.2 ≠ d := by omega
    simp [coeff_X_pow, hp2]

open PowerSeries in
private lemma a_gf :
    PowerSeries.mk (fun n => (a n : ℚ)) *
      ((1 - X) * (1 - 2 * X) * (1 + 2 * X) : PowerSeries ℚ) =
      1 - X + X ^ 2 + 2 * X ^ 3 := by
  have hpoly : ((1 - X) * (1 - 2 * X) * (1 + 2 * X) : PowerSeries ℚ) =
      1 - X - C 4 * X ^ 2 + C 4 * X ^ 3 := by
    simp only [map_ofNat]
    ring
  rw [hpoly]
  set F : PowerSeries ℚ := PowerSeries.mk (fun n => (a n : ℚ))
  have hmul : F * (1 - X - C 4 * X ^ 2 + C 4 * X ^ 3) =
      F - F * X ^ 1 - C 4 * (F * X ^ 2) + C 4 * (F * X ^ 3) := by ring
  have hrhs : (1 - X + X ^ 2 + 2 * X ^ 3 : PowerSeries ℚ) =
      1 - X + X ^ 2 + C 2 * X ^ 3 := by
    simp only [map_ofNat]
  rw [hmul, hrhs]
  have ha0 : (a 0 : ℚ) = 1 := by exact_mod_cast a_zero
  have ha1 : (a 1 : ℚ) = 0 := by exact_mod_cast a_one
  have ha2 : (a 2 : ℚ) = 5 := by
    have := a_closed_form 2 (by omega)
    norm_num at this
    exact this
  have ha3 : (a 3 : ℚ) = 3 := by
    have := a_closed_form 3 (by omega)
    norm_num at this
    exact this
  ext m
  simp only [map_add, map_sub, coeff_C_mul, coeff_one, coeff_X, coeff_X_pow, coeff_mul_X_pow_eq]
  have hF : ∀ k, coeff k F = (a k : ℚ) := fun k => coeff_mk k _
  simp only [hF]
  rcases m with _ | _ | _ | _ | k
  · simp [ha0]
  · simp [ha0, ha1]
  · simp [ha0, ha1, ha2]; norm_num
  · simp [ha0, ha1, ha2, ha3]; norm_num
  · have hrec := a_recurrence (k + 4) (by omega)
    have h1 : 1 ≤ k + 4 := by omega
    have h2 : 2 ≤ k + 4 := by omega
    have h3 : 3 ≤ k + 4 := by omega
    simp only [h1, h2, h3, ↓reduceIte, show k + 4 ≠ 0 by omega, show k + 4 ≠ 1 by omega,
      show k + 4 ≠ 2 by omega, show k + 4 ≠ 3 by omega, add_zero, sub_zero, mul_zero]
    linarith

end OMA.A283507Proof

theorem OMA.solution : type_of% @OMA.S_oeis_a283507.main :=
  ⟨OMA.A283507Proof.a_gf, OMA.A283507Proof.a_closed_form, OMA.A283507Proof.a_recurrence⟩
