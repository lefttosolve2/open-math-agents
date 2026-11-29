import OMAStatements.S_oeis_a293559
import Mathlib

/-!
OEIS A293559, assuming Hypothesis H as stated.

Apply it to `X` and `F = n X ^ n - (n + 1)`. Their product takes the value `-1` at `1`, so no prime
divides all values. `F` is primitive, so it is irreducible over the integers once
`X ^ n - c`, `c = (n + 1) / n`, is irreducible over the rationals. If `X ^ n - c = g h` with `g`, `h`
monic of positive degree, let `k = deg g`, so `0 < k < n`. In `ℚ[X] / (g)` the class `α` of `X` has
`α ^ n = c`; taking norms, `r = N(α)` is a rational with `r ^ n = c ^ k`. Write `|r| = a / b` in
lowest terms: `a ^ n n ^ k = b ^ n (n + 1) ^ k`. Then `b ^ n ∣ n ^ k < n ^ n` gives `b < n`, and
`a > b`, so `a ^ n n ^ k ≥ (b + 1) ^ n n ^ k > b ^ n (n + 1) ^ k` because `(b + 1) n > b (n + 1)`:
a contradiction. A point `m` given by Hypothesis H is a prime with
`n m ^ n - (n + 1) = n (m ^ n - 1) - 1` prime.
-/

namespace OMA.A293559

open OMA.S_oeis_a293559 Polynomial

lemma no_rat (n k : ℕ) (hk0 : 0 < k) (hkn : k < n) (r : ℚ)
    (h : r ^ n = (((n : ℚ) + 1) / n) ^ k) : False := by
  have hn2 : 2 ≤ n := by omega
  have hnQ : (0 : ℚ) < n := by exact_mod_cast (by omega : 0 < n)
  have hcpos : (0 : ℚ) < (((n : ℚ) + 1) / n) ^ k := by positivity
  obtain ⟨s, hs0, hs⟩ : ∃ s : ℚ, 0 < s ∧ s ^ n = (((n : ℚ) + 1) / n) ^ k := by
    refine ⟨|r|, ?_, ?_⟩
    · apply abs_pos.2
      rintro rfl
      rw [zero_pow (by omega)] at h
      linarith
    · rw [← abs_pow, h, abs_of_pos hcpos]
  have hnum : 0 < s.num := Rat.num_pos.2 hs0
  obtain ⟨a, ha⟩ : ∃ a : ℕ, (a : ℤ) = s.num := ⟨s.num.natAbs, Int.natAbs_of_nonneg hnum.le⟩
  have ha0 : 0 < a := by
    have : (0 : ℤ) < a := by rw [ha]; exact hnum
    exact_mod_cast this
  have hb0 : 0 < s.den := s.den_pos
  have hcop : Nat.Coprime a s.den := by
    have h1 := s.reduced
    rw [← ha, Int.natAbs_natCast] at h1
    exact h1
  have hsq : s = (a : ℚ) / (s.den : ℚ) := by
    have h2 : ((s.num : ℤ) : ℚ) = (a : ℚ) := by
      rw [← ha]
      exact Int.cast_natCast a
    have h1 := Rat.num_div_den s
    rw [h2] at h1
    exact h1.symm
  have hmain : a ^ n * n ^ k = s.den ^ n * (n + 1) ^ k := by
    have hbQ : (0 : ℚ) < s.den := by exact_mod_cast hb0
    have h1 : ((a : ℚ) / s.den) ^ n = (((n : ℚ) + 1) / n) ^ k := by rw [← hsq]; exact hs
    rw [div_pow, div_pow] at h1
    have h2 : (a : ℚ) ^ n * (n : ℚ) ^ k = (s.den : ℚ) ^ n * ((n : ℚ) + 1) ^ k := by
      field_simp at h1
      linarith
    exact_mod_cast h2
  -- `b < n`
  have hbn : s.den < n := by
    have h1 : s.den ^ n ∣ a ^ n * n ^ k := ⟨(n + 1) ^ k, hmain⟩
    have h2 : Nat.Coprime (s.den ^ n) (a ^ n) := Nat.Coprime.pow n n hcop.symm
    have h3 : s.den ^ n ∣ n ^ k := h2.dvd_of_dvd_mul_left h1
    have h4 : s.den ^ n ≤ n ^ k := Nat.le_of_dvd (by positivity) h3
    have h5 : n ^ k < n ^ n := Nat.pow_lt_pow_right (by omega) hkn
    by_contra hge
    have h6 : n ^ n ≤ s.den ^ n := Nat.pow_le_pow_left (by omega) n
    omega
  -- `a > b`
  have hab : s.den < a := by
    by_contra hle
    have h1 : a ^ n ≤ s.den ^ n := Nat.pow_le_pow_left (by omega) n
    have h2 : n ^ k < (n + 1) ^ k := Nat.pow_lt_pow_left (by omega) (by omega)
    have h3 : a ^ n * n ^ k ≤ s.den ^ n * n ^ k := Nat.mul_le_mul_right _ h1
    have h4 : s.den ^ n * n ^ k < s.den ^ n * (n + 1) ^ k :=
      Nat.mul_lt_mul_of_pos_left h2 (by positivity)
    omega
  obtain ⟨b, hb⟩ : ∃ b, b = s.den := ⟨_, rfl⟩
  rw [← hb] at hmain hbn hab hb0
  obtain ⟨j, hj⟩ : ∃ j, n = j + k := ⟨n - k, by omega⟩
  have h1 : (b + 1) ^ n ≤ a ^ n := Nat.pow_le_pow_left (by omega) n
  have h2 : (b * (n + 1)) ^ k < ((b + 1) * n) ^ k := by
    apply Nat.pow_lt_pow_left _ (by omega)
    nlinarith
  have h3 : b ^ j ≤ (b + 1) ^ j := Nat.pow_le_pow_left (by omega) j
  have h4 : 0 < b ^ j := by positivity
  have e1 : (b + 1) ^ n * n ^ k = (b + 1) ^ j * ((b + 1) * n) ^ k := by
    rw [hj, pow_add, mul_pow]
    ring
  have e2 : b ^ n * (n + 1) ^ k = b ^ j * (b * (n + 1)) ^ k := by
    rw [hj, pow_add, mul_pow]
    ring
  have h5 : b ^ j * (b * (n + 1)) ^ k < b ^ j * ((b + 1) * n) ^ k :=
    Nat.mul_lt_mul_of_pos_left h2 h4
  have h6 : b ^ j * ((b + 1) * n) ^ k ≤ (b + 1) ^ j * ((b + 1) * n) ^ k :=
    Nat.mul_le_mul_right _ h3
  have h7 : (b + 1) ^ n * n ^ k ≤ a ^ n * n ^ k := Nat.mul_le_mul_right _ h1
  omega

lemma irr_rat (n : ℕ) (hn : 1 ≤ n) :
    Irreducible (X ^ n - C (((n : ℚ) + 1) / n) : ℚ[X]) := by
  have hn0 : n ≠ 0 := by omega
  have hmonic : (X ^ n - C (((n : ℚ) + 1) / n) : ℚ[X]).Monic := monic_X_pow_sub_C _ hn0
  have hdeg : (X ^ n - C (((n : ℚ) + 1) / n) : ℚ[X]).natDegree = n := natDegree_X_pow_sub_C
  rw [hmonic.irreducible_iff_natDegree]
  refine ⟨?_, ?_⟩
  · intro h1
    have h2 := congrArg natDegree h1
    rw [hdeg, natDegree_one] at h2
    omega
  · intro g h hg hh hgh
    by_contra hcon
    have hg0 : 0 < g.natDegree := Nat.pos_of_ne_zero (fun h0 => hcon (Or.inl h0))
    have hh0 : 0 < h.natDegree := Nat.pos_of_ne_zero (fun h0 => hcon (Or.inr h0))
    have hsum : g.natDegree + h.natDegree = n := by
      rw [← hg.natDegree_mul hh, hgh, hdeg]
    have hgne : g ≠ 0 := hg.ne_zero
    have hroot : (AdjoinRoot.root g) ^ n =
        algebraMap ℚ (AdjoinRoot g) (((n : ℚ) + 1) / n) := by
      have h1 : AdjoinRoot.mk g (X ^ n - C (((n : ℚ) + 1) / n)) = 0 :=
        AdjoinRoot.mk_eq_zero.2 ⟨h, hgh.symm⟩
      rw [map_sub, map_pow, AdjoinRoot.mk_X, AdjoinRoot.mk_C] at h1
      rw [AdjoinRoot.algebraMap_eq]
      exact sub_eq_zero.1 h1
    have hfin : Module.finrank ℚ (AdjoinRoot g) = g.natDegree :=
      (AdjoinRoot.powerBasis hgne).finrank.trans (AdjoinRoot.powerBasis_dim hgne)
    have hnorm : (Algebra.norm ℚ (AdjoinRoot.root g)) ^ n =
        (((n : ℚ) + 1) / n) ^ g.natDegree := by
      rw [← map_pow, hroot, Algebra.norm_algebraMap, hfin]
    exact no_rat n g.natDegree hg0 (by omega) _ hnorm

lemma irr (n : ℕ) (hn : 1 ≤ n) :
    Irreducible (C (n : ℤ) * X ^ n - C ((n : ℤ) + 1) : ℤ[X]) := by
  have hn0 : n ≠ 0 := by omega
  have hprim : (C (n : ℤ) * X ^ n - C ((n : ℤ) + 1) : ℤ[X]).IsPrimitive := by
    intro r hr
    have h0 : r ∣ (n : ℤ) + 1 := by
      have h := (Polynomial.C_dvd_iff_dvd_coeff r _).mp hr 0
      simp only [coeff_sub, coeff_C_mul, coeff_X_pow, coeff_C] at h
      have h' : r ∣ -((n : ℤ) + 1) := by simpa [hn0, eq_comm] using h
      exact (dvd_neg (a := r)).1 h'
    have h1 : r ∣ (n : ℤ) := by
      have h := (Polynomial.C_dvd_iff_dvd_coeff r _).mp hr n
      simp only [coeff_sub, coeff_C_mul, coeff_X_pow, coeff_C] at h
      simpa [hn0] using h
    have h2 := dvd_sub h0 h1
    rw [add_sub_cancel_left] at h2
    exact isUnit_of_dvd_one h2
  rw [Polynomial.IsPrimitive.Int.irreducible_iff_irreducible_map_cast hprim]
  have hnQ : (n : ℚ) ≠ 0 := by exact_mod_cast hn0
  have e : (C (n : ℤ) * X ^ n - C ((n : ℤ) + 1) : ℤ[X]).map (Int.castRingHom ℚ) =
      C (n : ℚ) * (X ^ n - C (((n : ℚ) + 1) / n)) := by
    rw [mul_sub, ← C_mul]
    have e2 : (n : ℚ) * (((n : ℚ) + 1) / n) = (n : ℚ) + 1 := by
      field_simp
    rw [e2]
    simp
  rw [e]
  exact (irreducible_isUnit_mul (Polynomial.isUnit_C.2 (isUnit_iff_ne_zero.2 hnQ))).2
    (irr_rat n hn)

lemma loc_two (F : ℤ → ℤ) (m0 m1 : ℤ) (N0 N1 : ℕ) (h0 : (F m0).natAbs = N0)
    (h1 : (F m1).natAbs = N1) (hc : Nat.Coprime N0 N1) :
    ∀ p : ℕ, p.Prime → ∃ m : ℤ, ¬ (p : ℤ) ∣ F m := by
  intro p hp
  by_cases h : (p : ℤ) ∣ F m0
  · refine ⟨m1, fun h' => ?_⟩
    have a0 : p ∣ N0 := by
      rw [← h0]
      exact Int.natCast_dvd.1 h
    have a1 : p ∣ N1 := by
      rw [← h1]
      exact Int.natCast_dvd.1 h'
    exact hp.one_lt.ne' (Nat.eq_one_of_dvd_coprimes hc a0 a1)
  · exact ⟨m0, h⟩

end OMA.A293559

open OMA.S_oeis_a293559 OMA.A293559 Polynomial in
theorem OMA.solution : type_of% @OMA.S_oeis_a293559.main := by
  intro hH n hn
  have hn0 : n ≠ 0 := by omega
  have hnZ : (n : ℤ) ≠ 0 := by exact_mod_cast hn0
  have hinf := hH 2 ![X, C (n : ℤ) * X ^ n - C ((n : ℤ) + 1)] ?_ ?_
  · obtain ⟨m, hm⟩ := hinf.nonempty
    have h0 : 0 < (X : ℤ[X]).eval (m : ℤ) ∧ ((X : ℤ[X]).eval (m : ℤ)).natAbs.Prime := hm 0
    have h1 : 0 < (C (n : ℤ) * X ^ n - C ((n : ℤ) + 1) : ℤ[X]).eval (m : ℤ) ∧
        ((C (n : ℤ) * X ^ n - C ((n : ℤ) + 1) : ℤ[X]).eval (m : ℤ)).natAbs.Prime := hm 1
    have hmp : m.Prime := by
      have h2 := h0.2
      rw [eval_X, Int.natAbs_natCast] at h2
      exact h2
    refine ⟨m, hmp, ?_⟩
    have ev : (C (n : ℤ) * X ^ n - C ((n : ℤ) + 1) : ℤ[X]).eval (m : ℤ) =
        (n : ℤ) * (m : ℤ) ^ n - ((n : ℤ) + 1) := by
      simp
    rw [ev] at h1
    obtain ⟨M, hM⟩ : ∃ M, m ^ n = M + 1 := ⟨m ^ n - 1, by have := Nat.pow_pos (n := n) hmp.pos; omega⟩
    obtain ⟨P, hP⟩ : ∃ P, P = n * M := ⟨_, rfl⟩
    have e1 : (n : ℤ) * (m : ℤ) ^ n - ((n : ℤ) + 1) = (P : ℤ) - 1 := by
      have h3 : ((m : ℤ)) ^ n = (M : ℤ) + 1 := by exact_mod_cast hM
      rw [h3, hP]
      push_cast
      ring
    rw [e1] at h1
    have e2 : n * (m ^ n - 1) - 1 = P - 1 := by
      rw [hM, Nat.add_sub_cancel, hP]
    rw [e2]
    have e3 : ((P : ℤ) - 1).natAbs = P - 1 := by omega
    rw [← e3]
    exact h1.2
  · intro i
    fin_cases i
    · exact ⟨irreducible_X, by simp⟩
    · refine ⟨irr n hn, ?_⟩
      show 0 < (C (n : ℤ) * X ^ n - C ((n : ℤ) + 1) : ℤ[X]).leadingCoeff
      have hdeg : (C ((n : ℤ) + 1) : ℤ[X]).degree < (C (n : ℤ) * X ^ n : ℤ[X]).degree := by
        rw [degree_C_mul_X_pow n hnZ]
        exact lt_of_le_of_lt degree_C_le (by exact_mod_cast (by omega : 0 < n))
      rw [leadingCoeff_sub_of_degree_lt hdeg, leadingCoeff_C_mul_X_pow]
      exact_mod_cast (by omega : 0 < n)
  · exact loc_two (fun m => ∏ i, (![X, C (n : ℤ) * X ^ n - C ((n : ℤ) + 1)] i : ℤ[X]).eval m) 1 1
      1 1 (by simp [Fin.prod_univ_succ]) (by simp [Fin.prod_univ_succ]) (by norm_num)
