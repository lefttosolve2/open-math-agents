import OMAStatements.S_mo_242701
import Mathlib


theorem OMA.part1 {R : Type} [CommRing R] [LinearOrder R] [IsStrictOrderedRing R]
    (a : R) (ha : ∀ n : ℕ, (n : R) < a) (P : Polynomial ℤ)
    (hP : Polynomial.eval₂ (Int.castRingHom R) a P = 0) : P = 0 := by
  by_contra hne
  have ha1 : (1 : R) < a := by simpa using ha 1
  have ha0 : (0 : R) < a := lt_trans one_pos ha1
  set n := P.natDegree with hn
  rcases Nat.eq_zero_or_pos n with h0 | hpos
  · have hC := Polynomial.eq_C_of_natDegree_eq_zero h0
    rw [hC] at hP hne
    rw [Polynomial.eval₂_C] at hP
    simp at hP
    exact hne (by rw [hP]; simp)
  · rw [Polynomial.eval₂_eq_sum_range, Finset.sum_range_succ] at hP
    set c := P.coeff n with hc
    have hc0 : c ≠ 0 := by
      rw [hc, hn]; exact mt Polynomial.leadingCoeff_eq_zero.mp hne
    set S := ∑ i ∈ Finset.range n, (Int.castRingHom R) (P.coeff i) * a ^ i with hS
    set B : ℕ := ∑ i ∈ Finset.range n, (P.coeff i).natAbs with hB
    have h1 : |S| ≤ (B : R) * a ^ (n - 1) := by
      rw [hS, hB]
      refine (Finset.abs_sum_le_sum_abs _ _).trans ?_
      push_cast
      rw [Finset.sum_mul]
      refine Finset.sum_le_sum (fun i hi => ?_)
      have hi' : i ≤ n - 1 := by
        have := Finset.mem_range.mp hi; omega
      rw [abs_mul, abs_of_pos (pow_pos ha0 i)]
      simp only [eq_intCast, Nat.cast_natAbs, Int.cast_abs]
      exact mul_le_mul_of_nonneg_left (pow_le_pow_right₀ ha1.le hi') (abs_nonneg _)
    have h2 : (B : R) * a ^ (n - 1) < a ^ n := by
      have : a ^ n = a * a ^ (n - 1) := by
        rw [← pow_succ']; congr 1; omega
      rw [this]
      exact mul_lt_mul_of_pos_right (ha B) (pow_pos ha0 _)
    have h3 : a ^ n ≤ |(Int.castRingHom R) c * a ^ n| := by
      rw [abs_mul, abs_of_pos (pow_pos ha0 n)]
      have : (1 : R) ≤ |(Int.castRingHom R) c| := by
        simp only [eq_intCast, ← Int.cast_abs]
        exact_mod_cast Int.one_le_abs hc0
      nlinarith [pow_pos ha0 n]
    have h4 : S = -((Int.castRingHom R) c * a ^ n) := by linear_combination hP
    rw [h4, abs_neg] at h1
    linarith

theorem OMA.evalExpand {R : Type} [CommRing R] (a : R) (d : ℕ) (Q : Polynomial ℤ) :
    Polynomial.eval₂ (Int.castRingHom R) a (Polynomial.expand ℤ d Q)
      = Polynomial.eval₂ (Int.castRingHom R) (a ^ d) Q := by
  induction Q using Polynomial.induction_on with
  | C c => simp only [Polynomial.expand_C, Polynomial.eval₂_C]
  | add p q hp hq => simp [hp, hq]
  | monomial k c _ =>
    simp only [map_mul, map_pow, Polynomial.expand_C, Polynomial.expand_X, Polynomial.eval₂_mul,
      Polynomial.eval₂_C, Polynomial.eval₂_pow, Polynomial.eval₂_X, pow_mul]

theorem OMA.part2 {R : Type} [CommRing R] [LinearOrder R] [IsStrictOrderedRing R]
      (hdisc : ∀ x : R, 0 < x → 1 ≤ x)
      (a : R) (ha : ∀ n : ℕ, (n : R) < a) (d : ℕ) (hd : 2 ≤ d) :
        ∃ M' : Set R,
          (∀ x ∈ M', 0 ≤ x) ∧
          0 ∈ M' ∧ 1 ∈ M' ∧
          (∀ x ∈ M', ∀ y ∈ M', x + y ∈ M' ∧ x * y ∈ M') ∧
          (∀ x ∈ M', ∀ y ∈ M', x ≤ y → ∃ z ∈ M', x + z = y) ∧
          (∀ x ∈ M', x = 0 ∨ ∃ y ∈ M', y + 1 = x) ∧
          (∀ n : ℕ, (n : R) ∈ M') ∧
          a ∉ M' ∧
          (∃ b ∈ M', a < b) := by
  have ha1 : (1 : R) < a := by simpa using ha 1
  refine ⟨{x | 0 ≤ x ∧ ∃ Q : Polynomial ℤ, Polynomial.eval₂ (Int.castRingHom R) (a ^ d) Q = x},
    fun x hx => hx.1, ⟨le_rfl, 0, by simp⟩, ⟨zero_le_one, 1, by simp⟩, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · rintro x ⟨hx, Q1, rfl⟩ y ⟨hy, Q2, rfl⟩
    exact ⟨⟨add_nonneg hx hy, Q1 + Q2, by simp⟩, ⟨mul_nonneg hx hy, Q1 * Q2, by simp⟩⟩
  · rintro x ⟨hx, Q1, rfl⟩ y ⟨hy, Q2, rfl⟩ hxy
    exact ⟨_, ⟨sub_nonneg.mpr hxy, Q2 - Q1, by simp⟩, by ring⟩
  · rintro x ⟨hx, Q, rfl⟩
    rcases hx.eq_or_lt with h | h
    · exact Or.inl h.symm
    · right
      exact ⟨_, ⟨sub_nonneg.mpr (hdisc _ h), Q - 1, by simp⟩, by ring⟩
  · intro n
    exact ⟨Nat.cast_nonneg n, (n : Polynomial ℤ), by simp⟩
  · rintro ⟨_, Q, hQ⟩
    have h0 := OMA.part1 a ha (Polynomial.expand ℤ d Q - Polynomial.X)
      (by rw [Polynomial.eval₂_sub, OMA.evalExpand, hQ]; simp)
    have hc := congrArg (fun p => Polynomial.coeff p 1) h0
    simp only [Polynomial.coeff_sub, Polynomial.coeff_X_one, Polynomial.coeff_zero] at hc
    rw [Polynomial.coeff_expand (by omega)] at hc
    have hnd : ¬ d ∣ 1 := fun h => by have := Nat.le_of_dvd one_pos h; omega
    simp [hnd] at hc
  · refine ⟨a ^ d, ⟨(lt_trans one_pos ha1).le.trans (le_self_pow₀ ha1.le (by omega)), Polynomial.X, by simp⟩, ?_⟩
    exact lt_self_pow₀ ha1 (by omega)

theorem OMA.solution : type_of% @OMA.S_mo_242701.main := by
  exact ⟨fun a ha P hP => OMA.part1 a ha P hP, fun hdisc a ha d hd => OMA.part2 hdisc a ha d hd⟩
