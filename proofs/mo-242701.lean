import OMAStatements.S_mo_242701
import Mathlib

/-- (1) the leading term of a nonzero integer polynomial dominates at an infinite element;
(2) take the nonnegative values `Q(a)` with `Q'(0) = 0`: closed under the operations,
contains `a²`, but not `a` (else `X - Q` would vanish at `a`). -/
theorem OMA.solution : type_of% @OMA.S_mo_242701.main := by
  have P1 : ∀ {R : Type} [CommRing R] [LinearOrder R] [IsStrictOrderedRing R] (a : R),
      (∀ n : ℕ, (n : R) < a) → ∀ P : Polynomial ℤ,
        Polynomial.eval₂ (Int.castRingHom R) a P = 0 → P = 0 := by
    intro R _ _ _ a ha P hP
    by_contra hne
    have ha1 : (1 : R) < a := by simpa using ha 1
    have ha0 : (0 : R) < a := lt_trans one_pos ha1
    set d := P.natDegree with hd
    rw [Polynomial.eval₂_eq_sum_range, Finset.sum_range_succ] at hP
    simp only [eq_intCast] at hP
    have hlead : P.coeff d ≠ 0 := Polynomial.leadingCoeff_ne_zero.mpr hne
    set B : ℤ := ∑ i ∈ Finset.range d, |P.coeff i| with hB
    have hB0 : 0 ≤ B := Finset.sum_nonneg (fun i _ => abs_nonneg _)
    have hS : |∑ i ∈ Finset.range d, (P.coeff i : R) * a ^ i| ≤ (B : R) * a ^ (d - 1) := by
      calc _ ≤ ∑ i ∈ Finset.range d, |(P.coeff i : R) * a ^ i| := Finset.abs_sum_le_sum_abs _ _
        _ ≤ ∑ i ∈ Finset.range d, ((|P.coeff i| : ℤ) : R) * a ^ (d - 1) := by
            apply Finset.sum_le_sum
            intro i hi
            rw [Finset.mem_range] at hi
            rw [abs_mul, abs_of_pos (pow_pos ha0 i), Int.cast_abs]
            exact mul_le_mul_of_nonneg_left (pow_le_pow_right₀ ha1.le (by omega)) (abs_nonneg _)
        _ = (B : R) * a ^ (d - 1) := by rw [← Finset.sum_mul, hB, Int.cast_sum]
    have hlt : (B : R) * a ^ (d - 1) < a ^ d := by
      rcases Nat.eq_zero_or_pos d with h0 | hpos
      · have : B = 0 := by rw [hB, h0]; simp
        rw [this, h0]; simp
      · have hBa : (B : R) < a := by
          have := ha B.toNat
          rwa [show ((B.toNat : ℕ) : R) = (B : R) by
            rw [← Int.cast_natCast, Int.toNat_of_nonneg hB0]] at this
        calc (B : R) * a ^ (d - 1) < a * a ^ (d - 1) := mul_lt_mul_of_pos_right hBa (pow_pos ha0 _)
          _ = a ^ d := by rw [← pow_succ']; congr 1; omega
    have hL : a ^ d ≤ |(P.coeff d : R) * a ^ d| := by
      rw [abs_mul, abs_of_pos (pow_pos ha0 d)]
      have h1 : (1 : R) ≤ |(P.coeff d : R)| := by
        rw [← Int.cast_abs]; exact_mod_cast Int.one_le_abs hlead
      nlinarith [pow_pos ha0 d]
    have heq : (P.coeff d : R) * a ^ d = -(∑ i ∈ Finset.range d, (P.coeff i : R) * a ^ i) := by
      linear_combination hP
    rw [heq, abs_neg] at hL
    linarith
  refine ⟨P1, ?_⟩
  intro R _ _ _ hdisc a ha d hd
  have ha1 : (1 : R) < a := by simpa using ha 1
  refine ⟨{x | 0 ≤ x ∧ ∃ Q : Polynomial ℤ, Q.eval₂ (Int.castRingHom R) a = x ∧
      (Polynomial.derivative Q).eval 0 = 0}, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · exact fun x hx => hx.1
  · exact ⟨le_rfl, 0, by simp, by simp⟩
  · exact ⟨zero_le_one, 1, by simp, by simp⟩
  · rintro x ⟨hx, P, rfl, hP⟩ y ⟨hy, Q, rfl, hQ⟩
    exact ⟨⟨add_nonneg hx hy, P + Q, by simp, by simp [hP, hQ]⟩,
      ⟨mul_nonneg hx hy, P * Q, by simp, by simp [Polynomial.derivative_mul, hP, hQ]⟩⟩
  · rintro x ⟨hx, P, rfl, hP⟩ y ⟨hy, Q, rfl, hQ⟩ hxy
    refine ⟨Q.eval₂ (Int.castRingHom R) a - P.eval₂ (Int.castRingHom R) a,
      ⟨sub_nonneg.mpr hxy, Q - P, by simp, by simp [hP, hQ]⟩, by ring⟩
  · rintro x ⟨hx, P, rfl, hP⟩
    rcases eq_or_lt_of_le hx with h | h
    · exact Or.inl h.symm
    · refine Or.inr ⟨P.eval₂ (Int.castRingHom R) a - 1,
        ⟨by linarith [hdisc _ h], P - 1, by simp, by simp [hP]⟩, by ring⟩
  · intro n
    exact ⟨Nat.cast_nonneg n, (n : Polynomial ℤ), by simp, by simp⟩
  · rintro ⟨_, Q, hQ, hd'⟩
    have := P1 a ha (Polynomial.X - Q) (by simp [hQ])
    have h2 := congrArg (fun P => (Polynomial.derivative P).eval 0) this
    simp [hd'] at h2
  · exact ⟨a * a, ⟨mul_self_nonneg a, Polynomial.X * Polynomial.X, by simp, by simp⟩, by nlinarith⟩
