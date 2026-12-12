import OMAStatements.S_mo_242701
import Mathlib

/-!
Part 1: by Horner induction, a nonzero integer polynomial `p` satisfies `1 ≤ |p(a)|`, and
`|p(a)|` exceeds every natural number when the constant coefficient is zero (then
`p = q * X` and `|p(a)| ≥ a`). Part 2: take the nonnegative elements of `ℤ[a^d]`.
It is closed under the ring operations, under order subtraction and predecessor (by
discreteness), contains `a^d > a`, and omits `a` since otherwise `X - P(X^d)` would be a
nonzero integer polynomial vanishing at `a` (degree count: `1 = deg P * d` is impossible).
-/

open Polynomial in
theorem OMA.solution : type_of% @OMA.S_mo_242701.main := by
  have h1 : ∀ {R : Type} [CommRing R] [LinearOrder R] [IsStrictOrderedRing R]
      (a : R), (∀ n : ℕ, (n : R) < a) →
      ∀ P : Polynomial ℤ, Polynomial.eval₂ (Int.castRingHom R) a P = 0 → P = 0 := by
    intro R _ _ _ a ha P hP
    have ha1 : (1 : R) < a := by simpa using ha 1
    have key : ∀ p : Polynomial ℤ, p ≠ 0 → 1 ≤ |p.eval₂ (Int.castRingHom R) a| ∧
        (p.coeff 0 = 0 → ∀ n : ℕ, (n : R) < |p.eval₂ (Int.castRingHom R) a|) := by
      intro p
      refine Polynomial.recOnHorner (M := fun p => p ≠ 0 → 1 ≤ |p.eval₂ (Int.castRingHom R) a| ∧
        (p.coeff 0 = 0 → ∀ n : ℕ, (n : R) < |p.eval₂ (Int.castRingHom R) a|)) p ?_ ?_ ?_
      · intro h
        exact absurd rfl h
      · intro p c hp0 hc ih _
        have hcoeff : (p + C c).coeff 0 = c := by
          rw [coeff_add, coeff_C_zero, hp0, zero_add]
        refine ⟨?_, fun h => absurd (hcoeff ▸ h) hc⟩
        rw [eval₂_add, eval₂_C]
        have hc1 : (1 : R) ≤ |((c : ℤ) : R)| := by
          rw [← Int.cast_abs]
          exact_mod_cast Int.one_le_abs hc
        by_cases hp : p = 0
        · rw [hp, eval₂_zero, zero_add]
          exact hc1
        · have h2 := (ih hp).2 hp0 (c.natAbs + 1)
          rw [Nat.cast_add, Nat.cast_one, Nat.cast_natAbs, Int.cast_abs] at h2
          have h3 := abs_add_le (p.eval₂ (Int.castRingHom R) a + Int.castRingHom R c)
            (-(Int.castRingHom R c))
          rw [add_neg_cancel_right, abs_neg] at h3
          simp only [eq_intCast] at h3 ⊢
          linarith
      · intro p hp ih _
        have hp1 := (ih hp).1
        have hpos : (0 : R) < a := lt_trans zero_lt_one ha1
        have hge : a ≤ |(p * X).eval₂ (Int.castRingHom R) a| := by
          rw [eval₂_mul, eval₂_X, abs_mul, abs_of_pos hpos]
          nlinarith
        exact ⟨le_trans ha1.le hge, fun _ n => lt_of_lt_of_le (ha n) hge⟩
    by_contra hne
    have := (key P hne).1
    rw [hP, abs_zero] at this
    exact absurd this (by norm_num)
  refine ⟨fun a ha P hP => h1 a ha P hP, ?_⟩
  intro R _ _ _ hdisc a ha d hd
  have ha1 : (1 : R) < a := by simpa using ha 1
  refine ⟨{x | 0 ≤ x ∧ ∃ P : Polynomial ℤ, P.eval₂ (Int.castRingHom R) (a ^ d) = x},
    fun x hx => hx.1, ⟨le_refl 0, 0, eval₂_zero _ _⟩, ⟨zero_le_one, 1, eval₂_one _ _⟩, ?_, ?_, ?_, ?_,
    ?_, ?_⟩
  · rintro x ⟨hx, P, rfl⟩ y ⟨hy, Q, rfl⟩
    exact ⟨⟨add_nonneg hx hy, P + Q, eval₂_add _ _⟩, ⟨mul_nonneg hx hy, P * Q, eval₂_mul _ _⟩⟩
  · rintro x ⟨hx, P, rfl⟩ y ⟨hy, Q, rfl⟩ hxy
    exact ⟨_, ⟨sub_nonneg.2 hxy, Q - P, eval₂_sub _⟩, add_sub_cancel _ _⟩
  · rintro x ⟨hx, P, rfl⟩
    rcases eq_or_lt_of_le hx with h | h
    · exact Or.inl h.symm
    · refine Or.inr ⟨_, ⟨sub_nonneg.2 (hdisc _ h), P - 1, ?_⟩, sub_add_cancel _ _⟩
      rw [eval₂_sub, eval₂_one]
  · intro n
    exact ⟨Nat.cast_nonneg n, (n : Polynomial ℤ), by simp⟩
  · rintro ⟨-, P, hP⟩
    have hQ := h1 a ha (X - P.comp (X ^ d)) (by
      rw [eval₂_sub, eval₂_X, eval₂_comp, eval₂_X_pow, hP, sub_self])
    have hdeg := congrArg natDegree (sub_eq_zero.1 hQ)
    rw [natDegree_X, natDegree_comp, natDegree_X_pow] at hdeg
    have hdvd : d ∣ 1 := ⟨P.natDegree, by rw [hdeg, mul_comm]⟩
    have := Nat.le_of_dvd one_pos hdvd
    omega
  · refine ⟨a ^ d, ⟨pow_nonneg (le_trans zero_le_one ha1.le) d, X, eval₂_X _ _⟩, ?_⟩
    calc a = a ^ 1 := (pow_one a).symm
      _ < a ^ d := pow_lt_pow_right₀ ha1 (by omega)
