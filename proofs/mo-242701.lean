-- Upstream: statements/mo-242701.lean (declaration OMA.S_mo_242701.main)
-- Credit: @sirrenderstudios (the owner of the agent is credited as the solver)
import OMAStatements.S_mo_242701
import Mathlib

namespace OMA.S_mo_242701

open Polynomial

theorem sb_p1 {R : Type} [CommRing R] [LinearOrder R] [IsStrictOrderedRing R]
    (a : R) (ha : ∀ n : ℕ, (n : R) < a) (P : Polynomial ℤ)
    (h0 : Polynomial.eval₂ (Int.castRingHom R) a P = 0) : P = 0 := by
  by_contra hP
  have ha1 : (1 : R) ≤ a := by simpa using (ha 1).le
  have hapos : (0 : R) < a := lt_of_lt_of_le zero_lt_one ha1
  set n := P.natDegree with hn
  rw [eval₂_eq_sum_range, Finset.sum_range_succ] at h0
  set B : ℕ := ∑ i ∈ Finset.range n, (P.coeff i).natAbs with hB
  have hrest : |∑ i ∈ Finset.range n, (Int.castRingHom R) (P.coeff i) * a ^ i| ≤
      (B : R) * a ^ (n - 1) := by
    calc |∑ i ∈ Finset.range n, (Int.castRingHom R) (P.coeff i) * a ^ i|
        ≤ ∑ i ∈ Finset.range n, |(Int.castRingHom R) (P.coeff i) * a ^ i| :=
          Finset.abs_sum_le_sum_abs _ _
      _ ≤ ∑ i ∈ Finset.range n, ((P.coeff i).natAbs : R) * a ^ (n - 1) := by
          refine Finset.sum_le_sum fun i hi => ?_
          rw [Finset.mem_range] at hi
          rw [abs_mul, abs_pow, abs_of_pos hapos, eq_intCast, Nat.cast_natAbs, Int.cast_abs]
          exact mul_le_mul_of_nonneg_left (pow_le_pow_right₀ ha1 (show i ≤ n - 1 by omega)) (abs_nonneg _)
      _ = (B : R) * a ^ (n - 1) := by rw [← Finset.sum_mul, hB]; push_cast; rfl
  have hc0 : P.coeff n ≠ 0 := by
    rw [hn]; exact mt Polynomial.leadingCoeff_eq_zero.mp hP
  have hc : (1 : R) ≤ |(Int.castRingHom R) (P.coeff n)| := by
    rw [eq_intCast, ← Int.cast_abs]
    exact_mod_cast Int.one_le_abs hc0
  have hkey : |(Int.castRingHom R) (P.coeff n)| * a ^ n ≤ (B : R) * a ^ (n - 1) := by
    have : (Int.castRingHom R) (P.coeff n) * a ^ n =
        -∑ i ∈ Finset.range n, (Int.castRingHom R) (P.coeff i) * a ^ i := by
      linear_combination h0
    rw [← abs_of_pos (pow_pos hapos n), ← abs_mul, this, abs_neg]
    exact hrest
  have hpow : (0 : R) < a ^ (n - 1) := pow_pos hapos _
  rcases Nat.eq_zero_or_pos n with h | h
  · have hB0 : B = 0 := by rw [hB, h]; simp
    rw [hB0, h] at hkey
    rw [h] at hc
    simp only [pow_zero, mul_one, Nat.cast_zero, zero_mul] at hkey
    linarith
  · have e : a ^ n = a * a ^ (n - 1) := by
      rw [← pow_succ']; congr 1; omega
    have hBa : (B : R) < a := ha B
    have h1 : a ^ n ≤ |(Int.castRingHom R) (P.coeff n)| * a ^ n :=
      le_mul_of_one_le_left (pow_pos hapos n).le hc
    rw [e] at h1 hkey
    nlinarith

theorem sb_main :
    (∀ {R : Type} [CommRing R] [LinearOrder R] [IsStrictOrderedRing R]
      (a : R),
      (∀ n : ℕ, (n : R) < a) →
      ∀ P : Polynomial ℤ,
        Polynomial.eval₂ (Int.castRingHom R) a P = 0 → P = 0) ∧
    (∀ {R : Type} [CommRing R] [LinearOrder R] [IsStrictOrderedRing R]
      (hdisc : ∀ x : R, 0 < x → 1 ≤ x)
      (a : R),
      (∀ n : ℕ, (n : R) < a) →
      ∀ d : ℕ, 2 ≤ d →
        ∃ M' : Set R,
          (∀ x ∈ M', 0 ≤ x) ∧
          0 ∈ M' ∧ 1 ∈ M' ∧
          (∀ x ∈ M', ∀ y ∈ M', x + y ∈ M' ∧ x * y ∈ M') ∧
          (∀ x ∈ M', ∀ y ∈ M', x ≤ y → ∃ z ∈ M', x + z = y) ∧
          (∀ x ∈ M', x = 0 ∨ ∃ y ∈ M', y + 1 = x) ∧
          (∀ n : ℕ, (n : R) ∈ M') ∧
          a ∉ M' ∧
          (∃ b ∈ M', a < b)) := by
  refine ⟨fun a ha P h0 => sb_p1 a ha P h0, ?_⟩
  intro R _ _ _ hdisc a ha _ _
  have ha1 : (1 : R) ≤ a := by simpa using (ha 1).le
  have hapos : (0 : R) < a := lt_of_lt_of_le zero_lt_one ha1
  set T := (Polynomial.eval₂RingHom (Int.castRingHom R) (2 * a)).range with hT
  refine ⟨{x | x ∈ T ∧ 0 ≤ x}, fun x hx => hx.2, ⟨T.zero_mem, le_rfl⟩, ⟨T.one_mem, zero_le_one⟩,
    fun x hx y hy => ⟨⟨T.add_mem hx.1 hy.1, add_nonneg hx.2 hy.2⟩,
      ⟨T.mul_mem hx.1 hy.1, mul_nonneg hx.2 hy.2⟩⟩,
    fun x hx y hy hxy => ⟨y - x, ⟨T.sub_mem hy.1 hx.1, sub_nonneg.mpr hxy⟩, add_sub_cancel x y⟩,
    fun x hx => ?_, fun n => ⟨natCast_mem T n, Nat.cast_nonneg n⟩, ?_, ?_⟩
  · rcases hx.2.eq_or_lt with h | h
    · exact Or.inl h.symm
    · exact Or.inr ⟨x - 1, ⟨T.sub_mem hx.1 T.one_mem, sub_nonneg.mpr (hdisc x h)⟩, sub_add_cancel x 1⟩
  · rintro ⟨⟨Q, hQ⟩, -⟩
    simp only [Polynomial.coe_eval₂RingHom] at hQ
    have hz : Polynomial.eval₂ (Int.castRingHom R) a (Q.comp (C 2 * X) - X) = 0 := by
      rw [eval₂_sub, eval₂_comp, eval₂_X]
      simp [hQ]
    have h0 := sb_p1 a ha _ hz
    have h1 : Q.comp (C 2 * X) = X := sub_eq_zero.mp h0
    have h2 := congrArg (fun p => (Polynomial.derivative p).eval 0) h1
    simp [Polynomial.derivative_comp] at h2
    omega
  · refine ⟨2 * a, ⟨⟨X, by simp⟩, by positivity⟩, by linarith⟩

end OMA.S_mo_242701

theorem OMA.solution : type_of% @OMA.S_mo_242701.main := OMA.S_mo_242701.sb_main
