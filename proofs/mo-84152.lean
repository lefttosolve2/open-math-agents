import OMAStatements.S_mo_84152
import Mathlib.Data.ZMod.Basic
import Mathlib.FieldTheory.Finite.Basic
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

private lemma no_int_sol (q : ℕ) (a : ℤ) (hq : q.Prime)
    (ha : ¬ ∃ t : ZMod q, t ^ 2 = (a : ZMod q)) :
    ∀ D : ℕ, 0 < D → ∀ X Y : ℤ, Y ^ 2 = (q : ℤ) * X ^ 2 + a * (D : ℤ) ^ 2 → False := by
  haveI : Fact q.Prime := ⟨hq⟩
  intro D
  induction D using Nat.strong_induction_on with
  | h D ih =>
    intro hD X Y hEq
    have hmod : ((Y : ZMod q) ^ 2) = (a : ZMod q) * ((D : ZMod q) ^ 2) := by
      have h1 := congrArg (Int.cast : ℤ → ZMod q) hEq
      simp only [Int.cast_pow, Int.cast_add, Int.cast_mul, Int.cast_natCast,
        ZMod.natCast_self, zero_mul, zero_add] at h1
      exact h1
    by_cases hD0 : (D : ZMod q) = 0
    · have hqD : q ∣ D := (ZMod.natCast_eq_zero_iff D q).mp hD0
      rw [hD0, zero_pow two_ne_zero, mul_zero] at hmod
      have hY0 : (Y : ZMod q) = 0 := by
        rw [sq] at hmod; exact mul_self_eq_zero.mp hmod
      have hqY : (q : ℤ) ∣ Y := (ZMod.intCast_zmod_eq_zero_iff_dvd Y q).mp hY0
      rcases hqD with ⟨D', hDD'⟩
      rcases hqY with ⟨Y', hYY'⟩
      have hD'pos : 0 < D' := by
        rcases Nat.eq_zero_or_pos D' with rfl | h
        · omega
        · exact h
      have hD'lt : D' < D := by
        have hq2 : 2 ≤ q := hq.two_le
        nlinarith
      have hqne : (q : ℤ) ≠ 0 := by exact_mod_cast hq.ne_zero
      have hEq1 : (q : ℤ) * Y' ^ 2 = X ^ 2 + a * (q : ℤ) * (D' : ℤ) ^ 2 := by
        have h2 : (q : ℤ) * ((q : ℤ) * Y' ^ 2) = (q : ℤ) * (X ^ 2 + a * (q : ℤ) * (D' : ℤ) ^ 2) := by
          have hDcast : (D : ℤ) = (q : ℤ) * (D' : ℤ) := by exact_mod_cast hDD'
          rw [hYY', hDcast] at hEq
          linarith
        exact mul_left_cancel₀ hqne h2
      have hXmod : ((X : ZMod q) ^ 2) = 0 := by
        have h1 := congrArg (Int.cast : ℤ → ZMod q) hEq1
        simp only [Int.cast_mul, Int.cast_natCast, Int.cast_pow, Int.cast_add,
          ZMod.natCast_self, zero_mul, mul_zero, add_zero] at h1
        exact h1.symm
      have hX0 : (X : ZMod q) = 0 := by
        rw [sq] at hXmod; exact mul_self_eq_zero.mp hXmod
      have hqX : (q : ℤ) ∣ X := (ZMod.intCast_zmod_eq_zero_iff_dvd X q).mp hX0
      rcases hqX with ⟨X', hXX'⟩
      have hEq2 : Y' ^ 2 = (q : ℤ) * X' ^ 2 + a * (D' : ℤ) ^ 2 := by
        have h2 : (q : ℤ) * Y' ^ 2 = (q : ℤ) * ((q : ℤ) * X' ^ 2 + a * (D' : ℤ) ^ 2) := by
          rw [hXX'] at hEq1
          linarith
        exact mul_left_cancel₀ hqne h2
      exact ih D' hD'lt hD'pos X' Y' hEq2
    · apply ha
      refine ⟨(Y : ZMod q) * (D : ZMod q)⁻¹, ?_⟩
      rw [mul_pow, hmod, mul_assoc, ← mul_pow, mul_inv_cancel₀ hD0, one_pow, mul_one]

theorem OMA.solution : type_of% @OMA.S_mo_84152.main := by
  intro q a hq ha
  have hpart1 : ¬ ∃ x y : ℚ, y ^ 2 = (q : ℚ) * x ^ 2 + (a : ℚ) := by
    rintro ⟨x, y, hxy⟩
    let D : ℕ := x.den * y.den
    have hDpos : 0 < D := Nat.mul_pos x.pos y.pos
    let X : ℤ := x.num * (y.den : ℤ)
    let Y : ℤ := y.num * (x.den : ℤ)
    have hX : (X : ℚ) = x * (D : ℚ) := by
      dsimp only [X, D]
      push_cast
      have hx := Rat.mul_den_eq_num x
      have : (x.num : ℚ) = x * (x.den : ℚ) := hx.symm
      rw [this]; ring
    have hY : (Y : ℚ) = y * (D : ℚ) := by
      dsimp only [Y, D]
      push_cast
      have hy := Rat.mul_den_eq_num y
      have : (y.num : ℚ) = y * (y.den : ℚ) := hy.symm
      rw [this]; ring
    have hEqQ : ((Y ^ 2 : ℤ) : ℚ) = (((q : ℤ) * X ^ 2 + a * (D : ℤ) ^ 2 : ℤ) : ℚ) := by
      push_cast
      rw [hX, hY]
      calc (y * (D : ℚ)) ^ 2 = y ^ 2 * (D : ℚ) ^ 2 := by ring
        _ = ((q : ℚ) * x ^ 2 + (a : ℚ)) * (D : ℚ) ^ 2 := by rw [hxy]
        _ = (q : ℚ) * (x * (D : ℚ)) ^ 2 + (a : ℚ) * (D : ℚ) ^ 2 := by ring
    have hEqZ : Y ^ 2 = (q : ℤ) * X ^ 2 + a * (D : ℤ) ^ 2 := Int.cast_injective hEqQ
    exact no_int_sol q a hq ha D hDpos X Y hEqZ
  refine ⟨hpart1, ?_⟩
  rintro ⟨x, y, hxy⟩
  apply hpart1
  refine ⟨x ^ 2, y, ?_⟩
  calc y ^ 2 = (q : ℚ) * x ^ 4 + (a : ℚ) := hxy
    _ = (q : ℚ) * (x ^ 2) ^ 2 + (a : ℚ) := by ring
