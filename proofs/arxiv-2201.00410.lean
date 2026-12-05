import OMAStatements.S_arxiv_2201_00410
import Mathlib

open Polynomial Polynomial.Chebyshev

theorem OMA.solution : type_of% @OMA.S_arxiv_2201_00410.main := by
  have hTU : ∀ (m : ℤ) (k : ℕ), 2 * T ℝ k * U ℝ m = U ℝ (m + k) + U ℝ (m - k) := by
    intro m k
    induction k using Nat.twoStepInduction with
    | zero => simp; ring
    | one =>
      simp only [Nat.cast_one, T_one]
      rw [U_add_one]
      ring
    | more k ih0 ih1 =>
      have hT : T ℝ ((k : ℤ) + 2) = 2 * X * T ℝ (k + 1) - T ℝ k := T_add_two ℝ k
      have h1 : U ℝ (m + (k : ℤ) + 2) = 2 * X * U ℝ (m + k + 1) - U ℝ (m + k) :=
        U_add_two ℝ (m + k)
      have h2 : U ℝ (m - (k : ℤ) - 2) = 2 * X * U ℝ (m - k - 1) - U ℝ (m - k) :=
        U_sub_two ℝ (m - k)
      push_cast at ih1 ⊢
      rw [show m + ((k : ℤ) + 2) = m + k + 2 by ring,
        show m - ((k : ℤ) + 2) = m - k - 2 by ring, hT, h1, h2]
      rw [show m + ((k : ℤ) + 1) = m + k + 1 by ring,
        show m - ((k : ℤ) + 1) = m - k - 1 by ring] at ih1
      linear_combination 2 * X * ih1 - ih0
  have hQ : ∀ (κ α : ℕ), U ℝ ((α : ℤ) * κ - 1) =
      U ℝ ((κ : ℤ) - 1) * (U ℝ ((α : ℤ) - 1)).comp (T ℝ κ) := by
    intro κ α
    induction α using Nat.twoStepInduction with
    | zero => simp
    | one => simp
    | more α ih0 ih1 =>
      push_cast at ih1 ⊢
      have h1 := hTU (((α : ℤ) + 1) * κ - 1) κ
      rw [show ((α : ℤ) + 1) * κ - 1 + κ = ((α : ℤ) + 2) * κ - 1 by ring,
        show ((α : ℤ) + 1) * κ - 1 - κ = (α : ℤ) * κ - 1 by ring] at h1
      rw [show ((α : ℤ) + 1 - 1) = α by ring] at ih1
      rw [show ((α : ℤ) + 2 - 1) = α + 1 by ring, U_add_one ℝ (α : ℤ)]
      have hc : (2 * X * U ℝ (α : ℤ) - U ℝ ((α : ℤ) - 1)).comp (T ℝ κ) =
          2 * T ℝ κ * (U ℝ (α : ℤ)).comp (T ℝ κ) - (U ℝ ((α : ℤ) - 1)).comp (T ℝ κ) := by
        simp
      rw [hc]
      linear_combination (-1) * h1 + 2 * T ℝ κ * ih1 - ih0
  have hE : ∀ (κ α : ℕ) (x : ℝ), (U ℝ ((α : ℤ) * κ - 1)).eval x =
      (U ℝ ((κ : ℤ) - 1)).eval x * (U ℝ ((α : ℤ) - 1)).eval ((T ℝ κ).eval x) := by
    intro κ α x
    rw [hQ κ α, eval_mul, eval_comp]
  intro κ hκ x y hx hy
  have hE1 : ∀ x : ℝ, (U ℝ (((1 : ℕ) : ℤ) * κ - 1)).eval x = (U ℝ ((κ : ℤ) - 1)).eval x := by
    intro x
    rw [hE κ 1 x]
    simp
  have hE2 : ∀ x : ℝ, (U ℝ (((2 : ℕ) : ℤ) * κ - 1)).eval x =
      (U ℝ ((κ : ℤ) - 1)).eval x * (2 * (T ℝ κ).eval x) := by
    intro x
    rw [hE κ 2 x, show (((2 : ℕ) : ℤ) - 1) = 1 by norm_num, U_one]
    simp
  constructor
  · intro h
    have h12 := h 1 2 le_rfl (by norm_num)
    rw [hE1 x, hE2 y, hE1 y, hE2 x] at h12
    have h3 : (U ℝ ((κ : ℤ) - 1)).eval x * (U ℝ ((κ : ℤ) - 1)).eval y *
        ((T ℝ κ).eval x - (T ℝ κ).eval y) = 0 := by
      linear_combination (-1 / 2 : ℝ) * h12
    rcases mul_eq_zero.mp h3 with h4 | h4
    · rcases mul_eq_zero.mp h4 with h5 | h5
      · left; exact h5
      · right; left; exact h5
    · right; right; exact sub_eq_zero.mp h4
  · rintro (h | h | h) α β hα hβ
    · rw [hE κ α x, hE κ β x, h]; ring
    · rw [hE κ α y, hE κ β y, h]; ring
    · rw [hE κ α x, hE κ β y, hE κ α y, hE κ β x, h]; ring
