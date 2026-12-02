import OMAStatements.S_mo_134762
import Mathlib

open OMA.S_mo_134762

theorem OMA.key {n : ℕ} (u v : Fin n → ℝ) (s : ℝ) :
    (∏ i, ((1 - u i) * s^2 - 2 * v i * s + (1 + u i))) =
      (s^2 + 1)^n * productAt u v ((s^2 - 1) / (s^2 + 1)) (2 * s / (s^2 + 1)) := by
  have hs : s^2 + 1 ≠ 0 := by positivity
  unfold productAt
  have h : ∀ i, ((1 - u i) * s^2 - 2 * v i * s + (1 + u i)) =
      (s^2 + 1) * (1 - (u i * ((s^2 - 1) / (s^2 + 1)) + v i * (2 * s / (s^2 + 1)))) := by
    intro i
    field_simp
    ring
  simp_rw [h]
  rw [Finset.prod_mul_distrib, Finset.prod_const, Finset.card_univ, Fintype.card_fin]

theorem OMA.solution : type_of% @OMA.S_mo_134762.main := by
  intro n _ u v _ _
  constructor
  · intro H s
    unfold polynomialTest
    rw [OMA.key]
    have hs : (0:ℝ) < s^2 + 1 := by positivity
    apply mul_lt_mul_of_pos_left _ (pow_pos hs n)
    apply H
    · field_simp
      ring
    · left
      intro h
      rw [div_eq_one_iff_eq hs.ne'] at h
      linarith
  · intro H x y hxy hne
    have hx : x ≠ 1 := by
      intro h1
      rcases hne with h | h
      · exact h h1
      · apply h
        subst h1
        nlinarith [sq_nonneg y]
    have h1x : (1:ℝ) - x ≠ 0 := sub_ne_zero.mpr (Ne.symm hx)
    set s := y / (1 - x) with hsdef
    have hs : (0:ℝ) < s^2 + 1 := by positivity
    have hs1 : s^2 + 1 = 2 / (1 - x) := by
      rw [hsdef]
      field_simp
      nlinarith
    have ex : (s^2 - 1) / (s^2 + 1) = x := by
      rw [div_eq_iff hs.ne']
      rw [hsdef]
      field_simp
      nlinarith
    have ey : 2 * s / (s^2 + 1) = y := by
      rw [hs1, hsdef]
      field_simp
    have := H s
    unfold polynomialTest at this
    rw [OMA.key, ex, ey] at this
    exact lt_of_mul_lt_mul_left this (pow_pos hs n).le
