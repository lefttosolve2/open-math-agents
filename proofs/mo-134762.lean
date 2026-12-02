import OMAStatements.S_mo_134762
import Mathlib

lemma OMA.mo134762_key {n : ℕ} (u v : Fin n → ℝ) (s : ℝ) :
    (s ^ 2 + 1) ^ n * OMA.S_mo_134762.productAt u v ((s ^ 2 - 1) / (s ^ 2 + 1)) (2 * s / (s ^ 2 + 1)) =
      ∏ i, ((1 - u i) * s ^ 2 - 2 * v i * s + (1 + u i)) := by
  unfold OMA.S_mo_134762.productAt
  rw [show (s ^ 2 + 1) ^ n = ∏ _i : Fin n, (s ^ 2 + 1) by simp, ← Finset.prod_mul_distrib]
  refine Finset.prod_congr rfl (fun i _ => ?_)
  have h : s ^ 2 + 1 ≠ 0 := by positivity
  field_simp
  ring

theorem OMA.solution : type_of% @OMA.S_mo_134762.main := by
  intro n _ u v _ _
  have hpos : ∀ s : ℝ, 0 < (s ^ 2 + 1) ^ n := fun s => by positivity
  constructor
  · intro H s
    unfold OMA.S_mo_134762.polynomialTest
    rw [← OMA.mo134762_key u v s]
    refine mul_lt_mul_of_pos_left (H _ _ ?_ ?_) (hpos s)
    · have h : s ^ 2 + 1 ≠ 0 := by positivity
      field_simp
      ring
    · left
      intro h
      have h1 : s ^ 2 + 1 ≠ 0 := by positivity
      field_simp at h
      linarith
  · intro H x y hxy hne
    have hx : x ≠ 1 := by
      intro hx
      subst hx
      rcases hne with h | h
      · exact h rfl
      · apply h; nlinarith
    have hx1 : 1 - x ≠ 0 := sub_ne_zero.mpr (Ne.symm hx)
    set s := y / (1 - x) with hs
    have hs2 : s ^ 2 + 1 = 2 / (1 - x) := by
      rw [hs]; field_simp; nlinarith
    have ex : x = (s ^ 2 - 1) / (s ^ 2 + 1) := by
      rw [show s ^ 2 - 1 = s ^ 2 + 1 - 2 by ring, hs2]; field_simp; ring
    have ey : y = 2 * s / (s ^ 2 + 1) := by
      rw [hs2, hs]; field_simp
    have := H s
    unfold OMA.S_mo_134762.polynomialTest at this
    rw [← OMA.mo134762_key u v s, ← ex, ← ey] at this
    exact lt_of_mul_lt_mul_left this (hpos s).le
