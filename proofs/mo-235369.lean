import OMAStatements.S_mo_235369
import Mathlib

theorem OMA.H_rec_235369 (k : ℕ) (x : ℝ) :
    OMA.S_mo_235369.H (k + 2) x =
      2 * x * OMA.S_mo_235369.H (k + 1) x - 2 * ((k : ℝ) + 1) * OMA.S_mo_235369.H k x := by
  rw [OMA.S_mo_235369.H]

theorem OMA.solution : type_of% @OMA.S_mo_235369.main := by
  intro n x y hxy
  have hne : y - x ≠ 0 := sub_ne_zero.mpr (Ne.symm hxy)
  induction n with
  | zero =>
    have h2x : OMA.S_mo_235369.H 2 x = 4 * x ^ 2 - 2 := by
      simp only [OMA.S_mo_235369.H]; push_cast; ring
    have h2y : OMA.S_mo_235369.H 2 y = 4 * y ^ 2 - 2 := by
      simp only [OMA.S_mo_235369.H]; push_cast; ring
    have h1x : OMA.S_mo_235369.H 1 x = 2 * x := by simp only [OMA.S_mo_235369.H]
    have h1y : OMA.S_mo_235369.H 1 y = 2 * y := by simp only [OMA.S_mo_235369.H]
    have h0y : OMA.S_mo_235369.H 0 y = 1 := by simp only [OMA.S_mo_235369.H]
    simp only [zero_add, Finset.sum_range_one, h2x, h2y, h1x, h1y, h0y, Nat.factorial]
    push_cast
    field_simp
    ring
  | succ n ih =>
    rw [Finset.sum_range_succ, ih]
    have hx3 : OMA.S_mo_235369.H (n + 1 + 2) x =
        2 * x * OMA.S_mo_235369.H (n + 2) x - 2 * ((n : ℝ) + 2) * OMA.S_mo_235369.H (n + 1) x := by
      have h := OMA.H_rec_235369 (n + 1) x
      rw [h]; push_cast; ring
    have hy3 : OMA.S_mo_235369.H (n + 1 + 2) y =
        2 * y * OMA.S_mo_235369.H (n + 2) y - 2 * ((n : ℝ) + 2) * OMA.S_mo_235369.H (n + 1) y := by
      have h := OMA.H_rec_235369 (n + 1) y
      rw [h]; push_cast; ring
    have hy2 := OMA.H_rec_235369 n y
    have hf : ((n + 1 + 1).factorial : ℝ) = ((n : ℝ) + 2) * ((n + 1).factorial : ℝ) := by
      rw [Nat.factorial_succ (n + 1)]; push_cast; ring
    have hfne : ((n + 1).factorial : ℝ) ≠ 0 := by positivity
    have hp : (2 : ℝ) ^ n ≠ 0 := by positivity
    have hn2 : (n : ℝ) + 2 ≠ 0 := by positivity
    rw [hx3, hy3, hf]
    rw [show n + 1 + 1 = n + 2 from rfl]
    rw [hy2]
    push_cast
    generalize OMA.S_mo_235369.H (n + 1) x = a
    generalize OMA.S_mo_235369.H (n + 2) x = b
    generalize OMA.S_mo_235369.H (n + 1) y = c
    generalize OMA.S_mo_235369.H n y = e
    generalize ((n + 1).factorial : ℝ) = f at hfne ⊢
    field_simp
    ring
