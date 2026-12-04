import OMAStatements.S_mo_401389
import Mathlib

/-!
Christoffel–Darboux plus summation by parts. With a n the n-th diagonal term and B n the
boundary kernel, B 0 = 1 and B (n + 1) = B n + a (n + 1) (from the three-term recurrence,
both off and on the diagonal). The identity then follows by induction on N.
-/

theorem OMA.solution : type_of% @OMA.S_mo_401389.main := by
  have h0 : ∀ z : ℝ, OMA.S_mo_401389.hermite 0 z = 1 := fun _ => rfl
  have h1 : ∀ z : ℝ, OMA.S_mo_401389.hermite (0 + 1) z = 2 * z := fun _ => rfl
  have hrec : ∀ (n : ℕ) (z : ℝ), OMA.S_mo_401389.hermite (n + 1 + 1) z =
      2 * z * OMA.S_mo_401389.hermite (n + 1) z
        - 2 * ((n + 1 : ℕ) : ℝ) * OMA.S_mo_401389.hermite n z := fun _ _ => rfl
  intro N x y t
  have hA : OMA.S_mo_401389.boundary 0 x y = 1 := by
    unfold OMA.S_mo_401389.boundary
    split_ifs with hxy
    · simp [h0]
    · have hd : x - y ≠ 0 := sub_ne_zero.mpr hxy
      rw [div_eq_iff (mul_ne_zero (by positivity) hd), h1, h1, h0, h0]
      simp
      ring
  have hB : ∀ n : ℕ, OMA.S_mo_401389.boundary (n + 1) x y = OMA.S_mo_401389.boundary n x y
      + OMA.S_mo_401389.hermite (n + 1) x * OMA.S_mo_401389.hermite (n + 1) y
        / (2 ^ (n + 1) * ((n + 1).factorial : ℝ)) := by
    intro n
    unfold OMA.S_mo_401389.boundary
    by_cases hxy : x = y
    · subst hxy
      rw [if_pos rfl, if_pos rfl, Nat.add_sub_cancel]
      cases n with
      | zero =>
        rw [hrec 0 x, h1, h0]
        simp
        ring
      | succ m =>
        rw [hrec (m + 1) x, Nat.add_sub_cancel, hrec m x, Nat.factorial_succ, Nat.factorial_succ]
        push_cast
        field_simp
        ring
    · have hd : x - y ≠ 0 := sub_ne_zero.mpr hxy
      rw [if_neg hxy, if_neg hxy, hrec n x, hrec n y, Nat.factorial_succ]
      push_cast
      field_simp
      ring
  induction N with
  | zero => simp [hA, h0]
  | succ N ih =>
    rw [Finset.sum_range_succ, ih, Finset.sum_range_succ, hB N]
    ring
