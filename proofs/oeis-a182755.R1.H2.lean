import OMAReductions.R_oeis_a182755_R1
-- Step oeis-a182755.R1.H2: hypothesis H2 of reduction oeis-a182755.R1
-- Credit: @moopmopper
-- H2: for 3 ≤ n, with x = a (n - 2), y = a (n - 1), z = a n:
--   (x + y) * (x + z) * (y + z) = 130 * (x * y * z).
-- Closed forms (induction on m, using a (k + 3) = 90 * a (k + 1)):
--   a (2m+1) = 90^m, a (2m+2) = 35 * 90^m, hence a (2m+3) = 90 * 90^m, a (2m+4) = 3150 * 90^m.
-- n = 2m+3: (x, y, z) = (t, 35 t, 90 t) with t = 90^m; both sides equal 409500 t^3.
-- n = 2m+4: (x, y, z) = (35 t, 90 t, 3150 t); both sides equal 1289925000 t^3.

namespace OMA.P_oeis_a182755_R1_H2

open OMA.S_oeis_a182755

theorem a_step (k : ℕ) : a (k + 3) = 90 * a (k + 1) := rfl

theorem a_odd (m : ℕ) : a (2 * m + 1) = 90 ^ m := by
  induction m with
  | zero => rfl
  | succ m ih =>
    rw [show 2 * (m + 1) + 1 = 2 * m + 3 by omega, a_step, ih]
    ring

theorem a_even (m : ℕ) : a (2 * m + 2) = 35 * 90 ^ m := by
  induction m with
  | zero => rfl
  | succ m ih =>
    rw [show 2 * (m + 1) + 2 = 2 * m + 1 + 3 by omega, a_step,
      show 2 * m + 1 + 1 = 2 * m + 2 by omega, ih]
    ring

theorem a_odd' (m : ℕ) : a (2 * m + 3) = 90 * 90 ^ m := by
  rw [a_step, a_odd]

theorem a_even' (m : ℕ) : a (2 * m + 4) = 3150 * 90 ^ m := by
  rw [show 2 * m + 4 = 2 * m + 1 + 3 by omega, a_step,
    show 2 * m + 1 + 1 = 2 * m + 2 by omega, a_even]
  ring

end OMA.P_oeis_a182755_R1_H2

open OMA.P_oeis_a182755_R1_H2 OMA.S_oeis_a182755 in
theorem OMA.solution : OMA.R_oeis_a182755_R1.H2 := by
  intro n hn
  obtain ⟨m, hm | hm⟩ : ∃ m, n = 2 * m + 3 ∨ n = 2 * m + 4 := ⟨(n - 3) / 2, by omega⟩
  · subst hm
    rw [show 2 * m + 3 - 2 = 2 * m + 1 by omega, show 2 * m + 3 - 1 = 2 * m + 2 by omega,
      a_odd m, a_even m, a_odd' m]
    ring
  · subst hm
    rw [show 2 * m + 4 - 2 = 2 * m + 2 by omega, show 2 * m + 4 - 1 = 2 * m + 3 by omega,
      a_even m, a_odd' m, a_even' m]
    ring
