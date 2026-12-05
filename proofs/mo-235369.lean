import OMAStatements.S_mo_235369
import Mathlib
open OMA.S_mo_235369
namespace OMAAux_S_mo_235369

theorem main_aux :
    ∀ (n : ℕ) (x y : ℝ), x ≠ y →
      ∑ k ∈ Finset.range (n + 1), H (k + 1) x * H k y / (2 ^ k * (k.factorial : ℝ)) =
        1 / (2 ^ (n + 2) * ((n + 1).factorial : ℝ)) *
          (2 * (((n : ℝ) + 2) * H (n + 1) x * H (n + 1) y -
              ((n : ℝ) + 1) * H (n + 2) x * H n y) / (y - x) +
            (H (n + 2) x * H (n + 1) y - H (n + 1) x * H (n + 2) y) / (y - x) ^ 2)  := by
  intro n x y hxy
  have h0 : y - x ≠ 0 := sub_ne_zero.mpr (Ne.symm hxy)
  have rec2 : ∀ (k : ℕ) (z : ℝ), H (k + 2) z = 2 * z * H (k + 1) z - 2 * ((k : ℝ) + 1) * H k z :=
    fun k z => rfl
  induction n with
  | zero =>
    have a0 : ∀ z, H 0 z = 1 := fun z => rfl
    have a1 : ∀ z, H 1 z = 2 * z := fun z => rfl
    simp only [zero_add, Finset.sum_range_one, rec2, a0, a1, Nat.factorial]
    push_cast
    field_simp
    ring
  | succ n ih =>
    rw [Finset.sum_range_succ, ih]
    have e3 : ∀ z, H (n + 1 + 2) z = 2 * z * H (n + 2) z - 2 * ((n : ℝ) + 2) * H (n + 1) z := by
      intro z
      rw [rec2 (n+1) z]
      push_cast
      ring
    have e4 : n + 1 + 1 = n + 2 := rfl
    have f1 : ((n + 1 + 1).factorial : ℝ) = ((n:ℝ) + 2) * ((n + 1).factorial : ℝ) := by
      rw [Nat.factorial_succ (n+1)]; push_cast; ring
    have f2 : ((n + 1).factorial : ℝ) = ((n:ℝ) + 1) * (n.factorial : ℝ) := by
      rw [Nat.factorial_succ n]; push_cast; ring
    have hf : (n.factorial : ℝ) ≠ 0 := by exact_mod_cast n.factorial_ne_zero
    have p1 : ((n:ℝ) + 1) ≠ 0 := by positivity
    have p2 : ((n:ℝ) + 2) ≠ 0 := by positivity
    rw [e3 x, e3 y, f1, f2, e4]
    push_cast
    rw [rec2 n x, rec2 n y]
    have q1 : (2:ℝ) ^ (n + 1 + 2) = 8 * 2 ^ n := by ring
    have q2 : (2:ℝ) ^ (n + 2) = 4 * 2 ^ n := by ring
    have q3 : (2:ℝ) ^ (n + 1) = 2 * 2 ^ n := by ring
    rw [q1, q2, q3]
    have h2 : (2:ℝ) ^ n ≠ 0 := by positivity
    field_simp
    ring
end OMAAux_S_mo_235369

theorem OMA.solution : type_of% @OMA.S_mo_235369.main := by exact @OMAAux_S_mo_235369.main_aux
