import OMAStatements.S_mo_332885
import Mathlib

theorem OMA.solution : type_of% @OMA.S_mo_332885.main := by
  constructor
  · refine ⟨⟨1, 1⟩, rfl, ?_⟩
    norm_num [Zsqrtd.norm]
  · rintro ⟨a, b⟩ hn
    have hn0 : a ^ 2 - 3 * b ^ 2 = -1 := by
      change a * a - 3 * b * b = -1 at hn
      nlinarith
    have hz : (a : ZMod 3) ^ 2 = -1 := by
      have hh : ((a ^ 2 - 3 * b ^ 2 : ℤ) : ZMod 3) = -1 :=
        congrArg (fun n : ℤ => (n : ZMod 3)) hn0
      have h3 : (3 : ZMod 3) = 0 := by decide
      simpa [Int.cast_sub, Int.cast_mul, Int.cast_pow, h3] using hh
    have he : ∀ x : ZMod 3, x ^ 2 ≠ -1 := by decide
    exact he a hz
