import OMAStatements.S_mo_73471
import Mathlib

/-!
Take the zero power series: every point is a root, and its coefficients have norm 0 ≤ 1.
A bound `B 0 > 0` would then have to be at most `‖y‖` for every nonzero `y`, but the
field of `2`-adic complex numbers is nontrivially normed, so some `y` has `0 < ‖y‖ < B 0`.
-/

theorem OMA.solution : type_of% @OMA.S_mo_73471.main := by
  rintro ⟨B, hB⟩
  obtain ⟨hpos, hroot⟩ := hB 0 (fun n => by simp)
  have hz : ∀ z : PadicComplex 2, OMA.S_mo_73471.IsRoot 0 z := by
    intro z
    unfold OMA.S_mo_73471.IsRoot
    simp
  obtain ⟨y, hy0, hyB⟩ := NormedField.exists_norm_lt (PadicComplex 2) hpos
  have hne : (0 : PadicComplex 2) ≠ y := fun h => by
    rw [← h, norm_zero] at hy0
    exact lt_irrefl 0 hy0
  have := hroot 0 y (hz 0) (hz y) hne
  rw [zero_sub, norm_neg] at this
  linarith
