import OMAStatements.S_mse_2922924
import Mathlib

theorem OMA.solution : type_of% @OMA.S_mse_2922924.main := by
  refine ⟨Equiv.ofBijective (fun x : Set.Icc (0 : ℝ) 1 =>
    (⟨x.1 / 100, by constructor <;> nlinarith [x.2.1, x.2.2]⟩ : Set.Icc (0 : ℝ) (1 / 100))) ⟨?_, ?_⟩⟩
  · intro x y h
    apply Subtype.ext
    have := congrArg Subtype.val h
    simp only at this
    linarith
  · rintro ⟨y, hy0, hy1⟩
    exact ⟨⟨100 * y, by constructor <;> linarith⟩, Subtype.ext (by simp only; ring)⟩
