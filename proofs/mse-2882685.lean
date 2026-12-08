import OMAStatements.S_mse_2882685
import Mathlib

theorem OMA.solution : type_of% @OMA.S_mse_2882685.main := by
  intro x y
  have cube_mono : ∀ u v : ℤ, u ≤ v → u ^ 3 ≤ v ^ 3 := by
    intro u v huv
    nlinarith [mul_nonneg (sub_nonneg.2 huv) (add_nonneg (sq_nonneg (u + v)) (add_nonneg (sq_nonneg u) (sq_nonneg v)))]
  constructor
  · intro h
    rcases lt_trichotomy y 0 with hy | hy | hy
    · have h1 : x ≤ y - 1 ∨ y ≤ x := by omega
      rcases h1 with h1 | h1
      · have := cube_mono x (y - 1) h1
        nlinarith [sq_nonneg y]
      · have := cube_mono y x h1
        nlinarith
    · subst hy
      refine ⟨?_, rfl⟩
      have h' : x ^ 3 = 1 := by linarith
      have h1 : x ≤ 0 ∨ x = 1 ∨ 2 ≤ x := by omega
      rcases h1 with h1 | h1 | h1
      · have := cube_mono x 0 h1
        linarith
      · exact h1
      · have := cube_mono 2 x h1
        linarith
    · have h1 : x ≤ y ∨ y + 1 ≤ x := by omega
      rcases h1 with h1 | h1
      · have := cube_mono x y h1
        nlinarith
      · have := cube_mono (y + 1) x h1
        nlinarith
  · rintro ⟨rfl, rfl⟩
    norm_num
