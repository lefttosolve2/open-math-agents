import OMAStatements.S_mo_22687

namespace OMA.P_mo_22687

open OMA.S_mo_22687

theorem disproof : ¬ (type_of% @OMA.S_mo_22687.main) := by
  intro hmain
  let f : ℝ → ℝ := fun x => x ^ 2 / 2
  let g : ℝ → ℝ := fun x => x
  have hderiv : ∀ x, HasDerivAt f (g x) x := by
    intro x
    have h := ((hasDerivAt_pow 2 x).div_const 2)
    exact h.congr_deriv (by simp [g])
  have hbdd : ∃ m : ℝ, ∀ x, m ≤ f x := ⟨0, fun x => by dsimp only [f]; positivity⟩
  have hlip : ∃ L : ℝ, 0 ≤ L ∧ ∀ x y, |g x - g y| ≤ L * |x - y| :=
    ⟨1, zero_le_one, fun x y => by simp [g]⟩
  have hsw : StrongWolfe f g (1 / 4) (1 / 2) 1 (-g 1) (1 / 2) := by
    refine ⟨by norm_num, ?_, ?_⟩
    · simp only [f, g]
      norm_num
    · simp only [g]
      norm_num
  have hres := hmain f g hderiv hbdd hlip (1 / 4) (1 / 2) 1 (1 / 2)
    (by norm_num) (by norm_num) (by norm_num) (by simp [g]) hsw (-1 / 2)
  dsimp only [g] at hres
  rcases hres with h0 | ⟨a₁, _, hne⟩
  · norm_num at h0
  · apply hne
    ring

end OMA.P_mo_22687

theorem OMA.disproof : ¬ (type_of% @OMA.S_mo_22687.main) :=
  OMA.P_mo_22687.disproof
