import OMAStatements.S_mo_22687
open OMA.S_mo_22687
namespace OMAAux_S_mo_22687

theorem main_aux : ¬ (∀ (f g : ℝ → ℝ), (∀ x, HasDerivAt f (g x) x) →
      (∃ m : ℝ, ∀ x, m ≤ f x) →
      (∃ L : ℝ, 0 ≤ L ∧ ∀ x y, |g x - g y| ≤ L * |x - y|) →
      ∀ (c₁ c₂ x₀ a₀ : ℝ), 0 < c₁ → c₁ < c₂ → c₂ < 1 →
        g x₀ ≠ 0 → StrongWolfe f g c₁ c₂ x₀ (-g x₀) a₀ →
        ∀ β₁ : ℝ,
          let d₀ := -g x₀
          let x₁ := x₀ + a₀ * d₀
          let d₁ := -g x₁ + β₁ * d₀
          g x₁ = 0 ∨ ∃ a₁ : ℝ, StrongWolfe f g c₁ c₂ x₁ d₁ a₁ ∧
            d₁ * (g (x₁ + a₁ * d₁) - g x₁) ≠ 0) := by
  intro H
  have hf : ∀ x : ℝ, HasDerivAt (fun x : ℝ => x^2/2) x x := by
    intro x
    have := (hasDerivAt_pow 2 x).div_const 2
    refine this.congr_deriv ?_
    norm_num
  have W : StrongWolfe (fun x : ℝ => x^2/2) (fun x => x) (1/10) (9/10) 1 (-(1:ℝ)) (1/2) := by
    refine ⟨by norm_num, by norm_num, ?_⟩
    norm_num [abs_le]
  have h := H (fun x => x^2/2) (fun x => x) hf ⟨0, fun x => by positivity⟩
    ⟨1, zero_le_one, fun x y => by simp⟩ (1/10) (9/10) 1 (1/2) (by norm_num) (by norm_num)
    (by norm_num) one_ne_zero W (-(1/2))
  simp only at h
  rcases h with h | ⟨a1, _, h⟩
  · norm_num at h
  · apply h
    norm_num
end OMAAux_S_mo_22687

theorem OMA.disproof : ¬ (type_of% @OMA.S_mo_22687.main) := by exact @OMAAux_S_mo_22687.main_aux
