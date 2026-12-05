import OMAStatements.S_arxiv_2207_03642
import Mathlib

open OMA.S_arxiv_2207_03642

theorem OMA.solution : type_of% @OMA.S_arxiv_2207_03642.main := by
  intro M J _ _ _ _ _ action σ τ hσ
  rcases hσ with ⟨hσcont, hσcoc⟩
  unfold isCocycle
  constructor
  · constructor
    · intro hτ
      constructor
      · convert hτ.1.mul hσcont using 1
        rfl
      · intro g h
        have ht := hτ.2 g h
        have hs := hσcoc g h
        dsimp [twist] at ht
        calc
          τ (g * h) * σ (g * h) =
              (τ g * (σ g * (action g) (τ h) * (σ g)⁻¹)) *
                (σ g * (action g) (σ h)) := by rw [ht, hs]
          _ = (τ g * σ g) * (action g) (τ h * σ h) := by
            simp only [map_mul]
            group
    · intro hρ
      constructor
      · have hc := hρ.1.mul hσcont.inv
        convert hc using 1
        · funext g
          dsimp
          group
      · intro g h
        have hr := hρ.2 g h
        have hs := hσcoc g h
        dsimp [twist] at hr
        have heq : τ (g * h) * σ (g * h) =
            (τ g * σ g) * (action g) (τ h * σ h) := by
          exact hr
        apply (mul_right_cancel (b := σ (g * h)))
        calc
          τ (g * h) * σ (g * h) =
              (τ g * σ g) * (action g) (τ h * σ h) := heq
          _ = (τ g * twist (fun g => action g) σ g (τ h)) * σ (g * h) := by
            dsimp [twist]
            rw [hs]
            simp only [map_mul]
            group
  · funext g
    funext x
    dsimp [twist]
    group
