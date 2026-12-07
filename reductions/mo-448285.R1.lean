import OMAStatements.S_mo_448285

-- Reduction mo-448285.R1: split of the top-level conjunction.
-- Credit: @User0000003
-- Each H becomes its own step once this file is accepted.

namespace OMA.R_mo_448285_R1

open OMA.S_mo_448285

def H1 : Prop := ∀ {H : Type} [NormedAddCommGroup H] [InnerProductSpace ℝ H], (∀ (C : H →L[ℝ] H) (l : ℝ) (u : H), ‖u‖ = 1 → C u = l • u →
      C (-u) = l • (-u) ∧ -u ≠ u ∧ ‖(-u)-u‖ = 2 ∧
      ((∀ w, C w = l • w → w ∈ Submodule.span ℝ ({u}:Set H)) →
        ∀ v, ‖v‖ = 1 → C v = l • v → v = u ∨ v = -u))

def H2 : Prop := ∀ {H : Type} [NormedAddCommGroup H] [InnerProductSpace ℝ H], (∀ u v : H, ‖u‖ = 1 → ‖v‖ = 1 →
      (alignment u v = 1 ∨ alignment u v = -1) ∧
      ‖u-(alignment u v) • v‖^2 = min (‖u-v‖^2) (‖u+v‖^2) ∧
      min (‖u-v‖^2) (‖u+v‖^2) = 2-2*|⟪u,v⟫| ∧
      ‖projection u-projection v‖ = Real.sqrt (1-⟪u,v⟫^2))

def H3 : Prop := ∀ {H : Type} [NormedAddCommGroup H] [InnerProductSpace ℝ H], (∀ u x y : H, projection (-u) = projection u ∧
      scoreProduct (-u) x y = scoreProduct u x y)

def H4 : Prop := ∀ {H : Type} [NormedAddCommGroup H] [InnerProductSpace ℝ H], (∀ (C D : H →L[ℝ] H) (l m gap : ℝ) (u v : H),
      0 < gap → ‖u‖ = 1 → ‖v‖ = 1 → C u = l • u → D v = m • v →
      (∀ w, ⟪u,w⟫ = 0 → gap*‖w‖ ≤ ‖C w-l • w‖) →
      ‖projection u-projection v‖ ≤ (‖C-D‖+|m-l|)/gap ∧
      ‖u-(alignment u v) • v‖^2 ≤ 2*((‖C-D‖+|m-l|)/gap)^2)

theorem main : H1 → H2 → H3 → H4 → type_of% @OMA.S_mo_448285.main := by
  intro h1 h2 h3 h4
  exact ⟨by simpa only [H1] using h1, by simpa only [H2] using h2, by simpa only [H3] using h3, by simpa only [H4] using h4⟩

end OMA.R_mo_448285_R1
