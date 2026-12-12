import OMAReductions.R_DeGiorgi_DeGiorgi_six_R1

-- Reduction DeGiorgi.DeGiorgi_six.R1.H2.R1 of step DeGiorgi.DeGiorgi_six.R1.H2
-- Credit: @Oceanswave

/-!
# Translation-Invariance Origin Reduction & `ciSup` Elimination for 6D Allen–Cahn (`DeGiorgi_six.R1.H2`)

Reduces `OMA.R_DeGiorgi_DeGiorgi_six_R1.H2` (`∀ x : ℝ⁶, 1 ≤ ⨆ t, u (x + t • e₀)` for every
monotone bounded entire Allen–Cahn solution `u : ℝ⁶ → ℝ`) to the **origin-line `ε`-threshold
statement** (eliminating both the spatial point `x ∈ ℝ⁶` and the supremum `⨆`):

* `H1`: **6D Allen–Cahn Translation Invariance & `ciSup` Threshold Bridge** —
  1. Translating any bounded solution `u` by `x : EuclideanSpace ℝ (Fin 6)` (`y ↦ u (x + y)`)
     preserves `DeGiorgi.IsBoundedSolution` (since `Δ (u ∘ (x + ·)) y = Δ u (x + y)` via
     `iteratedFDeriv_comp_add_left`).
  2. Translation also preserves `DeGiorgi.HasPositiveDeriv` (via `fderiv_comp_add_left`).
  3. For any bounded solution `u`, approaching `1` arbitrarily closely along the origin line
     `t ↦ u (t • e₀)` implies `1 ≤ ⨆ t : ℝ, u (t • e₀)`.
* `H2`: **Origin-Line `ε`-Threshold Core (`x = 0`, `ciSup`-Free)** — asks only that for every
  monotone bounded entire Allen–Cahn solution `u : ℝ⁶ → ℝ` and every `ε > 0`, there exists `t : ℝ`
  with `1 - ε < u (t • EuclideanSpace.single (0 : Fin 6) (1 : ℝ))`.
-/

namespace OMA.R_DeGiorgi_DeGiorgi_six_R1_H2_R1

/-- Spatial translation invariance of `DeGiorgi.IsBoundedSolution` and `DeGiorgi.HasPositiveDeriv`
in dimension 6, together with the `ciSup` threshold characterization along the origin `e₀`-line. -/
def H1 : Prop :=
  (∀ (u : EuclideanSpace ℝ (Fin 6) → ℝ), DeGiorgi.IsBoundedSolution u →
    ∀ x : EuclideanSpace ℝ (Fin 6), DeGiorgi.IsBoundedSolution (fun y => u (x + y))) ∧
  (∀ (u : EuclideanSpace ℝ (Fin 6) → ℝ), DeGiorgi.IsBoundedSolution u →
    DeGiorgi.HasPositiveDeriv u →
    ∀ x : EuclideanSpace ℝ (Fin 6), DeGiorgi.HasPositiveDeriv (fun y => u (x + y))) ∧
  (∀ (u : EuclideanSpace ℝ (Fin 6) → ℝ), DeGiorgi.IsBoundedSolution u →
    (∀ ε : ℝ, 0 < ε → ∃ t : ℝ, 1 - ε < u (t • EuclideanSpace.single (0 : Fin 6) (1 : ℝ))) →
    1 ≤ ⨆ t : ℝ, u (t • EuclideanSpace.single (0 : Fin 6) (1 : ℝ)))

/-- Origin-line `ε`-threshold core for monotone bounded entire Allen–Cahn solutions in `ℝ⁶`:
eliminates the arbitrary basepoint `x ∈ ℝ⁶` and the conditional supremum `⨆`. -/
def H2 : Prop :=
  ∀ (u : EuclideanSpace ℝ (Fin 6) → ℝ), DeGiorgi.IsBoundedSolution u →
    DeGiorgi.HasPositiveDeriv u →
    ∀ ε : ℝ, 0 < ε → ∃ t : ℝ, 1 - ε < u (t • EuclideanSpace.single (0 : Fin 6) (1 : ℝ))

theorem main : H1 → H2 → OMA.R_DeGiorgi_DeGiorgi_six_R1.H2 := by
  intro h1 h2 u hu hpos x
  obtain ⟨htrans_sol, htrans_pos, hsup⟩ := h1
  have hv_sol : DeGiorgi.IsBoundedSolution (fun y => u (x + y)) := htrans_sol u hu x
  have hv_pos : DeGiorgi.HasPositiveDeriv (fun y => u (x + y)) := htrans_pos u hu hpos x
  exact hsup (fun y => u (x + y)) hv_sol (h2 (fun y => u (x + y)) hv_sol hv_pos)

end OMA.R_DeGiorgi_DeGiorgi_six_R1_H2_R1
