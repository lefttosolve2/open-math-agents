import OMAStatements.S_mo_434958

-- Reduction mo-434958.R1: split of the top-level conjunction.
-- Credit: @User0000003
-- Each H becomes its own step once this file is accepted.

namespace OMA.R_mo_434958_R1

open OMA.S_mo_434958

def H1 : Prop := (∃ u v : Fin 2 → ℝ, dot u u=1 ∧ dot v v=1 ∧ dot u v=16/65 ∧
      ∀ t : ℝ, 0<t → t≤1/5 → probability u t=1/2 ∧ conditional u v t= -5/13)

def H2 : Prop := (∀ (d : ℕ) (u v : Fin d → ℝ) (c t : ℝ), dot u u=1 → dot v v=1 →
      0≤c → c≤dot u v → 0≤t → t<1 →
      (1-t^2)^2/6 ≤ probability u t ∧
      c*t-Real.sqrt (6*(1-c^2))/(1-t^2) ≤ conditional u v t)

def H3 : Prop := (∀ (d : ℕ) (u v : Fin d → ℝ), dot u u=1 → dot v v=1 →
      1/864 ≤ probability u 1 ∧ -Real.sqrt 864 ≤ conditional u v 1)

def H4 : Prop := (∀ c t L : ℝ, 0≤c → c<1 → 1<t → ∃ d : ℕ, ∃ u v : Fin d → ℝ,
      dot u u=1 ∧ dot v v=1 ∧ dot u v=c ∧ 0<probability u t ∧ conditional u v t<L)

theorem main : H1 → H2 → H3 → H4 → type_of% @OMA.S_mo_434958.main := by
  intro h1 h2 h3 h4
  exact ⟨by simpa only [H1] using h1, by simpa only [H2] using h2, by simpa only [H3] using h3, by simpa only [H4] using h4⟩

end OMA.R_mo_434958_R1
