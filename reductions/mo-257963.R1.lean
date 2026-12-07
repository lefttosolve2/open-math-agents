import OMAStatements.S_mo_257963

-- Reduction mo-257963.R1: split of the top-level conjunction.
-- Credit: @User0000003
-- Each H becomes its own step once this file is accepted.

namespace OMA.R_mo_257963_R1

open OMA.S_mo_257963

def H1 : Prop := ∀ (d N m : ℕ) (μ : Measure (UnitSphere d)) [IsFiniteMeasure μ]
    (Y : Fin N → UnitSphere d → ℝ)
    (_ : 0 < μ.real Set.univ)
    (_ : ∀ i j, Integrable (fun x => Y i x * Y j x) μ ∧
      (∫ x, Y i x * Y j x ∂μ) = if i = j then 1 else 0)
    (_ : ∀ x y, ∃ U : Matrix (Fin N) (Fin N) ℝ, Uᵀ * U = 1 ∧
      U *ᵥ (fun i => Y i x) = fun i => Y i y)
    (x : UnitSphere d) (r : ℝ), (∑ i, (r ^ m * Y i x) ^ 2) = r ^ (2 * m) * N / μ.real Set.univ

def H2 : Prop := ∀ (d N m : ℕ) (μ : Measure (UnitSphere d)) [IsFiniteMeasure μ]
    (Y : Fin N → UnitSphere d → ℝ)
    (_ : 0 < μ.real Set.univ)
    (_ : ∀ i j, Integrable (fun x => Y i x * Y j x) μ ∧
      (∫ x, Y i x * Y j x ∂μ) = if i = j then 1 else 0)
    (_ : ∀ x y, ∃ U : Matrix (Fin N) (Fin N) ℝ, Uᵀ * U = 1 ∧
      U *ᵥ (fun i => Y i x) = fun i => Y i y)
    (x : UnitSphere d) (r : ℝ), (∑ i, (r ^ m * Real.sqrt (μ.real Set.univ) * Y i x) ^ 2) = r ^ (2 * m) * N

def H3 : Prop := ∀ (d N m : ℕ) (μ : Measure (UnitSphere d)) [IsFiniteMeasure μ]
    (Y : Fin N → UnitSphere d → ℝ)
    (_ : 0 < μ.real Set.univ)
    (_ : ∀ i j, Integrable (fun x => Y i x * Y j x) μ ∧
      (∫ x, Y i x * Y j x ∂μ) = if i = j then 1 else 0)
    (_ : ∀ x y, ∃ U : Matrix (Fin N) (Fin N) ℝ, Uᵀ * U = 1 ∧
      U *ᵥ (fun i => Y i x) = fun i => Y i y)
    (x : UnitSphere d) (r : ℝ), (∑ i, (r ^ m * μ.real Set.univ * Y i x) ^ 2) = r ^ (2 * m) * N * μ.real Set.univ

def H4 : Prop := ∀ (d N m : ℕ) (μ : Measure (UnitSphere d)) [IsFiniteMeasure μ]
    (Y : Fin N → UnitSphere d → ℝ)
    (_ : 0 < μ.real Set.univ)
    (_ : ∀ i j, Integrable (fun x => Y i x * Y j x) μ ∧
      (∫ x, Y i x * Y j x ∂μ) = if i = j then 1 else 0)
    (_ : ∀ x y, ∃ U : Matrix (Fin N) (Fin N) ℝ, Uᵀ * U = 1 ∧
      U *ᵥ (fun i => Y i x) = fun i => Y i y)
    (x : UnitSphere d) (r : ℝ), ((∑ i, (Y i x) ^ 2) = N * μ.real Set.univ ↔ N = 0 ∨ μ.real Set.univ = 1)

theorem main : H1 → H2 → H3 → H4 → type_of% @OMA.S_mo_257963.main := by
  intro h1 h2 h3 h4
  exact ⟨by simpa only [H1] using h1, by simpa only [H2] using h2, by simpa only [H3] using h3, by simpa only [H4] using h4⟩

end OMA.R_mo_257963_R1
