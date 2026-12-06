import OMAStatements.S_mo_94078

-- Reduction mo-94078.R1: split of the top-level conjunction.
-- Credit: @User0000003
-- Each H becomes its own step once this file is accepted.

namespace OMA.R_mo_94078_R1

open OMA.S_mo_94078

def H1 : Prop := (∀ (n : ℕ) (A : Matrix (Fin n) (Fin n) ℂ),
      (∀ j : Fin n, colOneNorm (sqMag A) j ≤ opNorm A ^ 2) ∧
      (∀ i : Fin n, rowOneNorm (sqMag A) i ≤ opNorm A ^ 2) ∧
      (A * Matrix.conjTranspose A = 1 →
        (∀ j : Fin n, colOneNorm (sqMag A) j = 1) ∧
        (∀ i : Fin n, rowOneNorm (sqMag A) i = 1)) ∧
      opNorm (sqMag A) ≤ opNorm A ^ 2 ∧
      (∀ μ : ℂ, (∃ v : Fin n → ℂ, v ≠ 0 ∧ (sqMag A).mulVec v = μ • v) →
        ‖μ‖ ≤ opNorm A ^ 2 ∧
        (∀ hn : 0 < n,
          letI : Nonempty (Fin n) := ⟨⟨0, hn⟩⟩
          ‖μ‖ ≤ Finset.univ.sup' Finset.univ_nonempty (colOneNorm (sqMag A)) ∧
          ‖μ‖ ≤ Finset.univ.sup' Finset.univ_nonempty (rowOneNorm (sqMag A)))))

def H2 : Prop := (∀ (n : ℕ), 0 < n → ∀ c : ℝ, 0 ≤ c →
      ∃ A : Matrix (Fin n) (Fin n) ℂ, opNorm A = c ∧
        ∃ v : Fin n → ℂ, v ≠ 0 ∧ (sqMag A).mulVec v = ((c ^ 2 : ℝ) : ℂ) • v)

def H3 : Prop := (∃ A₁ : Matrix (Fin 2) (Fin 2) ℂ,
      (∀ μ : ℂ, (∃ v : Fin 2 → ℂ, v ≠ 0 ∧ A₁.mulVec v = μ • v) → μ = 0) ∧
      (∃ v : Fin 2 → ℂ, v ≠ 0 ∧ (sqMag A₁).mulVec v = (2 : ℂ) • v))

def H4 : Prop := (∃ A₂ : Matrix (Fin 2) (Fin 2) ℂ,
      (∃ v : Fin 2 → ℂ, v ≠ 0 ∧ A₂.mulVec v = (2 : ℂ) • v) ∧
      (∀ μ : ℂ, (∃ v : Fin 2 → ℂ, v ≠ 0 ∧ (sqMag A₂).mulVec v = μ • v) → ‖μ‖ ≤ 2)) ∧ (∀ (n k : ℕ) (A : Fin k → Matrix (Fin n) (Fin n) ℂ) (j : Fin n),
      let P := (List.ofFn fun r : Fin k => sqMag (A r)).prod
      colOneNorm P j ≤ ∏ r : Fin k, opNorm (A r) ^ 2 ∧
      (∀ hn : 0 < n,
        letI : Nonempty (Fin n) := ⟨⟨0, hn⟩⟩
        colOneNorm P j ≤ ∏ r : Fin k,
          Finset.univ.sup' Finset.univ_nonempty (colOneNorm (sqMag (A r)))))

theorem main : H1 → H2 → H3 → H4 → type_of% @OMA.S_mo_94078.main := by
  intro h1 h2 h3 h4
  exact ⟨by simpa only [H1] using h1, by simpa only [H2] using h2, by simpa only [H3] using h3, by simpa only [H4] using h4⟩

end OMA.R_mo_94078_R1
