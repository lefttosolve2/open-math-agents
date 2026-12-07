import OMAStatements.S_mo_140006

-- Reduction mo-140006.R1: split of the top-level conjunction.
-- Credit: @User0000003
-- Each H becomes its own step once this file is accepted.

namespace OMA.R_mo_140006_R1

open OMA.S_mo_140006

def H1 : Prop := (∀ (α A : ℝ), 1 < α → A < 1 →
      Summable (fun n : ℕ =>
        pochhammerReal (α - 1) n / (pochhammerReal (α - A) n * (α + (n : ℝ)))) ∧
      (∫ x in Set.Ioo (0 : ℝ) 1,
          x ^ (α - 1) * (1 - x) ^ (-A) * hypergeometric2F1 (1 - A) (α - 1 - A) (α - A) x) =
        (∑' n : ℕ, pochhammerReal (α - 1) n / (pochhammerReal (α - A) n * (α + (n : ℝ)))) ∧
      (∫ x in Set.Ioo (0 : ℝ) 1,
          x ^ (α - 1) * (1 - x) ^ (-A) * hypergeometric2F1 (1 - A) (α - 1 - A) (α - A) x) =
        (1 / α) * hypergeometric3F2 1 (α - 1) α (α - A) (α + 1) 1)

def H2 : Prop := (∀ (α : ℝ), 1 < α →
      (∫ x in Set.Ioo (0 : ℝ) 1,
          x ^ (α - 1) * hypergeometric2F1 1 (α - 1) α x) = 1)

def H3 : Prop := (∀ (α : ℝ), 1 < α →
      (∫ x in Set.Ioo (0 : ℝ) 1,
          x ^ (α - 1) * (1 - x) * hypergeometric2F1 2 α (α + 1) x) =
        α * (1 - (α - 1) * ∑' n : ℕ, 1 / (α + (n : ℝ)) ^ 2))

def H4 : Prop := ((∫ x in Set.Ioo (0 : ℝ) 1,
        x * (1 - x) * hypergeometric2F1 2 2 3 x) = 4 - Real.pi ^ 2 / 3)

theorem main : H1 → H2 → H3 → H4 → type_of% @OMA.S_mo_140006.main := by
  intro h1 h2 h3 h4
  exact ⟨by simpa only [H1] using h1, by simpa only [H2] using h2, by simpa only [H3] using h3, by simpa only [H4] using h4⟩

end OMA.R_mo_140006_R1
