import OMAStatements.S_mo_57962

-- Reduction mo-57962.R1: split of the top-level conjunction.
-- Credit: @User0000003
-- Each H becomes its own step once this file is accepted.

namespace OMA.R_mo_57962_R1

open OMA.S_mo_57962

def H1 : Prop := ∀ a b c d : ℝ, 0 < a → 0 < b → 0 < c → 0 < d →
      (∃ l m α β : ℝ, 0 < l ∧ 0 < m ∧ 0 < α ∧ 0 < β ∧ Balanced a b c d l m α β)

def H2 : Prop := ∀ a b c d : ℝ, ∀ l m α β : ℝ, 0 < l → 0 < m → 0 < α → 0 < β → Balanced a b c d l m α β →
        l * α * a = 1 / (2 * (1 + Real.sqrt (b * c / (d * a))))

def H3 : Prop := ∀ a b c d : ℝ, l * β * b = m * α * c

def H4 : Prop := ∀ a b c d : ℝ, l * α * a = m * β * d

theorem main : H1 → H2 → H3 → H4 → type_of% @OMA.S_mo_57962.main := by
  intro h1 h2 h3 h4
  exact ⟨by simpa only [H1] using h1, by simpa only [H2] using h2, by simpa only [H3] using h3, by simpa only [H4] using h4⟩

end OMA.R_mo_57962_R1
