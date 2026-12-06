import OMAStatements.S_mo_431839

-- Reduction mo-431839.R1: split of the top-level conjunction.
-- Credit: @User0000003
-- Each H becomes its own step once this file is accepted.

namespace OMA.R_mo_431839_R1

open OMA.S_mo_431839

def H1 : Prop := ∀ r : ℝ, 2 ≤ r →
    Measurable (value r)

def H2 : Prop := ∀ r : ℝ, (∀ p, value r p = bellman r (value r) p)

def H3 : Prop := ∀ r : ℝ, (∀ (p : Point) (n : ℕ),
      0 ≤ value r p - iterate r n p ∧
      value r p - iterate r n p ≤
        (blockLength r : ℝ) / blockChance r *
          (1 - blockChance r) ^ (n / blockLength r))

def H4 : Prop := ∀ r : ℝ, Admissible (optimal r) ∧ expectedExit r (0, 0) (optimal r) = ENNReal.ofReal (value r (0, 0)) ∧ ∀ policy : Policy, Admissible policy →
      expectedExit r (0, 0) policy ≤ expectedExit r (0, 0) (optimal r)

theorem main : H1 → H2 → H3 → H4 → type_of% @OMA.S_mo_431839.main := by
  intro h1 h2 h3 h4
  exact ⟨by simpa only [H1] using h1, by simpa only [H2] using h2, by simpa only [H3] using h3, by simpa only [H4] using h4⟩

end OMA.R_mo_431839_R1
