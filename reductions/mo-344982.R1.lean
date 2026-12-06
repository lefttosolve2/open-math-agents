import OMAStatements.S_mo_344982

-- Reduction mo-344982.R1: split of the top-level conjunction.
-- Credit: @User0000003
-- Each H becomes its own step once this file is accepted.

namespace OMA.R_mo_344982_R1

open OMA.S_mo_344982

def H1 : Prop := (∀ {s a : ℕ}, 0 < s → ∀ (x : Fin s → Fin a) (y : Fin s → Fin 2),
      fair y → information x y ≤ Real.log 2)

def H2 : Prop := (∀ i j, Nat.dist (bit i).val (bit j).val ≤ Nat.dist i.val j.val)

def H3 : Prop := (∃ x y : Fin 16 → Fin 8,
      (∀ j, mass x j = 1/8 ∧ mass y j = 1/8) ∧ fair (bit ∘ x) ∧ fair (bit ∘ y) ∧
      information x (bit ∘ y) = Real.log 2 ∧ information y (bit ∘ x) = Real.log 2 ∧
      information x (bit ∘ x) = Real.log 2 ∧
      information x y = Real.log 4 ∧ information x x = Real.log 8 ∧
      information (bit ∘ x) (bit ∘ y) = 0 ∧ information (bit ∘ x) (bit ∘ x) = Real.log 2 ∧
      Wasserstein (mass x) (mass y) 0 ∧ mean (bit ∘ x) - mean (bit ∘ y) = 0)

def H4 : Prop := (∃ x y₀ y₁ : Fin 4 → Fin 3,
      information x y₀ = 0 ∧ information x y₁ = Real.log 2 ∧
      Wasserstein (mass x) (mass y₀) 0 ∧ Wasserstein (mass x) (mass y₁) 1 ∧
      mean x - mean y₀ = 0 ∧ mean x - mean y₁ = 1)

theorem main : H1 → H2 → H3 → H4 → type_of% @OMA.S_mo_344982.main := by
  intro h1 h2 h3 h4
  exact ⟨by simpa only [H1] using h1, by simpa only [H2] using h2, by simpa only [H3] using h3, by simpa only [H4] using h4⟩

end OMA.R_mo_344982_R1
