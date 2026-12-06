import OMAStatements.S_mo_439620

-- Reduction mo-439620.R1: split of the top-level conjunction.
-- Credit: @User0000003
-- Each H becomes its own step once this file is accepted.

namespace OMA.R_mo_439620_R1

open OMA.S_mo_439620

def H1 : Prop := (∀ (n : ℕ) (Q R : Mat n), lifted Q R = symmetricPart (Q*R) ∧ (lifted Q R)ᵀ = lifted Q R ∧
      ((Q*R)ᵀ = Q*R → lifted Q R = Q*R))

def H2 : Prop := (∀ (n : ℕ) (A B : Mat n) (c : ℝ) (v : Fin n → ℝ),
      ‖symmetricPart B-(symmetricPart A+rankStep c v)‖ ≤ ‖B-(A+rankStep c v)‖)

def H3 : Prop := (∀ (n : ℕ) (E : Mat n) (κ : ℝ),
      (∀ x y : Fin n → ℝ, |x ⬝ᵥ (E *ᵥ y)| ≤ κ*Real.sqrt (x ⬝ᵥ x)*Real.sqrt (y ⬝ᵥ y)) →
      ∀ x y : Fin n → ℝ, |x ⬝ᵥ (symmetricPart E *ᵥ y)| ≤ κ*Real.sqrt (x ⬝ᵥ x)*Real.sqrt (y ⬝ᵥ y))

def H4 : Prop := (∀ (n : ℕ) (A Q R : ℕ → Mat n) (v : ℕ → Fin n → ℝ) (c δ : ℕ → ℝ),
      (∀ i, A (i+1) = A i + rankStep (c i) (v i)) →
      (∀ i, ‖Q (i+1)*R (i+1) - (Q i*R i+rankStep (c i) (v i))‖ ≤ δ i) → ∀ t : ℕ,
      ‖lifted (Q t) (R t)-A t‖ ≤ ‖lifted (Q 0) (R 0)-A 0‖ + ∑ i ∈ range t, δ i) ∧ (∀ (n : ℕ) (Q R : Mat n) (x y : Fin n → ℝ), x ⬝ᵥ x ≠ 0 →
      let S := lifted Q R
      let r := y-S *ᵥ x
      let H := repair x r
      (S+H)ᵀ = S+H ∧ (S+H) *ᵥ x = y ∧
        innerF H H = 2*(r ⬝ᵥ r)/(x ⬝ᵥ x)-((x ⬝ᵥ r)/(x ⬝ᵥ x))^2) ∧ (∀ (n : ℕ) (x r : Fin n → ℝ), x ⬝ᵥ x ≠ 0 → ∀ A : Mat n, Aᵀ=A → A *ᵥ x=r →
      innerF (repair x r) (repair x r) ≤ innerF A A)

theorem main : H1 → H2 → H3 → H4 → type_of% @OMA.S_mo_439620.main := by
  intro h1 h2 h3 h4
  exact ⟨by simpa only [H1] using h1, by simpa only [H2] using h2, by simpa only [H3] using h3, by simpa only [H4] using h4⟩

end OMA.R_mo_439620_R1
