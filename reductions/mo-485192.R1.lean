import OMAStatements.S_mo_485192

-- Reduction mo-485192.R1: split of the top-level conjunction.
-- Credit: @User0000003
-- Each H becomes its own step once this file is accepted.

namespace OMA.R_mo_485192_R1

open OMA.S_mo_485192

def H1 : Prop := ∀ (q : ℝ), 0 < q → q < 1 →
    -- U is a ℂ-submodule
    (0 : ℤ → ℂ) ∈ U

def H2 : Prop := ∀ (q : ℝ), (∀ f g : ℤ → ℂ, f ∈ U → g ∈ U → f + g ∈ U)

def H3 : Prop := ∀ (q : ℝ), (∀ (c : ℂ) (f : ℤ → ℂ), f ∈ U → c • f ∈ U)

def H4 : Prop := ∀ (q : ℝ), -- U is dense in ℓ²(ℤ)
    (∀ f : ℤ → ℂ, Summable (fun k : ℤ => ‖f k‖ ^ 2) →
      ∀ ε : ℝ, 0 < ε → ∃ g : ℤ → ℂ,
        g ∈ U ∧ Summable (fun k : ℤ => ‖f k - g k‖ ^ 2) ∧
        (∑' k : ℤ, ‖f k - g k‖ ^ 2) < ε ^ 2) ∧ -- seminorms finite on U
    (∀ f : ℤ → ℂ, f ∈ U → ∀ a : ℝ, 0 < a →
      Summable (fun k : ℤ => ‖f k‖ ^ 2 * Real.exp (2 * a * |(k : ℝ)|))) ∧ -- nuclearity witness: Hilbert-Schmidt inclusions
    (∀ a b : ℝ, 0 < a → a < b →
      Summable (fun k : ℤ => Real.exp (-2 * (b - a) * |(k : ℝ)|))) ∧ -- u and u⁻¹ preserve U
    (∀ f : ℤ → ℂ, f ∈ U → u f ∈ U) ∧ (∀ f : ℤ → ℂ, f ∈ U → u_inv f ∈ U) ∧ -- v and v⁻¹ preserve U
    (∀ f : ℤ → ℂ, f ∈ U → v q f ∈ U) ∧ (∀ f : ℤ → ℂ, f ∈ U → v_inv q f ∈ U) ∧ -- seminorm inequalities for u
    (∀ f : ℤ → ℂ, f ∈ U → ∀ a : ℝ, 0 < a →
      (∑' k : ℤ, ‖u f k‖ ^ 2 * Real.exp (2 * a * |(k : ℝ)|)) ≤
        Real.exp (2 * a) * (∑' k : ℤ, ‖f k‖ ^ 2 * Real.exp (2 * a * |(k : ℝ)|))) ∧ (∀ f : ℤ → ℂ, f ∈ U → ∀ a : ℝ, 0 < a →
      (∑' k : ℤ, ‖u_inv f k‖ ^ 2 * Real.exp (2 * a * |(k : ℝ)|)) ≤
        Real.exp (2 * a) * (∑' k : ℤ, ‖f k‖ ^ 2 * Real.exp (2 * a * |(k : ℝ)|))) ∧ -- seminorm inequalities for v
    (∀ f : ℤ → ℂ, f ∈ U → ∀ a : ℝ, 0 < a →
      (∑' k : ℤ, ‖v q f k‖ ^ 2 * Real.exp (2 * a * |(k : ℝ)|)) ≤
        (∑' k : ℤ, ‖f k‖ ^ 2 * Real.exp (2 * (a + (-Real.log q)) * |(k : ℝ)|))) ∧ (∀ f : ℤ → ℂ, f ∈ U → ∀ a : ℝ, 0 < a →
      (∑' k : ℤ, ‖v_inv q f k‖ ^ 2 * Real.exp (2 * a * |(k : ℝ)|)) ≤
        (∑' k : ℤ, ‖f k‖ ^ 2 * Real.exp (2 * (a + (-Real.log q)) * |(k : ℝ)|))) ∧ -- quantum torus relation
    (∀ f : ℤ → ℂ, f ∈ U → u (v q f) = fun k => (q : ℂ) * v q (u f) k)

theorem main : H1 → H2 → H3 → H4 → type_of% @OMA.S_mo_485192.main := by
  intro h1 h2 h3 h4
  exact ⟨by simpa only [H1] using h1, by simpa only [H2] using h2, by simpa only [H3] using h3, by simpa only [H4] using h4⟩

end OMA.R_mo_485192_R1
