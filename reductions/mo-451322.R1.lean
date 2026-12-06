import OMAStatements.S_mo_451322

-- Reduction mo-451322.R1: split of the top-level conjunction.
-- Credit: @User0000003
-- Each H becomes its own step once this file is accepted.

namespace OMA.R_mo_451322_R1

open OMA.S_mo_451322

def H1 : Prop := (∀ (s : Finset ℤ) (D : ℤ → Prop) (v : ℤ → ℝ),
 (∃! t, Compatible s D v t) ↔ ∀ i ∈ s, D i)

def H2 : Prop := (∀ (s : Finset ℤ) (D : ℤ → Prop) (v : ℤ → ℝ),
 (∃ i ∈ s, ¬ D i) → ∀ t, Compatible s D v t)

def H3 : Prop := (∀ (a b : ℤ) (f : ℝ → ℝ), Continuous f → let s := Icc a b;
 ((∃! t, Compatible s gammaDom (fun i => Real.Gamma i) t) ↔ (b < a ∨ 0 < a)) ∧
 ((∃! t, Compatible s (fun i => gammaDom i ∧ 0 < Real.Gamma i) (fun i => Real.log (Real.Gamma i)) t) ↔ (b < a ∨ 0 < a)) ∧
 ((∃! t, Compatible s (fun i => 0 < f i) (fun i => Real.log (f i)) t) ↔ ∀ i ∈ s, 0 < f i) ∧
 ((∃! t, Compatible s (fun i => f i ≠ 0) (fun i => 1 / (f i)^2) t) ↔ ∀ i ∈ s, f i ≠ 0))

def H4 : Prop := (∀ (a b : ℤ) (q : Finset ℝ) (k : ℤ), k ∈ Icc a b → (k : ℝ) ∉ q →
 ∃ g : ℝ → ℝ, Continuous g ∧ (∀ x ∈ q, g x = 1) ∧ (∀ x, 0 ≤ g x) ∧ g k = 0)

theorem main : H1 → H2 → H3 → H4 → type_of% @OMA.S_mo_451322.main := by
  intro h1 h2 h3 h4
  exact ⟨by simpa only [H1] using h1, by simpa only [H2] using h2, by simpa only [H3] using h3, by simpa only [H4] using h4⟩

end OMA.R_mo_451322_R1
