import Mathlib
/-! # Topological criterion for GIT semistability
https://mathoverflow.net/questions/288318

Counterexample: the dual tautological bundle on the projective line, with diag(1,a)
acting on homogeneous coordinates. Total-space points are recorded in the first
chart except over infinity. The second fiber coordinate is w=s*v for s=1/t.
-/
namespace OMA.S_mo_288318
abbrev Total := Option ℂ × ℂ
def chart₀ (t v : ℂ) : Total := (some t,v)
noncomputable def chart₁ (s w : ℂ) : Total := if s = 0 then (none,w) else (some s⁻¹,w/s)
noncomputable def act (a : ℂˣ) (p : Total) : Total := match p.1 with
  | some t => (some ((a : ℂ)*t), p.2)
  | none => (none,(a : ℂ)⁻¹*p.2)
def affineClosed (S : ℂ → ℂ → Prop) : Prop := ∃ E : Set (Polynomial (Polynomial ℂ)), ∀ t v, S t v ↔ ∀ P ∈ E, (P.eval (Polynomial.C v)).eval t = 0
def closedTotal (S : Set Total) : Prop := affineClosed (fun t v => chart₀ t v ∈ S) ∧ affineClosed (fun s w => chart₁ s w ∈ S)
def orbitClosure (p : Total) : Set Total := {q | ∀ S : Set Total, closedTotal S → (∀ a, act a p ∈ S) → q ∈ S}
def glues (r : ℕ) (f g : Polynomial ℂ) : Prop := ∀ s : ℂ, s ≠ 0 → g.eval s = s^r*f.eval s⁻¹
def invariant (r : ℕ) (f g : Polynomial ℂ) : Prop := ∀ (a : ℂˣ) (t : ℂ), f.eval ((a : ℂ)*t) = f.eval t ∧ g.eval ((a : ℂ)⁻¹*t) = (a : ℂ)⁻¹^r*g.eval t
theorem main : ¬ ((∃ r : ℕ, ∃ f g, glues r f g ∧ invariant r f g ∧ f.eval 1 ≠ 0) ↔
  ∀ v : ℂ, v ≠ 0 → Disjoint (orbitClosure (chart₀ 1 v)) {p | p.2 = 0}) := by sorry
end OMA.S_mo_288318
