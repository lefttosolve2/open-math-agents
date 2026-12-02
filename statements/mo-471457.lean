import Mathlib
/-! # Chronology and the path topology
https://mathoverflow.net/questions/471457

Use the null cylinder: in covering null coordinates (u,v) the metric is
-du dv, with both coordinates future increasing, and v is periodic modulo one.
Every future timelike path is a graph over its u interval with continuous strictly
increasing lifted v. Projection to u inverts the graph parametrization, so relative
openness in the parameter interval tests the subspace topology on the whole image.
-/
namespace OMA.S_mo_471457
abbrev C := AddCircle (1 : ℝ)
abbrev M := ℝ × C
def Chron (p q : M) : Prop := p.1 < q.1 ∧ ∃ v : ℝ, 0 < v ∧ q.2 = p.2 + (v : C)
def PathOpen (U : Set M) : Prop := ∀ (I : Set ℝ), I.OrdConnected → ∀ f : ℝ → ℝ,
  ContinuousOn f I → StrictMonoOn f I → IsOpen {t : I | ((t.val, (f t.val : C)) : M) ∈ U}
theorem main : ∀ h : M ≃ₜ M, (∀ p q, Chron p q ↔ Chron (h p) (h q)) →
  ∀ U : Set M, PathOpen U ↔ PathOpen (h ⁻¹' U) := by sorry
end OMA.S_mo_471457
