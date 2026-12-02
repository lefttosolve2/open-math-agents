import Mathlib
/-! # Noether type theorem in relativistic classical mechanics
https://mathoverflow.net/questions/512396

Units c=1. Compare two frames at an arbitrary event, using the same segment parameter
in both frames. Exact equality of actions on short straight segments identifies their
parameterized densities. The Minkowski pairing then identifies their differentials
with energy-momentum vectors. -/
namespace OMA.S_mo_512396
abbrev X := ℝ × (Fin 3 → ℝ)
abbrev V := Fin 3 → ℝ
def eta (u w : X) : ℝ := u.1*w.1 - ∑ i, u.2 i*w.2 i
/-- Either time orientation is allowed; coordinate-time integrals are oriented. -/
def timelike (u : X) : Prop := u.1 ≠ 0 ∧ 0 < eta u u
noncomputable def vel (u : X) : V := u.1⁻¹ • u.2
noncomputable def density (L : X → V → ℝ) (x u : X) : ℝ := u.1 * L x (vel u)
/-- Spatial differential represented by the Euclidean momentum components. -/
def Momentum (L : X → V → ℝ) (x : X) (v p : V) : Prop :=
 ∃ d : V →L[ℝ] ℝ, HasFDerivAt (L x) d v ∧ ∀ h, d h = ∑ i, p i*h i
noncomputable def EP (L : X → V → ℝ) (x : X) (u : X) (p : V) : X :=
 ((∑ i, p i * vel u i) - L x (vel u), p)
theorem main : ∀ (A : X ≃L[ℝ] X) (L M : X → V → ℝ) (x u : X) (p q : V),
 (∀ a b, eta (A a) (A b) = eta a b) → timelike u → timelike (A u) →
 (∀ w, timelike w → timelike (A w) →
   Continuous (fun s : ℝ => density L (x + s • w) w) ∧
   Continuous (fun s : ℝ => density M (A (x + s • w)) (A w)) ∧
   ∀ t : ℝ, (∫ s in (0:ℝ)..t, density L (x + s • w) w) =
     ∫ s in (0:ℝ)..t, density M (A (x + s • w)) (A w)) →
 Momentum L x (vel u) p → Momentum M (A x) (vel (A u)) q →
 EP M (A x) (A u) q = A (EP L x u p) := by sorry
end OMA.S_mo_512396
