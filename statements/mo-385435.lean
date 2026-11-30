import Mathlib

/-!
# Positive time change on the flat torus

https://mathoverflow.net/questions/385435 asks whether a common regular
fiberwise star-shaped level determines the oriented Hamiltonian flow.
We test the claim on the unit cosphere bundle of the flat two-torus, using
periodic canonical coordinates on the cover of its cotangent bundle.
A positive time change is normalized at zero and strictly increases in time.
-/

namespace OMA.S_mo_385435

abbrev Phase := (ℝ × ℝ) × (ℝ × ℝ)
abbrev TorusPhase := (UnitAddCircle × UnitAddCircle) × (ℝ × ℝ)

def project (z : Phase) : TorusPhase := ((z.1.1, z.1.2), z.2)

def shift (m : ℤ × ℤ) (z : Phase) : Phase :=
  ((z.1.1 + m.1, z.1.2 + m.2), z.2)

def OnUnitLevel (z : Phase) : Prop := z.2.1 ^ 2 + z.2.2 ^ 2 = 1

noncomputable def vectorField (H : Phase → ℝ) (z : Phase) : Phase :=
  ((deriv (fun p => H (z.1, (p, z.2.2))) z.2.1,
    deriv (fun p => H (z.1, (z.2.1, p))) z.2.2),
   (-deriv (fun q => H ((q, z.1.2), z.2)) z.1.1,
    -deriv (fun q => H ((z.1.1, q), z.2)) z.1.2))

def IsHamiltonianFlow (H : Phase → ℝ) (Φ : ℝ → Phase → Phase) : Prop :=
  (∀ z, Φ 0 z = z) ∧
    (∀ s t z, Φ (s + t) z = Φ s (Φ t z)) ∧
    (∀ t m z, Φ t (shift m z) = shift m (Φ t z)) ∧
    ∀ t z, HasDerivAt (fun s => Φ s z) (vectorField H (Φ t z)) t

def DefinesUnitLevel (H : Phase → ℝ) : Prop :=
  ContDiff ℝ ⊤ H ∧ (∀ m z, H (shift m z) = H z) ∧
    (∀ z, H z = 1 ↔ OnUnitLevel z) ∧
    ∀ z, OnUnitLevel z → fderiv ℝ H z ≠ 0

theorem main :
    ∀ (H G : Phase → ℝ) (Φ Ψ : ℝ → Phase → Phase),
      DefinesUnitLevel H → DefinesUnitLevel G →
      IsHamiltonianFlow H Φ → IsHamiltonianFlow G Ψ →
      ∃ τ : ℝ → TorusPhase → ℝ, ∀ z, OnUnitLevel z →
        ContDiff ℝ ⊤ (fun t => τ t (project z)) ∧ τ 0 (project z) = 0 ∧
        StrictMono (fun t => τ t (project z)) ∧
        ∀ t, project (Ψ t z) = project (Φ (τ t (project z)) z) := by
  sorry

end OMA.S_mo_385435
