import Mathlib

/-!
MathOverflow 299195 asks for a nontrivial topology on the algebraic numbers for which
their absolute Galois group acts continuously, and for a description of the completion.
https://mathoverflow.net/questions/299195

We realize the algebraic numbers inside the complex numbers. The metric is the uniform
distance between their functions of Galois conjugates. Its completion consists of the
continuous complex functions on the Krull group satisfying the indicated compatibility
with complex conjugation. Right translation extends the Galois action. A nondiscrete
metric ensures that the topology is both Hausdorff and nontrivial.
The MathOverflow question had no posted answer when this was formalized.

Credit: @mjkang-estrella
-/

namespace OMA.S_mo_299195

noncomputable abbrev A : Type := ↥(algebraicClosure ℚ ℂ)

instance : IsAlgClosure ℚ A := algebraicClosure.isAlgClosure ℚ ℂ
noncomputable abbrev G := A ≃ₐ[ℚ] A

noncomputable def conjugation : G := (Complex.conjAe.restrictScalars ℚ).restrictNormal A

def compatible : Set C(G, ℂ) :=
  {f | ∀ σ : G, f (conjugation * σ) = star (f σ)}

def realizes {K : Type} (m : MetricSpace K) (j : K → C(G, ℂ)) (act : G → K → K) : Prop :=
  letI := m
  Isometry j ∧ ¬ DiscreteTopology K ∧ Continuous (fun p : G × K => act p.1 p.2)

theorem main : ∃ m : MetricSpace A,
    ∃ j : A → C(G, ℂ),
      (∀ (x : A) (σ : G), j x σ = (σ x : ℂ)) ∧
      realizes m j (fun σ x => σ x) ∧
      closure (Set.range j) = compatible ∧
      CompleteSpace compatible ∧
      ∃ act : G × compatible → compatible, Continuous act ∧
        ∀ (σ : G) (f : compatible) (τ : G), (act (σ, f)).1 τ = f.1 (τ * σ) := by
  sorry

end OMA.S_mo_299195
