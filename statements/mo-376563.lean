import Mathlib

/-!
# Spin-network evaluation on the space of gauge orbits

Malkoun, Spin networks as functionals on the moduli space of connections modulo gauge
transformations on a graph, and the answer describing Baez's tensor contraction.
https://mathoverflow.net/questions/376563

In bases for the edge representations, tensor products have entries given by finite
products. The trace of the product of the vertex and transport tensors contracts
the two indices on each edge. The construction also works without irreducibility.
-/

namespace OMA.S_mo_376563

open scoped BigOperators
open MeasureTheory

noncomputable section

variable {V E G : Type*} [Fintype V] [Fintype E] [DecidableEq V] [DecidableEq E] [Group G]

abbrev Indices (d : E → ℕ) := ∀ e, Fin (d e)
abbrev LocalIndices (d : E → ℕ) (r : E → V) (v : V) := ∀ e : {e // r e = v}, Fin (d e.1)

def edgeTensor {d : E → ℕ} (A : ∀ e, Matrix (Fin (d e)) (Fin (d e)) ℂ) :
    Matrix (Indices d) (Indices d) ℂ := fun i j => ∏ e, A e (i e) (j e)

def localTensor {d : E → ℕ} {r : E → V} {v : V}
    (A : ∀ e, Matrix (Fin (d e)) (Fin (d e)) ℂ) :
    Matrix (LocalIndices d r v) (LocalIndices d r v) ℂ :=
  fun i j => ∏ e : {e // r e = v}, A e.1 (i e) (j e)

def vertexTensor {d : E → ℕ} {s t : E → V}
    (T : ∀ v, Matrix (LocalIndices d s v) (LocalIndices d t v) ℂ) :
    Matrix (Indices d) (Indices d) ℂ :=
  fun i j => ∏ v, T v (fun e => i e.1) (fun e => j e.1)

def gauge (s t : E → V) (g : V → G) (A : E → G) : E → G :=
  fun e => g (t e) * A e * (g (s e))⁻¹

def gaugeSetoid (s t : E → V) : Setoid (E → G) where
  r A B := ∃ g, B = gauge s t g A
  iseqv := {
    refl A := ⟨1, by ext e; simp [gauge]⟩
    symm := by
      rintro A B ⟨g, rfl⟩
      exact ⟨g⁻¹, by ext e; simp [gauge, mul_assoc]⟩
    trans := by
      rintro A B C ⟨g, rfl⟩ ⟨h, rfl⟩
      exact ⟨h * g, by ext e; simp [gauge, mul_assoc]⟩ }

theorem main : ∀ [TopologicalSpace G] [CompactSpace G]
    (s t : E → V) (d : E → ℕ) (hd : ∀ e, 0 < d e)
    (ρ : ∀ e, G →* (Matrix (Fin (d e)) (Fin (d e)) ℂ)ˣ)
    (_ : ∀ e i j, Continuous (fun x => (ρ e x).val i j))
    (T : ∀ v, Matrix (LocalIndices d s v) (LocalIndices d t v) ℂ),
    (∀ v (x : G),
      localTensor (r := s) (v := v) (fun e => (ρ e x).val) * T v =
      T v * localTensor (r := t) (v := v) (fun e => (ρ e x).val)) →
    ∃ f : C(Quotient (gaugeSetoid (G := G) s t), ℂ),
      (∀ A, f (Quotient.mk _ A) =
        Matrix.trace (vertexTensor T * edgeTensor (fun e => (ρ e (A e)).val))) ∧
      letI : MeasurableSpace (Quotient (gaugeSetoid (G := G) s t)) := borel _
      ∀ (μ : Measure (Quotient (gaugeSetoid (G := G) s t))) [IsFiniteMeasure μ],
        MemLp f 2 μ := by
  sorry

end

end OMA.S_mo_376563
