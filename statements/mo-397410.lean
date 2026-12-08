import Mathlib

/-!
# Embedding with vanishing images of homotopy groups

Source: https://mathoverflow.net/questions/397410
Credit: @bufoproover

Let X = S² × ℝ², where S² is the unit sphere in ℝ³. Let f : X → X be a
locally flat embedding such that the induced map πₖ(X, x) → πₖ(X, f x)
has trivial image for every natural number k ≥ 2. Must there exist a
domain U in X containing the entire image of f and homeomorphic to ℝ⁴?

The source basepoint x is arbitrary and fixed, and the target basepoint
is f x. The homotopy groups use k-cubes indexed by Fin k, with the
boundary sent to the basepoint. The trivial class is represented by
the constant cube. In equal dimensions, local flatness is expressed
by requiring the embedding to have open image. A domain is a nonempty
connected open subset, with its subspace topology; containment does
not require taking the closure of the image.
-/

namespace OMA.S_mo_397410

open scoped Topology.Homotopy

abbrev Ambient : Type :=
  ↥(Metric.sphere (0 : EuclideanSpace ℝ (Fin 3)) 1) × EuclideanSpace ℝ (Fin 2)

def mapCubeLoop (f : ContinuousMap Ambient Ambient) (k : ℕ) (x : Ambient)
    (g : GenLoop (Fin k) Ambient x) : GenLoop (Fin k) Ambient (f x) :=
  ⟨f.comp g.1, fun t ht => congrArg (fun y => f y) (GenLoop.boundary g t ht)⟩

def inducedHomotopyMap (f : ContinuousMap Ambient Ambient) (k : ℕ) (x : Ambient) :
    HomotopyGroup (Fin k) Ambient x → HomotopyGroup (Fin k) Ambient (f x) :=
  Quotient.map (mapCubeLoop f k x) (by
    intro g h hgh
    change GenLoop.Homotopic g h at hgh
    change GenLoop.Homotopic (mapCubeLoop f k x g) (mapCubeLoop f k x h)
    obtain ⟨H⟩ := hgh
    exact ⟨H.compContinuousMap f⟩)

theorem main :
    ∀ (f : ContinuousMap Ambient Ambient) (x : Ambient),
      Topology.IsOpenEmbedding (f : Ambient → Ambient) →
      (∀ k : ℕ, 2 ≤ k → ∀ a : HomotopyGroup (Fin k) Ambient x,
        inducedHomotopyMap f k x a =
          Quotient.mk'' (GenLoop.const : GenLoop (Fin k) Ambient (f x))) →
      ∃ U : Set Ambient,
        IsOpen U ∧ IsConnected U ∧ Set.range (f : Ambient → Ambient) ⊆ U ∧
          Nonempty (Homeomorph ↥U (EuclideanSpace ℝ (Fin 4))) := by
  sorry

end OMA.S_mo_397410
