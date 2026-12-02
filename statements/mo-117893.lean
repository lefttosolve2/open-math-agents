import Mathlib

open Set Metric TopologicalSpace Bornology Cardinal
open scoped Cardinal
namespace OMA.S_mo_117893
noncomputable section

def H (X : Type) [MetricSpace X] :=
  {s : Closeds X // (s : Set X).Nonempty ∧ IsBounded (s : Set X)}

def carrier {X : Type} [MetricSpace X] (s : H X) : Set X := s.val

instance hypMetric (X : Type) [MetricSpace X] : MetricSpace (H X) :=
  @EMetricSpace.toMetricSpace (H X) (inferInstanceAs (EMetricSpace {s : Closeds X //
     (s : Set X).Nonempty ∧ IsBounded (s : Set X)})) fun s t =>
    hausdorffEDist_ne_top_of_nonempty_of_bounded s.2.1 t.2.1 s.2.2 t.2.2

def Equilateral {I X : Type} [MetricSpace X] (f : I → X) (d : ℝ) :=
  ∀ i j, i ≠ j → dist (f i) (f j) = d

structure Stage where
  space : Type
  metric : MetricSpace space

instance stageMetric (Z : Stage) : MetricSpace Z.space := Z.metric

def stages (X : Type) [m : MetricSpace X] : ℕ → Stage
  | 0 => ⟨X, m⟩
  | k+1 => ⟨H (stages X k).space, hypMetric _⟩

def Rich (Z : Stage) (d : ℝ) :=
  Infinite Z.space ∧ ∃ f : Z.space → Z.space, Equilateral f d

def single {X : Type} [MetricSpace X] (x : X) : H X :=
  ⟨⟨{x},isClosed_singleton⟩, Set.singleton_nonempty x, isBounded_singleton⟩

/-- The punctured Hilbert cube with the origin removed. -/
def CubeStar := {x : ℕ → Set.Icc (0 : ℝ) 1 // ∃ i, (x i : ℝ) ≠ 0}
instance cubeTopology : TopologicalSpace CubeStar :=
  inferInstanceAs (TopologicalSpace {x : ℕ → Set.Icc (0 : ℝ) 1 // ∃ i, (x i : ℝ) ≠ 0})

/-- The finite Euclidean and infinite Hilbert alternatives, and continuation at
the first limit ordinal by the isometric union along singleton embeddings. -/
theorem main :
    (∀ n : ℕ, ∃ k : ℕ, Nonempty ((stages (EuclideanSpace ℝ (Fin n)) k).space ≃ₜ
      (stages (EuclideanSpace ℝ (Fin n)) (k+1)).space)) ∧
    (∀ (E : Type) [NormedAddCommGroup E] [InnerProductSpace ℝ E] [CompleteSpace E],
      ¬ FiniteDimensional ℝ E → ∀ k, ¬ Nonempty ((stages E k).space ≃ₜ
        (stages E (k+1)).space)) ∧
    (∀ (X : Type) [MetricSpace X], ∃ (L : Stage) (j : (n : ℕ) → (stages X n).space → L.space),
      (∀ n, Isometry (j n)) ∧
      (∀ n, ∀ x, j (n+1) (single x) = j n x) ∧
      (⋃ n, Set.range (j n)) = Set.univ) := by
  sorry

end
end OMA.S_mo_117893
