import Mathlib

/-! Source: https://mathoverflow.net/questions/347353 -/

namespace OMA.S_mo_347353

/-- Chart domains and the scalar changes of coordinate for the canonical line bundle. -/
structure CanonicalCharts (X I : Type) [TopologicalSpace X] where
  chart : I → OpenPartialHomeomorph X ℂ
  chartAt : X → I
  mem_chartAt : ∀ x, x ∈ (chart (chartAt x)).source
  jacobian : I → I → X → ℂ
  jacobian_self : ∀ i x, x ∈ (chart i).source → jacobian i i x = 1
  jacobian_comp : ∀ i j k x, x ∈ (chart i).source ∩ (chart j).source ∩ (chart k).source →
    jacobian j k x * jacobian i j x = jacobian i k x
  continuousOn_jacobian : ∀ i j, ContinuousOn (jacobian i j) ((chart i).source ∩ (chart j).source)

  analytic_jacobian : ∀ i j,
    AnalyticOnNhd ℂ (fun z => jacobian i j ((chart i).symm z))
      ((chart i).target ∩ (chart i).symm ⁻¹' (chart j).source)

def CanonicalCharts.domain {X I : Type} [TopologicalSpace X]
    (A : CanonicalCharts X I) (i : I) : Set X := (A.chart i).source

/-- Rows of the matrix are indexed by forms and columns by derivative orders. -/
def wronskian {X I : Type} {g : ℕ}
    (jets : I → X → Matrix (Fin g) (Fin g) ℂ) (i : I) (x : X) : ℂ :=
  (jets i x).det

/-- The Wronskian is a section of the indicated power of the canonical line bundle. Changing basis multiplies it by the constant determinant of the basis change. -/
theorem main : ∀ (X I : Type) [TopologicalSpace X] (A : CanonicalCharts X I)
    (g : ℕ) (jets : I → X → Matrix (Fin g) (Fin g) ℂ),
    (∀ i, ContinuousOn (wronskian jets i) (A.domain i)) →
    (∀ i, AnalyticOnNhd ℂ (wronskian jets i ∘ (A.chart i).symm) (A.chart i).target) →
    (∀ i j x, x ∈ A.domain i ∩ A.domain j →
      wronskian jets j x = A.jacobian i j x ^ (g * (g + 1) / 2) * wronskian jets i x) →
    ∃ (L : VectorBundleCore ℂ X ℂ I) (s : ∀ x, L.Fiber x),
      L.baseSet = A.domain ∧
      (∀ i j x v, L.coordChange i j x v = A.jacobian i j x ^ (g * (g + 1) / 2) * v) ∧
      Continuous (fun x => Bundle.TotalSpace.mk' ℂ x (s x)) ∧
      (∀ i x, x ∈ A.domain i → (L.localTriv i ⟨x, s x⟩).2 = wronskian jets i x) ∧
      (∀ i, AnalyticOnNhd ℂ
        (fun z => (L.localTriv i ⟨(A.chart i).symm z, s ((A.chart i).symm z)⟩).2)
        (A.chart i).target) ∧
      (∀ i j, AnalyticOnNhd ℂ (fun z => L.coordChange i j ((A.chart i).symm z) 1)
        ((A.chart i).target ∩ (A.chart i).symm ⁻¹' A.domain j)) ∧
      (∀ (C : Matrix (Fin g) (Fin g) ℂ) (i : I) (x : X),
        C.det ≠ 0 →
        wronskian (fun j y => C * jets j y) i x =
            C.det * wronskian jets i x ∧
          (wronskian (fun j y => C * jets j y) i x = 0 ↔ wronskian jets i x = 0)) := by sorry

end OMA.S_mo_347353
