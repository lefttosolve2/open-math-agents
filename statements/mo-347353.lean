import Mathlib

/-!
# The Wronskian section of a Riemann surface
https://mathoverflow.net/questions/347353

The question supplies the coordinate and basis transformation laws of the local
Wronskians. These laws glue the determinants to a holomorphic section of the
indicated tensor power of the canonical line bundle. A basis change acts on the
section by its determinant. The construction works on any holomorphic atlas.
-/

namespace OMA.S_mo_347353

open Set

noncomputable def jacobian {X ι : Type*} [TopologicalSpace X]
    (z : ι → OpenPartialHomeomorph X ℂ) (i j : ι) (x : X) : ℂ :=
  deriv (fun w => z i ((z j).symm w)) (z j x)

/-- Coordinate charts and the cocycle of the local canonical frames. -/
structure CanonicalFrames (X ι : Type*) [TopologicalSpace X] where
  chart : ι → OpenPartialHomeomorph X ℂ
  indexAt : X → ι
  covers : ∀ x, x ∈ (chart (indexAt x)).source
  analyticChange : ∀ i j, AnalyticOnNhd ℂ (fun w => chart i ((chart j).symm w))
    (chart j '' ((chart i).source ∩ (chart j).source))
  jacobianSelf : ∀ i x, x ∈ (chart i).source → jacobian chart i i x = 1
  jacobianComp : ∀ i j k x, x ∈ (chart i).source → x ∈ (chart j).source →
    x ∈ (chart k).source → jacobian chart j k x * jacobian chart i j x = jacobian chart i k x

variable {X ι : Type*} [TopologicalSpace X]

/-- The canonical tensor power has transitions given by the same powers of the Jacobians. -/
noncomputable def canonicalPower (A : CanonicalFrames X ι) (N : ℕ) :
    VectorBundleCore ℂ X ℂ ι where
  baseSet i := (A.chart i).source
  isOpen_baseSet i := (A.chart i).open_source
  indexAt := A.indexAt
  mem_baseSet_at := A.covers
  coordChange i j x := ContinuousLinearMap.lsmul ℂ ℂ (jacobian A.chart i j x ^ N)
  coordChange_self i x hx v := by
    simp [A.jacobianSelf i x hx]
  continuousOn_coordChange i j := by
    have h : ContinuousOn (jacobian A.chart i j) ((A.chart i).source ∩ (A.chart j).source) :=
      (A.analyticChange i j).deriv.continuousOn.comp
        ((A.chart j).continuousOn.mono inter_subset_right) (fun x hx => ⟨x, hx, rfl⟩)
    exact (ContinuousLinearMap.lsmul ℂ ℂ).continuous.comp_continuousOn (h.pow N)
  coordChange_comp i j k x hx v := by
    simp only [ContinuousLinearMap.lsmul_apply, smul_eq_mul, ← mul_assoc, ← mul_pow,
      A.jacobianComp i j k x hx.1.1 hx.1.2 hx.2]

noncomputable def wronskian {g : ℕ} (f : Fin g → ℂ → ℂ) (w : ℂ) : ℂ :=
  (Matrix.of fun m k => iteratedDeriv (m : Fin g).val (f k) w).det

noncomputable def coefficient (A : CanonicalFrames X ι) (N : ℕ)
    (s : ∀ x, (canonicalPower A N).Fiber x) (i : ι) (w : ℂ) : ℂ :=
  ((canonicalPower A N).localTriv i ⟨(A.chart i).symm w, s ((A.chart i).symm w)⟩).2

def Represents {g : ℕ} (A : CanonicalFrames X ι) (N : ℕ)
    (f : ι → Fin g → ℂ → ℂ) (s : ∀ x, (canonicalPower A N).Fiber x) : Prop :=
  ∀ i, AnalyticOnNhd ℂ (coefficient A N s i) (A.chart i).target ∧
    EqOn (coefficient A N s i) (wronskian (f i)) (A.chart i).target

theorem main :
    ∀ (A : CanonicalFrames X ι) (g : ℕ) (f f' : ι → Fin g → ℂ → ℂ)
      (C : Matrix (Fin g) (Fin g) ℂ), C.det ≠ 0 →
      let N := g * (g + 1) / 2
      (∀ i, AnalyticOnNhd ℂ (wronskian (f' i)) (A.chart i).target) →
      (∀ i j x, x ∈ (A.chart i).source → x ∈ (A.chart j).source →
        wronskian (f' j) (A.chart j x) =
          jacobian A.chart i j x ^ N * wronskian (f' i) (A.chart i x)) →
      (∀ i w, w ∈ (A.chart i).target → wronskian (f i) w = C.det * wronskian (f' i) w) →
      ∃! t : (∀ x, (canonicalPower A N).Fiber x),
        Represents A N f' t ∧ Represents A N f (fun x => C.det • t x) := by
  sorry

end OMA.S_mo_347353
