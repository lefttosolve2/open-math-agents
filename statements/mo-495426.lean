import Mathlib
/-! # How many degrees of freedom does a planar point set have
https://mathoverflow.net/questions/495426 -/
namespace OMA.S_mo_495426
abbrev V (k : ℕ) := ℝ × ((Fin k → ℝ) × (Fin k → ℝ))
abbrev Vertex (k : ℕ) := Bool ⊕ Fin k
def pos {k : ℕ} (q : V k) : Vertex k → ℝ × ℝ
  | .inl false => (0,0)
  | .inl true => (q.1,0)
  | .inr i => (q.2.1 i,q.2.2 i)
def sq (u v : ℝ × ℝ) : ℝ := (u.1-v.1)^2 + (u.2-v.2)^2
def pairDistance {k : ℕ} (q : V k) (u v : Vertex k) : ℝ := sq (pos q u) (pos q v)
def fanEdges {k : ℕ} : (Fin 1 ⊕ Fin k ⊕ Fin k) → Vertex k × Vertex k
  | Sum.inl _ => (Sum.inl false, Sum.inl true)
  | Sum.inr (Sum.inl i) => (Sum.inr i, Sum.inl false)
  | Sum.inr (Sum.inr i) => (Sum.inr i, Sum.inl true)
def fanDistance {k : ℕ} (q : V k) (j : Fin 1 ⊕ Fin k ⊕ Fin k) : ℝ :=
  pairDistance q (fanEdges j).1 (fanEdges j).2
def fan {k : ℕ} (q : V k) : V k :=
  (q.1^2, (fun i => (q.2.1 i)^2 + (q.2.2 i)^2, fun i => (q.2.1 i-q.1)^2 + (q.2.2 i)^2))
def measures {k m : ℕ} (e : Fin m → Vertex k × Vertex k) (q : V k) (i : Fin m) : ℝ :=
  pairDistance q (e i).1 (e i).2
/-- The anchored fan of the base pair and two edges incident to every other point
is a local coordinate system.  Thus the generic infinitesimal count is `2*k+1`. -/
theorem main : ∀ (k : ℕ) (q : V k), Function.Injective (pos q) → 0 < q.1 → (∀ i, q.2.2 i ≠ 0) →
  Module.finrank ℝ (V k) = 2*k+1 ∧
  (∃ U W, IsOpen U ∧ IsOpen W ∧ q ∈ U ∧ fan q ∈ W ∧ Set.BijOn (@fan k) U W) ∧
  (∀ j, fanDistance q j = pairDistance q (fanEdges j).1 (fanEdges j).2) ∧
  ∀ (m : ℕ) (e : Fin m → Vertex k × Vertex k),
    (Function.Injective (fderiv ℝ (measures e) q) → 2*k+1 ≤ m) ∧
    (Function.Surjective (fderiv ℝ (measures e) q) → m ≤ 2*k+1) := by sorry
end OMA.S_mo_495426