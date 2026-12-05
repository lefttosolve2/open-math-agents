import Mathlib
/-! # Invariant SU(3) structure on the three-sphere product
https://mathoverflow.net/questions/298567

Use the unit quaternion model of SU(2) and ambient quaternion tangent vectors.
The imaginary coordinates of the two left Maurer–Cartan forms give the plus/minus
coframe by taking their half sum and difference. The complex orthonormal coframe
encodes the SU(3) structure. Right diagonal multiplication acts on both imaginary
triples by conjugation; the circle is the unit quaternions in the real-i plane.
-/
namespace OMA.S_mo_298567
abbrev Q := Quaternion ℝ
abbrev G := {q : Q // Quaternion.normSq q = 1}
abbrev P := G × G
abbrev V := Q × Q
noncomputable def act (h p : P) : P :=
  (⟨h.1.val * p.1.val, by simp [h.1.property, p.1.property]⟩,
   ⟨h.2.val * p.2.val, by simp [h.2.property, p.2.property]⟩)
noncomputable def push (h : P) (v : V) : V := (h.1.val * v.1, h.2.val * v.2)
noncomputable def coords (p : P) (v : V) : V := (star p.1.val * v.1, star p.2.val * v.2)
noncomputable def axes (q : Q) : Fin 3 → ℝ := ![q.imI,q.imJ,q.imK]
noncomputable def frame (A B : Fin 3 → ℝ) (p : P) (v : V) (i : Fin 3) : ℂ :=
  let w := coords p v
  ⟨A i * (axes w.1 i + axes w.2 i), B i * (axes w.1 i - axes w.2 i)⟩
noncomputable def metric (A B : Fin 3 → ℝ) (p : P) (u v : V) : ℝ :=
  ∑ i, ((frame A B p u i).re * (frame A B p v i).re + (frame A B p u i).im * (frame A B p v i).im)
noncomputable def rot (q : G) (v : V) : V := (q.val * v.1 * star q.val, q.val * v.2 * star q.val)
noncomputable def origin : P := (⟨1, by simp⟩, ⟨1, by simp⟩)
def tangent (v : V) : Prop := v.1.re = 0 ∧ v.2.re = 0
noncomputable def preserves (A B : Fin 3 → ℝ) (q : G) : Prop := ∀ v : V, tangent v →
  metric A B origin (rot q v) (rot q v) = metric A B origin v v
theorem main : ∀ A B : Fin 3 → ℝ, (∀ i, 0 < A i) → (∀ i, 0 < B i) →
  (∀ h p v, frame A B (act h p) (push h v) = frame A B p v) ∧
  (∀ h p u v, metric A B (act h p) (push h u) (push h v) = metric A B p u v) ∧
  ((∀ q : G, q.val.imJ = 0 → q.val.imK = 0 → preserves A B q) → A 1 = A 2 ∧ B 1 = B 2) ∧
  ((∀ q : G, preserves A B q) → (A 0 = A 1 ∧ A 1 = A 2) ∧ (B 0 = B 1 ∧ B 1 = B 2)) := by sorry
end OMA.S_mo_298567
