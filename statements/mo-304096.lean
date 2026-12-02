import Mathlib
/-! # Pascal theorem for three dimensions
Source: https://mathoverflow.net/questions/304096 -/
namespace OMA.S_mo_304096
abbrev Pt := ℝ × ℝ × ℝ
structure Plane where
  a : ℝ
  b : ℝ
  c : ℝ
  d : ℝ
  regular : a ≠ 0 ∨ b ≠ 0 ∨ c ≠ 0

def Plane.carrier (h : Plane) : Set Pt := {p | h.a*p.1+h.b*p.2.1+h.c*p.2.2=h.d}
def Line (S : Set Pt) := ∃ p v : Pt, v ≠ 0 ∧ S = {q | ∃ t : ℝ, q = p + t • v}
def Quadric (Q : Set Pt) := ∃ e : Pt ≃ᵃ[ℝ] Pt,
 Q = e '' {p | p.1^2 + p.2.1^2 + p.2.2^2 = 1} ∨
 Q = e '' {p | p.1^2 + p.2.1^2 - p.2.2^2 = 1} ∨
 Q = e '' {p | p.1^2 + p.2.1^2 - p.2.2^2 = -1} ∨
 Q = e '' {p | p.1^2 + p.2.1^2 = p.2.2} ∨
 Q = e '' {p | p.1^2 - p.2.1^2 = p.2.2}

theorem main : ∀ (Q : Set Pt) (H K : Plane) (A : Fin 6 → Pt) (B : Fin 7 → Pt) (P : Fin 6 → Plane),
 Quadric Q → Function.Injective A → (∀ i, A i ∈ Q ∩ H.carrier) → (∀ j, B j ∈ Q ∩ K.carrier) →
 (∀ i : Fin 6, A i ∈ (P i).carrier ∧ A (i+1) ∈ (P i).carrier ∧
 (∀ t : ℝ, B i.castSucc ≠ A i + t • (A (i+1) - A i)) ∧ B i.castSucc ≠ B i.succ ∧
 (P i).carrier ∩ (Q ∩ K.carrier) = {B i.castSucc, B i.succ}) →
 B 6 = B 0 ∧ (∀ i : Fin 3, Line ((P (Fin.ofNat 6 i.val)).carrier ∩ (P (Fin.ofNat 6 (i.val+3))).carrier)) ∧
 ∃ T : Plane, ∀ i : Fin 3, (P (Fin.ofNat 6 i.val)).carrier ∩ (P (Fin.ofNat 6 (i.val+3))).carrier ⊆ T.carrier := by sorry
end OMA.S_mo_304096
