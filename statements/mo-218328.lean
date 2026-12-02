import Mathlib
/-! # Extension of chain homotopy equivalences from a closed point
https://mathoverflow.net/questions/218328

Use the Sierpiński space: the two nonempty opens are the whole space and the open singleton. Every cover of either contains itself, so a complex of abelian sheaves is precisely an arrow of complexes (empty sections are zero). Its closed stalk is the source of the arrow. -/
namespace OMA.S_mo_218328
structure Cpx where
  A : ℤ → AddCommGrpCat.{0}
  d : ∀ i j : ℤ, A i →+ A j
  shape : ∀ i j, j ≠ i-1 → d i j = 0
  sq : ∀ i j k x, d j k (d i j x) = 0

structure Map (C D : Cpx) where
  f : ∀ i, C.A i →+ D.A i
  comm : ∀ i j x, f j (C.d i j x) = D.d i j (f i x)
def inverseSide {C D : Cpx} (u : Map C D) (v : Map D C) : Prop :=
  ∃ h : ∀ i j, C.A i →+ C.A j, ∀ i x, x - v.f i (u.f i x) = C.d (i+1) i (h i (i+1) x) + h (i-1) i (C.d i (i-1) x)
def equivMap {C D : Cpx} (u : Map C D) : Prop := ∃ v, inverseSide u v ∧ inverseSide v u
/-- Even the necessary conditions on the open component of a global extension can fail. -/
theorem main : ∃ (C O G : Cpx) (r : Map C O) (u : Map C G), equivMap u ∧
  ¬ ∃ (H P : Cpx) (s : Map H P) (a : Map C H) (b : Map O P),
    (∀ i, Nonempty (H.A i ≃+ G.A i)) ∧ (∀ i x, b.f i (r.f i x) = s.f i (a.f i x)) ∧ equivMap b := by sorry
end OMA.S_mo_218328
