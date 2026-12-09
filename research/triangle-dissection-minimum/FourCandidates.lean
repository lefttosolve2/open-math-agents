import FullMatchCount

open Set AffineMap OMA.S_oeis_a290653
namespace TriLower

structure FourCandidates {n : ℕ} (b : AffineBasis (Fin 3) ℝ Plane) (T : Fin n→Set Plane) (l : Fin 3) where
  x : Fin n
  y : Fin n
  z : Fin n
  e : Fin n
  X : UpTriangle b (T x)
  Y : UpTriangle b (T y)
  Z : UpTriangle b (T z)
  E : UpTriangle b (T e)
  px : 0<X.a l ∧ X.a l<1
  py : 0<Y.a l ∧ Y.a l<1
  pz : 0<Z.a l ∧ Z.a l<1
  xy : X.a l≠Y.a l
  xz : X.a l≠Z.a l
  yz : Y.a l≠Z.a l
  ex : ∀ v (V : UpTriangle b (T v)), 0<V.a l → v=x ∨ v=y ∨ v=z ∨ v=e

namespace FourCandidates
variable {n : ℕ} {b : AffineBasis (Fin 3) ℝ Plane} {T : Fin n→Set Plane} {l : Fin 3}

theorem weak (F : FourCandidates b T l) : ThreeLevelRow b T l l := by
  apply weak_three_of_classification F.X F.Y F.Z F.px F.py F.pz F.xy F.xz F.yz (F.E.a l)
  intro v V pos
  rcases F.ex v V pos with h|h|h|rfl
  · exact Or.inl h
  · exact Or.inr (Or.inl h)
  · exact Or.inr (Or.inr (Or.inl h))
  · exact Or.inr (Or.inr (Or.inr ⟨rfl,V.lower_unique F.E l⟩))

theorem strong (F : FourCandidates b T l) (pos : 0<F.E.a l ∧ F.E.a l<1)
    (ex : F.E.a l≠F.X.a l) (ey : F.E.a l≠F.Y.a l) (ez : F.E.a l≠F.Z.a l) :
    SingleLevelRow b T l 4 := by
  let z : Fin 4 → Fin n := ![F.x,F.y,F.z,F.e]
  let W : ∀ m, UpTriangle b (T (z m)) :=
    Fin.cases F.X (Fin.cases F.Y (Fin.cases F.Z (Fin.cases F.E (fun r => Fin.elim0 r))))
  have h0 : (W 0).a l=F.X.a l := rfl
  have h1 : (W 1).a l=F.Y.a l := rfl
  have h2 : (W 2).a l=F.Z.a l := rfl
  have h3 : (W 3).a l=F.E.a l := rfl
  have p (m : Fin 4) : 0<(W m).a l ∧ (W m).a l<1 := by
    fin_cases m <;> first | exact F.px | exact F.py | exact F.pz | exact pos
  have inj : Function.Injective (fun r => (W r).a l) := by
    intro u v eq
    have xy := F.xy; have xz := F.xz; have yz := F.yz
    fin_cases u <;> fin_cases v <;> first | rfl |
      (simp only [Fin.zero_eta,Fin.mk_one,Fin.reduceFinMk,h0,h1,h2,h3] at eq; solve_by_elim [Ne.symm])
  refine ⟨z,W,p,inj,?_⟩
  intro r v V h
  rcases F.ex v V (h ▸ (p r).1) with rfl|rfl|rfl|rfl
  · have rr : r=0 := inj (h.symm.trans (V.lower_unique F.X l))
    exact rr ▸ rfl
  · have rr : r=1 := inj (h.symm.trans (V.lower_unique F.Y l))
    exact rr ▸ rfl
  · have rr : r=2 := inj (h.symm.trans (V.lower_unique F.Z l))
    exact rr ▸ rfl
  · have rr : r=3 := inj (h.symm.trans (V.lower_unique F.E l))
    exact rr ▸ rfl

end FourCandidates
end TriLower
