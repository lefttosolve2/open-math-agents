import NineSealedDown
import SealedGapOwners
import SealedTwoInteriorConfig

open Set OMA.S_oeis_a290653
namespace TriLower

theorem same_down_parameters {b : AffineBasis (Fin 3) ℝ Plane} {S : Set Plane}
    (D E : DownTriangle b S) : D.a=E.a ∧ D.g=E.g := by
  have le (A B : DownTriangle b S) (r : Fin 3) : A.a r≤B.a r := by
    obtain ⟨l,hl⟩ := exists_ne r
    have mem : A.v l∈S := (Set.ext_iff.mp A.hull _).mpr (subset_convexHull ℝ _ (mem_range_self _))
    simpa [A.coords,Ne.symm hl] using (B.mem_iff _).mp mem r
  have eq : D.a=E.a := funext fun r => le_antisymm (le D E r) (le E D r)
  exact ⟨eq,by linarith [D.sum_upper,eq ▸ E.sum_upper]⟩

structure FourSealedDown {E : Type*} {b : AffineBasis (Fin 3) ℝ Plane} {S : E → Set Plane}
    (W : ∀ e,DownTriangle b (S e)) (t : Fin 3 → ℝ) (i j k : Fin 3) where
  A : E
  B : E
  C : E
  H : E
  ab : A≠B
  ac : A≠C
  ah : A≠H
  bc : B≠C
  bh : B≠H
  ch : C≠H
  all : ∀ d,d=A ∨ d=B ∨ d=C ∨ d=H
  aCaps : (W A).a i=t j ∧ (W A).a j=(W A).g ∧ (W A).a k=t i
  bCaps : (W B).a i=(W B).g ∧ (W B).a j=t i ∧ (W B).a k=t j
  cCaps : (W C).a i=t k ∧ (W C).a j=(W C).g ∧ (W C).a k=1-t k
  cornerC : (W C).g=t k ∨ ((W H).a j=t k ∧ (W H).a k=1-t k ∧ (W H).a i=(W H).g)

theorem four_sealed_down {E : Type*} [Fintype E] (card : Fintype.card E=4)
    (b : AffineBasis (Fin 3) ℝ Plane) (t : Fin 3 → ℝ) (S : E→Set Plane)
    (W : ∀ d,DownTriangle b (S d)) (sub : ∀ d, S d⊆convexHull ℝ (range b))
    (hit : ∀ i j,i≠j → ∃ d,cutPoint b t i j ∈ S d)
    {i j k : Fin 3} (ij : i≠j) (ik : i≠k) (jk : j≠k)
    (ba : t j<t i) (cb : t k<t j) (sealed : t i+t j=1) : Nonempty (FourSealedDown W t i j k) := by
  classical
  have data (x y z : Fin 3) (xy : x≠y) (xz : x≠z) (yz : y≠z) :
      ∃ e, (W e).a z=(W e).g ∧ (W e).a x=1-t x ∧ (W e).a y=t x := by
    obtain ⟨e,he⟩ := hit x y xy
    obtain ⟨w,c⟩ := (W e).boundary_caps (sub e) he (by simp [cut_coord,xz.symm,yz.symm] : b.coord z (cutPoint b t x y)=0)
    exact ⟨e,w,by simpa [cut_coord,xy] using c x xz,by simpa [cut_coord,xy.symm] using c y yz⟩
  obtain ⟨A,Ag,Ai,Ak⟩ := data i k j ik ij jk.symm
  obtain ⟨B,Bg,Bj,Bk⟩ := data j k i jk ij.symm ik.symm
  obtain ⟨C,Cg,Ck,Ci⟩ := data k i j ik.symm jk.symm ij
  have ab : A≠B := by rintro rfl; linarith
  have ac : A≠C := by rintro rfl; linarith
  have bc : B≠C := by rintro rfl; linarith
  let s : Finset E := {A,B,C}
  have scrd : s.card=3 := by simp [s,ab,ac,bc]
  have ex : ∃ H,H∉s := by
    by_contra! ha
    have e : s=Finset.univ := Finset.eq_univ_iff_forall.mpr ha
    rw [e,Finset.card_univ,card] at scrd
    contradiction
  obtain ⟨H,hH⟩ := ex
  have ah : A≠H := by rintro rfl; simp [s] at hH
  have bh : B≠H := by rintro rfl; simp [s] at hH
  have ch : C≠H := by rintro rfl; simp [s] at hH
  have all (d : E) : d=A ∨ d=B ∨ d=C ∨ d=H := by
    have su : ({A,B,C,H} : Finset E)=Finset.univ := Finset.eq_univ_of_card _ (by simp [ab,ac,bc,ah,bh,ch,card])
    have mem : d∈({A,B,C,H} : Finset E) := su ▸ Finset.mem_univ _
    simpa using mem
  refine ⟨⟨A,B,C,H,ab,ac,ah,bc,bh,ch,all,⟨by linarith,Ag,Ak⟩,⟨Bg,by linarith,Bk⟩,⟨Ci,Cg,Ck⟩,?_⟩⟩
  obtain ⟨e,ew,ek,ej⟩ := data k j i jk.symm ik.symm ij.symm
  rcases all e with rfl|rfl|rfl|rfl
  · exfalso; linarith
  · exfalso; linarith
  · exact Or.inl (by linarith)
  · exact Or.inr ⟨ej,ek,ew⟩

end TriLower
