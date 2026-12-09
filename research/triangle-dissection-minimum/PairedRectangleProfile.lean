import PairedQuarterGrid
import RectangleRowCounting

namespace TriLower.TwoUnmatched
open Fig8 TriLower.LatticeTable TriLower.SquareProfile

/-- The rhombi lying in the x-coordinate chamber of the normalized table. -/
noncomputable def FullPairing.leftPairs {n : ℕ} {T : Fin n → Tile} {a b : Fin n}
    {ι : Type*} [Fintype ι] (P : FullPairing T a b ι) : Finset ι := by
  classical
  exact Finset.univ.filter P.left

/-- A positive residual chamber has an integer squared-rectangle profile. Every
edge is one matched pair and its width differs from the unmatched height. -/
theorem FullPairing.left_profile_exact {D n : ℕ} {T : Fin n → Tile} {a b : Fin n}
    {ι : Type*} [Fintype ι] (P : FullPairing T a b ι) (C : CertifiedTable D T)
    (nf : Normalized D (T a) (T b)) (pa : 0<(T a).d) (pb : 0<(T b).d) (width_pos : 0<(T b).a) :
    ∃ S : Finset Edge, Profile S (T b).d.toNat (T b).a.toNat ∧ S.card = P.leftPairs.card ∧
      ∀ e∈S, width e≠(T b).d.toNat := by
  classical
  let F := Finset.univ.filter P.left
  let x := fun j => (T (P.up j)).a.toNat
  let dif := fun j => (T (P.up j)).a+(T (P.up j)).b-(T a).d
  let y := fun j => (dif j).toNat
  let s := fun j => (T (P.up j)).d.toNat
  have mem j : j∈F ↔ P.left j := by simp [F]
  have hheight := Int.toNat_of_nonneg pb.le
  have hwidth := Int.toNat_of_nonneg width_pos.le
  have tot := nf.2.2.2.2.2
  have coords (j : ι) : 0≤(T (P.up j)).a ∧ 0≤dif j ∧
      (T (P.up j)).a+(T (P.up j)).b+(T (P.up j)).d≤D := by
    have pos := P.positive j
    have bound := C.bounded (P.up j)
    have ne := P.unmatched j
    have ch := tile_chamber nf pa pb pos.ne' bound (C.separated _ _ ne.1.symm) (C.separated _ _ ne.2.symm)
    simp only [Bounded,min_eq_left pos.le,max_eq_right pos.le,add_zero] at bound ch
    dsimp [dif]
    omega
  have nonneg (j : ι) : ((x j:ℕ):ℤ)=(T (P.up j)).a ∧
      ((y j:ℕ):ℤ)=dif j ∧ ((s j:ℕ):ℤ)=(T (P.up j)).d :=
    ⟨Int.toNat_of_nonneg (coords j).1,Int.toNat_of_nonneg (coords j).2.1,
      Int.toNat_of_nonneg (P.positive j).le⟩
  have identity (j : ι) (hj : j∈F) (c r : ℕ) :
      (P.rock j).covers (4*(c:ℤ)+2) (4*((T a).d+(r:ℤ)-(c:ℤ))+1) ↔
      x j≤c ∧ c<x j+s j ∧ y j≤r ∧ r<y j+s j := by
    have e := P.left_align C nf pa pb ((mem j).mp hj)
    have cast := nonneg j
    change (shape (P.axes j) (T (P.up j))).covers _ _ ↔ _
    rw [e]
    simp only [shape,Lozenge.covers,band]
    change (4*(T (P.up j)).a≤_ ∧ _≤4*((T (P.up j)).a+(s j:ℤ))) ∧
      4*((T (P.up j)).a+(T (P.up j)).b)≤_ ∧ _≤4*((T (P.up j)).a+(T (P.up j)).b+(s j:ℤ)) ↔ _
    dsimp only [dif] at cast
    omega
  have fit (j) (hj : j∈F) : 0<s j ∧ x j+s j≤(T b).a.toNat ∧ y j+s j≤(T b).d.toNat := by
    have ca := nonneg j
    have co := coords j
    have pos := P.positive j
    have left := (mem j).mp hj
    dsimp only [FullPairing.left] at left
    dsimp only [dif] at ca co
    omega
  have unique : Set.InjOn s F := by
    intro i _ j _ ij
    apply P.injective
    by_contra ne
    have ca := nonneg i; have cb := nonneg j
    exact C.unique _ _ ne (by omega)
  have cells (c : ℕ) (hc : c<(T b).a.toNat) (r : ℕ) (hr : r<(T b).d.toNat) :
      ∃! j, j∈F ∧ x j≤c ∧ c<x j+s j ∧ y j≤r ∧ r<y j+s j := by
    let X : ℤ := 4*c+2
    let Y : ℤ := 4*((T a).d+r-c)+1
    have nx : X%4≠0 := by dsimp [X]; omega
    have ny : Y%4≠0 := by dsimp [Y]; omega
    have nw : (X+Y)%4≠0 := by dsimp [X,Y]; omega
    obtain ⟨j,left,hit⟩ := P.left_cover C nf pa pb nx nw
      (by dsimp [X]; omega) (by dsimp [X,Y]; omega)
    have jF := (mem j).mpr left
    exact ⟨j,⟨jF,(identity j jF c r).mp hit⟩,
      fun k hk => P.row_unique C nx ny nw ((identity k hk.1 c r).mpr hk.2) hit⟩
  have result := rectangle_profile F x y s (H:=(T b).d.toNat) (W:=(T b).a.toNat)
    (by omega) (by omega) fit unique cells
  refine ⟨_,result.1,result.2,?_⟩
  intro e he eq
  obtain ⟨j,jF,rfl⟩ := Finset.mem_image.mp he
  simp only [width,Nat.add_sub_cancel_left] at eq
  have ca := nonneg j
  apply C.unique _ _ (P.unmatched j).2
  omega

/-- A positive residual chamber has an integer squared-rectangle profile. Every
edge is one matched pair and its width differs from the unmatched height. -/
theorem FullPairing.left_profile {D n : ℕ} {T : Fin n → Tile} {a b : Fin n}
    {ι : Type*} [Fintype ι] (P : FullPairing T a b ι) (C : CertifiedTable D T)
    (nf : Normalized D (T a) (T b)) (pa : 0<(T a).d) (pb : 0<(T b).d) (width_pos : 0<(T b).a) :
    ∃ S : Finset Edge, Profile S (T b).d.toNat (T b).a.toNat ∧ S.card≤Fintype.card ι ∧
      ∀ e∈S, width e≠(T b).d.toNat := by
  obtain ⟨S,pr,eq,proper⟩ := P.left_profile_exact C nf pa pb width_pos
  exact ⟨S,pr,eq.trans_le (Finset.card_le_univ _),proper⟩

end TriLower.TwoUnmatched
