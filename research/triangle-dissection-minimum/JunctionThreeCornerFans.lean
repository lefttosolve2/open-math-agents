import CornerFanRay

open Fig8 TriLower.LatticeTable TriLower.DissectionEdges TriLower.JunctionValence
namespace TriLower.JunctionRay

/-- Two sectors share the ray labelled by the upright corner and the inverted corner. -/
def FanAt {n : ℕ} (T : Fin n → Tile) (p : Point) (l : Fin 3 × Fin 3) : Prop :=
  l.1 ≠ l.2 ∧ ∃ u v, 0<(T u).d ∧ (T v).d<0 ∧ corner (T u) l.1=p ∧ corner (T v) l.2=p

private theorem distinct_corner_sector {u v : Tile} {r : Fin 3} (nz : u.d≠0) (nv : v.d≠0)
    (sgn : (0<u.d) ↔ (0<v.d)) (pt : corner u r = corner v r) (sep : Separated u v) : False := by
  fin_cases r <;> simp [corner] at pt <;> dsimp [Separated] at sep <;> omega

private theorem labels_complete {D n : ℕ} {T : Fin n → Tile} (C : CertifiedTable D T) {p : Point}
    (three : (Finset.univ.filter (fun i => atVertex (T i) p.1 p.2)).card=3) (U : Fin 3 → Prop)
    (half : ∀ i r, corner (T i) r=p → ((0<(T i).d) ↔ U r)) :
    ∀ r, ∃ i, corner (T i) r=p ∧ ((0<(T i).d) ↔ U r) := by
  classical
  let owners := Finset.univ.filter (fun i => atVertex (T i) p.1 p.2)
  let e : Fin 3 ≃ owners := (Finset.equivFinOfCardEq (s:=owners) three).symm
  let J (a : Fin 3) : Fin n := (e a).val
  have points (a) : atVertex (T (J a)) p.1 p.2 := (Finset.mem_filter.mp (e a).property).2
  choose label atp using fun a => (at_corner_iff _ _).mp (points a)
  have inj : Function.Injective label := by
    intro a b eq
    by_contra ne
    have rows : J a ≠ J b := fun h => ne (e.injective (Subtype.ext h))
    have sb : corner (T (J b)) (label a)=p := eq ▸ atp b
    exact distinct_corner_sector (C.nonzero _) (C.nonzero _)
      ((half _ _ (atp a)).trans (half _ _ sb).symm)
      ((atp a).trans sb.symm) (C.separated _ _ rows)
  intro r
  obtain ⟨a,rfl⟩ := (Finite.surjective_of_injective inj) r
  exact ⟨J a,atp a,half _ _ (atp a)⟩

private theorem rising_fan {D n : ℕ} {T : Fin n → Tile} (C : CertifiedTable D T) {p : Point} (h : Fin 3)
    (three : (Finset.univ.filter (fun i => atVertex (T i) p.1 p.2)).card=3)
    (half : ∀ i r, corner (T i) r=p → ((0<(T i).d) ↔ r≠h)) :
    ∃ f : Fin 2 ↪ Fin 3 × Fin 3, ∀ j, FanAt T p (f j) ∧ (f j).2=h := by
  classical
  choose row atp sgn using labels_complete C three (fun r => r≠h) half
  let f : Fin 2 ↪ Fin 3 × Fin 3 :=
    ⟨fun i => (h.succAbove i,h),fun i j eq => h.succAbove_right_injective (congrArg Prod.fst eq)⟩
  refine ⟨f,fun j => ⟨⟨Fin.succAbove_ne _ _,row (h.succAbove j),row h,?_,?_,atp _,atp _⟩,rfl⟩⟩
  · exact (sgn _).mpr (Fin.succAbove_ne _ _)
  · have hp := sgn h
    have nz := C.nonzero (row h)
    omega

private theorem falling_fan {D n : ℕ} {T : Fin n → Tile} (C : CertifiedTable D T) {p : Point} (h : Fin 3)
    (three : (Finset.univ.filter (fun i => atVertex (T i) p.1 p.2)).card=3)
    (half : ∀ i r, corner (T i) r=p → ((0<(T i).d) ↔ r=h)) :
    ∃ f : Fin 2 ↪ Fin 3 × Fin 3, ∀ j, FanAt T p (f j) := by
  classical
  choose row atp sgn using labels_complete C three (fun r => r=h) half
  let f : Fin 2 ↪ Fin 3 × Fin 3 :=
    ⟨fun i => (h,h.succAbove i),fun i j eq => h.succAbove_right_injective (congrArg Prod.snd eq)⟩
  refine ⟨f,fun j => ⟨(Fin.succAbove_ne _ _).symm,row h,row (h.succAbove j),(sgn _).mpr rfl,?_,atp _,atp _⟩⟩
  have hp := sgn (h.succAbove j)
  have ne := Fin.succAbove_ne h j
  have nz := C.nonzero (row (h.succAbove j))
  omega


private theorem support_axis (q : Tile) (p : Point) (onSide : OnOpenSide q p.1 p.2) :
    ∃ h : Fin 3, bary p h=base q h := by
  rcases onSide.2.2 with x|y|s
  · exact ⟨1,x⟩
  · exact ⟨2,y⟩
  · refine ⟨0,?_⟩
    simp [bary,base]
    omega

set_option maxHeartbeats 2500000 in
private theorem facing_through {q u : Tile} {p : Point} (h r : Fin 3) (_qn : q.d≠0) (un : u.d≠0)
    (onSide : OnOpenSide q p.1 p.2) (axis : bary p h=base q h)
    (atp : corner u r=p) (apart : Separated q u) :
    (0<u.d) ↔ (if 0<q.d then r=h else r≠h) := by
  subst p
  by_cases qs : 0≤q.d <;> by_cases us : 0≤u.d <;> fin_cases h <;> fin_cases r <;>
    simp [OnOpenSide,insideLattice,atVertex,bary,base,corner,Separated,min_def,max_def,qs,us] at onSide axis apart ⊢ <;> omega

/-- Three tile corners abutting the open side of another tile determine two distinct internal rays. -/
theorem two_junction_rays {D n : ℕ} {T : Fin n → Tile} (C : CertifiedTable D T) (p : Point)
    (through : Fin n) (onSide : OnOpenSide (T through) p.1 p.2)
    (three : (Finset.univ.filter (fun i => atVertex (T i) p.1 p.2)).card=3) :
    ∃ f : Fin 2 ↪ Fin 3 × Fin 3, ∀ j, FanAt T p (f j) := by
  obtain ⟨h,axis⟩ := support_axis _ _ onSide
  have half (i r) (atp : corner (T i) r=p) :=
    facing_through h r (C.nonzero through) (C.nonzero i) onSide axis atp (C.separated through i (by
      rintro rfl
      exact onSide.2.1 ((at_corner_iff _ _).mpr ⟨r,atp⟩)))
  by_cases positive : 0 < (T through).d
  · exact falling_fan C h three (fun i r atp => by simpa [positive] using half i r atp)
  · obtain ⟨f,F⟩ := rising_fan C h three (fun i r atp => by simpa [positive] using half i r atp)
    exact ⟨f,fun j => (F j).1⟩

private theorem boundary_half {D : ℕ} {t : Tile} {p : Point} (r h : Fin 3) (nz : t.d ≠ 0)
    (bound : Bounded D t) (pt : corner t r=p) (axis : bary p h=boardLevel D h) :
    (0<t.d) ↔ r≠h := by
  subst p
  rcases lt_or_gt_of_ne nz with neg|pos <;> fin_cases h <;> fin_cases r <;>
    simp [Bounded,bary,corner,boardLevel] at * <;> omega

/-- The two rays at an open boundary subdivision use its supporting coordinate on the inverted tile. -/
theorem two_boundary_rays {D n : ℕ} {T : Fin n → Tile} (C : CertifiedTable D T) (p : Point)
    (onSide : OnOpenSide (⟨0,0,D⟩ : Tile) p.1 p.2)
    (positive : 0 < (Finset.univ.filter (fun i => atVertex (T i) p.1 p.2)).card) :
    ∃ h : Fin 3, bary p h=boardLevel D h ∧ (∀ i, i≠h → boardLevel D i < bary p i) ∧
      ∃ f : Fin 2 ↪ Fin 3 × Fin 3, ∀ j, FanAt T p (f j) ∧ (f j).2=h := by
  obtain ⟨h,axis⟩ := support_axis _ _ onSide
  have A : bary p h=boardLevel D h := by
    convert axis using 1
    fin_cases h <;> simp [boardLevel,base]
  refine ⟨h,A,?_,rising_fan C h (outer_side_corner_valence_of_pos C _ _ onSide positive)
    (fun i r pt => boundary_half r h (C.nonzero _) (C.bounded _) pt A)⟩
  intro i ne
  fin_cases h <;> fin_cases i <;>
    simp [OnOpenSide,insideLattice,atVertex,bary,boardLevel,base] at * <;> omega

end TriLower.JunctionRay
