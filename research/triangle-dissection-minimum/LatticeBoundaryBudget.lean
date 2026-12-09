import LatticeBoundaryBreaks
import JunctionRayFibres
import LatticeJunctionValence

/-! Reserve the three outer corners and three tile-corner incidences at each of five
open-side subdivision points. Incidences use the shared coordinate corner labels. -/

open Fig8 TriLower.LatticeTable TriLower.DissectionEdges TriLower.JunctionRay
namespace TriLower.LatticeBoundary

private theorem corner_index {q : Tile} {p : Point} (h : atVertex q p.1 p.2) :
    ∃ r : Fin 3, corner q r=p := by
  rcases p with ⟨x,y⟩
  rcases h with ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩
  · exact ⟨0,rfl⟩
  · exact ⟨1,rfl⟩
  · exact ⟨2,rfl⟩

/-- Counting interface for the local fact that each open-side subdivision has three incident tiles. -/
theorem budget_of_local_valence {D n : ℕ} {T : Fin n → Tile} (C : CertifiedTable D T) (hn : 2≤n)
    (three : ∀ p : Point, OpenBoundary D p → (∃ i, atVertex (T i) p.1 p.2) →
      ∃ J : Fin 3 ↪ Fin n, ∀ r, atVertex (T (J r)) p.1 p.2) :
    ∃ W : Fin 18 ↪ Fin n × Fin 3, ∀ i, OnBoundary D (corner (T (W i).1) (W i).2) := by
  classical
  obtain ⟨p,bp⟩ := five_boundary_breaks C hn
  choose J vertex using fun j => three (p j) (bp j).1 (bp j).2
  choose kind kind_eq using fun j r => corner_index (vertex j r)
  let core (j : Fin 5 × Fin 3) : Fin n × Fin 3 := (J j.1 j.2,kind j.1 j.2)
  let physical (v : Fin n × Fin 3) := corner (T v.1) v.2
  have core_eq (u : Fin 5 × Fin 3) : physical (core u) = p u.1 := kind_eq _ _
  have core_inj : Function.Injective core := by
    rintro ⟨i,r⟩ ⟨j,s⟩ eq
    obtain rfl : i=j := p.injective ((core_eq _).symm.trans ((congrArg physical eq).trans (core_eq _)))
    exact Prod.ext rfl ((J i).injective (congrArg Prod.fst eq))
  obtain ⟨A,B,G,owner,widths,_,left,right,top⟩ := Classical.choice (corner_rows C hn)
  let corners (r : Fin 3) : Fin n × Fin 3 := (owner r,r)
  have corners_eq (r : Fin 3) : physical (corners r)=outerCorners D r := by
    fin_cases r <;> simp [physical,corners,outerCorners,corner,left,right,top]
  let put : (Fin 5 × Fin 3) ⊕ Fin 3 → Fin n × Fin 3 := Sum.elim core corners
  have separate (u : Fin 5 × Fin 3) (r : Fin 3) : core u≠corners r := by
    intro eq
    have values : p u.1=outerCorners D r := (core_eq _).symm.trans ((congrArg physical eq).trans (corners_eq _))
    have openSide := (bp u.1).1
    rw [values] at openSide
    fin_cases r <;> simp [OpenBoundary,outerCorners] at openSide
  have put_inj : Function.Injective put := by
    rintro (u|r) (v|s) eq
    · exact congrArg Sum.inl (core_inj eq)
    · exact (separate _ _ eq).elim
    · exact (separate _ _ eq.symm).elim
    · exact congrArg Sum.inr (congrArg Prod.snd eq)
  have on (u) : OnBoundary D (physical (put u)) := by
    rcases u with u|r
    · change OnBoundary D (physical (core u)); rw [core_eq]
      have h := (bp u.1).1
      unfold OpenBoundary at h; unfold OnBoundary; tauto
    · change OnBoundary D (physical (corners r)); rw [corners_eq]
      fin_cases r <;> simp [OnBoundary,outerCorners]
  let e : ((Fin 5 × Fin 3) ⊕ Fin 3) ≃ Fin 18 := Fintype.equivFinOfCardEq (by decide)
  exact ⟨e.symm.toEmbedding.trans ⟨put,put_inj⟩,fun i => on (e.symm i)⟩

/-- Eighteen distinct labelled tile corners lie on the outer boundary of every nontrivial
perfect lattice dissection. Interior point and junction incidences are disjoint from these slots. -/
theorem boundary_incidences {D n : ℕ} {T : Fin n → Tile} (C : CertifiedTable D T) (hn : 2≤n) :
    ∃ W : Fin 18 ↪ Fin n × Fin 3, ∀ i, OnBoundary D (corner (T (W i).1) (W i).2) := by
  classical
  apply budget_of_local_valence C hn
  intro p side atCorner
  have openSide : JunctionValence.OnOpenSide (⟨0,0,D⟩ : Tile) p.1 p.2 := by
    simp [JunctionValence.OnOpenSide,JunctionValence.insideLattice,atVertex]
    unfold OpenBoundary at side
    omega
  let owners := Finset.univ.filter (fun i => atVertex (T i) p.1 p.2)
  have nonempty : 0<owners.card := by
    obtain ⟨i,hi⟩ := atCorner
    exact Finset.card_pos.mpr ⟨i,Finset.mem_filter.mpr ⟨Finset.mem_univ _,hi⟩⟩
  have card := JunctionValence.outer_side_corner_valence_of_pos C p.1 p.2 openSide nonempty
  let eq : Fin 3 ≃ owners := (Finset.equivFinOfCardEq (s:=owners) card).symm
  exact ⟨⟨fun i => (eq i).val,fun i j e => eq.injective (Subtype.ext e)⟩,
    fun i => (Finset.mem_filter.mp (eq i).property).2⟩

/-- Equivalent finite-cardinality form of the boundary incidence budget. -/
theorem boundary_corner_count {D n : ℕ} {T : Fin n → Tile} (C : CertifiedTable D T) (hn : 2≤n) :
    18 ≤ Nat.card {v : Fin n × Fin 3 // OnBoundary D (corner (T v.1) v.2)} := by
  classical
  obtain ⟨W,bd⟩ := boundary_incidences C hn
  let f (i : Fin 18) : {v : Fin n × Fin 3 // OnBoundary D (corner (T v.1) v.2)} := ⟨W i,bd i⟩
  have inj : Function.Injective f := fun i j e => W.injective (congrArg Subtype.val e)
  simpa [Nat.card_eq_fintype_card] using Fintype.card_le_of_injective f inj

end TriLower.LatticeBoundary
