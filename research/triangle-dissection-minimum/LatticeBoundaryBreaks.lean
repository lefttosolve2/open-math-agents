import PhysicalLatticeTable
import LatticeDissectionEdges

/-! The three distinct upright outer-corner tiles provide at least five distinct
subdivision points on the open sides of a nontrivial perfect lattice table. -/

open Fig8 TriLower.LatticeTable TriLower.DissectionEdges
namespace TriLower.LatticeBoundary

abbrev Point := ℤ × ℤ

def OpenBoundary (D : ℕ) (p : Point) : Prop :=
  (p.2=0 ∧ 0<p.1 ∧ p.1<D) ∨ (p.1=0 ∧ 0<p.2 ∧ p.2<D) ∨ (p.1+p.2=D ∧ 0<p.1 ∧ 0<p.2)

def OnBoundary (D : ℕ) (p : Point) : Prop := p.1=0 ∨ p.2=0 ∨ p.1+p.2=D

def outerCorners (D : ℕ) : Fin 3 → Point := ![(0,0),(D,0),(0,D)]

structure Corners {n : ℕ} (D : ℕ) (T : Fin n → Tile) where
  a : ℤ
  b : ℤ
  c : ℤ
  owner : Fin 3 → Fin n
  widths : 0<a ∧ a<D ∧ 0<b ∧ b<D ∧ 0<c ∧ c<D
  distinct : a≠b ∧ a≠c ∧ b≠c
  left : T (owner 0) = ⟨0,0,a⟩
  right : T (owner 1) = ⟨(D:ℤ)-b,0,b⟩
  top : T (owner 2) = ⟨0,(D:ℤ)-c,c⟩

private theorem unit_outer_rows {D : ℕ} {q : Tile} (h : Bounded D q) (nz : q.d≠0) {x y : ℤ}
    (inTile : inside q x y) :
    (x=0 → y=0 → q.a=0 ∧ q.b=0 ∧ 0<q.d) ∧
    (x=D → y=0 → q.a+q.d=D ∧ q.b=0 ∧ 0<q.d) ∧
    (x=0 → y=D → q.a=0 ∧ q.b+q.d=D ∧ 0<q.d) := by
  unfold Bounded at h
  by_cases pos : 0≤q.d
  · simp only [inside,if_pos pos] at inTile
    have grid : q.a≤x ∧ q.b≤y ∧ x+y≤q.a+q.b+q.d := by exact_mod_cast inTile
    omega
  · simp only [inside,if_neg pos] at inTile
    have grid : x≤q.a ∧ y≤q.b ∧ q.a+q.b+q.d≤x+y := by exact_mod_cast inTile
    omega

/-- The actual rows at the outer corners and their distinct positive widths. -/
theorem corner_rows {D n : ℕ} {T : Fin n → Tile} (C : CertifiedTable D T) (hn : 2≤n) : Nonempty (Corners D T) := by
  have inside0 (x y : ℤ) (hx : 0≤x) (hy : 0≤y) (sum : x+y≤D) : ∃ i, inside (T i) (x:ℝ) (y:ℝ) :=
    C.cover x y (by exact_mod_cast hx) (by exact_mod_cast hy) (by exact_mod_cast sum)
  obtain ⟨i,hi⟩ := inside0 0 0 (by omega) (by omega) (by omega)
  obtain ⟨j,hj⟩ := inside0 D 0 (by omega) (by omega) (by omega)
  obtain ⟨k,hk⟩ := inside0 0 D (by omega) (by omega) (by omega)
  obtain ⟨ia,ib,ip⟩ := (unit_outer_rows (C.bounded i) (C.nonzero i) hi).1 rfl rfl
  obtain ⟨ja,jb,jp⟩ := (unit_outer_rows (C.bounded j) (C.nonzero j) hj).2.1 rfl rfl
  obtain ⟨ka,kb,kp⟩ := (unit_outer_rows (C.bounded k) (C.nonzero k) hk).2.2 rfl rfl
  have short (s : Fin n) (pos : 0<(T s).d) : (T s).d < D := by
    have : Nontrivial (Fin n) := Fin.nontrivial_iff_two_le.mpr hn
    obtain ⟨t,ne⟩ := exists_ne s
    have b := C.bounded s; have v := C.bounded t; have sep := C.separated t s ne; have nz := C.nonzero t
    unfold Bounded at b v; unfold Separated at sep
    omega
  have di := short i ip; have dj := short j jp; have dk := short k kp
  have ij : i≠j := by rintro rfl; omega
  have ik : i≠k := by rintro rfl; omega
  have jk : j≠k := by rintro rfl; omega
  refine ⟨⟨(T i).d,(T j).d,(T k).d,![i,j,k],⟨ip,di,jp,dj,kp,dk⟩,
    ⟨C.unique _ _ ij,C.unique _ _ ik,C.unique _ _ jk⟩,?_,?_,?_⟩⟩
  · change T i=⟨0,0,(T i).d⟩; cases q : T i; simp_all
  · change T j=⟨(D:ℤ)-(T j).d,0,(T j).d⟩; cases q : T j; simp_all; omega
  · change T k=⟨0,(D:ℤ)-(T k).d,(T k).d⟩; cases q : T k; simp_all; omega

private def candidates (D : ℕ) (a b c : ℤ) : Fin 6 → Point :=
  ![(a,0),((D:ℤ)-b,0),(0,a),(0,(D:ℤ)-c),((D:ℤ)-b,b),(c,(D:ℤ)-c)]

/-- A pair of sides cannot both have coincident corner-tile endpoints. -/
private def chooseFive (D : ℕ) (a b c : ℤ) : Fin 5 → Fin 6 :=
  if a+b=D then ![0,2,3,4,5] else if a+c=D then ![0,1,2,4,5] else ![0,1,2,3,4]

private theorem candidates_injective {D : ℕ} {a b c : ℤ}
    (lengths : 0<a ∧ a<D ∧ 0<b ∧ b<D ∧ 0<c ∧ c<D) (diff : a≠b ∧ a≠c ∧ b≠c) :
    Function.Injective (candidates D a b c ∘ chooseFive D a b c) := by
  rintro i j eq
  have x := congrArg Prod.fst eq
  have y := congrArg Prod.snd eq
  by_cases ab : a+b=D <;> by_cases ac : a+c=D
  all_goals fin_cases i <;> fin_cases j <;> first | rfl | (simp [candidates,chooseFive,ab,ac] at x y; omega)

/-- Five distinct points on the open outer sides, each supplied as a vertex of an actual tile. -/
theorem five_boundary_breaks {D n : ℕ} {T : Fin n → Tile} (C : CertifiedTable D T) (hn : 2≤n) :
    ∃ p : Fin 5 ↪ Point, ∀ i, OpenBoundary D (p i) ∧ ∃ j, atVertex (T j) (p i).1 (p i).2 := by
  obtain ⟨a,b,c,owner,widths,distinct,left,right,top⟩ := Classical.choice (corner_rows C hn)
  have all (i : Fin 6) : OpenBoundary D (candidates D a b c i) ∧
      ∃ j, atVertex (T j) (candidates D a b c i).1 (candidates D a b c i).2 := by
    constructor
    · fin_cases i <;> simp [OpenBoundary,candidates] <;> omega
    · fin_cases i
      · exact ⟨owner 0,by simp [candidates,left,atVertex]⟩
      · exact ⟨owner 1,by simp [candidates,right,atVertex]⟩
      · exact ⟨owner 0,by simp [candidates,left,atVertex]⟩
      · exact ⟨owner 2,by simp [candidates,top,atVertex]⟩
      · exact ⟨owner 1,by simp [candidates,right,atVertex]⟩
      · exact ⟨owner 2,by simp [candidates,top,atVertex]⟩
  exact ⟨⟨_,candidates_injective widths distinct⟩,fun i => all (chooseFive D a b c i)⟩

end TriLower.LatticeBoundary
