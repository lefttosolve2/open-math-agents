import CornerFanRay
import LatticeBoundaryBudget

open Fig8 TriLower.LatticeTable TriLower.DissectionEdges TriLower.JunctionValence
namespace TriLower.JunctionRay

/-- A family of inward rays with different point-and-direction codes. -/
structure RayFamily {n : ℕ} (D : ℕ) (T : Fin n → Tile) (α : Type*) where
  point : α → Point
  ray : ∀ i, FanRay T (point i)
  unique : Function.Injective (fun i => (point i,(ray i).labels))
  inward : ∀ i,(ray i).inward D

noncomputable def RayFamily.atPoints {D n : ℕ} {T : Fin n → Tile} {A B : Type*}
    (p : A ↪ Point) (f : ∀ i, B → FanRay T (p i))
    (inject : ∀ i,Function.Injective (fun j => (f i j).labels))
    (inside : ∀ i j,(f i j).inward D) : RayFamily D T (A × B) where
  point z := p z.1
  ray z := f z.1 z.2
  unique := by
    rintro ⟨a,b⟩ ⟨c,d⟩ h
    obtain rfl : a=c := p.injective (congrArg Prod.fst h)
    exact Prod.ext rfl (inject a (congrArg Prod.snd h))
  inward z := inside z.1 z.2

def RayFamily.merge {D n : ℕ} {T : Fin n → Tile} {A B : Type*}
    (u : RayFamily D T A) (v : RayFamily D T B) (distinct : ∀ i j,u.point i≠v.point j) :
    RayFamily D T (A ⊕ B) where
  point := Sum.elim u.point v.point
  ray := fun z => match z with | .inl i => u.ray i | .inr j => v.ray j
  unique := by
    rintro (i|i) (j|j) h
    · exact congrArg Sum.inl (u.unique h)
    · exact (distinct _ _ (congrArg Prod.fst h)).elim
    · exact (distinct _ _ (congrArg Prod.fst h.symm)).elim
    · exact congrArg Sum.inr (v.unique h)
  inward := fun z => match z with | .inl i => u.inward i | .inr j => v.inward j

private theorem inward_at_interior {D n : ℕ} {T : Fin n → Tile} {p : Point}
    (inside : InteriorPoint D p) (ray : FanRay T p) : ray.inward D := by
  obtain ⟨x,y,sum⟩ := inside
  intro i _ _
  fin_cases i <;> simp [boardLevel,bary] <;> omega

/-- At every marked sixfold point, every one of the six ordered directions is available. -/
noncomputable def sixfold_source_rays {D n k : ℕ} {T : Fin n → Tile} (C : CertifiedTable D T)
    (p : Fin k ↪ Point) (six : ∀ i, ∃ J : Fin 6 ↪ Fin n, ∀ j, atVertex (T (J j)) (p i).1 (p i).2) :
    RayFamily D T (Fin k × (Fin 3 × Fin 2)) := by
  classical
  choose J atP using six
  choose pick signs coords using fun i => all_lattice_sectors C (J i) (atP i)
  let rays (i : Fin k) (v : Fin 3 × Fin 2) : FanRay T (p i) :=
    { r := v.1, s := v.1.succAbove v.2, diff := (Fin.succAbove_ne _ _).symm
      up := pick i true v.1, down := pick i false (v.1.succAbove v.2)
      positive := by simpa using signs i true v.1
      negative := by
        have h := signs i false (v.1.succAbove v.2)
        simp only [decide_eq_false_iff_not,not_lt] at h
        exact lt_of_le_of_ne h (C.nonzero _)
      up_corner := coords _ _ _, down_corner := coords _ _ _ }
  exact RayFamily.atPoints p rays (by
    rintro i ⟨a,b⟩ ⟨c,d⟩ h
    obtain rfl : a=c := congrArg Prod.fst h
    exact Prod.ext rfl (Fin.succAbove_right_injective (p:=a) (congrArg Prod.snd h)))
    (fun i j => inward_at_interior (marked_interior C (J i) (atP i)) (rays i j))

theorem sixfold_source_point {D n k : ℕ} {T : Fin n → Tile} (C : CertifiedTable D T)
    (p : Fin k ↪ Point) (six : ∀ i, ∃ J : Fin 6 ↪ Fin n, ∀ j, atVertex (T (J j)) (p i).1 (p i).2)
    (v : Fin k × (Fin 3 × Fin 2)) : (sixfold_source_rays C p six).point v=p v.1 := rfl

theorem sixfold_not_through {D n : ℕ} {T : Fin n → Tile} (C : CertifiedTable D T) {p : Point}
    (J : Fin 6 ↪ Fin n) (six : ∀ j, atVertex (T (J j)) p.1 p.2) :
    ¬ ∃ i, OnOpenSide (T i) p.1 p.2 := by
  classical
  intro through
  obtain ⟨x,y,s⟩ := marked_interior C J six
  have val := (interior_junction_valence C _ _ x y s ⟨J 0,six 0⟩ through).1
  let L := Finset.univ.filter fun i => atVertex (T i) p.1 p.2
  let f (a : Fin 6) : ↥L := ⟨J a,Finset.mem_filter.mpr ⟨Finset.mem_univ _,six a⟩⟩
  have lower := Fintype.card_le_of_injective f (fun _ _ e => J.injective (congrArg Subtype.val e))
  simp only [Fintype.card_fin,Fintype.card_coe] at lower
  change L.card=3 at val
  omega

end TriLower.JunctionRay
