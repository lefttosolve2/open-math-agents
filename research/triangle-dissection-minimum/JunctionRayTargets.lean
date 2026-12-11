import JunctionRayGeometry
import JunctionLatticeSectors

open Fig8 TriLower.LatticeTable TriLower.DissectionEdges
namespace TriLower.JunctionRay

def InteriorPoint (D : ℕ) (p : Point) := 0 < p.1 ∧ 0 < p.2 ∧ p.1+p.2 < D

private def outerLevel (D : ℕ) : Fin 3 → ℤ := ![-(D:ℤ),0,0]

private theorem interior_iff (D : ℕ) (p : Point) :
    InteriorPoint D p ↔ ∀ i, outerLevel D i < bary p i := by
  simp [Fin.forall_fin_succ,outerLevel,bary,InteriorPoint]
  omega

private theorem bounded_corner_level {D : ℕ} {t : Tile} (h : Bounded D t) (s i : Fin 3) :
    outerLevel D i ≤ bary (corner t s) i := by
  unfold Bounded at h
  rw [corner_height]
  fin_cases s <;> fin_cases i <;> simp [outerLevel,base] <;> omega

theorem Trace.interior {D : ℕ} {t : Tile} {p q : Point} {r : Fin 3}
    (h : Trace p q r t) (inside : InteriorPoint D p) (bound : Bounded D t) : InteriorPoint D q := by
  apply (interior_iff D q).mpr
  intro i
  by_cases e : i=r
  · exact e ▸ (lt_of_le_of_lt (bounded_corner_level bound h.finish r) h.beyond)
  · exact ((interior_iff D p).mp inside i).trans_le (le_of_not_gt (fun a => e ((h.decrease i).mp a)))

theorem marked_interior {D n : ℕ} {T : Fin n → Tile} (C : CertifiedTable D T)
    {p : Point} (J : Fin 6 ↪ Fin n) (corners : ∀ a, atVertex (T (J a)) p.1 p.2) : InteriorPoint D p := by
  apply (interior_iff D p).mpr
  intro i
  obtain ⟨j,sign,e⟩ := all_lattice_sectors C J corners true i
  have pos : 0<(T j).d := by simpa using sign
  obtain ⟨s,ne⟩ := exists_ne i
  have b := bounded_corner_level (C.bounded j) s i
  rw [←e,corner_height,if_pos rfl]
  rw [corner_height,if_neg ne.symm,add_zero] at b
  omega

theorem mismatch_target {D n : ℕ} {T : Fin n → Tile} (C : CertifiedTable D T)
    {p : Point} (J : Fin 6 ↪ Fin n) (corners : ∀ a, atVertex (T (J a)) p.1 p.2)
    (r : Fin 3) : ∃ q : Point, ∃ i : Fin n, InteriorPoint D q ∧ (∃ l, atVertex (T l) q.1 q.2) ∧
      Nonempty (Trace p q r (T i)) := by
  obtain ⟨u,v,s,ne,up,down,unequal,pu,pv⟩ := three_lattice_mismatches C J corners r
  have inside := marked_interior C J corners
  rcases mismatch_trace _ _ _ _ _ ne up down unequal pu pv with ⟨_,⟨z⟩⟩|⟨_,⟨z⟩⟩
  · exact ⟨_,v,z.interior inside (C.bounded _),⟨u,(at_corner_iff _ _).mpr ⟨s,rfl⟩⟩,⟨z⟩⟩
  · exact ⟨_,u,z.interior inside (C.bounded _),⟨v,(at_corner_iff _ _).mpr ⟨r,rfl⟩⟩,⟨z⟩⟩

end TriLower.JunctionRay
#print axioms TriLower.JunctionRay.mismatch_target
