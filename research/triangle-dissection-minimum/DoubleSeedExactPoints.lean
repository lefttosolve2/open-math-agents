import DoubleSixfoldSeed
import JunctionLatticeSectors

open Fig8 OMA.S_oeis_a290653 TriLower.LatticeTable TriLower.DissectionEdges
namespace TriLower.DoubleSeed
open JunctionRay

private theorem card_at {n D : ℕ} {T : Fin n → Tile} (C : CertifiedTable D T) (q : Point) :
    Nat.card {i : Fin n // Pt q.1 q.2 ∈ (tileRegion (T i)).extremePoints ℝ} =
      (Finset.univ.filter (fun i => atVertex (T i) q.1 q.2)).card := by
  classical
  let A := {i : Fin n // Pt q.1 q.2 ∈ (tileRegion (T i)).extremePoints ℝ}
  let B := Finset.univ.filter (fun i => atVertex (T i) q.1 q.2)
  let e : A ≃ ↥B := Equiv.subtypeEquivRight (fun i => by
    simpa [B] using extreme_iff_atVertex (T i) (C.nonzero i) q.1 q.2)
  change Nat.card A = B.card
  rw [Nat.card_eq_fintype_card,←Fintype.card_coe B]
  exact Fintype.card_congr e

set_option maxRecDepth 16000 in
set_option maxHeartbeats 3000000 in
private theorem finite_positions : ∀ (i : Fin 45) (r : Fin 3),
    let q := corner (table45 i) r
    6 ≤ (Finset.univ.filter (fun u => atVertex (table45 u) q.1 q.2)).card →
    q=sites 0 ∨ q=sites 1 := by decide +kernel

/-- The two marked points exhaust all sixfold points of this physical dissection. -/
theorem all_sixfold_points_45 (z : Plane) :
    Nat.card {i : Fin 45 // z∈(tileRegion (table45 i)).extremePoints ℝ}=6 ↔
      z=Pt 1008 1872 ∨ z=Pt 1092 1824 := by
  classical
  constructor
  · intro six
    have pos : Nonempty {i : Fin 45 // z∈(tileRegion (table45 i)).extremePoints ℝ} :=
      Nat.card_pos_iff.mp (by omega) |>.1
    obtain ⟨⟨i,atp⟩⟩ := pos
    rw [extreme_points_eq_vertices _ (certificate45.nonzero i)] at atp
    have repr : ∃ r : Fin 3, z=Pt (corner (table45 i) r).1 (corner (table45 i) r).2 := by
      rcases atp with e|e|e
      · exact ⟨0,e⟩
      · exact ⟨1,e⟩
      · exact ⟨2,e⟩
    obtain ⟨r,rfl⟩ := repr
    rw [card_at certificate45] at six
    rcases finite_positions i r six.ge with e|e <;> rw [e] <;> first | exact Or.inl rfl | exact Or.inr rfl
  · intro either
    have location : ∃ q : Fin 2, z=Pt (sites q).1 (sites q).2 := by
      rcases either with e|e
      · exact ⟨0,e⟩
      · exact ⟨1,e⟩
    obtain ⟨q,rfl⟩ := location
    rw [card_at certificate45]
    have h : ∀ j : Fin 2, (Finset.univ.filter (fun u => atVertex (table45 u) (sites j).1 (sites j).2)).card=6 :=
      by decide +kernel
    exact h q

end TriLower.DoubleSeed
#print axioms TriLower.DoubleSeed.all_sixfold_points_45
