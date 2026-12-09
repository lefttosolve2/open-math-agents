import SixfoldParityTables
import LatticeDissectionEdges

/-! An upright unit tile available for refinement in a perfect 33-tile dissection.
The unit tile is strictly interior and does not contain the chosen sixfold vertex. -/

open Fig8 OMA.S_oeis_a290653 TriLower.LatticeTable TriLower.DissectionEdges

namespace TriLower.MarkedSeed

def slot : Fin 33 := 31

def incident : Fin 6 ↪ Fin 33 :=
  ⟨![2,4,5,16,22,24], by decide⟩

/-- The six rows after removing row 31, for use in a finite sum of retained and inserted tiles. -/
def seedSix : Fin 6 ↪ Fin 32 :=
  ⟨![2,4,5,16,22,24], by decide⟩

theorem seedSix_vertex (j : Fin 6) :
    atVertex (NS.table33 ((31 : Fin 33).succAbove (seedSix j))) 40 60 := by
  revert j
  decide +kernel

theorem slot_coordinates : (NS.table33 (31 : Fin 33)).a = 56 ∧
    (NS.table33 (31 : Fin 33)).b = 51 ∧ (NS.table33 (31 : Fin 33)).d = 1 := by decide

theorem all_widths_lt (i : Fin 33) : (NS.table33 i).d.natAbs < 195 := by
  revert i
  decide +kernel

theorem slot_data : NS.table33 slot = ⟨56,51,1⟩ := by decide

theorem slot_minimal (i : Fin 33) :
    (NS.table33 slot).d.natAbs ≤ (NS.table33 i).d.natAbs := by
  revert i
  decide +kernel

theorem incident_ne_slot (j : Fin 6) : incident j ≠ slot := by
  revert j
  decide

theorem marked_corner (j : Fin 6) :
    Pt 40 60 ∈ (tileRegion (NS.table33 (incident j))).extremePoints ℝ := by
  have corners : ∀ i : Fin 6, atVertex (NS.table33 (incident i)) 40 60 := by decide +kernel
  exact vertex_extreme _ (NS.certificate33.nonzero _) 40 60 (corners j)

theorem mark_outside_slot : Pt 40 60 ∉ tileRegion (NS.table33 slot) := by
  rw [slot_data]
  norm_num [tileRegion,reg]

private theorem inner_of_coords {p : Plane} (hu : 0 < U p) (hv : 0 < V p)
    (hs : U p + V p < 195) : p ∈ interior (reg 0 0 195) := by
  have cu : Continuous U := by unfold U V; fun_prop
  have cv : Continuous V := by unfold V; fun_prop
  let A : Set Plane := {q | 0 < U q} ∩ {q | 0 < V q} ∩ {q | U q + V q < 195}
  have op : IsOpen A :=
    ((isOpen_lt continuous_const cu).inter (isOpen_lt continuous_const cv)).inter
      (isOpen_lt (cu.add cv) continuous_const)
  apply mem_interior_iff_mem_nhds.mpr
  apply Filter.mem_of_superset (op.mem_nhds (show p ∈ A from ⟨⟨hu,hv⟩,hs⟩))
  rintro q ⟨⟨x,y⟩,sum⟩
  simpa [reg] using And.intro x.le (And.intro y.le sum.le)

theorem mark_interior : Pt 40 60 ∈ interior (reg 0 0 195) := by
  apply inner_of_coords <;> norm_num

theorem slot_interior : tileRegion (NS.table33 slot) ⊆ interior (reg 0 0 195) := by
  rw [slot_data]
  intro q h
  have inner : 56 ≤ U q ∧ 51 ≤ V q ∧ U q + V q ≤ 108 := by
    norm_num [tileRegion,reg] at h
    exact h
  apply inner_of_coords <;> linarith [inner.1,inner.2.1,inner.2.2]

end TriLower.MarkedSeed
