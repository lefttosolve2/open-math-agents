import GeometricWidthMinimum
import ScaleAxisTests
import ScaleMomentCases

/-! A perfect dissection into fifteen integral-sided triangles has outer side at least 25. -/

open Finset Set OMA.S_oeis_a290653
namespace TriLower

theorem fifteen_integral_tiles_outer_lower_twenty_five {L : ℝ} {S : Set Plane}
    {side : Fin 15 → ℕ} {T : Fin 15 → Set Plane}
    (outer : IsEquilateralTriangle L S) (shape : ∀ i, IsEquilateralTriangle (side i : ℝ) (T i))
    (cover : (⋃ i,T i)=S) (dis : ∀ i j, i≠j → Disjoint (interior (T i)) (interior (T j)))
    (per : ∀ i j, i≠j → ∀ v : Plane, T j≠(fun x=>x+v) '' T i) :
    ∃ D : ℕ, 25 ≤ D ∧ (D:ℝ)=L := by
  classical
  obtain ⟨D,lo,eq⟩ := fifteen_integral_tiles_outer_lower_twenty_three outer shape cover dis per
  refine ⟨D,?_,eq⟩
  by_contra! bad
  have d : D=23 ∨ D=24 := by omega
  have out : IsEquilateralTriangle (D:ℝ) S := eq.symm ▸ outer
  obtain ⟨w,a,inj,nz,ws,ww,flow⟩ := integral_tiles_axis_flow_at (by decide : 2 ≤ 15) out shape cover dis per
  let U := Finset.univ.image w
  have card : U.card=15 := by simp [U,Finset.card_image_of_injective _ inj]
  have miss : (0:ℤ) ∉ U := by
    intro mem
    obtain ⟨i,_,hi⟩ := Finset.mem_image.mp mem
    exact nz i hi
  obtain ⟨W,hW,WU⟩ := fifteen_width_cases_23_24 d U card miss
    ((Finset.sum_image inj.injOn).trans ws) ((Finset.sum_image inj.injOn).trans ww)
  have system : Nonempty (AxisWidthSystem D W) := axis_width_system_of_flow flow inj (fun v =>
    List.mem_toFinset.mp (WU.symm ▸ (Finset.mem_image_of_mem w (Finset.mem_univ v) : w v ∈ U)))
  rcases d with rfl|rfl
  · exact reject_width_cases_23 (by simpa using hW) system
  · exact reject_width_cases_24 (by simpa using hW) system

end TriLower
#print axioms TriLower.fifteen_integral_tiles_outer_lower_twenty_five
