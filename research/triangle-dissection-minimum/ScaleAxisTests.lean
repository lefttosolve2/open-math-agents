import ScaleWidthTables

namespace TriLower

set_option maxRecDepth 12000
set_option maxHeartbeats 15000000

/-- Processing the pending heights in increasing-width order sharply reduces the search. -/
private theorem reverse_system {D : ℤ} {W : List ℤ} (system : Nonempty (AxisWidthSystem D W)) :
    Nonempty (AxisWidthSystem D W.reverse) := by
  obtain ⟨S⟩ := system
  refine ⟨?_⟩
  exact {
    atLevel := S.atLevel
    supplied := fun h w hw => List.mem_reverse.mpr (S.supplied h w hw)
    unique := S.unique
    bounds := S.bounds
    balance := S.balance
    next := S.next }

private theorem all_rejected_23 : widthCases23.all (fun W => !(axisWidthTest 23 W.reverse 18)) = true := by decide +kernel

theorem reject_width_cases_23 {W : List ℤ} (hW : W ∈ widthCases23) :
    ¬ Nonempty (AxisWidthSystem 23 W) := by
  intro system
  have actual := axisWidthTest_of_system (by decide : (23:ℤ) ≠ 0) (reverse_system system) 18
  have invalid := List.all_eq_true.mp all_rejected_23 W hW
  simp [actual] at invalid

private theorem all_rejected_24 : widthCases24.all (fun W => !(axisWidthTest 24 W.reverse 18)) = true := by decide +kernel

theorem reject_width_cases_24 {W : List ℤ} (hW : W ∈ widthCases24) :
    ¬ Nonempty (AxisWidthSystem 24 W) := by
  intro system
  have actual := axisWidthTest_of_system (by decide : (24:ℤ) ≠ 0) (reverse_system system) 18
  have invalid := List.all_eq_true.mp all_rejected_24 W hW
  simp [actual] at invalid

end TriLower
