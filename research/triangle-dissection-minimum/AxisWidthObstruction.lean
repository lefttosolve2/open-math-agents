import Mathlib

/-! A finite obstruction for a single axis of the width profile at outer side 22.
An occupied height must send a nonempty set of distinct widths and each edge
that ends below the outer endpoint forces its target height to be occupied. -/

open Finset
namespace TriLower

private def traceRow : ℕ → ℤ → List ℤ → List ℤ → List ℤ → Bool
  | 0, _, _, _, _ => true
  | _+1, _, _, _, [] => true
  | fuel+1, D, remaining, done, h::tail =>
    if h ∈ done then traceRow fuel D remaining done tail else
      let eligible := remaining.filter fun w => decide (0 ≤ h+w ∧ h+w ≤ D)
      eligible.sublists.any fun row =>
        !row.isEmpty && decide (row.toFinset.sum id = if h=0 then D else 0) &&
          traceRow fuel D (remaining.filter fun z => z ∉ row) (h::done)
            (((row.map (h+·)).filter (· != D)) ++ tail)

structure AxisWidthSystem (D : ℤ) (W : List ℤ) where
  atLevel : ℤ → Finset ℤ
  supplied : ∀ h w, w ∈ atLevel h → w ∈ W
  unique : ∀ h k w, w ∈ atLevel h → w ∈ atLevel k → h=k
  bounds : ∀ h w, w ∈ atLevel h → 0 ≤ h+w ∧ h+w ≤ D
  balance : ∀ h, (atLevel h).sum id = if h=0 then D else 0
  next : ∀ h w, w ∈ atLevel h → h+w ≠ D → (atLevel (h+w)).Nonempty

private theorem trace_complete {D : ℤ} {W : List ℤ} (S : AxisWidthSystem D W)
    (fuel : ℕ) (remaining done pending : List ℤ)
    (supply : ∀ h, h ∉ done → ∀ w ∈ S.atLevel h, w ∈ remaining)
    (needed : ∀ h ∈ pending, (S.atLevel h).Nonempty) :
    traceRow fuel D remaining done pending = true := by
  induction fuel generalizing remaining done pending with
  | zero => rfl
  | succ fuel ih =>
    cases pending with
    | nil => rfl
    | cons h tail =>
      have has := needed h (by simp)
      have rest := fun z (hz : z ∈ tail) => needed z (List.mem_cons_of_mem _ hz)
      by_cases old : h ∈ done
      · simpa [traceRow,old] using ih remaining done tail supply rest
      simp only [traceRow,if_neg old,List.any_eq_true]
      let eligible := remaining.filter fun w => decide (0 ≤ h+w ∧ h+w ≤ D)
      let row := eligible.filter fun w => decide (w ∈ S.atLevel h)
      have agrees (w) : w ∈ row ↔ w ∈ S.atLevel h := by
        simp only [row,eligible,List.mem_filter,decide_eq_true_eq]
        exact ⟨fun p => p.2,fun p => ⟨⟨supply h old w p,S.bounds h w p⟩,p⟩⟩
      have eq : row.toFinset = S.atLevel h := by ext w; simpa using agrees w
      have nonempty : row ≠ [] := by
        obtain ⟨w,hw⟩ := has
        intro empty
        simpa [empty] using (agrees w).mpr hw
      refine ⟨row,List.mem_sublists.mpr (List.filter_sublist),?_⟩
      have step := ih (remaining.filter fun z => z ∉ row) (h::done)
        (((row.map (h+·)).filter (· != D)) ++ tail) (by
          intro k fresh w hw
          have ne : k ≠ h := by simpa using fun e => fresh (List.mem_cons.mpr (Or.inl e))
          have notDone : k ∉ done := fun e => fresh (List.mem_cons_of_mem _ e)
          apply List.mem_filter.mpr
          exact ⟨supply k notDone w hw,by simpa using fun e => ne (S.unique k h w hw ((agrees w).mp e))⟩) (by
          intro k hk
          rcases List.mem_append.mp hk with hk | hk
          · obtain ⟨mem,nd⟩ := List.mem_filter.mp hk
            obtain ⟨w,hw,rfl⟩ := List.mem_map.mp mem
            exact S.next h w ((agrees w).mp hw) (by simpa using nd)
          · exact rest k hk)
      simp [nonempty,eq]
      exact ⟨by simpa using S.balance h,by simpa using step⟩

/-- Run the necessary first-axis balance test, starting at the exterior edge. -/
def axisWidthTest (D : ℤ) (W : List ℤ) (fuel : ℕ) : Bool := traceRow fuel D W [] [0]

/-- Every geometric width system passes the root test at every finite depth. -/
theorem axisWidthTest_of_system {D : ℤ} (nonzero : D ≠ 0) {W : List ℤ}
    (system : Nonempty (AxisWidthSystem D W)) (fuel : ℕ) : axisWidthTest D W fuel = true := by
  obtain ⟨S⟩ := system
  have root : (S.atLevel 0).Nonempty := by
    by_contra! emp
    have h := S.balance 0
    simp [emp] at h
    exact nonzero h.symm
  exact trace_complete S fuel W [] [0] (fun h _ => S.supplied h) (by simpa using root)

def signed22 : List ℤ := [12,8,7,6,5,4,3,2,1,-7,-6,-5,-4,-3,-1]

set_option maxRecDepth 20000 in
set_option maxHeartbeats 8000000 in
private theorem obstruction : traceRow 55 22 signed22 [] [0] = false := by decide +kernel

/-- No single balanced axis realizes the fifteen signed widths at scale 22. -/
theorem no_axis_width_system_at_twenty_two : ¬ Nonempty (AxisWidthSystem 22 signed22) := by
  rintro ⟨S⟩
  have root : (S.atLevel 0).Nonempty := by
    by_contra! emp
    have h := S.balance 0
    simp [emp] at h
  have ok := trace_complete S 55 signed22 [] [0] (fun h _ => S.supplied h) (by simpa using root)
  simp [obstruction] at ok

end TriLower
#print axioms TriLower.no_axis_width_system_at_twenty_two
