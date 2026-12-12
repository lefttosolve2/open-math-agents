import OMAStatements.S_mo_357963
import Mathlib

open OMA.S_mo_357963

namespace OMA.P_mo_357963

lemma chk0 : (List.range 15).all
    (fun m => decide (delta (m + 1) % 4 = (if 4 ∣ (m + 1) then 1 else 0))) = true := by
  decide +kernel

lemma chk1 : (List.range 15).all
    (fun m => decide (delta (m + 16) % 4 = (if 4 ∣ (m + 16) then 1 else 0))) = true := by
  decide +kernel

lemma chk2 : (List.range 15).all
    (fun m => decide (delta (m + 31) % 4 = (if 4 ∣ (m + 31) then 1 else 0))) = true := by
  decide +kernel

lemma chk3 : (List.range 15).all
    (fun m => decide (delta (m + 46) % 4 = (if 4 ∣ (m + 46) then 1 else 0))) = true := by
  decide +kernel

end OMA.P_mo_357963

open OMA.P_mo_357963 in
theorem OMA.solution : type_of% @OMA.S_mo_357963.main := by
  refine ⟨by decide +kernel, by decide +kernel, by decide +kernel, by decide +kernel,
    by decide +kernel, ?_⟩
  intro n h1 h2
  by_cases h0 : n ≤ 15
  · have := List.all_eq_true.mp chk0 (n - 1) (List.mem_range.mpr (by omega))
    have e : n - 1 + 1 = n := by omega
    simpa [e] using this
  by_cases h1 : n ≤ 30
  · have := List.all_eq_true.mp chk1 (n - 16) (List.mem_range.mpr (by omega))
    have e : n - 16 + 16 = n := by omega
    simpa [e] using this
  by_cases h2 : n ≤ 45
  · have := List.all_eq_true.mp chk2 (n - 31) (List.mem_range.mpr (by omega))
    have e : n - 31 + 31 = n := by omega
    simpa [e] using this
  · have := List.all_eq_true.mp chk3 (n - 46) (List.mem_range.mpr (by omega))
    have e : n - 46 + 46 = n := by omega
    simpa [e] using this
