import OMAStatements.S_mo_391547
import Mathlib

namespace OMA.MO391547P

open OMA.S_mo_391547

set_option maxHeartbeats 0 in
theorem small : ∀ n < 8, ∀ k < 8,
    ((List.range' 1 n).permutations'.filter (fun p => (peaks p).length = k)).length =
      ((List.range' 1 n).permutations'.filter (fun p => (peaks (runsort p)).length = k)).length := by
  decide +kernel

set_option maxHeartbeats 0 in
theorem bound : ∀ n < 8, ((List.range' 1 n).permutations'.all
    (fun p => decide ((peaks p).length < 8) && decide ((peaks (runsort p)).length < 8))) = true := by
  decide +kernel

theorem solved : ∀ n : ℕ, n ≤ 7 → ∀ k : ℕ,
    ((List.range' 1 n).permutations'.filter (fun p => (peaks p).length = k)).length =
      ((List.range' 1 n).permutations'.filter (fun p => (peaks (runsort p)).length = k)).length := by
  intro n hn k
  by_cases hk : k < 8
  · exact small n (by omega) k hk
  · have hb := bound n (by omega)
    rw [List.all_eq_true] at hb
    have e1 : (List.range' 1 n).permutations'.filter (fun p => (peaks p).length = k) = [] := by
      rw [List.filter_eq_nil_iff]
      intro p hp
      have h := hb p hp
      simp only [Bool.and_eq_true, decide_eq_true_eq] at h
      simp only [decide_eq_true_eq]
      omega
    have e2 : (List.range' 1 n).permutations'.filter
        (fun p => (peaks (runsort p)).length = k) = [] := by
      rw [List.filter_eq_nil_iff]
      intro p hp
      have h := hb p hp
      simp only [Bool.and_eq_true, decide_eq_true_eq] at h
      simp only [decide_eq_true_eq]
      omega
    rw [e1, e2]

end OMA.MO391547P

theorem OMA.solution : type_of% @OMA.S_mo_391547.main := OMA.MO391547P.solved
