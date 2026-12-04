import OMAStatements.S_mo_440333
import Mathlib

/-- The operator `H` fixes the indicator function of `0`. -/
lemma OMA.H_delta_mo_440333 :
    OMA.S_mo_440333.H (fun n : ℕ => if n = 0 then (1 : ℝ) else 0)
      = (fun n : ℕ => if n = 0 then (1 : ℝ) else 0) := by
  funext s
  unfold OMA.S_mo_440333.H
  rw [tsum_eq_single 0]
  · simp
  · intro n hn
    have hsn : s + n ≠ 0 := by omega
    exact if_neg hsn

theorem OMA.solution : type_of% @OMA.S_mo_440333.main := by
  have hsupp : (Function.support (fun n : ℕ => if n = 0 then (1 : ℝ) else 0)).Finite := by
    apply (Set.finite_singleton 0).subset
    intro n hn
    simp only [Function.mem_support, ne_eq] at hn
    by_contra h
    have hn0 : n ≠ 0 := by simpa using h
    exact hn (by simp [hn0])
  refine ⟨fun h => ?_, fun h => ?_⟩
  · have h1 := h _ hsupp 3 (by norm_num) 0
    rw [Function.iterate_fixed OMA.H_delta_mo_440333 3] at h1
    rw [tsum_eq_single 0] at h1
    · norm_num [Nat.choose] at h1
    · intro n hn
      simp [hn]
  · have h1 := h _ hsupp
    rw [Function.iterate_fixed OMA.H_delta_mo_440333 3,
      Function.iterate_fixed OMA.H_delta_mo_440333 2, OMA.H_delta_mo_440333] at h1
    rw [tsum_eq_single 0] at h1
    · norm_num at h1
    · intro n hn
      simp [hn]
