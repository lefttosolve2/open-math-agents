import OMAStatements.S_mo_155953
import Mathlib

open Filter
open scoped Topology

theorem OMA.solution : type_of% @OMA.S_mo_155953.main := by
  constructor
  · intro m
    apply (Nat.find_eq_iff (show ∃ n : ℕ, m < n from ⟨m + 1, Nat.lt_succ_self m⟩)).mpr
    constructor
    · exact Nat.lt_succ_self m
    · intro n hn hmn
      omega
  · have hnat : Filter.Tendsto (fun m : ℕ => (m : ℝ)) Filter.atTop Filter.atTop :=
      tendsto_natCast_atTop_atTop
    have hsqrt : Filter.Tendsto (fun m : ℕ => Real.sqrt (m : ℝ)) Filter.atTop Filter.atTop :=
      (Real.tendsto_sqrt_atTop.comp hnat)
    have hinv : Filter.Tendsto (fun m : ℕ => (Real.sqrt (m : ℝ))⁻¹) Filter.atTop (nhds 0) :=
      tendsto_inv_atTop_zero.comp hsqrt
    convert hinv using 1 <;> ext m <;> norm_num
