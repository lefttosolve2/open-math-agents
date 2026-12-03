import OMAStatements.S_mo_155953

namespace OMA.P_mo_155953

open Filter
open scoped Topology

theorem solution : type_of% @OMA.S_mo_155953.main := by
  constructor
  · intro m
    rw [Nat.find_eq_iff]
    exact ⟨Nat.lt_succ_self m, fun n hn => not_lt_of_ge (Nat.le_of_lt_succ hn)⟩
  · have heq : (fun m : ℕ => (((m + 1 : ℕ) : ℝ) - m) / Real.sqrt m) =
        fun m : ℕ => (Real.sqrt m)⁻¹ := by
      funext m
      push_cast
      ring_nf
    rw [heq]
    exact tendsto_inv_atTop_zero.comp (Real.tendsto_sqrt_atTop.comp tendsto_natCast_atTop_atTop)

end OMA.P_mo_155953

theorem OMA.solution : type_of% @OMA.S_mo_155953.main :=
  OMA.P_mo_155953.solution
