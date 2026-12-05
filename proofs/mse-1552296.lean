import OMAStatements.S_mse_1552296
import Mathlib

theorem OMA.solution : type_of% @OMA.S_mse_1552296.main := by
  have hinj : Function.Injective (fun k : ℕ => 35 * (k + 1) + 1) := fun a b h => by
    simp at h
    omega
  refine Set.infinite_of_injective_forall_mem hinj (fun k => ?_)
  simp only [Set.mem_setOf_eq]
  refine ⟨by omega, fun hp => ?_, fun hp => ?_⟩
  · have h5 : 5 ∣ 6 * (35 * (k + 1) + 1) - 1 := ⟨42 * (k + 1) + 1, by omega⟩
    rcases hp.eq_one_or_self_of_dvd 5 h5 with h | h <;> omega
  · have h7 : 7 ∣ 6 * (35 * (k + 1) + 1) + 1 := ⟨30 * (k + 1) + 1, by omega⟩
    rcases hp.eq_one_or_self_of_dvd 7 h7 with h | h <;> omega
