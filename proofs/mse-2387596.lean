import OMAStatements.S_mse_2387596
import Mathlib

theorem OMA.solution : type_of% @OMA.S_mse_2387596.main := by
  have hf : Function.Injective (fun t : ℤ => ((-18 + 19 * t, 20 - 21 * t) : ℤ × ℤ)) := by
    intro a b h
    simp only [Prod.mk.injEq] at h
    omega
  refine Set.infinite_of_injective_forall_mem hf ?_
  intro t
  simp only [Set.mem_setOf_eq]
  ring
