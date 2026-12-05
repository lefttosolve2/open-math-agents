import OMAStatements.S_mo_125844
import Mathlib
open OMA.S_mo_125844
 theorem OMA.disproof : ¬ (type_of% @OMA.S_mo_125844.main) := by
  intro h
  let u : FreeGroup (Fin 2) := FreeGroup.of 0
  let b : FreeGroup (Fin 2) := FreeGroup.of 1
  let p : FreeGroup (Fin 2) →* Equiv.Perm (Fin 3) :=
    FreeGroup.lift (fun i => if i = 0 then Equiv.swap 0 1 else Equiv.swap 1 2)
  have hu : u ≠ 1 := by
    intro e
    have he := congrArg (fun g => p g 0) e
    simp [p, u, Equiv.swap_apply_def] at he
  have hb : b ≠ 1 := by
    intro e
    have he := congrArg (fun g => p g 1) e
    simp [p, b, Equiv.swap_apply_def] at he
  have hc : u ≠ b⁻¹ * u * b := by
    intro e
    have he := congrArg (fun g => p g 0) e
    simp [p, u, b, Equiv.Perm.mul_apply, Equiv.swap_apply_def] at he
  have bound := h 2 1 (by omega) (by omega) (fun i => if i = 0 then b else b⁻¹) u (fun _ => 0)
    (by intro i; fin_cases i <;> simp [hb]) hu {1,b}
    (by intro x hx; exact ⟨0, by simp [W, List.finRange_succ, List.finRange_zero]⟩)
    (by
      intro x hx y hy he
      simp only [Finset.mem_coe, Finset.mem_insert, Finset.mem_singleton] at hx hy
      rcases hx with rfl | rfl <;> rcases hy with rfl | rfl
      · rfl
      · simp only [inv_one, one_mul, mul_one] at he; exact (hc he).elim
      · simp only [inv_one, one_mul, mul_one] at he; exact (hc he.symm).elim
      · rfl)
  have : ({1,b} : Finset (FreeGroup (Fin 2))).card = 2 := by simp [Ne.symm hb]
  omega
