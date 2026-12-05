import OMAStatements.S_mo_446985
import Mathlib

/-! Explicit periodic machines (found by computer search): each returns to its start state, so
the run never stops. -/

namespace OMA.S_mo_446985.Proof

open OMA.S_mo_446985

theorem run_add (ord c : List ℕ) (P : ℕ) (h : run ord c P = some c) (t : ℕ) :
    run ord c (P + t) = run ord c t := by
  induction t with
  | zero => rw [Nat.add_zero, h]; rfl
  | succ t ih =>
    show run ord c (P + t + 1) = run ord c (t + 1)
    simp only [run, ih]

theorem pmm_of_period (ord c : List ℕ) (P : ℕ) (hP : 0 < P) (h : run ord c P = some c)
    (hall : ∀ t < P, (run ord c t).isSome) : IsPMM ord c := by
  intro t
  have key : ∀ q r, run ord c (P * q + r) = run ord c r := by
    intro q r
    induction q with
    | zero => simp
    | succ q ih =>
      rw [Nat.mul_succ, show P * q + P + r = P + (P * q + r) by ring, run_add _ _ _ h, ih]
  rw [← Nat.div_add_mod t P, key]
  exact hall _ (Nat.mod_lt _ hP)

end OMA.S_mo_446985.Proof

open OMA.S_mo_446985 OMA.S_mo_446985.Proof in
theorem OMA.solution : type_of% @OMA.S_mo_446985.main := by
  intro M hM
  simp only [Finset.mem_insert, Finset.mem_singleton] at hM
  rcases hM with rfl | rfl | rfl | rfl
  · exact ⟨[1, 2], [0, 2], by decide, rfl,
      pmm_of_period _ _ 2 (by norm_num) (by decide +kernel) (by decide +kernel)⟩
  · exact ⟨[1, 2, 3, 4], [0, 0, 1, 4], by decide, rfl,
      pmm_of_period _ _ 6 (by norm_num) (by decide +kernel) (by decide +kernel)⟩
  · exact ⟨[1, 2, 3, 4, 5, 6], [0, 0, 0, 2, 2, 6], by decide, rfl,
      pmm_of_period _ _ 14 (by norm_num) (by decide +kernel) (by decide +kernel)⟩
  · exact ⟨[7, 5, 3, 1, 6, 4, 2, 8], [6, 1, 2, 0, 2, 0, 2, 4], by decide, rfl,
      pmm_of_period _ _ 30 (by norm_num) (by decide +kernel) (by decide +kernel)⟩
