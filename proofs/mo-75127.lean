import OMAStatements.S_mo_75127
import Mathlib.Data.ZMod.Basic
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.NormNum

open OMA.S_mo_75127

private def hasInvariant (M : Mat) : Prop :=
  (M 1 0 : ZMod 5) = 0 ∧ ((M 0 0 : ZMod 5) = 1 ∨ (M 0 0 : ZMod 5) = -1)

private def invariant : Submonoid Mat where
  carrier := {M | hasInvariant M}
  one_mem' := by
    change ((1 : Mat) 1 0 : ZMod 5) = 0 ∧ _
    simp
  mul_mem' := by
    intro A B hA hB
    change ((A * B) 1 0 : ZMod 5) = 0 ∧
      (((A * B) 0 0 : ZMod 5) = 1 ∨ ((A * B) 0 0 : ZMod 5) = -1)
    change (A 1 0 : ZMod 5) = 0 ∧
      ((A 0 0 : ZMod 5) = 1 ∨ (A 0 0 : ZMod 5) = -1) at hA
    change (B 1 0 : ZMod 5) = 0 ∧
      ((B 0 0 : ZMod 5) = 1 ∨ (B 0 0 : ZMod 5) = -1) at hB
    rcases hA with ⟨ha, ha' | ha'⟩ <;> rcases hB with ⟨hb, hb' | hb'⟩ <;>
      simp [Matrix.mul_apply, Fin.sum_univ_two, ha, ha', hb, hb']

theorem OMA.disproof : ¬ (type_of% @OMA.S_mo_75127.main) := by
  intro generates
  let P : Mat := !![2, 1; 5, 3]
  let Q : Mat := !![3, -5; -1, 2]
  have hP : IsUnit P.det := by norm_num [P, Matrix.det_fin_two]
  have hQ : IsUnit Q.det := by norm_num [Q, Matrix.det_fin_two]
  have hPQ : P * smithForm * Q = smithForm := by
    ext i j
    fin_cases i <;> fin_cases j <;>
      norm_num [P, Q, smithForm, Matrix.mul_apply, Fin.sum_univ_two]
  have hElem : elementary ⊆ invariant := by
    intro A hA
    simp only [elementary, Set.mem_insert_iff, Set.mem_singleton_iff] at hA
    rcases hA with rfl | rfl | rfl | rfl | rfl | rfl <;>
      change hasInvariant _ <;> unfold hasInvariant <;> decide
  have h : P ∈ invariant :=
    (Submonoid.closure_le.mpr hElem) (generates P Q hP hQ hPQ)
  change hasInvariant P at h
  exact (by unfold hasInvariant; decide : ¬ hasInvariant P) h
