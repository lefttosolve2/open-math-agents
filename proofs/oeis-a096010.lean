import OMAStatements.S_oeis_a096010
import Mathlib

namespace OMA.A096010

open OMA.S_oeis_a096010

theorem orbit_one : ∀ j : ℕ, (step 1 3)^[j] 1 = 1 ∨ (step 1 3)^[j] 1 = 4 ∨ (step 1 3)^[j] 1 = 2 := by
  intro j
  induction j with
  | zero => left; rfl
  | succ j ih =>
    rw [Function.iterate_succ_apply']
    rcases ih with h | h | h <;> rw [h] <;> simp [step]

end OMA.A096010

open OMA.S_oeis_a096010 OMA.A096010 in
theorem OMA.disproof : ¬ (type_of% @OMA.S_oeis_a096010.main) := by
  intro h
  have h0 : IsGreatest {s | newCycle (step 1 3) s} 3 := h 1 0 one_pos
  have h1 := h0.1
  obtain ⟨_, x, k, p, hp, hper, hk, hnot⟩ := h1
  have h7 : (step 1 3)^[7] 3 = 1 := by simp [step]
  have hx : x = (step 1 3)^[k + p * 7] 3 := by
    have hpp : Function.IsPeriodicPt (step 1 3) (p * 7) x :=
      (show Function.IsPeriodicPt (step 1 3) p x from hper).mul_const 7
    rw [Nat.add_comm, Function.iterate_add_apply, hk]
    exact hpp.eq.symm
  have hx1 : x = (step 1 3)^[k + p * 7 - 7] 1 := by
    have e : (step 1 3)^[k + p * 7] 3 = (step 1 3)^[k + p * 7 - 7] ((step 1 3)^[7] 3) := by
      rw [← Function.iterate_add_apply]
      congr 1
      omega
    rw [hx, e, h7]
  rcases orbit_one (k + p * 7 - 7) with e | e | e <;> rw [← hx1] at e
  · exact hnot 1 one_pos (by norm_num) 0 (by simp [e])
  · exact hnot 1 one_pos (by norm_num) 1 (by simp [e, step])
  · exact hnot 1 one_pos (by norm_num) 2 (by simp [e, step])
