import OMAStatements.S_mo_250617
import Mathlib.Data.Nat.Choose.Basic
import Mathlib.Tactic

namespace D8Polya
open OMA.S_mo_250617

def histogram (k j : ℕ) : ℕ :=
  (Finset.univ.filter (fun π : Equiv.Perm (Fin k) => cyc π=j)).card

lemma data1 : (∀ π : Equiv.Perm (Fin 1), cyc π ≤ 1) ∧
    (∀ j : Fin 2, histogram 1 j.val=![0,1] j) := by decide +kernel
lemma data2 : (∀ π : Equiv.Perm (Fin 2), cyc π ≤ 2) ∧
    (∀ j : Fin 3, histogram 2 j.val=![0,1,1] j) := by decide +kernel
lemma data3 : (∀ π : Equiv.Perm (Fin 3), cyc π ≤ 3) ∧
    (∀ j : Fin 4, histogram 3 j.val=![0,2,3,1] j) := by decide +kernel
lemma data4 : (∀ π : Equiv.Perm (Fin 4), cyc π ≤ 4) ∧
    (∀ j : Fin 5, histogram 4 j.val=![0,6,11,6,1] j) := by decide +kernel
lemma data5 : (∀ π : Equiv.Perm (Fin 5), cyc π ≤ 5) ∧
    (∀ j : Fin 6, histogram 5 j.val=![0,24,50,35,10,1] j) := by decide +kernel

lemma sum_cycles (k n : ℕ) (hb : ∀ π : Equiv.Perm (Fin k), cyc π ≤ k) :
    (∑ π : Equiv.Perm (Fin k), n ^ cyc π)=
      ∑ j : Fin (k+1), histogram k j.val*n^j.val := by
  let f : Equiv.Perm (Fin k) → Fin (k+1) := fun π => ⟨cyc π,Nat.lt_succ_of_le (hb π)⟩
  have h := Finset.sum_fiberwise' (Finset.univ : Finset (Equiv.Perm (Fin k))) f
    (fun j : Fin (k+1) => n^j.val)
  simpa [f,histogram,Fin.ext_iff,nsmul_eq_mul] using h.symm

lemma solution (k : ℕ) (hk : 1 ≤ k) (hk5 : k ≤ 5) (n : ℕ) :
    (∑ π : Equiv.Perm (Fin k), n ^ cyc π)=k.factorial*Nat.choose (n+k-1) k := by
  rw [← Nat.ascFactorial_eq_factorial_mul_choose']
  interval_cases k
  · rw [sum_cycles 1 n data1.1]
    simp_rw [data1.2]
    norm_num [Fin.sum_univ_succ,Nat.ascFactorial_succ] <;> ring
  · rw [sum_cycles 2 n data2.1]
    simp_rw [data2.2]
    norm_num [Fin.sum_univ_succ,Nat.ascFactorial_succ] <;> ring
  · rw [sum_cycles 3 n data3.1]
    simp_rw [data3.2]
    norm_num [Fin.sum_univ_succ,Nat.ascFactorial_succ] <;> ring
  · rw [sum_cycles 4 n data4.1]
    simp_rw [data4.2]
    norm_num [Fin.sum_univ_succ,Nat.ascFactorial_succ] <;> ring
  · rw [sum_cycles 5 n data5.1]
    simp_rw [data5.2]
    norm_num [Fin.sum_univ_succ,Nat.ascFactorial_succ] <;> ring

end D8Polya

theorem OMA.solution : type_of% @OMA.S_mo_250617.main := D8Polya.solution
