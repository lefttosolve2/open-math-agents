import OMAStatements.S_mo_250617
import Mathlib

namespace OMA250617

open OMA.S_mo_250617 Multiset

theorem m1 : (Finset.univ : Finset (Equiv.Perm (Fin 1))).val.map cyc = replicate 1 1 := by
  decide +kernel

theorem m2 : (Finset.univ : Finset (Equiv.Perm (Fin 2))).val.map cyc =
    replicate 1 1 + replicate 1 2 := by
  decide +kernel

theorem m3 : (Finset.univ : Finset (Equiv.Perm (Fin 3))).val.map cyc =
    replicate 2 1 + replicate 3 2 + replicate 1 3 := by
  decide +kernel

theorem m4 : (Finset.univ : Finset (Equiv.Perm (Fin 4))).val.map cyc =
    replicate 6 1 + replicate 11 2 + replicate 6 3 + replicate 1 4 := by
  decide +kernel

theorem m5 : (Finset.univ : Finset (Equiv.Perm (Fin 5))).val.map cyc =
    replicate 24 1 + replicate 50 2 + replicate 35 3 + replicate 10 4 + replicate 1 5 := by
  decide +kernel

theorem sum_eq {k : ℕ} (n : ℕ) : ∑ π : Equiv.Perm (Fin k), n ^ cyc π =
    (((Finset.univ : Finset (Equiv.Perm (Fin k))).val.map cyc).map (fun c => n ^ c)).sum := by
  rw [Finset.sum_eq_multiset_sum, Multiset.map_map]
  rfl

theorem c1 (n : ℕ) : ((((Finset.univ : Finset (Equiv.Perm (Fin 1))).val.map cyc).map
    (fun c => n ^ c)).sum) = n.ascFactorial 1 := by
  rw [m1]
  simp only [Multiset.map_add, Multiset.map_replicate, Multiset.sum_add, Multiset.sum_replicate, smul_eq_mul, Nat.ascFactorial_succ, Nat.ascFactorial_zero]
  ring

theorem c2 (n : ℕ) : ((((Finset.univ : Finset (Equiv.Perm (Fin 2))).val.map cyc).map
    (fun c => n ^ c)).sum) = n.ascFactorial 2 := by
  rw [m2]
  simp only [Multiset.map_add, Multiset.map_replicate, Multiset.sum_add, Multiset.sum_replicate, smul_eq_mul, Nat.ascFactorial_succ, Nat.ascFactorial_zero]
  ring

theorem c3 (n : ℕ) : ((((Finset.univ : Finset (Equiv.Perm (Fin 3))).val.map cyc).map
    (fun c => n ^ c)).sum) = n.ascFactorial 3 := by
  rw [m3]
  simp only [Multiset.map_add, Multiset.map_replicate, Multiset.sum_add, Multiset.sum_replicate, smul_eq_mul, Nat.ascFactorial_succ, Nat.ascFactorial_zero]
  ring

theorem c4 (n : ℕ) : ((((Finset.univ : Finset (Equiv.Perm (Fin 4))).val.map cyc).map
    (fun c => n ^ c)).sum) = n.ascFactorial 4 := by
  rw [m4]
  simp only [Multiset.map_add, Multiset.map_replicate, Multiset.sum_add, Multiset.sum_replicate, smul_eq_mul, Nat.ascFactorial_succ, Nat.ascFactorial_zero]
  ring

theorem c5 (n : ℕ) : ((((Finset.univ : Finset (Equiv.Perm (Fin 5))).val.map cyc).map
    (fun c => n ^ c)).sum) = n.ascFactorial 5 := by
  rw [m5]
  simp only [Multiset.map_add, Multiset.map_replicate, Multiset.sum_add, Multiset.sum_replicate, smul_eq_mul, Nat.ascFactorial_succ, Nat.ascFactorial_zero]
  ring

end OMA250617

open OMA250617 in
theorem OMA.solution : type_of% @OMA.S_mo_250617.main := by
  intro k hk1 hk5 n
  rw [sum_eq, ← Nat.ascFactorial_eq_factorial_mul_choose']
  interval_cases k
  · exact c1 n
  · exact c2 n
  · exact c3 n
  · exact c4 n
  · exact c5 n
