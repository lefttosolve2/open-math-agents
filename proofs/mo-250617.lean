import OMAStatements.S_mo_250617
import Mathlib

open OMA.S_mo_250617 Finset

private def cycleCount (k : ℕ) (i : Fin (k + 1)) : ℕ :=
  ((univ : Finset (Equiv.Perm (Fin k))).filter fun π => cyc π = i.val).card

private def cycleTable : (k : ℕ) → Fin (k + 1) → ℕ
  | 1 => ![0, 1]
  | 2 => ![0, 1, 1]
  | 3 => ![0, 2, 3, 1]
  | 4 => ![0, 6, 11, 6, 1]
  | 5 => ![0, 24, 50, 35, 10, 1]
  | _ => fun _ => 0

private theorem sum_by_count (k n : ℕ) (hk : ∀ π : Equiv.Perm (Fin k), cyc π < k + 1) :
    ∑ π : Equiv.Perm (Fin k), n ^ cyc π =
      ∑ i : Fin (k + 1), cycleCount k i * n ^ i.val := by
  let a (π : Equiv.Perm (Fin k)) : Fin (k + 1) := ⟨cyc π, hk π⟩
  rw [← sum_fiberwise univ a (fun π => n ^ cyc π)]
  apply sum_congr rfl
  intro i _
  have hf : (univ.filter fun π => a π = i) =
      (univ.filter fun π => cyc π = i.val) := by
    ext π
    simp [a, Fin.ext_iff]
  rw [hf, cycleCount]
  calc
    _ = ∑ π ∈ (univ : Finset (Equiv.Perm (Fin k))).filter (fun π => cyc π = i.val),
        n ^ i.val := by
      apply sum_congr rfl
      intro π hπ
      rw [(mem_filter.mp hπ).2]
    _ = _ := by simp [sum_const]

set_option maxRecDepth 4096 in
set_option maxHeartbeats 4000000 in
theorem OMA.solution : type_of% @OMA.S_mo_250617.main := by
  intro k h₁ h₂ n
  have hbound : ∀ π : Equiv.Perm (Fin k), cyc π < k + 1 := by
    interval_cases k <;> decide
  have htable : ∀ i : Fin (k + 1), cycleCount k i = cycleTable k i := by
    interval_cases k <;> decide
  rw [sum_by_count k n hbound, ← Nat.ascFactorial_eq_factorial_mul_choose']
  simp_rw [htable]
  interval_cases k <;>
    norm_num [cycleTable, Fin.sum_univ_succ, Nat.ascFactorial_succ, Nat.ascFactorial_zero] <;> ring
