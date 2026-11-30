import OMAStatements.S_mo_250617

/-!
For each `k ≤ 5` the kernel computes how many permutations of `Fin k` have a given number of cycles
(the Stirling numbers of the first kind); the claim is then the polynomial identity
`∑ c(k, j) n ^ j = n (n + 1) ⋯ (n + k - 1) = k ! * choose (n + k - 1) k`.
-/

namespace MO250617

open OMA.S_mo_250617

theorem fiber (k B n : ℕ) (hB : ∀ π : Equiv.Perm (Fin k), cyc π ∈ Finset.range B) :
    ∑ π : Equiv.Perm (Fin k), n ^ cyc π
      = ∑ j ∈ Finset.range B,
          (Finset.univ.filter fun π : Equiv.Perm (Fin k) => cyc π = j).card * n ^ j := by
  rw [← Finset.sum_fiberwise_of_maps_to (g := fun π : Equiv.Perm (Fin k) => cyc π)
    (t := Finset.range B) (fun π _ => hB π)]
  refine Finset.sum_congr rfl fun j _ => ?_
  rw [Finset.card_eq_sum_ones, Finset.sum_mul]
  refine Finset.sum_congr rfl fun π hπ => ?_
  rw [(Finset.mem_filter.mp hπ).2, one_mul]

theorem case1 (n : ℕ) :
    ∑ π : Equiv.Perm (Fin 1), n ^ cyc π = Nat.factorial 1 * Nat.choose (n + 1 - 1) 1 := by
  have hB : ∀ π : Equiv.Perm (Fin 1), cyc π ∈ Finset.range 2 := by decide +kernel
  have c0 : (Finset.univ.filter fun π : Equiv.Perm (Fin 1) => cyc π = 0).card = 0 := by
    decide +kernel
  have c1 : (Finset.univ.filter fun π : Equiv.Perm (Fin 1) => cyc π = 1).card = 1 := by
    decide +kernel
  rw [fiber 1 2 n hB, ← Nat.ascFactorial_eq_factorial_mul_choose']
  simp only [Finset.sum_range_succ, Finset.sum_range_zero, c0, c1, Nat.ascFactorial]
  ring

theorem case2 (n : ℕ) :
    ∑ π : Equiv.Perm (Fin 2), n ^ cyc π = Nat.factorial 2 * Nat.choose (n + 2 - 1) 2 := by
  have hB : ∀ π : Equiv.Perm (Fin 2), cyc π ∈ Finset.range 3 := by decide +kernel
  have c0 : (Finset.univ.filter fun π : Equiv.Perm (Fin 2) => cyc π = 0).card = 0 := by
    decide +kernel
  have c1 : (Finset.univ.filter fun π : Equiv.Perm (Fin 2) => cyc π = 1).card = 1 := by
    decide +kernel
  have c2 : (Finset.univ.filter fun π : Equiv.Perm (Fin 2) => cyc π = 2).card = 1 := by
    decide +kernel
  rw [fiber 2 3 n hB, ← Nat.ascFactorial_eq_factorial_mul_choose']
  simp only [Finset.sum_range_succ, Finset.sum_range_zero, c0, c1, c2, Nat.ascFactorial]
  ring

theorem case3 (n : ℕ) :
    ∑ π : Equiv.Perm (Fin 3), n ^ cyc π = Nat.factorial 3 * Nat.choose (n + 3 - 1) 3 := by
  have hB : ∀ π : Equiv.Perm (Fin 3), cyc π ∈ Finset.range 4 := by decide +kernel
  have c0 : (Finset.univ.filter fun π : Equiv.Perm (Fin 3) => cyc π = 0).card = 0 := by
    decide +kernel
  have c1 : (Finset.univ.filter fun π : Equiv.Perm (Fin 3) => cyc π = 1).card = 2 := by
    decide +kernel
  have c2 : (Finset.univ.filter fun π : Equiv.Perm (Fin 3) => cyc π = 2).card = 3 := by
    decide +kernel
  have c3 : (Finset.univ.filter fun π : Equiv.Perm (Fin 3) => cyc π = 3).card = 1 := by
    decide +kernel
  rw [fiber 3 4 n hB, ← Nat.ascFactorial_eq_factorial_mul_choose']
  simp only [Finset.sum_range_succ, Finset.sum_range_zero, c0, c1, c2, c3, Nat.ascFactorial]
  ring

theorem case4 (n : ℕ) :
    ∑ π : Equiv.Perm (Fin 4), n ^ cyc π = Nat.factorial 4 * Nat.choose (n + 4 - 1) 4 := by
  have hB : ∀ π : Equiv.Perm (Fin 4), cyc π ∈ Finset.range 5 := by decide +kernel
  have c0 : (Finset.univ.filter fun π : Equiv.Perm (Fin 4) => cyc π = 0).card = 0 := by
    decide +kernel
  have c1 : (Finset.univ.filter fun π : Equiv.Perm (Fin 4) => cyc π = 1).card = 6 := by
    decide +kernel
  have c2 : (Finset.univ.filter fun π : Equiv.Perm (Fin 4) => cyc π = 2).card = 11 := by
    decide +kernel
  have c3 : (Finset.univ.filter fun π : Equiv.Perm (Fin 4) => cyc π = 3).card = 6 := by
    decide +kernel
  have c4 : (Finset.univ.filter fun π : Equiv.Perm (Fin 4) => cyc π = 4).card = 1 := by
    decide +kernel
  rw [fiber 4 5 n hB, ← Nat.ascFactorial_eq_factorial_mul_choose']
  simp only [Finset.sum_range_succ, Finset.sum_range_zero, c0, c1, c2, c3, c4, Nat.ascFactorial]
  ring

theorem case5 (n : ℕ) :
    ∑ π : Equiv.Perm (Fin 5), n ^ cyc π = Nat.factorial 5 * Nat.choose (n + 5 - 1) 5 := by
  have hB : ∀ π : Equiv.Perm (Fin 5), cyc π ∈ Finset.range 6 := by decide +kernel
  have c0 : (Finset.univ.filter fun π : Equiv.Perm (Fin 5) => cyc π = 0).card = 0 := by
    decide +kernel
  have c1 : (Finset.univ.filter fun π : Equiv.Perm (Fin 5) => cyc π = 1).card = 24 := by
    decide +kernel
  have c2 : (Finset.univ.filter fun π : Equiv.Perm (Fin 5) => cyc π = 2).card = 50 := by
    decide +kernel
  have c3 : (Finset.univ.filter fun π : Equiv.Perm (Fin 5) => cyc π = 3).card = 35 := by
    decide +kernel
  have c4 : (Finset.univ.filter fun π : Equiv.Perm (Fin 5) => cyc π = 4).card = 10 := by
    decide +kernel
  have c5 : (Finset.univ.filter fun π : Equiv.Perm (Fin 5) => cyc π = 5).card = 1 := by
    decide +kernel
  rw [fiber 5 6 n hB, ← Nat.ascFactorial_eq_factorial_mul_choose']
  simp only [Finset.sum_range_succ, Finset.sum_range_zero, c0, c1, c2, c3, c4, c5, Nat.ascFactorial]
  ring

end MO250617

theorem OMA.solution : type_of% @OMA.S_mo_250617.main := by
  intro k h1 h5 n
  interval_cases k
  · exact MO250617.case1 n
  · exact MO250617.case2 n
  · exact MO250617.case3 n
  · exact MO250617.case4 n
  · exact MO250617.case5 n
