import OMAStatements.S_mo_460211
import Mathlib

open OMA.S_mo_460211

theorem OMA.solution : type_of% @OMA.S_mo_460211.main := by
  intro red blue
  let σ : Equiv.Perm (Fin 10) := Tuple.sort (fun i : Fin 10 => OrderDual.toDual (red i))
  have hanti : ∀ a b : Fin 10, a ≤ b → red (σ b) ≤ red (σ a) := by
    intro a b hab
    exact Tuple.monotone_sort (fun i : Fin 10 => OrderDual.toDual (red i)) hab
  let r : Fin 10 → ℕ := fun i => red (σ i)
  let b : Fin 10 → ℕ := fun i => blue (σ i)
  have hr_sum : ∑ i : Fin 10, red i = ∑ i : Fin 10, r i :=
    (Equiv.sum_comp σ red).symm
  have hb_sum : ∑ i : Fin 10, blue i = ∑ i : Fin 10, b i :=
    (Equiv.sum_comp σ blue).symm
  have hr_all : ∑ i : Fin 10, r i =
      r 0 + r 1 + r 2 + r 3 + r 4 + r 5 + r 6 + r 7 + r 8 + r 9 := by
    simp [Fin.sum_univ_succ]
    ring
  have hb_all : ∑ i : Fin 10, b i =
      b 0 + b 1 + b 2 + b 3 + b 4 + b 5 + b 6 + b 7 + b 8 + b 9 := by
    simp [Fin.sum_univ_succ]
    ring
  have h01 : r 1 ≤ r 0 := hanti 0 1 (by decide)
  have h12 : r 2 ≤ r 1 := hanti 1 2 (by decide)
  have h23 : r 3 ≤ r 2 := hanti 2 3 (by decide)
  have h34 : r 4 ≤ r 3 := hanti 3 4 (by decide)
  have h45 : r 5 ≤ r 4 := hanti 4 5 (by decide)
  have h56 : r 6 ≤ r 5 := hanti 5 6 (by decide)
  have h67 : r 7 ≤ r 6 := hanti 6 7 (by decide)
  have h78 : r 8 ≤ r 7 := hanti 7 8 (by decide)
  have h89 : r 9 ≤ r 8 := hanti 8 9 (by decide)
  let T1 : Finset (Fin 10) := {0, 3, 6, 9}
  let T2 : Finset (Fin 10) := {0, 1, 4, 7}
  let T3 : Finset (Fin 10) := {0, 2, 5, 8}
  have hB : ∑ i : Fin 10, b i ≤ 3 * (b 0 + b 3 + b 6 + b 9) ∨
      ∑ i : Fin 10, b i ≤ 3 * (b 0 + b 1 + b 4 + b 7) ∨
      ∑ i : Fin 10, b i ≤ 3 * (b 0 + b 2 + b 5 + b 8) := by
    rw [hb_all]; omega
  rcases hB with hB1 | hB2 | hB3
  · refine ⟨T1.map σ.toEmbedding, by simp [T1], ?_, ?_⟩
    · rw [Finset.sum_map, hr_sum, hr_all]
      change _ ≤ 3 * ∑ x ∈ T1, r x
      simp only [T1, Finset.sum_insert, Finset.sum_singleton, Finset.mem_insert,
        Finset.mem_singleton, Fin.reduceEq, or_self, not_false_eq_true]
      omega
    · rw [Finset.sum_map, hb_sum]
      change _ ≤ 3 * ∑ x ∈ T1, b x
      simp only [T1, Finset.sum_insert, Finset.sum_singleton, Finset.mem_insert,
        Finset.mem_singleton, Fin.reduceEq, or_self, not_false_eq_true]
      omega
  · refine ⟨T2.map σ.toEmbedding, by simp [T2], ?_, ?_⟩
    · rw [Finset.sum_map, hr_sum, hr_all]
      change _ ≤ 3 * ∑ x ∈ T2, r x
      simp only [T2, Finset.sum_insert, Finset.sum_singleton, Finset.mem_insert,
        Finset.mem_singleton, Fin.reduceEq, or_self, not_false_eq_true]
      omega
    · rw [Finset.sum_map, hb_sum]
      change _ ≤ 3 * ∑ x ∈ T2, b x
      simp only [T2, Finset.sum_insert, Finset.sum_singleton, Finset.mem_insert,
        Finset.mem_singleton, Fin.reduceEq, or_self, not_false_eq_true]
      omega
  · refine ⟨T3.map σ.toEmbedding, by simp [T3], ?_, ?_⟩
    · rw [Finset.sum_map, hr_sum, hr_all]
      change _ ≤ 3 * ∑ x ∈ T3, r x
      simp only [T3, Finset.sum_insert, Finset.sum_singleton, Finset.mem_insert,
        Finset.mem_singleton, Fin.reduceEq, or_self, not_false_eq_true]
      omega
    · rw [Finset.sum_map, hb_sum]
      change _ ≤ 3 * ∑ x ∈ T3, b x
      simp only [T3, Finset.sum_insert, Finset.sum_singleton, Finset.mem_insert,
        Finset.mem_singleton, Fin.reduceEq, or_self, not_false_eq_true]
      omega
