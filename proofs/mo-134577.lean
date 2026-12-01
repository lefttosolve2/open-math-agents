import OMAStatements.S_mo_134577
import Mathlib

-- Problem: statistics on partitions equidistributed with the number of even parts (MathOverflow
-- 134577), cases n ≤ 8
-- Upstream: formal-conjectures statements/mo-134577.lean (declaration OMA.S_mo_134577.main)
-- For each n ≤ 8 the three statistics have the same multiset of values on the partitions of n
-- (a finite computation, checked by the kernel); the filtered counts are the multiplicities.

namespace OMA.P134577

open OMA.S_mo_134577

theorem card_eq {n : ℕ} (f : (Fin n → ℕ) → ℕ) (k : ℕ) :
    ((partitions n).filter fun a => f a = k).card =
      Multiset.count k ((partitions n).val.map f) := by
  rw [Multiset.count_map, Finset.card_def, Finset.filter_val]
  congr 1
  exact Multiset.filter_congr fun a _ => eq_comm

theorem key : ∀ n ≤ 8, (partitions n).val.map evenParts = (partitions n).val.map largestRepeated ∧
    (partitions n).val.map evenParts = (partitions n).val.map halfMult := by
  intro n hn
  interval_cases n <;> decide +kernel

end OMA.P134577

open OMA.P134577 OMA.S_mo_134577 in
theorem OMA.solution : type_of% @OMA.S_mo_134577.main := by
  intro n hn k
  obtain ⟨h1, h2⟩ := key n hn
  rw [card_eq, card_eq, card_eq, h1, ← h1, h2]
  exact ⟨rfl, rfl⟩
