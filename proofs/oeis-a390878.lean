import OMAStatements.S_oeis_a390878
import Mathlib

/-! Proof. Both sides are `∑_{k=1}^{n} p(n-k) · b(k)`: on the right, `b(k)` is the number of maximal
2-dense blocks of the sorted divisors of `k`, on the left the formula `a237271 k`.

* `List.splitBy R l` (for `l ≠ []`) has `1 + #{consecutive pairs (x, y) with ¬ R x y}` blocks
  (induction on the internal loop).
* For consecutive divisors `x < y` of `k`, `y > 2x` holds iff `y` is odd and `2x ≤ y`: if `y > 2x`
  and `y` were even then `y/2` would be a divisor strictly between `x` and `y`; conversely an odd `y`
  cannot equal `2x`. Hence the two counts of consecutive pairs agree. -/

namespace OMA.P390878

theorem loop_length {α : Type*} (R : α → α → Bool) : ∀ (l : List α) (b : α) (r : List α)
    (acc : List (List α)), (List.splitBy.loop R l b r acc).length =
      acc.length + 1 + ((b :: l).zip l).countP (fun p => !R p.1 p.2)
  | [], b, r, acc => by simp [List.splitBy.loop]
  | a :: as, b, r, acc => by
    cases h : R b a
    · simp only [List.splitBy.loop, h]
      rw [loop_length R as a [] _]
      simp [h]
      omega
    · simp only [List.splitBy.loop, h]
      rw [loop_length R as a (b :: r) acc]
      simp [h]

theorem length_splitBy {α : Type*} (R : α → α → Bool) (l : List α) (hl : l ≠ []) :
    (l.splitBy R).length = 1 + (l.zip l.tail).countP (fun p => !R p.1 p.2) := by
  obtain ⟨a, as, rfl⟩ := List.exists_cons_of_ne_nil hl
  simp only [List.splitBy, List.tail_cons]
  rw [loop_length]
  simp

theorem adjacent : ∀ (l : List ℕ), l.Pairwise (· < ·) → ∀ x y, (x, y) ∈ l.zip l.tail →
    x < y ∧ ∀ d ∈ l, ¬ (x < d ∧ d < y)
  | [], _, x, y, h => by simp at h
  | [a], _, x, y, h => by simp at h
  | a :: b :: t, hp, x, y, h => by
    rw [List.tail_cons, List.zip_cons_cons, List.mem_cons] at h
    have hp' := List.pairwise_cons.mp hp
    rcases h with h | h
    · simp only [Prod.mk.injEq] at h
      obtain ⟨rfl, rfl⟩ := h
      refine ⟨hp'.1 _ List.mem_cons_self, fun d hd => ?_⟩
      rcases List.mem_cons.mp hd with rfl | hd
      · omega
      rcases List.mem_cons.mp hd with rfl | hd
      · omega
      have := (List.pairwise_cons.mp hp'.2).1 d hd
      omega
    · have ih := adjacent (b :: t) hp'.2 x y h
      refine ⟨ih.1, fun d hd => ?_⟩
      rcases List.mem_cons.mp hd with rfl | hd
      · have hx : x ∈ b :: t := (List.of_mem_zip h).1
        have := hp'.1 x hx
        omega
      · exact ih.2 d hd

open OMA.S_oeis_a390878 in
theorem blocks_eq (k : ℕ) (hk : 1 ≤ k) : (denseBlocks k).length = a237271 k := by
  unfold denseBlocks a237271
  have hmem : ∀ d, d ∈ sortedDivisors k ↔ d ∣ k := by
    intro d
    simp [sortedDivisors]
    omega
  have hne : sortedDivisors k ≠ [] := by
    intro h
    have := (hmem 1).mpr (one_dvd k)
    rw [h] at this
    simp at this
  rw [length_splitBy _ _ hne]
  congr 1
  apply List.countP_congr
  rintro ⟨x, y⟩ hp
  have hsorted : (sortedDivisors k).Pairwise (· < ·) := by
    have h1 := Finset.pairwise_sort k.divisors (· ≤ ·)
    have h2 := Finset.sort_nodup k.divisors (· ≤ ·)
    exact (h1.and h2).imp (fun h => lt_of_le_of_ne h.1 h.2)
  obtain ⟨hlt, hadj⟩ := adjacent _ hsorted x y hp
  have hy : y ∣ k := (hmem y).mp (List.mem_of_mem_tail (List.of_mem_zip hp).2)
  simp only [Bool.not_eq_true', decide_eq_false_iff_not, decide_eq_true_eq, not_le]
  constructor
  · intro h
    refine ⟨?_, h.le⟩
    by_contra hodd
    rw [Nat.not_odd_iff_even] at hodd
    obtain ⟨m, hm⟩ := hodd
    have hmk : m ∣ k := Dvd.dvd.trans ⟨2, by omega⟩ hy
    exact hadj m ((hmem m).mpr hmk) ⟨by omega, by omega⟩
  · rintro ⟨hodd, hle⟩
    rcases hle.lt_or_eq with h | h
    · exact h
    · exfalso
      rw [← h] at hodd
      exact (Nat.not_odd_iff_even.mpr (even_two_mul _)) hodd

open OMA.S_oeis_a390878 in
theorem sum_aux (n : ℕ) : ∀ L : List ℕ,
    ((L.flatMap fun j => List.replicate (partitionCount (n - (j + 1))) (j + 1)).map
        fun k => (denseBlocks k).length).sum =
      (L.map fun j => partitionCount (n - (j + 1)) * (denseBlocks (j + 1)).length).sum
  | [] => by simp
  | j :: L => by
    simp only [List.flatMap_cons, List.map_append, List.sum_append, List.map_replicate,
      List.sum_replicate, smul_eq_mul, List.map_cons, List.sum_cons, sum_aux n L]

end OMA.P390878

open OMA.S_oeis_a390878 in
theorem OMA.solution : type_of% @OMA.S_oeis_a390878.main := by
  intro n hn
  unfold a totalDenseBlocks integerRow
  rw [OMA.P390878.sum_aux n]
  simp only [List.map_reverse, List.sum_reverse]
  congr 1
  apply List.map_congr_left
  intro j hj
  rw [OMA.P390878.blocks_eq (j + 1) (by omega)]
