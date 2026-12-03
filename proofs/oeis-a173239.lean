import OMAStatements.S_oeis_a173239
import Mathlib

lemma nat_eq_sum_boole (c M : ℕ) (hc : c ≤ M) :
    c = ∑ j ∈ Finset.range M, if j + 1 ≤ c then 1 else 0 := by
  induction M generalizing c with
  | zero =>
    have hc0 : c = 0 := by omega
    subst hc0; simp
  | succ M ih =>
    rw [Finset.sum_range_succ]
    by_cases h : c ≤ M
    · have hnot : ¬ (M + 1 ≤ c) := by omega
      rw [if_neg hnot, add_zero]
      exact ih c h
    · have heq : c = M + 1 := by omega
      subst heq
      rw [if_pos (le_refl _)]
      have hconst : (∑ j ∈ Finset.range M, if j + 1 ≤ M + 1 then 1 else 0) =
          ∑ _j ∈ Finset.range M, 1 := by
        refine Finset.sum_congr rfl (fun j hj => ?_)
        have hjlt := Finset.mem_range.mp hj
        rw [if_pos (by omega)]
      rw [hconst]
      simp

lemma multiset_replicate_le_iff (s : Multiset ℕ) (k m : ℕ) :
    Multiset.replicate m k ≤ s ↔ m ≤ s.count k := by
  rw [Multiset.le_iff_count]
  constructor
  · intro h
    have hk := h k
    simpa [Multiset.count_replicate_self] using hk
  · intro hm a
    by_cases hak : a = k
    · subst hak; simpa [Multiset.count_replicate_self] using hm
    · have hne : k ≠ a := Ne.symm hak
      simp [Multiset.count_replicate, hne]

lemma count_k_le_div_succ (k n : ℕ) (hk : 1 ≤ k) (π : Nat.Partition (n + k)) :
    π.parts.count k ≤ n / k + 1 := by
  have hle : Multiset.replicate (π.parts.count k) k ≤ π.parts :=
    (multiset_replicate_le_iff π.parts k (π.parts.count k)).mpr (le_refl _)
  have heq : (π.parts - Multiset.replicate (π.parts.count k) k) +
      Multiset.replicate (π.parts.count k) k = π.parts :=
    tsub_add_cancel_of_le hle
  have hsum := congr_arg Multiset.sum heq
  simp only [Multiset.sum_add, Multiset.sum_replicate, smul_eq_mul, π.parts_sum] at hsum
  have hmul_le : π.parts.count k * k ≤ n + k := by omega
  have hdiv : π.parts.count k ≤ (n + k) / k :=
    (Nat.le_div_iff_mul_le (by omega)).mpr hmul_le
  have hsplit : (n + k) / k = n / k + 1 := Nat.add_div_right n (by omega)
  omega

def shiftPartitionEquiv (k n j : ℕ) (hk : 1 ≤ k) (hj : j < n / k + 1) :
    Nat.Partition (n - k * j) ≃ { π : Nat.Partition (n + k) // j + 1 ≤ π.parts.count k } where
  toFun σ :=
    ⟨{ parts := σ.parts + Multiset.replicate (j + 1) k
       parts_pos := by
         intro x hx
         simp only [Multiset.mem_add, Multiset.mem_replicate] at hx
         rcases hx with hx | ⟨_, rfl⟩
         · exact σ.parts_pos hx
         · omega
       parts_sum := by
         have hjk : j * k ≤ n := (Nat.le_div_iff_mul_le (by omega)).mp (by omega)
         have hkj : k * j ≤ n := by rw [mul_comm]; exact hjk
         have hmul : (j + 1) * k = k * j + k := by ring
         simp only [Multiset.sum_add, Multiset.sum_replicate, smul_eq_mul, σ.parts_sum, hmul]
         omega },
     by simp [Multiset.count_add, Multiset.count_replicate_self]⟩
  invFun π :=
    have hrep : Multiset.replicate (j + 1) k ≤ π.1.parts :=
      (multiset_replicate_le_iff π.1.parts k (j + 1)).mpr π.2
    { parts := π.1.parts - Multiset.replicate (j + 1) k
      parts_pos := by
        intro x hx
        exact π.1.parts_pos (Multiset.subset_of_le (Multiset.sub_le_self _ _) hx)
      parts_sum := by
        have hjk : j * k ≤ n := (Nat.le_div_iff_mul_le (by omega)).mp (by omega)
        have hkj : k * j ≤ n := by rw [mul_comm]; exact hjk
        have hadd : (π.1.parts - Multiset.replicate (j + 1) k) + Multiset.replicate (j + 1) k = π.1.parts :=
          tsub_add_cancel_of_le hrep
        have hs := congr_arg Multiset.sum hadd
        have hmul : (j + 1) * k = k * j + k := by ring
        simp only [Multiset.sum_add, Multiset.sum_replicate, smul_eq_mul, π.1.parts_sum, hmul] at hs
        omega }
  left_inv σ := Nat.Partition.ext (add_tsub_cancel_right _ _)
  right_inv π :=
    Subtype.ext (Nat.Partition.ext (tsub_add_cancel_of_le
      ((multiset_replicate_le_iff π.1.parts k (j + 1)).mpr π.2)))

theorem OMA.solution : type_of% @OMA.S_oeis_a173239.main := by
  intro k n hk
  unfold OMA.S_oeis_a173239.rowSum OMA.S_oeis_a173239.T OMA.S_oeis_a173239.p OMA.S_oeis_a173239.numParts
  have h1 : (∑ π : Nat.Partition (n + k), π.parts.count k) =
      ∑ π : Nat.Partition (n + k), ∑ j ∈ Finset.range (n / k + 1), if j + 1 ≤ π.parts.count k then 1 else 0 := by
    refine Finset.sum_congr rfl (fun π _ => ?_)
    exact nat_eq_sum_boole (π.parts.count k) (n / k + 1) (count_k_le_div_succ k n hk π)
  rw [h1, Finset.sum_comm]
  refine Finset.sum_congr rfl (fun j hj => ?_)
  have hj_lt : j < n / k + 1 := Finset.mem_range.mp hj
  have hcard : (∑ π : Nat.Partition (n + k), if j + 1 ≤ π.parts.count k then 1 else 0) =
      Fintype.card { π : Nat.Partition (n + k) // j + 1 ≤ π.parts.count k } := by
    rw [Fintype.card_subtype]
    simp [Finset.sum_boole]
  rw [hcard]
  exact Fintype.card_congr (shiftPartitionEquiv k n j hk hj_lt)
