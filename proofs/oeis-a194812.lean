import OMAStatements.S_oeis_a194812
import Mathlib

open Finset OMA.S_oeis_a194812

lemma part_count_step (n k : ℕ) (hk : 1 ≤ k) :
    F k (n+k) = F k n + Fintype.card (Nat.Partition n) := by
  classical
  have hz : (∑ q : {q : Nat.Partition (n+k) // k ∉ q.parts}, q.1.parts.count k) = 0 := by
    apply Finset.sum_eq_zero
    intro q hq
    exact Multiset.count_eq_zero_of_notMem q.property
  have hfilter : F k (n+k) = ∑ q : {q : Nat.Partition (n+k) // k ∈ q.parts}, q.1.parts.count k := by
    have h := Fintype.sum_subtype_add_sum_subtype (fun q : Nat.Partition (n+k) => k ∈ q.parts) (fun q => q.parts.count k)
    simpa [F, hz] using h.symm
  let e : Nat.Partition n ≃ {q : Nat.Partition (n+k) // k ∈ q.parts} := {
    toFun := fun p => ⟨⟨k ::ₘ p.parts, by
      intro j hj
      simp only [Multiset.mem_cons] at hj
      rcases hj with rfl | hj
      · omega
      · exact p.parts_pos hj, by simp [p.parts_sum, Nat.add_comm]⟩, by simp⟩
    invFun := fun p => ⟨p.1.parts.erase k, by
      intro j hj
      exact p.1.parts_pos (Multiset.erase_subset _ _ hj), by
      have h := congrArg Multiset.sum (Multiset.cons_erase p.property)
      simp only [Multiset.sum_cons, p.1.parts_sum] at h
      omega⟩
    left_inv := by intro p; apply Nat.Partition.ext; simp
    right_inv := by intro p; apply Subtype.ext; apply Nat.Partition.ext; exact Multiset.cons_erase p.property }
  rw [hfilter, ← e.sum_comp]
  simp [e, F, Finset.sum_add_distrib]

lemma telescoping (n k r : ℕ) :
    (∑ j ∈ Finset.Icc 1 r, T (n + j) k) = (F k (n+r) : ℤ) - F k n := by
  induction r with
  | zero => simp
  | succ r ih =>
    rw [Finset.sum_Icc_succ_top (by omega), ih]
    simp only [T]
    have he : n + (r + 1) - 1 = n + r := by omega
    rw [he]
    ring

theorem OMA.solution : type_of% @OMA.S_oeis_a194812.main := by
  intro n k hk
  rw [telescoping]
  have h := part_count_step n k hk
  omega