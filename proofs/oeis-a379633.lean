import OMAStatements.S_oeis_a379633
import Mathlib

open OMA.S_oeis_a379633 Finset

private def valid (n j a : ℕ) : Prop :=
  1 ≤ j ∧ 1 ≤ a ∧ ∑ i ∈ range j, (a+i) = n

private def entries (n j : ℕ) : List ℕ :=
  (List.range (n+1)).filterMap (fun a =>
    if 1 ≤ j ∧ 1 ≤ a ∧ ∑ i ∈ range j, (a+i) = n then some (a+j-1) else none)

private theorem entry (n j e : ℕ) :
    e ∈ entries n j ↔ ∃ a ≤ n, valid n j a ∧ e = a+j-1 := by
  unfold entries
  rw [List.mem_filterMap]
  constructor
  · rintro ⟨a,ha,h⟩
    split at h
    · exact ⟨a, by simpa using ha, ‹valid n j a›, (Option.some.inj h).symm⟩
    · contradiction
  · rintro ⟨a,ha,hv,rfl⟩
    exact ⟨a, List.mem_range.mpr (by omega), if_pos hv⟩

private theorem reverse_sum (a j : ℕ) (_hj : 1 ≤ j) :
    (∑ i ∈ range j, (a+i)) = ∑ i ∈ range j, (a+j-1-i) := by
  rw [← sum_range_reflect (fun i => a+i) j]
  apply sum_congr rfl
  intro i hi
  have := mem_range.mp hi
  omega

private theorem ends (n j k a b : ℕ) (hj : j ≤ k)
    (ha : valid n j a) (hb : valid n k b) : b+k-1 ≤ a+j-1 := by
  by_contra! h
  have he : (∑ i ∈ range j, (a+j-1-i)) < ∑ i ∈ range j, (b+k-1-i) := by
    apply sum_lt_sum
    · intro i hi
      omega
    · exact ⟨0, mem_range.mpr (by have := ha.1; omega), by simpa using h⟩
  have hf : (∑ i ∈ range j, (b+k-1-i)) ≤ ∑ i ∈ range k, (b+k-1-i) :=
    sum_le_sum_of_subset (range_mono hj)
  have hA := (reverse_sum a j ha.1).symm.trans ha.2.2
  have hB := (reverse_sum b k hb.1).symm.trans hb.2.2
  omega

private theorem sorted (n : ℕ) : (row n).Pairwise (· ≥ ·) := by
  change ((List.range (n+1)).flatMap (entries n)).Pairwise (· ≥ ·)
  refine List.pairwise_flatMap.mpr ⟨?_, ?_⟩
  · intro j _
    apply List.pairwise_of_forall_mem_list
    intro e he f hf
    obtain ⟨a,_,ha,rfl⟩ := (entry n j e).mp he
    obtain ⟨b,_,hb,rfl⟩ := (entry n j f).mp hf
    exact ends n j j a b le_rfl ha hb
  · have hr := (List.pairwise_lt_range : (List.range (n+1)).Pairwise (· < ·))
    apply hr.imp
    intro j k hj e he f hf
    obtain ⟨a,_,ha,rfl⟩ := (entry n j e).mp he
    obtain ⟨b,_,hb,rfl⟩ := (entry n k f).mp hf
    exact ends n j k a b hj.le ha hb

private theorem tri (a j : ℕ) :
    (∑ i ∈ range j, (a+1+i)) = T (a+j) - T a := by
  have eq (x : ℕ) : T x = ∑ i ∈ range (x+1), i := by
    rw [sum_range_id, T]
    simp [Nat.mul_comm]
  rw [eq, eq, show a+j+1 = a+1+j by omega, sum_range_add, Nat.add_sub_cancel_left]

private theorem row_mem (n e : ℕ) (hn : 1 ≤ n) :
    e ∈ row n ↔ 1 ≤ e ∧ ∃ k, k ≤ e ∧ n = T e - T k := by
  change e ∈ (List.range (n+1)).flatMap (entries n) ↔ _
  rw [List.mem_flatMap]
  constructor
  · rintro ⟨j,_,he⟩
    obtain ⟨a,_,⟨hj,ha,hs⟩,rfl⟩ := (entry n j e).mp he
    refine ⟨by omega, a-1, by omega, ?_⟩
    have h := tri (a-1) j
    rwa [show a-1+1 = a by omega, show a-1+j = a+j-1 by omega, hs] at h
  · rintro ⟨he,k,hk,hs⟩
    by_cases h : k = e
    · subst k
      simp at hs
      omega
    · have hs' := tri k (e-k)
      rw [Nat.add_sub_of_le hk, ← hs] at hs'
      have bound : e ≤ n := by
        have ht := single_le_sum (f := fun i : ℕ => k+1+i)
          (fun i _ => Nat.zero_le _) (mem_range.mpr (show e-k-1 < e-k by omega))
        omega
      refine ⟨e-k, List.mem_range.mpr (by omega), (entry n _ _).mpr ?_⟩
      exact ⟨k+1, by omega, ⟨by omega, by omega, hs'⟩, by omega⟩

theorem OMA.solution : type_of% @OMA.S_oeis_a379633.main := by
  intro n hn
  have hmem : n ∈ row n := by
    apply (row_mem n n hn).mpr
    refine ⟨hn, n-1, by omega, ?_⟩
    have h := tri (n-1) 1
    simpa [show n-1+1 = n by omega] using h
  have hnemp : row n ≠ [] := by
    intro he
    simp [he] at hmem
  rw [List.getLast?_eq_some_getLast hnemp]
  congr 1
  unfold A212652
  symm
  let S : Set ℕ := {M | 1 ≤ M ∧ ∃ k, k ≤ M ∧ n = T M - T k}
  change sInf S = (row n).getLast hnemp
  have hm : (row n).getLast hnemp ∈ S :=
    (row_mem _ _ hn).mp (List.getLast_mem hnemp)
  refine le_antisymm (Nat.sInf_le hm) ?_
  have hb := Nat.sInf_mem ⟨_,hm⟩
  exact (sorted n).rel_getLast ((row_mem _ _ hn).mpr hb)
