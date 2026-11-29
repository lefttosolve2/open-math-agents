import OMAStatements.S_oeis_a132415
import Mathlib

/-!
Proof of Kotesovec's observation on OEIS A132415: the sequence is the list of indices of
primes in A033461.

A set S of positive integers with sum of squares n corresponds to the partition of n whose
parts are the squares k^2 for k in S. Squaring is injective, so these parts are distinct, and
conversely a partition into distinct squares comes from the set of square roots of its parts.
Hence `ways n = A033461 n` for every n. Since `ways 0 = 1` is not prime, the two predicates
defining the sequences agree, and so do their enumerations.
-/

namespace OMA.A132415Proof

open OMA.S_oeis_a132415

/-- The partition of `n` with parts `k^2`, `k ∈ S`. -/
def toPart (n : ℕ) (S : Finset ℕ) (h0 : 0 ∉ S) (hs : ∑ k ∈ S, k ^ 2 = n) : Nat.Partition n where
  parts := S.val.map (· ^ 2)
  parts_pos := by
    intro i hi
    obtain ⟨k, hk, rfl⟩ := Multiset.mem_map.mp hi
    have : k ≠ 0 := fun h => h0 (h ▸ hk)
    positivity
  parts_sum := hs

theorem sq_inj : Function.Injective (fun k : ℕ => k ^ 2) :=
  Nat.pow_left_injective two_ne_zero

theorem ways_eq (n : ℕ) : ways n = A033461 n := by
  unfold ways A033461
  apply Finset.card_bij (fun S hS => toPart n S (Finset.mem_filter.mp hS).2.1
    (Finset.mem_filter.mp hS).2.2)
  · intro S hS
    simp only [Finset.mem_filter, Finset.mem_univ, true_and]
    refine ⟨?_, ?_⟩
    · exact Multiset.Nodup.map sq_inj S.nodup
    · intro i hi
      obtain ⟨k, _, rfl⟩ := Multiset.mem_map.mp hi
      exact ⟨k, sq k⟩
  · intro S hS T hT h
    have h' := congrArg Nat.Partition.parts h
    simp only [toPart] at h'
    exact Finset.val_injective (Multiset.map_injective sq_inj h')
  · intro p hp
    simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hp
    obtain ⟨hnd, hsq⟩ := hp
    have hroot : ∀ i ∈ p.parts, Nat.sqrt i ^ 2 = i := by
      intro i hi
      obtain ⟨r, rfl⟩ := hsq i hi
      rw [Nat.sqrt_eq, sq]
    have hnd' : (p.parts.map Nat.sqrt).Nodup := by
      apply Multiset.Nodup.map_on _ hnd
      intro x hx y hy hxy
      rw [← hroot x hx, ← hroot y hy, hxy]
    have hval : (p.parts.map Nat.sqrt).toFinset.val = p.parts.map Nat.sqrt := by
      rw [Multiset.toFinset_val, Multiset.dedup_eq_self.mpr hnd']
    have hmap : ((p.parts.map Nat.sqrt).toFinset.val).map (· ^ 2) = p.parts := by
      rw [hval, Multiset.map_map]
      conv_rhs => rw [← Multiset.map_id p.parts]
      apply Multiset.map_congr rfl
      intro i hi
      exact hroot i hi
    have hsum : ∑ k ∈ (p.parts.map Nat.sqrt).toFinset, k ^ 2 = n := by
      rw [Finset.sum_eq_multiset_sum, hmap, p.parts_sum]
    have h0 : 0 ∉ (p.parts.map Nat.sqrt).toFinset := by
      intro h
      rw [Multiset.mem_toFinset, Multiset.mem_map] at h
      obtain ⟨i, hi, hi0⟩ := h
      have := p.parts_pos hi
      rw [Nat.sqrt_eq_zero] at hi0
      omega
    refine ⟨(p.parts.map Nat.sqrt).toFinset, ?_, ?_⟩
    · simp only [Finset.mem_filter, Finset.mem_powerset]
      refine ⟨?_, h0, hsum⟩
      intro k hk
      rw [Multiset.mem_toFinset, Multiset.mem_map] at hk
      obtain ⟨i, hi, rfl⟩ := hk
      rw [Finset.mem_range, Nat.lt_succ_iff]
      apply Nat.sqrt_le_sqrt
      rw [← p.parts_sum]
      exact Multiset.le_sum_of_mem hi
    · apply Nat.Partition.ext
      exact hmap

theorem pred_eq : (fun n => 0 < n ∧ (ways n).Prime) = (fun n => (A033461 n).Prime) := by
  funext n
  rw [← ways_eq]
  apply propext
  constructor
  · exact fun h => h.2
  · intro h
    refine ⟨Nat.pos_of_ne_zero ?_, h⟩
    rintro rfl
    have : ways 0 = 1 := by decide +kernel
    rw [this] at h
    exact Nat.not_prime_one h

end OMA.A132415Proof

theorem OMA.solution : type_of% @OMA.S_oeis_a132415.main := by
  intro k _
  unfold OMA.S_oeis_a132415.a OMA.S_oeis_a132415.primeIndex
  rw [OMA.A132415Proof.pred_eq]
