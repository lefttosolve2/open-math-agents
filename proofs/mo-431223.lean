import OMAStatements.S_mo_431223
import Mathlib

/-!
The observed part of `σ.partition` is `observed n M σ.cycleType` (`Equiv.Perm.parts_partition`,
`Equiv.Perm.sum_cycleType`), every cycle type lies in `shapes n`, and `classSize n s` is the number
of permutations of cycle type `s` (`Equiv.Perm.card_of_cycleType`). Counting permutations fiber by
fiber over their cycle type makes both numerators and both denominators equal.
-/

open OMA.S_mo_431223 Finset

namespace PF6_431223

theorem obs_eq (n M : ℕ) (σ : Equiv.Perm (Fin n)) :
    σ.partition.parts.filter (· ≤ M) = observed n M σ.cycleType := by
  rw [Equiv.Perm.parts_partition, observed, Equiv.Perm.sum_cycleType, Fintype.card_fin]

theorem mem_shapes (n : ℕ) (σ : Equiv.Perm (Fin n)) : σ.cycleType ∈ shapes n := by
  unfold shapes
  rw [Finset.mem_image]
  refine ⟨⟨σ.cycleType + Multiset.replicate (n - σ.cycleType.sum) 1, ?_, ?_⟩, mem_univ _, ?_⟩
  · intro i hi
    rcases Multiset.mem_add.1 hi with h | h
    · exact lt_of_lt_of_le (by norm_num) (Equiv.Perm.two_le_of_mem_cycleType h)
    · rw [Multiset.eq_of_mem_replicate h]; norm_num
  · have := Equiv.Perm.sum_cycleType_le σ
    rw [Fintype.card_fin] at this
    rw [Multiset.sum_add, Multiset.sum_replicate, smul_eq_mul, mul_one]
    omega
  · show (σ.cycleType + Multiset.replicate (n - σ.cycleType.sum) 1).filter (2 ≤ ·) = σ.cycleType
    rw [Multiset.filter_add, Multiset.filter_eq_self.2 fun _ h => Equiv.Perm.two_le_of_mem_cycleType h,
      Multiset.filter_eq_nil.2 fun a h => ?_, add_zero]
    rw [Multiset.eq_of_mem_replicate h]
    decide

theorem count (n : ℕ) (P : Multiset ℕ → Prop) [DecidablePred P] :
    #(univ.filter fun σ : Equiv.Perm (Fin n) => P σ.cycleType) =
      ∑ s ∈ (shapes n).filter P, classSize n s := by
  rw [card_eq_sum_card_fiberwise (f := fun σ : Equiv.Perm (Fin n) => σ.cycleType)
    (t := (shapes n).filter P)]
  · apply sum_congr rfl
    intro s hs
    have hP := (mem_filter.1 hs).2
    have e := Equiv.Perm.card_of_cycleType (α := Fin n) s
    rw [Fintype.card_fin] at e
    unfold classSize
    rw [← e]
    congr 1
    ext σ
    simp only [mem_filter, mem_univ, true_and]
    constructor
    · exact fun h => h.2
    · intro h; exact ⟨h ▸ hP, h⟩
  · intro σ hσ
    exact mem_filter.2 ⟨mem_shapes n σ, (mem_filter.1 hσ).2⟩

end PF6_431223

open PF6_431223 in
theorem OMA.solution : type_of% @OMA.S_mo_431223.main := by
  intro n M k a obs given types _
  have hobs : ∀ σ, obs σ = observed n M σ.cycleType := fun σ => obs_eq n M σ
  have h1 : given.card = ∑ s ∈ types, classSize n s := by
    have := count n (fun s => (observed n M s).card = k)
    rw [← this]
    congr 1
    ext σ
    simp only [given, mem_filter, mem_univ, true_and, hobs]
  have h2 : (given.filter fun σ => obs σ = a).card =
      ∑ s ∈ types.filter (fun s => observed n M s = a), classSize n s := by
    have := count n (fun s => (observed n M s).card = k ∧ observed n M s = a)
    simp only [types, filter_filter]
    rw [← this]
    congr 1
    ext σ
    simp only [given, mem_filter, mem_univ, true_and, hobs]
  rw [h1, h2]
