import OMAStatements.S_mo_93081
import Mathlib.Order.OrderIsoNat
import Mathlib.Data.Nat.Nth
import Mathlib.Order.Interval.Set.Infinite
import Mathlib.Data.Set.Finite.Lattice

-- Problem: density for selective ultrafilters (MathOverflow 93081)
-- Upstream: statements/mo-93081.lean (declaration OMA.S_mo_93081.main)
-- An infinite fiber gives a constant set; otherwise enumerate A, take a monotone
-- subsequence of the values; a non-increasing one would put infinitely many points of A
-- into finitely many finite fibers.

namespace OMA.P93081

theorem key (f : ℕ → ℕ) (A : Set ℕ) (hA : A.Infinite) :
    ∃ B ⊆ A, B.Infinite ∧ ((∃ c, ∀ x ∈ B, f x = c) ∨ StrictMonoOn f B) := by
  by_cases hfib : ∃ v, (A ∩ f ⁻¹' {v}).Infinite
  · obtain ⟨v, hv⟩ := hfib
    exact ⟨A ∩ f ⁻¹' {v}, Set.inter_subset_left, hv, Or.inl ⟨v, fun x hx => hx.2⟩⟩
  push Not at hfib
  have hA' : (Set.ofPred (· ∈ A)).Infinite := hA
  set e := Nat.nth (· ∈ A) with he
  have emono : StrictMono e := Nat.nth_strictMono hA'
  have emem : ∀ n, e n ∈ A := fun n => Nat.nth_mem_of_infinite hA' n
  obtain ⟨g, hg | hg⟩ := exists_increasing_or_nonincreasing_subseq (· < ·) (fun n => f (e n))
  · refine ⟨Set.range (fun n => e (g n)), ?_, ?_, Or.inr ?_⟩
    · rintro _ ⟨n, rfl⟩; exact emem _
    · exact Set.infinite_range_of_injective (emono.injective.comp g.injective)
    · rintro _ ⟨m, rfl⟩ _ ⟨n, rfl⟩ hmn
      have : m < n := by
        by_contra h
        push Not at h
        exact absurd hmn (not_lt.2 (emono.monotone (g.monotone h)))
      exact hg m n this
  · exfalso
    set M := f (e (g 0))
    have hsub : Set.range (fun n => e (g n)) ⊆ ⋃ v ∈ Set.Iic M, A ∩ f ⁻¹' {v} := by
      rintro _ ⟨n, rfl⟩
      simp only [Set.mem_iUnion, Set.mem_Iic, Set.mem_inter_iff, Set.mem_preimage,
        Set.mem_singleton_iff]
      refine ⟨f (e (g n)), ?_, emem _, rfl⟩
      rcases Nat.eq_zero_or_pos n with h | h
      · rw [h]
      · exact not_lt.1 (hg 0 n h)
    have hfin : (⋃ v ∈ Set.Iic M, A ∩ f ⁻¹' {v}).Finite :=
      (Set.finite_Iic M).biUnion fun v _ => hfib v
    exact (Set.infinite_range_of_injective (emono.injective.comp g.injective)) (hfin.subset hsub)

end OMA.P93081

open OMA.P93081 in
theorem OMA.solution : type_of% @OMA.S_mo_93081.main := key
