import OMAReductions.R_oeis_a373616_R1_H1_R1
import Mathlib

/-! Stewart-Sierpinski criterion: a positive integer is practical iff each divisor is at most one
more than the sum of the smaller divisors. -/

open Finset OMA.S_oeis_a373616

lemma OMA.subsetSum_of_gap (S : Finset ℕ)
    (hS : ∀ d ∈ S, d ≤ (∑ a ∈ S.filter (· < d), a) + 1) :
    ∀ m, m ≤ ∑ a ∈ S, a → ∃ t ⊆ S, ∑ d ∈ t, d = m := by
  induction S using Finset.induction_on_max with
  | empty =>
    intro m hm
    refine ⟨∅, subset_refl _, ?_⟩
    simp only [sum_empty] at hm ⊢
    omega
  | insert a s ha ih =>
    have has : a ∉ s := fun h => lt_irrefl a (ha a h)
    have hs : ∀ d ∈ s, d ≤ (∑ x ∈ s.filter (· < d), x) + 1 := by
      intro d hd
      have h1 := hS d (mem_insert_of_mem hd)
      have heq : (insert a s).filter (· < d) = s.filter (· < d) := by
        rw [filter_insert]
        have : ¬ a < d := not_lt.mpr (ha d hd).le
        simp [this]
      rwa [heq] at h1
    have hA : a ≤ (∑ x ∈ s, x) + 1 := by
      have h1 := hS a (mem_insert_self a s)
      have heq : (insert a s).filter (· < a) = s := by
        rw [filter_insert]
        simp only [lt_irrefl, if_false]
        exact filter_true_of_mem ha
      rwa [heq] at h1
    intro m hm
    rw [sum_insert has] at hm
    by_cases hms : m ≤ ∑ x ∈ s, x
    · obtain ⟨t, hts, htm⟩ := ih hs m hms
      exact ⟨t, hts.trans (subset_insert a s), htm⟩
    · obtain ⟨t, hts, htm⟩ := ih hs (m - a) (by omega)
      have hat : a ∉ t := fun h => has (hts h)
      refine ⟨insert a t, insert_subset_insert a hts, ?_⟩
      rw [sum_insert hat, htm]
      omega

theorem OMA.solution : OMA.R_oeis_a373616_R1_H1_R1.H1 := by
  intro p
  constructor
  · rintro ⟨hp, hm⟩
    refine ⟨hp, fun d hd => ?_⟩
    have hdpos : 0 < d := Nat.pos_of_mem_divisors hd
    have hdle : d ≤ p := Nat.divisor_le hd
    obtain ⟨s, hs, hsum⟩ := hm (d - 1) (by omega)
    have hsub : s ⊆ p.divisors.filter (· < d) := by
      intro x hx
      have hle : x ≤ ∑ b ∈ s, b := single_le_sum (fun b _ => Nat.zero_le b) hx
      rw [mem_filter]
      exact ⟨hs hx, by omega⟩
    have := sum_le_sum_of_subset (f := fun x : ℕ => x) hsub
    omega
  · rintro ⟨hp, hgap⟩
    refine ⟨hp, fun m hm => ?_⟩
    have hpmem : p ∈ p.divisors := Nat.mem_divisors_self p hp.ne'
    have hle : p ≤ ∑ a ∈ p.divisors, a := single_le_sum (fun b _ => Nat.zero_le b) hpmem
    exact OMA.subsetSum_of_gap p.divisors hgap m (by omega)
