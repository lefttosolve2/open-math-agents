import OMAStatements.S_oeis_a324249
import Mathlib
open OMA.S_oeis_a324249

private lemma many : (Set.ofPred qualifies).Infinite := by
  apply Set.infinite_of_forall_exists_gt
  intro a
  refine ⟨32*a+31, ?_, by omega⟩
  change qualifies _
  refine ⟨by omega, ⟨16*a+15, by omega⟩, ?_⟩
  intro i hi
  have h1 : step (32*a+31) = 48*a+47 := by unfold step; split <;> omega
  have h2 : step (48*a+47) = 72*a+71 := by unfold step; split <;> omega
  have h3 : step (72*a+71) = 108*a+107 := by unfold step; split <;> omega
  have h4 : step (108*a+107) = 162*a+161 := by unfold step; split <;> omega
  have h5 : step (162*a+161) = 243*a+242 := by unfold step; split <;> omega
  interval_cases i <;> simp only [Function.iterate_succ_apply', Function.iterate_zero_apply,h1,h2,h3,h4,h5] <;> omega

theorem OMA.solution : type_of% @OMA.S_oeis_a324249.main := by
  intro hc
  have specs (n : ℕ) (hn : 1 < n) : step^[dropTime n] n < n ∧ ∀ j < dropTime n, n ≤ step^[j] n := by
    obtain ⟨k,h⟩ := hc n (by omega)
    have ne : ({i : ℕ | step^[i] n < n} : Set ℕ).Nonempty := ⟨k, show step^[k] n < n from h ▸ hn⟩
    refine ⟨Nat.sInf_mem ne, ?_⟩
    intro j hj
    by_contra! hlt
    exact (not_lt_of_ge (Nat.sInf_le (s := {i : ℕ | step^[i] n < n}) hlt)) hj
  have eqv (n : ℕ) : qualifies n ↔ 1 < n ∧ Odd n ∧ 5 < dropTime n := by
    constructor
    · rintro ⟨h,o,hm⟩
      refine ⟨h,o,?_⟩
      by_contra! hh
      exact (not_lt_of_ge (hm _ hh)) (specs n h).1
    · rintro ⟨h,o,hh⟩
      exact ⟨h,o,fun i hi => (specs n h).2 i (by omega)⟩
  refine ⟨Nat.nth_strictMono many, ?_, ?_⟩
  · unfold starts
    rw [Nat.range_nth_of_infinite many]
    ext n
    exact eqv n
  · intro i
    obtain ⟨h,_,hh⟩ := (eqv _).mp (Nat.nth_mem_of_infinite many i)
    exact ⟨hh,specs _ h⟩
