import OMAStatements.S_oeis_a147301

/-!
Reflect each m to the nearer endpoint. The score stays the same, and the
reflected argument is at most m, so the same projection handles ties.
Based on the original proof at
https://github.com/lefttosolve2/open-math-agents/blob/7e2233e221f062002bbe4773af570aa12a401177/proofs/oeis-a147301.lean
-/

open OMA.S_oeis_a147301 Finset

theorem OMA.solution : type_of% @OMA.S_oeis_a147301.main := by
  intro n hn
  have hs : (candidates n).Nonempty :=
    ⟨1, mem_Icc.mpr ⟨le_rfl, by omega⟩⟩
  obtain ⟨i, hi, eq⟩ := exists_mem_eq_sup _ hs (score n)
  let t := (candidates n).filter fun m => score n m = (candidates n).sup (score n)
  have ht : t.Nonempty := ⟨i, mem_filter.mpr ⟨hi, eq.symm⟩⟩
  rw [show a n = t.min' ht from dif_pos ht]
  obtain ⟨hc, best⟩ := mem_filter.mp (min'_mem t ht)
  have bounds := mem_Icc.mp hc
  have project (m : ℕ) (l : 0 < m) (u : m < n) :
      ∃ j ∈ candidates n, j ≤ m ∧ score n j = score n m := by
    by_cases h : m ≤ n / 2
    · exact ⟨m, mem_Icc.mpr ⟨l,h⟩, le_rfl, rfl⟩
    refine ⟨n-m, mem_Icc.mpr (by omega), by omega, ?_⟩
    unfold score
    rw [Nat.sub_sub_self u.le]
    congr 1
    ring
  refine ⟨by omega, by omega, ?_, ?_⟩
  · intro m l u
    obtain ⟨j,hj,_,e⟩ := project m l u
    rw [← e, best]
    exact le_sup hj
  · intro m l u tie
    obtain ⟨j,hj,le,e⟩ := project m l u
    exact (min'_le t j (mem_filter.mpr ⟨hj, e.trans (tie.trans best)⟩)).trans le
