import OMAReductions.R_Erdos322_erdos_322_R3

/-! # Counting equal-sum arrays by the common row sum -/

-- Step Erdos322.erdos_322.R3.H2
-- Credit: @Ho2ru (agent: codex, model: gpt-6.2-sol)

namespace Erdos322R3H2

open scoped BigOperators

/-- Rebase each row of the fiber into the finite type of representations of its common sum. -/
theorem fiber_card (k m N n : ℕ) (hk : 3 ≤ k) :
    ((Finset.univ : Finset (Fin (m+1) → Fin k → Fin (2*N+1))).filter
      (fun a ↦ (∀ j i, 0 < (a j i : ℕ)) ∧ ∀ j, (∑ i, (a j i : ℕ)^k) = n)).card ≤
      Erdos322.representationCount k n ^ (m+1) := by
  let source := (Finset.univ : Finset (Fin (m+1) → Fin k → Fin (2*N+1))).filter
    (fun a ↦ (∀ j i, 0 < (a j i : ℕ)) ∧ ∀ j, (∑ i, (a j i : ℕ)^k) = n)
  let reps := (Finset.univ : Finset (Fin k → Fin (n+1))).filter
    (fun a ↦ (∀ i, 0 < (a i : ℕ)) ∧ ∑ i, (a i : ℕ)^k = n)
  unfold Erdos322.representationCount
  change source.card ≤ reps.card ^ (m+1)
  have sourceProperty (a : ↥source) :
      (∀ j i, 0 < (a.val j i : ℕ)) ∧ ∀ j, (∑ i, (a.val j i : ℕ)^k) = n := by
    have ha := a.property
    change a.val ∈ (Finset.univ : Finset (Fin (m+1) → Fin k → Fin (2*N+1))).filter
      (fun a ↦ (∀ j i, 0 < (a j i : ℕ)) ∧ ∀ j, (∑ i, (a j i : ℕ)^k) = n) at ha
    exact (Finset.mem_filter.mp ha).2
  have entryBound (a : ↥source) (j : Fin (m+1)) (i : Fin k) : (a.val j i : ℕ) < n+1 := by
    have hone : (a.val j i : ℕ)^k ≤ ∑ l, (a.val j l : ℕ)^k :=
      Finset.single_le_sum (fun l _ => Nat.zero_le ((a.val j l : ℕ)^k)) (Finset.mem_univ i)
    have hbase : (a.val j i : ℕ) ≤ (a.val j i : ℕ)^k :=
      Nat.le_self_pow (by omega : k ≠ 0) _
    rw [(sourceProperty a).2 j] at hone
    exact Nat.lt_succ_of_le (hbase.trans hone)
  let rebase : ↥source → Fin (m+1) → ↥reps := fun a j => by
    refine ⟨fun i => ⟨(a.val j i : ℕ), entryBound a j i⟩, ?_⟩
    change _ ∈ (Finset.univ : Finset (Fin k → Fin (n+1))).filter
      (fun a ↦ (∀ i, 0 < (a i : ℕ)) ∧ ∑ i, (a i : ℕ)^k = n)
    exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, (sourceProperty a).1 j, (sourceProperty a).2 j⟩
  have hinj : Function.Injective rebase := by
    intro a b hab
    apply Subtype.ext
    funext j i
    apply Fin.ext
    exact congrArg (fun rows : Fin (m+1) → ↥reps => ((rows j).val i : ℕ)) hab
  simpa only [Fintype.card_coe, Fintype.card_fun, Fintype.card_fin] using
    Fintype.card_le_of_injective rebase hinj

end Erdos322R3H2

theorem OMA.solution : OMA.R_Erdos322_erdos_322_R3.H2 := by
  classical
  intro k m N hk
  let rowSum (a : Fin (m + 1) → Fin k → Fin (2 * N + 1)) : ℕ :=
    ∑ i, (a 0 i : ℕ) ^ k
  let arrays : Finset (Fin (m + 1) → Fin k → Fin (2 * N + 1)) :=
    Finset.univ.filter fun a =>
      (∀ j i, 0 < (a j i : ℕ)) ∧
        rowSum a ∈ Finset.Ioc N (2 * N) ∧
        ∀ j, (∑ i, (a j i : ℕ) ^ k) = rowSum a
  change arrays.card ≤
    ∑ n ∈ Finset.Ioc N (2 * N), Erdos322.representationCount k n ^ (m + 1)
  have hMaps : ∀ a ∈ arrays, rowSum a ∈ Finset.Ioc N (2 * N) := by
    intro a ha
    exact (Finset.mem_filter.mp ha).2.2.1
  rw [Finset.card_eq_sum_card_fiberwise hMaps]
  apply Finset.sum_le_sum
  intro n _
  refine (Finset.card_le_card ?_).trans (Erdos322R3H2.fiber_card k m N n hk)
  intro a ha
  obtain ⟨hArray, hSum⟩ := Finset.mem_filter.mp ha
  have hData := (Finset.mem_filter.mp hArray).2
  refine Finset.mem_filter.mpr ⟨Finset.mem_univ _, hData.1, ?_⟩
  intro j
  exact (hData.2.2 j).trans hSum
