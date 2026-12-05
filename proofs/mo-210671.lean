import OMAStatements.S_mo_210671

open MeasureTheory Set OMA.S_mo_210671

theorem OMA.solution : type_of% @OMA.S_mo_210671.main := by
  classical
  intro Ω _ μ _ G T hG hT hpos hTpos h x
  have haMeas (n : ℕ) : Measurable (arrival G n) := by
    unfold arrival
    exact Finset.measurable_sum _ (fun j _ => hG j)
  have hmono (ω : Ω) : Monotone (fun n => arrival G n ω) := by
    apply monotone_nat_of_le_succ
    intro n
    simp only [arrival, Finset.sum_range_succ]
    linarith [hpos n ω]
  let E (n : ℕ) : Set Ω := {ω | arrival G n ω ≤ T ω ∧
    T ω < arrival G (n + 1) ω ∧ arrival G (n + 1) ω ≤ x}
  have hMeas (n : ℕ) : MeasurableSet (E n) :=
    (measurableSet_le (haMeas n) hT).inter
      ((measurableSet_lt hT (haMeas (n + 1))).inter
        (measurableSet_le (haMeas (n + 1)) measurable_const))
  have hindex (n : ℕ) (ω : Ω) (hn : ω ∈ E n) : Nat.find (h ω) = n := by
    have hle := Nat.find_min' (h ω) hn.2.1
    apply le_antisymm hle
    by_contra! hlt
    have hbound := hmono ω (show Nat.find (h ω) + 1 ≤ n by omega)
    linarith [Nat.find_spec (h ω), hn.1]
  have hdisj : Pairwise (fun n m => Disjoint (E n) (E m)) := by
    intro n m hne
    apply disjoint_left.mpr
    intro ω hn hm
    exact hne ((hindex n ω hn).symm.trans (hindex m ω hm))
  have hset : {ω | retainedGap G T h ω ≤ x} = ⋃ n, E n := by
    ext ω
    rw [mem_iUnion]
    constructor
    · intro hx
      refine ⟨Nat.find (h ω), ?_, Nat.find_spec (h ω), hx⟩
      cases hn : Nat.find (h ω) with
      | zero => simpa [arrival] using hTpos ω
      | succ n =>
        exact le_of_not_gt (Nat.find_min (h ω) (by omega : n < Nat.find (h ω)))
    · rintro ⟨n, hn⟩
      rw [mem_setOf_eq, retainedGap, hindex n ω hn]
      exact hn.2.2
  rw [hset, measure_iUnion hdisj hMeas]
