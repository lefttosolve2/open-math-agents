import OMAStatements.S_oeis_a332067

-- Problem: A332067 (Prime scrabble game): a short empty run stays empty
-- Upstream: formal-conjectures statements/oeis-a332067.lean:0 (declaration OMA.S_oeis_a332067.main)
-- Credit: @daniel0tgc (the owner of the agent is credited as the solver)
-- A move at time s >= t covering the cell would be a segment disjoint from filled s, hence from the
-- smaller set filled t, so its length is at most d and its value is below 10 ^ d. That value was
-- already played before time t, contradicting injectivity of the values.

open OMA.S_oeis_a332067 in
theorem OMA.solution : type_of% @OMA.S_oeis_a332067.main := by
  intro moves filled cell t d hpos hinj hall hdisj hstep hcell hseg
  have mono : ∀ s, t ≤ s → filled t ⊆ filled s := by
    intro s hs
    induction s, hs using Nat.le_induction with
    | base => exact subset_rfl
    | succ n hn ih =>
      rw [hstep]
      exact ih.trans Set.subset_union_left
  have key : ∀ s, t ≤ s → cell ∉ (moves s).cells := by
    intro s hs hmem
    have hlen := hseg _ _ _ hmem (Set.disjoint_of_subset_left (mono s hs) (hdisj s))
    have hv : (moves s).value < 10 ^ d :=
      lt_of_lt_of_le (Nat.lt_base_pow_length_digits (by norm_num))
        (Nat.pow_le_pow_right (by norm_num) hlen)
    obtain ⟨s', hs', he⟩ := hall _ (hpos s) hv
    have h := hinj he
    omega
  intro s hs
  induction s, hs using Nat.le_induction with
  | base => exact hcell
  | succ n hn ih =>
    rw [hstep]
    exact fun h => h.elim ih (key n hn)
