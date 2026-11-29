import OMAStatements.S_oeis_a064466

open OMA.S_oeis_a064466 in
theorem OMA.solution : type_of% @OMA.S_oeis_a064466.main := by
  intro k hk
  let S : Set ℕ := {m : ℕ | a k < m ∧ ∃ p : ℕ, p.Prime ∧ (a k - p).Prime ∧ (m - p).Prime}
  have ha : a (k + 1) = sInf S := rfl
  have hne : S.Nonempty := by
    by_contra h
    rw [Set.not_nonempty_iff_eq_empty] at h
    rw [ha, h, Nat.sInf_empty] at hk
    omega
  have hmem : a (k + 1) ∈ S := by
    rw [ha]
    exact Nat.sInf_mem hne
  rcases hmem with ⟨_, p, hp, hq, hq2⟩
  have hpos : 0 < a k - p := hq.pos
  refine ⟨p, a k - p, hp, hq, ?_, ?_, ?_⟩
  · have heq : a (k + 1) - p = a k - p + 2 := by omega
    rw [← heq]
    exact hq2
  · omega
  · omega
