import OMAStatements.S_mo_124337

/-!
# Proof for MathOverflow 124337

Over `ZMod 2 × ZMod 2` with `q(x, y) = x * y` and polar form `x₁ * y₂ + x₂ * y₁`, any subset
`S` of the null quadric `{u | u.1 * u.2 = 0}` whose distinct pairs have nonzero pairing has at most
`2` elements: if `(0, 0) ∈ S` then `S = {(0, 0)}` has size `1`, and otherwise
`S ⊆ {(1, 0), (0, 1)}`. Conversely, `{(1, 0), (0, 1)}` is a valid subset of size `2`.
-/

/-- Proof of `OMA.S_mo_124337.main`: the maximum size of a pairwise nonorthogonal subset of the
null quadric `x * y = 0` over `ZMod 2 × ZMod 2` is `2`. -/
theorem OMA.solution : type_of% @OMA.S_mo_124337.main := by
  constructor
  · intro S ⟨hq, hB⟩
    by_cases h0 : ((0 : ZMod 2), (0 : ZMod 2)) ∈ S
    · have hsub : S ⊆ {((0 : ZMod 2), (0 : ZMod 2))} := by
        intro v hv
        rw [Finset.mem_singleton]
        by_contra hne
        have hnz := hB ((0 : ZMod 2), (0 : ZMod 2)) h0 v hv (Ne.symm hne)
        simp at hnz
      exact le_trans (Finset.card_le_card hsub) (by simp)
    · have hsub : S ⊆ {((1 : ZMod 2), (0 : ZMod 2)), ((0 : ZMod 2), (1 : ZMod 2))} := by
        intro u hu
        have huq := hq u hu
        rcases u with ⟨a, b⟩
        fin_cases a <;> fin_cases b
        · exact absurd hu h0
        · decide
        · decide
        · revert huq; decide
      exact le_trans (Finset.card_le_card hsub) (Finset.card_le_two)
  · refine ⟨{((1 : ZMod 2), (0 : ZMod 2)), ((0 : ZMod 2), (1 : ZMod 2))}, ?_, ?_⟩
    · constructor
      · intro u hu
        simp only [Finset.mem_insert, Finset.mem_singleton] at hu
        rcases hu with rfl | rfl <;> simp
      · intro u hu v hv huv
        simp only [Finset.mem_insert, Finset.mem_singleton] at hu hv
        rcases hu with rfl | rfl <;> rcases hv with rfl | rfl <;> simp_all
    · decide
