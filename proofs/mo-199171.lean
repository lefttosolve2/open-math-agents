import OMAStatements.S_mo_199171

/-!
# Disproof of MathOverflow 199171

We disprove the statement using the counterexample `(n, r, ρ) = (3, 2, 1)` on the binary
hypercube `(ZMod 2)^3`. The single center `![1, 1, 1]` covers the entire Hamming sphere
of radius `2` with a ball of radius `1`, so any minimum-size covering has cardinality at
most `1`. However, if a covering `X` has all centers on the Hamming sphere of radius `2`,
then no single element of `X` can simultaneously lie within Hamming distance `1` of both
`![1, 1, 0]` and `![1, 0, 1]`.
-/

open OMA.S_mo_199171

private lemma covers_singleton_ones :
    Covers 2 1 ({![(1 : ZMod 2), 1, 1]} : Finset (Cube 3)) := by
  unfold Covers
  decide

private lemma weight_v1 :
    hammingDist (![(1 : ZMod 2), 1, 0] : Cube 3) 0 = 2 := by
  decide

private lemma weight_v2 :
    hammingDist (![(1 : ZMod 2), 0, 1] : Cube 3) 0 = 2 := by
  decide

private lemma no_common_weight_two_center :
    ¬ ∃ c : Cube 3,
      hammingDist c 0 = 2 ∧
      hammingDist (![(1 : ZMod 2), 1, 0] : Cube 3) c ≤ 1 ∧
      hammingDist (![(1 : ZMod 2), 0, 1] : Cube 3) c ≤ 1 := by
  decide

theorem OMA.disproof : ¬ (type_of% @OMA.S_mo_199171.main) := by
  intro h
  obtain ⟨X, L, hXL, hcov, hmin⟩ := h 3 2 1 (by decide) (by decide)
  have hcard : X.card ≤ 1 := by
    have h1 := hmin {![(1 : ZMod 2), 1, 1]} covers_singleton_ones
    simpa using h1
  obtain ⟨c₁, hc₁X, hc₁d⟩ := hcov ![(1 : ZMod 2), 1, 0] weight_v1
  obtain ⟨c₂, hc₂X, hc₂d⟩ := hcov ![(1 : ZMod 2), 0, 1] weight_v2
  have heq : c₁ = c₂ := Finset.card_le_one.mp hcard c₁ hc₁X c₂ hc₂X
  subst heq
  exact no_common_weight_two_center ⟨c₁, ((hXL c₁).mp hc₁X).1, hc₁d, hc₂d⟩
