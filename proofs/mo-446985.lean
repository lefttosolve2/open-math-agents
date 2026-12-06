import OMAStatements.S_mo_446985
import Mathlib

/-!
# Proof for MO 446985: Candy-sharing cats perpetual motion machines of sizes 2, 4, 6, 8

We exhibit explicit periodic configurations `(ord, c)` of periods `2, 6, 8, 12` for
`M = 2, 4, 6, 8` respectively, and prove perpetuity from periodicity of `run`.
-/

namespace OMA.S_mo_446985

private lemma run_add_period (ord c : List ℕ) (p : ℕ) (hp : run ord c p = some c) :
    ∀ q : ℕ, run ord c (q + p) = run ord c q
  | 0 => by simpa [run] using hp
  | q + 1 => by
    have ih := run_add_period ord c p hp q
    rw [Nat.add_right_comm]
    change (run ord c (q + p)).bind (next ord) = (run ord c q).bind (next ord)
    rw [ih]

private lemma isPMM_of_period (ord c : List ℕ) (p : ℕ) (hp0 : 0 < p) (hp : run ord c p = some c)
    (hinit : ∀ i ∈ List.range p, (run ord c i).isSome = true) : IsPMM ord c := by
  intro t
  induction t using Nat.strong_induction_on with
  | h t ih =>
    by_cases ht : t < p
    · exact hinit t (List.mem_range.mpr ht)
    · have hle : p ≤ t := Nat.le_of_not_lt ht
      have hlt : t - p < t := Nat.sub_lt (lt_of_lt_of_le hp0 hle) hp0
      have heq : run ord c t = run ord c (t - p) := by
        have := run_add_period ord c p hp (t - p)
        rwa [Nat.sub_add_cancel hle] at this
      rw [heq]
      exact ih (t - p) hlt

end OMA.S_mo_446985

/-- Explicit periodic witnesses for `M ∈ {2, 4, 6, 8}` candy-sharing cat machines. -/
theorem OMA.solution : type_of% @OMA.S_mo_446985.main := by
  intro M hM
  fin_cases hM
  · refine ⟨[1, 2], [1, 1], by decide, rfl, ?_⟩
    exact OMA.S_mo_446985.isPMM_of_period [1, 2] [1, 1] 2 (by decide) (by decide) (by decide)
  · refine ⟨[3, 1, 2, 4], [1, 0, 0, 4], by decide, rfl, ?_⟩
    exact OMA.S_mo_446985.isPMM_of_period [3, 1, 2, 4] [1, 0, 0, 4] 6
      (by decide) (by decide) (by decide)
  · refine ⟨[6, 1, 4, 3, 2, 5], [6, 0, 2, 1, 1, 0], by decide, rfl, ?_⟩
    exact OMA.S_mo_446985.isPMM_of_period [6, 1, 4, 3, 2, 5] [6, 0, 2, 1, 1, 0] 8
      (by decide) (by decide) (by decide)
  · refine ⟨[4, 5, 2, 7, 8, 1, 6, 3], [0, 0, 2, 6, 4, 0, 4, 2], by decide, rfl, ?_⟩
    exact OMA.S_mo_446985.isPMM_of_period [4, 5, 2, 7, 8, 1, 6, 3] [0, 0, 2, 6, 4, 0, 4, 2] 12
      (by decide) (by decide) (by decide)
