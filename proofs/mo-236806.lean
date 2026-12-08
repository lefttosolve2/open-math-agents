import OMAStatements.S_mo_236806

/-!
`2 ^ (1 + N) * ∏_{j ≤ N} (1 - z ^ j / 2) = ∏_{1 ≤ t ≤ N} (2 - z ^ t)` (the factor `j = 0` is `1/2`),
so the two functions coincide, and so do all their iterated derivatives.
-/

namespace MO236806

theorem aux {K : Type*} [Field K] (h2 : (2 : K) ≠ 0) (z : K) (N : ℕ) :
    (2 : K) ^ (1 + N) * ∏ j ∈ Finset.range (1 + N), (1 - (1 / 2 : K) * z ^ j)
      = ∏ t ∈ Finset.Icc 1 N, (2 - z ^ t) := by
  induction N with
  | zero =>
    simp
    field_simp
    norm_num
  | succ N ih =>
    rw [Finset.prod_Icc_succ_top (by omega), ← ih, show 1 + (N + 1) = (1 + N) + 1 by ring,
      Finset.prod_range_succ, pow_succ]
    field_simp
    ring

theorem key {K : Type*} [Field K] (h2 : (2 : K) ≠ 0) (z : K) (N : ℕ) :
    ∏ t ∈ Finset.Icc 1 N, (1 / (2 - z ^ t))
      = 1 / (2 ^ (1 + N) * ∏ j ∈ Finset.range (1 + N), (1 - (1 / 2 : K) * z ^ j)) := by
  rw [aux h2 z N]
  simp only [one_div, Finset.prod_inv_distrib]

end MO236806

theorem OMA.solution : type_of% @OMA.S_mo_236806.main := by
  intro N
  refine ⟨fun z => MO236806.key two_ne_zero z N, fun k => ?_⟩
  have e : (fun z : ℝ => ∏ t ∈ Finset.Icc 1 N, (1 / (2 - z ^ t)))
      = fun z : ℝ => 1 / (2 ^ (1 + N) * ∏ j ∈ Finset.range (1 + N), (1 - (1 / 2 : ℝ) * z ^ j)) :=
    funext fun z => MO236806.key two_ne_zero z N
  rw [e]
