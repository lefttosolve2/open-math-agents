import OMAStatements.S_mo_315142
import Mathlib

/-!
# Proof for mo-315142: Action of Weyl group element on Weyl vector

We prove the inversion-sum identity in a `ℚ`-vector space `E` for finite permutations
`σ` of `I` and `τ` of `J`:
1. Rewriting `if p then -x else x` as `x - (2 : ℚ) • (if p then x else 0)` and summing
   over `I` (resp. `J`) via `Equiv.sum_comp` expresses `w (∑ i, even i)` (resp.
   `w (∑ j, odd j)`) in terms of the original sum minus twice the inverted-root sum.
2. Applying `ℚ`-linearity of `w` and dividing by `2` via `(1 / 2 : ℚ) • ((2 : ℚ) • v) = v`
   yields the target formula.
-/

theorem OMA.solution : type_of% @OMA.S_mo_315142.main := by
  intro E I J _ _ _ _ even odd w σ τ ne no _ _ heven hodd
  dsimp only
  have hsum_even :
      w (∑ i : I, even i) =
        (∑ i : I, even i) - (2 : ℚ) • (∑ i : I, if ne i then even (σ i) else 0) := by
    rw [map_sum]
    have hpt : ∀ i : I,
        w (even i) = even (σ i) - (2 : ℚ) • (if ne i then even (σ i) else 0) := by
      intro i
      rw [heven i]
      by_cases h : ne i
      · simp [h]
        module
      · simp [h]
    simp_rw [hpt, Finset.sum_sub_distrib, ← Finset.smul_sum, Equiv.sum_comp σ even]
  have hsum_odd :
      w (∑ j : J, odd j) =
        (∑ j : J, odd j) - (2 : ℚ) • (∑ j : J, if no j then odd (τ j) else 0) := by
    rw [map_sum]
    have hpt : ∀ j : J,
        w (odd j) = odd (τ j) - (2 : ℚ) • (if no j then odd (τ j) else 0) := by
      intro j
      rw [hodd j]
      by_cases h : no j
      · simp [h]
        module
      · simp [h]
    simp_rw [hpt, Finset.sum_sub_distrib, ← Finset.smul_sum, Equiv.sum_comp τ odd]
  rw [map_smul, map_sub, hsum_even, hsum_odd]
  have hid :
      ((∑ i : I, even i) - (2 : ℚ) • ∑ i : I, if ne i then even (σ i) else 0) -
          ((∑ j : J, odd j) - (2 : ℚ) • ∑ j : J, if no j then odd (τ j) else 0) =
        ((∑ i : I, even i) - ∑ j : J, odd j) +
          (2 : ℚ) • ((∑ j : J, if no j then odd (τ j) else 0) -
            (∑ i : I, if ne i then even (σ i) else 0)) := by
    module
  rw [hid, smul_add, smul_smul, show (1 / 2 : ℚ) * 2 = 1 by norm_num, one_smul]
  module
