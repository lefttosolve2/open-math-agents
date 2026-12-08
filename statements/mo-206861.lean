import Mathlib

/-!
# independent symmetric 3-valued random variables in Lp

Source: https://mathoverflow.net/questions/206861
Credit: @SirMacke

Question 1 of the source (the only precise mathematical question there): given `1 < p < 2`,
`0 < w ≤ 1` and `n ∈ ℕ`, do there exist independent, symmetric, 3-valued random variables
`f_1, …, f_n` with `‖f_j‖_{L_p} = 1` and `‖f_j‖_{L_2} = 1 / w` for every `j`?

Conventions (following the source, which works in `L_p[0,1]` and partitions `[0,1]`):
* the random variables live on `[0,1]` (`unitInterval`) with Lebesgue measure;
* "3-valued" means every `f_j` takes its values in a fixed set of three reals;
* "symmetric" means `f_j` and `-f_j` have the same distribution;
* the indices `1 ≤ j ≤ n` are `Fin n`.
Questions 2 and 3 of the source (how to view the span as a subspace of `ℓ_p^{3^n}`, and whether
4-valued variables were studied) are requests for explanation/literature and are not stated.
-/

namespace OMA.S_mo_206861

open MeasureTheory ProbabilityTheory

theorem main :
    ∀ (p w : ℝ), 1 < p → p < 2 → 0 < w → w ≤ 1 → ∀ n : ℕ,
      ∃ f : Fin n → unitInterval → ℝ,
        (∀ j, Measurable (f j)) ∧
        iIndepFun f volume ∧
        (∀ j, IdentDistrib (f j) (fun t => -f j t) volume volume) ∧
        (∀ j, ∃ S : Finset ℝ, S.card = 3 ∧ ∀ t, f j t ∈ S) ∧
        (∀ j, eLpNorm (f j) (ENNReal.ofReal p) volume = 1) ∧
        (∀ j, eLpNorm (f j) 2 volume = ENNReal.ofReal (1 / w)) := by
  sorry

end OMA.S_mo_206861
