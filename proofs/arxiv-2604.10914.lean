import OMAStatements.S_arxiv_2604_10914
import Mathlib

open scoped MatrixGroups
open ModularForm

namespace OMA.P_arxiv_2604_10914

/-- For a weight `k` divisible by 4, the level-one cusp forms of weight `k` have dimension
`k / 12` (from Mathlib's dimension formula via division by the discriminant). -/
theorem rank_cusp (k : ℕ) (hk : k % 4 = 0) :
    Module.rank ℂ (CuspForm 𝒮ℒ (k : ℤ)) = ((k / 12 : ℕ) : Cardinal) := by
  rcases lt_or_ge k 12 with hlt | hge
  · rw [CuspForm.rank_eq_zero_of_weight_lt_twelve (by omega)]
    have : k / 12 = 0 := by omega
    simp [this]
  · rw [CuspForm.discriminantEquiv.rank_eq, show ((k : ℤ) - 12) = ((k - 12 : ℕ) : ℤ) by omega,
      dimension_level_one (k - 12) ⟨(k - 12) / 2, by omega⟩]
    rw [if_neg (by unfold Nat.ModEq; omega)]
    congr 1
    omega

end OMA.P_arxiv_2604_10914

theorem OMA.solution : type_of% @OMA.S_arxiv_2604_10914.main := by
  intro d hd h8
  rw [OMA.P_arxiv_2604_10914.rank_cusp (d / 2) (by omega)]
  constructor
  · intro h
    have : d / 2 / 12 ≤ 1 := by exact_mod_cast h
    omega
  · intro h
    have : d / 2 / 12 ≤ 1 := by omega
    exact_mod_cast this
