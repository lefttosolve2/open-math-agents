import OMAStatements.S_oeis_a376466

/-!
# Disproof of OEIS A376466

We disprove the conjectured pair of supercongruences in `OMA.S_oeis_a376466.main`
by instantiating the second supercongruence at `p = 5`, `n = 2`, `r = 1`.
This yields `a 9 ≡ a 1 [ZMOD 125]`, which is false since `a 1 = 3` and
`a 9 = 18063466831218981`, so `a 9 - a 1 ≡ 103 ≢ 0 (mod 125)`.
-/

open OMA.S_oeis_a376466

namespace OeisA376466Disproof

private lemma a_one : a 1 = 3 := by
  simp only [a, T, Finset.sum_range_succ, Finset.sum_range_zero]
  decide

private lemma T_eight (k : ℕ) (hk : k ≤ 9) :
    T 8 k =
      match k with
      | 0 => 1
      | 1 => 73
      | 2 => 1405
      | 3 => 13237
      | 4 => 79459
      | 5 => 350683
      | 6 => 1240399
      | 7 => 3716695
      | 8 => 9793891
      | _ => 23301307 := by
  interval_cases k <;> simp only [T, Finset.sum_range_succ, Finset.sum_range_zero] <;> decide

private lemma a_nine : a 9 = 18063466831218981 := by
  simp only [a, Finset.sum_range_succ, Finset.sum_range_zero]
  simp only [show 9 - 1 = 8 from rfl]
  simp only [T_eight 0 (by omega), T_eight 1 (by omega), T_eight 2 (by omega),
    T_eight 3 (by omega), T_eight 4 (by omega), T_eight 5 (by omega),
    T_eight 6 (by omega), T_eight 7 (by omega), T_eight 8 (by omega),
    T_eight 9 (by omega)]
  decide

end OeisA376466Disproof

theorem OMA.disproof : ¬ (type_of% @OMA.S_oeis_a376466.main) := by
  intro h
  have h2 := h.2 5 (by decide) (by omega) 2 1 (by omega) (by omega)
  have hmod : a 9 ≡ a 1 [ZMOD 125] := by simpa using h2
  rw [OeisA376466Disproof.a_nine, OeisA376466Disproof.a_one] at hmod
  exact absurd hmod (by decide)
