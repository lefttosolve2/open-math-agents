import OMAStatements.S_mo_63306
import Mathlib

/-!
Let `q w = ∑ y, p w y` be the marginal of `p` on `W`. It is nonnegative, sums to `1` and is
bounded by `2 ^ (-k)`, so the strong extractor hypothesis applies to `q`. Exchanging the sums
over `y` and `w` shows that the quantity in the conclusion is the one for `q`.
-/

theorem OMA.solution : type_of% @OMA.S_mo_63306.main := by
  intro W Y S R _ _ _ _ _ _ p hp hn k ε y₀ hm hy hc ext strong t
  have key := strong (fun w => ∑ y, p w y) (fun w => Finset.sum_nonneg fun y _ => hp w y) hn
    hm.1 t
  have e : ∀ s : S, (∑ y, ∑ w, if t s (ext w s) then p w y else 0) =
      ∑ w, if t s (ext w s) then ∑ y, p w y else 0 := by
    intro s
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun w _ => ?_
    split_ifs
    · rfl
    · exact Finset.sum_const_zero
  simp only [e]
  exact key
