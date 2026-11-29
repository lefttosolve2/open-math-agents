import OMAStatements.S_arxiv_2611_07625
import Mathlib

open OMA.S_arxiv_2611_07625

private lemma grows (u v w : ℤ) (hw : 3 ≤ w) (huv : v ≤ u) (hvw : w ≤ v) :
    let (u',v',w') := block u v w
    u < w' ∧ w' < v' ∧ v' < u' := by
  let w' := u*v-w
  let v' := u*w'-v
  have hw1 : u < w' := by
    dsimp [w']
    nlinarith [mul_nonneg (show 0 ≤ u-3 by omega) (show 0 ≤ v-3 by omega)]
  have hv1 : w' < v' := by
    dsimp [v']
    nlinarith [mul_nonneg (show 0 ≤ u-3 by omega) (show 0 ≤ w'-3 by omega)]
  have hu1 : v' < v'*w'-u := by
    nlinarith [mul_nonneg (show 0 ≤ v'-3 by omega) (show 0 ≤ w'-3 by omega)]
  simpa [block, w', v'] using And.intro hw1 (And.intro hv1 hu1)

theorem OMA.solution : type_of% @OMA.S_arxiv_2611_07625.main := by
  refine ⟨by norm_num [block], ?_, ?_⟩
  · intro r hr
    exact grows r r r hr (le_refl _) (le_refl _)
  · intro u v w hw hwv hvu
    exact grows u v w hw (le_of_lt hvu) (le_of_lt hwv)