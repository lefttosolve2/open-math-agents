import OMAStatements.S_arxiv_2605_05557
import Mathlib

open scoped ENNReal

theorem OMA.solution : type_of% @OMA.S_arxiv_2605_05557.main := by
  intro X Y S T F forward ε η scale scale_pos scale_finite forwardBudget forwardArea a x y
  constructor
  · unfold OMA.S_arxiv_2605_05557.sweptDistance
    rw [ENNReal.mul_iInf_of_ne scale_pos scale_finite, ENNReal.iInf_add]
    refine le_iInf (fun p => ?_)
    have hb : T.budget (forward p.1) ≤ a + ε := (forwardBudget _).trans (add_le_add p.2 le_rfl)
    exact (iInf_le (fun q : {q : T.Path (F x) (F y) // T.budget q ≤ a + ε} => T.area q.1)
      ⟨forward p.1, hb⟩).trans (forwardArea _)
  · intro G backward η' scale' scale'_pos scale'_finite backwardBudget backwardArea resource ax ay
      κx κy px py bx hby cx cy
    unfold OMA.S_arxiv_2605_05557.sweptDistance
    rw [ENNReal.mul_iInf_of_ne scale'_pos scale'_finite, ENNReal.iInf_add, ENNReal.iInf_add,
      ENNReal.iInf_add]
    refine le_iInf (fun q => ?_)
    let r : S.Path x y := S.concat px (S.concat (backward q.1) py)
    have h2 : a + 2 * ε = (a + ε) + ε := by rw [two_mul, add_assoc]
    have hb : S.budget r ≤ a + 2 * ε := by
      simp only [r, S.concat_budget, max_le_iff]
      refine ⟨bx.trans (add_le_add ax le_rfl), ?_, hby.trans (add_le_add ay le_rfl)⟩
      rw [h2]
      exact (backwardBudget _).trans (add_le_add q.2 le_rfl)
    refine (iInf_le (fun p : {p : S.Path x y // S.budget p ≤ a + 2 * ε} => S.area p.1)
      ⟨r, hb⟩).trans ?_
    simp only [r, S.concat_area]
    have h3 := backwardArea q.1
    calc S.area px + (S.area (backward q.1) + S.area py)
        ≤ κx + ((scale' * T.area q.1 + η') + κy) := add_le_add cx (add_le_add h3 cy)
      _ = scale' * T.area q.1 + η' + κx + κy := by ring
