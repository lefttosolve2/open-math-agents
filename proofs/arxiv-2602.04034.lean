import OMAStatements.S_arxiv_2602_04034
import Mathlib

theorem OMA.solution : type_of% @OMA.S_arxiv_2602_04034.main := by
  intro A R B _ _ _ _ ops k hR n
  obtain ⟨t, c, g, hm, h⟩ := hR n
  refine ⟨t, c, g, hm, ?_⟩
  intro f x
  classical
  have key : ∀ z : Fin n → A, f z = ∑ y, (if z = y then (1 : R) else 0) • f y := by
    intro z
    simp only [ite_smul, one_smul, zero_smul, Finset.sum_ite_eq, Finset.mem_univ, if_true]
  have hy : ∀ y : Fin n → A,
      ∑ i, c i * (if g i x = y then (1 : R) else 0) = (if x = y then (1 : R) else 0) := by
    intro y
    have := h (fun z => if z = y then (1 : R) else 0) x
    simpa only [smul_eq_mul] using this
  calc ∑ i, c i • f (g i x)
      = ∑ i, c i • ∑ y, (if g i x = y then (1 : R) else 0) • f y := by
        refine Finset.sum_congr rfl fun i _ => ?_
        rw [← key]
    _ = ∑ y, (∑ i, c i * (if g i x = y then (1 : R) else 0)) • f y := by
        simp only [Finset.smul_sum, smul_smul, Finset.sum_smul]
        exact Finset.sum_comm
    _ = ∑ y, (if x = y then (1 : R) else 0) • f y := by
        refine Finset.sum_congr rfl fun y _ => ?_
        rw [hy]
    _ = f x := (key x).symm
