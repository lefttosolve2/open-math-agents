-- Adapted from lefttosolve2/open-math-agents#90136 (Apache-2.0); modified.
import OMAStatements.S_arxiv_2508_12070

open OMA.S_arxiv_2508_12070

theorem OMA.solution : type_of% @OMA.S_arxiv_2508_12070.main := by
  intro V _ family p
  rintro ⟨H, hH, ⟨c⟩⟩
  let B : SimpleGraph V :=
    { Adj := fun x y => H.Adj x y ∧ p ≤ (c x).val ∧ p ≤ (c y).val
      symm := ⟨fun _ _ h => ⟨h.1.symm, h.2.2, h.2.1⟩⟩
      loopless := ⟨fun _ h => H.irrefl h.1⟩ }
  have hB : B.IsBipartite := by
    refine ⟨SimpleGraph.Coloring.mk
      (fun x => if (c x).val = p then 0 else 1) ?_⟩
    intro x y h
    have h := show H.Adj x y ∧ p ≤ (c x).val ∧ p ≤ (c y).val from h
    have hx := (c x).isLt
    have hy := (c y).isLt
    have hne : (c x).val ≠ (c y).val := fun he => c.valid h.1 (Fin.ext he)
    have hp : (c x).val = p ∧ (c y).val ≠ p ∨ (c y).val = p ∧ (c x).val ≠ p := by
      omega
    rcases hp with ⟨hx, hy⟩ | ⟨hy, hx⟩ <;> simp [hx, hy]
  have hcomp : AdmitsDecomposition family p B := by
    refine ⟨H, hH, fun x => ⟨min (c x).val p, by omega⟩, ?_⟩
    intro x y hxy he
    have hc : min (c x).val p = min (c y).val p := congrArg Fin.val he
    have hne : (c x).val ≠ (c y).val := fun h => c.valid hxy (Fin.ext h)
    have hxp : p ≤ (c x).val := by omega
    have hyp : p ≤ (c y).val := by omega
    exact ⟨min_eq_right hxp, hxy, hxp, hyp⟩
  obtain ⟨M, hMB, hM⟩ := exists_minimal_le_of_wellFoundedLT
    (AdmitsDecomposition family p) B hcomp
  exact ⟨M, hM, SimpleGraph.Colorable.mono_left hMB hB⟩
