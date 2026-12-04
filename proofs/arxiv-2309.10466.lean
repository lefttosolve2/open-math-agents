import OMAStatements.S_arxiv_2309_10466
import Mathlib

/-!
The point maps to 1 in the contractible unit interval, which gives the homotopy equivalence.
The boundary map has source PUnit, so its range is zero and H0 of the interval is Z x PUnit, that is Z.
The induced map sends y to the class of (0, y), which never equals the class of (1, unit).
-/

theorem OMA.solution : type_of% @OMA.S_arxiv_2309_10466.main := by
  have hC : ContractibleSpace unitInterval :=
    (convex_Icc (0 : ℝ) 1).contractibleSpace (Set.nonempty_Icc.2 zero_le_one)
  obtain ⟨y, hy⟩ := id_nullhomotopic unitInterval
  have h1 : (ContinuousMap.const unitInterval (1 : unitInterval)).Homotopic
      (ContinuousMap.const unitInterval y) :=
    ⟨(PathConnectedSpace.somePath (1 : unitInterval) y).toHomotopyConst⟩
  have hbot : OMA.S_arxiv_2309_10466.edgeBoundary.range = ⊥ :=
    LinearMap.range_eq_bot.2 (LinearMap.ext fun x => by simp only [Subsingleton.elim x 0, map_zero])
  refine ⟨⟨ContinuousMap.HomotopyEquiv.mk (ContinuousMap.const PUnit (1 : unitInterval))
      (ContinuousMap.const unitInterval PUnit.unit) (ContinuousMap.Homotopic.refl _)
      (h1.trans hy.symm), fun _ => rfl⟩,
    ⟨(Submodule.quotEquivOfEqBot _ hbot).trans LinearEquiv.prodUnique⟩, ?_⟩
  intro hs
  obtain ⟨z, hz⟩ := hs (Submodule.Quotient.mk ((1 : ℤ), PUnit.unit))
  have h2 : (Submodule.Quotient.mk ((0 : ℤ), z) : OMA.S_arxiv_2309_10466.IntervalH0) =
      Submodule.Quotient.mk ((1 : ℤ), PUnit.unit) := hz
  rw [Submodule.Quotient.eq, hbot, Submodule.mem_bot] at h2
  have h3 := congrArg Prod.fst h2
  norm_num at h3
