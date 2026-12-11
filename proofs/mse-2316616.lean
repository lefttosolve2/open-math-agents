import OMAStatements.S_mse_2316616
import Mathlib

theorem OMA.solution : type_of% @OMA.S_mse_2316616.main := by
  intro X _ x y hx hy
  have h : CauchySeq (fun n => dist (x n) (y n)) :=
    uniformContinuous_dist.comp_cauchySeq (hx.prodMk hy)
  exact cauchySeq_tendsto_of_complete h
