import OMAStatements.S_mo_222862
import Mathlib

open Filter Set
open scoped Topology

theorem OMA.solution : type_of% @OMA.S_mo_222862.main := by
  intro f M hpos hmono _ t hfR hMR g
  refine ⟨?_, ?_, ?_⟩
  · exact hfR.rpow hMR (Or.inl (hpos t).ne')
  · intro fLeft mLeft hfL hML
    have hev : ∀ᶠ s in 𝓝[<] t, f (t - 1) ≤ f s := by
      filter_upwards [Ioo_mem_nhdsLT (show t - 1 < t by linarith)] with s hs
      exact hmono hs.1.le
    have hle : f (t - 1) ≤ fLeft := ge_of_tendsto hfL hev
    have hfLpos : 0 < fLeft := lt_of_lt_of_le (hpos (t - 1)) hle
    exact tendsto_const_nhds.sub (hfL.rpow hML (Or.inl hfLpos.ne'))
  · intro df dM hdf hdM
    exact hdf.rpow hdM (hpos t)
