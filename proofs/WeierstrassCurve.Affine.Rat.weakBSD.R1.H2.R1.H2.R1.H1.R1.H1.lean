import OMAReductions.R_WeierstrassCurve_Affine_Rat_weakBSD_R1_H2_R1_H2_R1_H1_R1
import Mathlib

open scoped Topology

/-!
Order zero gives the analytic germ directly; order one gives the germ (z - 1) * g z, which
vanishes at 1 with derivative g 1.
-/

theorem OMA.solution : OMA.R_WeierstrassCurve_Affine_Rat_weakBSD_R1_H2_R1_H2_R1_H1_R1.H1 := by
  intro h E _ hL
  obtain ⟨L, hm, hord⟩ := hL
  apply h E
  have hmer : MeromorphicAt L 1 := hm.1 1
  rcases hord with h0 | h1
  · obtain ⟨g, hg, hg1, hev⟩ := (meromorphicOrderAt_eq_int_iff hmer).mp
      (by exact_mod_cast h0 : meromorphicOrderAt L 1 = ((0 : ℤ) : WithTop ℤ))
    refine ⟨L, g, hm, hg, ?_, Or.inl hg1⟩
    filter_upwards [hev] with z hz
    simpa using hz
  · obtain ⟨g, hg, hg1, hev⟩ := (meromorphicOrderAt_eq_int_iff hmer).mp
      (by exact_mod_cast h1 : meromorphicOrderAt L 1 = ((1 : ℤ) : WithTop ℤ))
    refine ⟨L, fun z => (z - 1) * g z, hm, ?_, ?_, Or.inr ⟨by simp, ?_⟩⟩
    · exact (analyticAt_id.sub analyticAt_const).mul hg
    · filter_upwards [hev] with z hz
      simpa using hz
    · have hd : HasDerivAt (fun z => (z - 1) * g z) (1 * g 1 + (1 - 1) * deriv g 1) 1 :=
        ((hasDerivAt_id (1 : ℂ)).sub_const 1).mul hg.differentiableAt.hasDerivAt
      rw [hd.deriv]
      simpa using hg1
