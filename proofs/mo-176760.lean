import OMAStatements.S_mo_176760
import Mathlib.Analysis.InnerProductSpace.Dual
import Mathlib.Analysis.LocallyConvex.Separation
import Mathlib.Topology.Sequences

open scoped RealInnerProductSpace Topology
open Filter InnerProductSpace

theorem OMA.solution : type_of% @OMA.S_mo_176760.main := by
  intro H _ _ _ T G hz hc hs ht u
  constructor
  · intro hu
    have hm : u ∈ closure (G '' T) := by
      by_contra he
      obtain ⟨L, a, hL, ha⟩ := geometric_hahn_banach_point_closed
        (hc.linear_image G).closure isClosed_closure he
      have lb (f : H) (hf : f ∈ T) := ha (G f) (subset_closure ⟨f, hf, rfl⟩)
      have ha0 : a < 0 := by simpa using lb 0 hz
      let v := (toDual ℝ H).symm L
      have hv (x : H) : ⟪v, x⟫ = L x := toDual_symm_apply
      have hvt : v ∈ closure T := by
        apply (ht v).mp
        intro f hf
        rw [hv]
        by_contra! hneg
        have h := lb _ (hs f hf (a / L (G f)) (div_pos_of_neg_of_neg ha0 hneg))
        rw [map_smul, map_smul, smul_eq_mul, div_mul_cancel₀ _ hneg.ne] at h
        exact lt_irrefl _ h
      obtain ⟨w, hw, hwu⟩ := mem_closure_iff_seq_limit.mp hvt
      have hn : 0 ≤ ⟪v, u⟫ :=
        ge_of_tendsto' (hwu.inner tendsto_const_nhds) (fun n => hu _ (hw n))
      rw [hv] at hn
      exact (not_lt_of_ge hn) (hL.trans ha0)
    obtain ⟨w, hw, hwlim⟩ := mem_closure_iff_seq_limit.mp hm
    choose f hf heq using hw
    exact ⟨f, hf, (show (fun n => G (f n)) = w from funext heq).symm ▸ hwlim⟩
  · rintro ⟨f, hf, hlim⟩ v hv
    exact ge_of_tendsto' (tendsto_const_nhds.inner hlim)
      (fun n => (ht v).mpr (subset_closure hv) _ (hf n))
