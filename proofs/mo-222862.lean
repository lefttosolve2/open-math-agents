import OMAStatements.S_mo_222862

namespace OMA.P_mo_222862

open OMA.S_mo_222862 Filter Set
open scoped Topology

theorem solution : type_of% @OMA.S_mo_222862.main := by
  intro f M hf_pos hf_mono _ t hf_right hM_right
  dsimp only
  refine ⟨?_, ?_, ?_⟩
  · -- Right-limit of f ^ M at t!
    exact hf_right.rpow hM_right (Or.inl (hf_pos t).ne')
  · -- Left-limit of g t - g s at t!
    intro fLeft mLeft hf_left hM_left
    have hfLeft_pos : 0 < fLeft := by
      have hge : ∀ᶠ s in 𝓝[<] t, f (t - 1) ≤ f s := by
        filter_upwards [Ioo_mem_nhdsLT (show t - 1 < t by linarith)] with s ⟨hs1, _⟩
        exact hf_mono hs1.le
      exact lt_of_lt_of_le (hf_pos (t - 1)) (ge_of_tendsto hf_left hge)
    exact tendsto_const_nhds.sub (hf_left.rpow hM_left (Or.inl hfLeft_pos.ne'))
  · -- Derivative of f ^ M at t!
    intro df dM hfd hMd
    exact hfd.rpow hMd (hf_pos t)

end OMA.P_mo_222862

theorem OMA.solution : type_of% @OMA.S_mo_222862.main :=
  OMA.P_mo_222862.solution
