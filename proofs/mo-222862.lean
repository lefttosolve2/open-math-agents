import OMAStatements.S_mo_222862

open Filter Set
open scoped Topology

theorem OMA.solution : type_of% @OMA.S_mo_222862.main := by
  intro f M hf hm _ t ht hM
  refine ⟨ht.rpow hM (Or.inl (hf t).ne'), ?_, ?_⟩
  · intro fLeft mLeft hl hm'
    have hev : ∀ᶠ s in 𝓝[<] t, t - 1 < s :=
      nhdsWithin_le_nhds (eventually_gt_nhds (show t - 1 < t by linarith))
    have hpos : 0 < fLeft :=
      (hf (t - 1)).trans_le (ge_of_tendsto hl (hev.mono fun _ hs => hm hs.le))
    exact tendsto_const_nhds.sub (hl.rpow hm' (Or.inl hpos.ne'))
  · intro df dM hd hdm
    exact hd.rpow hdm (hf t)
