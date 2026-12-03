import OMAStatements.S_mo_360952

open Set Filter Topology Diffeology OMA.S_mo_360952

theorem OMA.solution : type_of% @OMA.S_mo_360952.main := by
  intro G X _ _ _ hfree hsmooth
  constructor
  · intro h n p q hp hq z hrel
    obtain ⟨U, _, hz, chart, hfiber, _, hcoord⟩ := h n p hp z
    obtain ⟨g₀, hg₀⟩ := hrel.self_of_nhds
    have hr : IsPlot (fun w => g₀ • p w) := hp.dSmooth_comp' (hsmooth g₀)
    obtain ⟨i, hi⟩ := hcoord q (fun _ _ => ⟨q, hq, Filter.EventuallyEq.rfl⟩) z hz hrel
    obtain ⟨j, hj⟩ := hcoord (fun w => g₀ • p w)
      (fun _ _ => ⟨_, hr, Filter.EventuallyEq.rfl⟩) z hz
      (Filter.Eventually.of_forall (fun w => ⟨g₀, rfl⟩))
    have hij : i = j := (hfiber z hz).1 <|
      hi.self_of_nhds.symm.trans (hg₀.symm.trans hj.self_of_nhds)
    exact ⟨g₀, hj.trans (hij ▸ hi.symm)⟩
  · intro h n p hp z
    refine ⟨Set.univ, isOpen_univ, Set.mem_univ z, fun g w => g • p w, ?_, ?_, ?_⟩
    · exact fun w _ => ⟨hfree (p w), rfl⟩
    · intro g w hw
      exact ⟨_, hp.dSmooth_comp' (hsmooth g), Filter.EventuallyEq.rfl⟩
    · intro q hq w hw hrel
      obtain ⟨q', hq', hqq'⟩ := hq w hw
      have hrel' : ∀ᶠ v in 𝓝 w, q' v ∈ orbit (G := G) (p v) := by
        filter_upwards [hrel, hqq'] with v hv he
        simpa only [← he] using hv
      obtain ⟨g, hg⟩ := h n p q' hp hq' w hrel'
      refine ⟨g, ?_⟩
      filter_upwards [hqq', hg] with v he hh
      exact he.trans hh.symm
