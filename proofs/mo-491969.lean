import OMAStatements.S_mo_491969

open Set

theorem OMA.solution : type_of% @OMA.S_mo_491969.main := by
  intro X Y _ _ _ Ω hΩ hd g
  constructor
  · rintro ⟨f, hf, hk, hr⟩
    refine ⟨?_, ?_, fun x _ => ?_⟩
    · rw [show g = f ∘ (↑) from funext fun y => (hr y).symm]
      exact hf.comp_continuous continuous_subtype_val
    · apply hk.of_isClosed_subset isClosed_closure
      apply closure_minimal _ (isClosed_tsupport f)
      rintro _ ⟨y, hy, rfl⟩
      apply subset_tsupport f
      simpa only [Function.mem_support, hr] using hy
    · obtain ⟨U, ho, hx, hc⟩ := hf.exists_open x
      exact ⟨U, ho, hx, f x, fun y hy => (hr y).symm.trans (hc y hy)⟩
  · rintro ⟨hg, hk, hb⟩
    have h (x : X) : ∃ U : Set X, IsOpen U ∧ x ∈ U ∧
        ∃ c : Y, ∀ y : Ω, (y : X) ∈ U → g y = c := by
      by_cases hx : x ∈ Ω
      · obtain ⟨V, ho, hv, hc⟩ := hg.exists_open ⟨x, hx⟩
        refine ⟨Subtype.val '' V, hΩ.isOpenMap_subtype_val V ho, ⟨⟨x, hx⟩, hv, rfl⟩,
          g ⟨x, hx⟩, ?_⟩
        rintro y ⟨z, hz, he⟩
        exact hc y ((Subtype.ext he : z = y) ▸ hz)
      · exact hb x hx
    choose U hUo hUx hc using h
    choose f hf using hc
    have hl (x z : X) (hz : z ∈ U x) : f z = f x := by
      obtain ⟨y, hy, hyxz⟩ := hd.exists_mem_open ((hUo x).inter (hUo z))
        ⟨z, hz, hUx z⟩
      exact (hf z ⟨y, hy⟩ hyxz.2).symm.trans (hf x ⟨y, hy⟩ hyxz.1)
    refine ⟨f, (IsLocallyConstant.iff_exists_open f).2 fun x => ⟨U x, hUo x, hUx x, hl x⟩,
      ?_, fun y => (hf y y (hUx y)).symm⟩
    apply hk.of_isClosed_subset (isClosed_tsupport f)
    apply closure_minimal _ isClosed_closure
    intro x hx
    apply mem_closure_iff.mpr
    intro V hVo hxV
    obtain ⟨y, hy, hyV⟩ := hd.exists_mem_open (hVo.inter (hUo x))
      ⟨x, hxV, hUx x⟩
    exact ⟨y, hyV.1, ⟨⟨y, hy⟩, fun hz => hx ((hf x ⟨y, hy⟩ hyV.2).symm.trans hz), rfl⟩⟩
