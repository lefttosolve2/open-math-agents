import OMAStatements.S_mo_389030

open Set Filter

theorem OMA.solution : type_of% @OMA.S_mo_389030.main := by
  constructor
  · intro X Y _ _ n m φ ψ hφ hψ f hf
    constructor
    · rintro ⟨F,hF,h⟩
      refine ⟨F, ?_, fun x => (h x x (hφ x)).2, ?_⟩
      · intro x t ht
        rw [← (h x t ht).2]
        exact (ψ (F x)).map_source (h x t ht).1
      · intro x y t hxt hyt
        rw [← (h x t hxt).2, ← (h y t hyt).2,
          (ψ (F x)).left_inv (h x t hxt).1, (ψ (F y)).left_inv (h y t hyt).1]
    · rintro ⟨c,hc,hcenter,hglue⟩
      let localMap (x t : X) := (ψ (c x)).symm (f x (φ x t))
      let F (t : X) := localMap t t
      have hF (x t : X) (ht : t ∈ (φ x).source) : F t = localMap x t :=
        hglue t x t (hφ t) ht
      have hcx (x : X) : F x = c x := by
        change (ψ (c x)).symm (f x (φ x x)) = c x
        rw [← hcenter, (ψ (c x)).left_inv (hψ (c x))]
      refine ⟨F, continuous_iff_continuousAt.mpr ?_, ?_⟩
      · intro x
        have hf' : ContinuousOn (fun t => f x (φ x t)) (φ x).source :=
          (hf x).comp (φ x).continuousOn (φ x).mapsTo
        have hloc : ContinuousOn (localMap x) (φ x).source :=
          (ψ (c x)).continuousOn_symm.comp hf' (fun t ht => hc x t ht)
        apply ((hloc x (hφ x)).continuousAt ((φ x).open_source.mem_nhds (hφ x))).congr_of_eventuallyEq
        filter_upwards [(φ x).open_source.mem_nhds (hφ x)] with t ht
        exact hF x t ht
      · intro x t ht
        rw [hcx, hF x t ht]
        exact ⟨(ψ (c x)).symm.map_source (hc x t ht), (ψ (c x)).right_inv (hc x t ht)⟩
  · refine ⟨fun x _ => x, by intro x; fun_prop, ?_⟩
    rintro ⟨F,hF⟩
    have h : (0 : Fin 1 → ℝ) = 1 := (hF 0 0).symm.trans (hF 1 0)
    have hh : (0 : ℝ) = 1 := congrFun h 0
    exact zero_ne_one hh
