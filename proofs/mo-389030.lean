import OMAStatements.S_mo_389030

theorem OMA.solution : type_of% @OMA.S_mo_389030.main := by
  constructor
  · intro X Y _ _ n m φ ψ hφ hψ f hf
    constructor
    · rintro ⟨F, _, hF⟩
      refine ⟨F, ?_, fun x => (hF x x (hφ x)).2, ?_⟩
      · intro x t ht
        rw [← (hF x t ht).2]
        exact (ψ (F x)).map_source (hF x t ht).1
      · intro x y t hx hy
        rw [← (hF x t hx).2, ← (hF y t hy).2,
          (ψ (F x)).left_inv (hF x t hx).1, (ψ (F y)).left_inv (hF y t hy).1]
    · rintro ⟨c, hRange, hCenter, hOverlap⟩
      have decode x t (ht : t ∈ (φ x).source) :
          (ψ (c x)).symm (f x (φ x t)) = c t := by
        rw [hOverlap x t t ht (hφ t), ← hCenter t, (ψ (c t)).left_inv (hψ (c t))]
      refine ⟨c, ?_, ?_⟩
      · apply continuous_iff_continuousAt.mpr
        intro x
        have hLocal : ContinuousOn (fun t => (ψ (c x)).symm (f x (φ x t))) (φ x).source :=
          (ψ (c x)).continuousOn_symm.comp
            ((hf x).comp (φ x).continuousOn (fun _ ht => (φ x).map_source ht)) (fun t ht => hRange x t ht)
        apply (continuousWithinAt_iff_continuousAt ((φ x).open_source.mem_nhds (hφ x))).1
        exact (hLocal.congr (fun t ht => (decode x t ht).symm)) x (hφ x)
      · intro x t ht
        rw [← decode x t ht]
        exact ⟨(ψ (c x)).symm.map_source (hRange x t ht),
          (ψ (c x)).right_inv (hRange x t ht)⟩
  · refine ⟨fun x _ => x, fun _ => contDiff_const, ?_⟩
    rintro ⟨F, hF⟩
    have h : (0 : Fin 1 → ℝ) = 1 := (hF 0 0).symm.trans (hF 1 0)
    exact zero_ne_one (congrFun h 0)
