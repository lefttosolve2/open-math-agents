import OMAStatements.S_mo_389030
import Mathlib

open Filter Topology in
theorem OMA.solution : type_of% @OMA.S_mo_389030.main := by
  refine ⟨?_, ?_⟩
  · intro X Y _ _ n m φ ψ hφ hψ f hf
    constructor
    · rintro ⟨F, hFc, hF⟩
      refine ⟨F, fun x t ht => ?_, fun x => (hF x x (hφ x)).2, fun x y t htx hty => ?_⟩
      · rw [← (hF x t ht).2]
        exact (ψ (F x)).map_source (hF x t ht).1
      · rw [← (hF x t htx).2, ← (hF y t hty).2, (ψ (F x)).left_inv (hF x t htx).1,
          (ψ (F y)).left_inv (hF y t hty).1]
    · rintro ⟨c, h1, h2, h3⟩
      have hFc : ∀ x t, t ∈ (φ x).source → (ψ (c x)).symm (f x (φ x t)) = c t := by
        intro x t ht
        rw [h3 x t t ht (hφ t), ← h2 t, (ψ (c t)).left_inv (hψ (c t))]
      refine ⟨c, ?_, fun x t ht => ?_⟩
      · rw [continuous_iff_continuousAt]
        intro x
        have hcont : ContinuousOn (fun t => (ψ (c x)).symm (f x (φ x t))) (φ x).source :=
          (ψ (c x)).continuousOn_symm.comp ((hf x).comp (φ x).continuousOn (φ x).mapsTo)
            (fun t ht => h1 x t ht)
        have := hcont.continuousAt ((φ x).open_source.mem_nhds (hφ x))
        refine this.congr ?_
        filter_upwards [(φ x).open_source.mem_nhds (hφ x)] with t ht
        exact hFc x t ht
      · rw [← hFc x t ht]
        exact ⟨(ψ (c x)).map_target (h1 x t ht), (ψ (c x)).right_inv (h1 x t ht)⟩
  · refine ⟨fun x _ => x, fun x => contDiff_const, ?_⟩
    rintro ⟨F, hF⟩
    have h0 := hF 0 0
    have h1 := hF 1 0
    have h01 : (0 : Fin 1 → ℝ) = 1 := h0.symm.trans h1
    have := congrFun h01 0
    simp at this
