import OMAStatements.S_mo_389030
import Mathlib

/-!
Forward direction: take c = F; the conditions follow from `left_inv` and `map_source`.
Backward direction: define F t = (ψ (c t)).symm (f t (φ t t)). By the overlap condition, F agrees
on (φ x).source with (ψ (c x)).symm ∘ f x ∘ φ x, which is continuous there, so F is continuous; and
F x = c x since c x lies in the source of ψ (c x).
Second part: f x t = x is smooth in t, but F t would have to equal every x.
-/

theorem OMA.solution : type_of% @OMA.S_mo_389030.main := by
  refine ⟨?_, ?_⟩
  · intro X Y _ _ n m φ ψ hφ hψ f hf
    constructor
    · rintro ⟨F, -, hF⟩
      refine ⟨F, fun x t ht => ?_, fun x => (hF x x (hφ x)).2, fun x y t hx hy => ?_⟩
      · rw [← (hF x t ht).2]
        exact (ψ (F x)).map_source (hF x t ht).1
      · rw [← (hF x t hx).2, ← (hF y t hy).2, (ψ (F x)).left_inv (hF x t hx).1,
          (ψ (F y)).left_inv (hF y t hy).1]
    · rintro ⟨c, h1, h2, h3⟩
      let F : X → Y := fun t => (ψ (c t)).symm (f t (φ t t))
      have hFc : ∀ x, F x = c x := fun x => by
        change (ψ (c x)).symm (f x (φ x x)) = c x
        rw [← h2 x, (ψ (c x)).left_inv (hψ (c x))]
      have hFeq : ∀ x t, t ∈ (φ x).source → F t = (ψ (c x)).symm (f x (φ x t)) :=
        fun x t ht => (h3 x t t ht (hφ t)).symm
      refine ⟨F, ?_, fun x t ht => ?_⟩
      · refine continuous_iff_continuousAt.2 fun t0 => ?_
        have hG : ContinuousOn (fun s => (ψ (c t0)).symm (f t0 (φ t0 s))) (φ t0).source :=
          (ψ (c t0)).continuousOn_symm.comp
            ((hf t0).comp (φ t0).continuousOn fun s hs => (φ t0).map_source hs)
            fun s hs => h1 t0 s hs
        exact (hG.congr fun s hs => hFeq t0 s hs).continuousAt
          ((φ t0).open_source.mem_nhds (hφ t0))
      · rw [hFc x, hFeq x t ht]
        exact ⟨(ψ (c x)).map_target (h1 x t ht), (ψ (c x)).right_inv (h1 x t ht)⟩
  · refine ⟨fun x _ => x, fun x => contDiff_const, ?_⟩
    rintro ⟨F, hF⟩
    have h := congrFun ((hF 0 0).symm.trans (hF 1 0)) 0
    simp at h
