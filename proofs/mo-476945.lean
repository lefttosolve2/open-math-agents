import OMAStatements.S_mo_476945
import Mathlib

open Filter Topology in
theorem OMA.solution : type_of% @OMA.S_mo_476945.main := by
  classical
  intro X Y _ _ e
  constructor
  · intro h
    constructor
    · refine continuous_iff_continuousAt.2 fun x => ?_
      intro V hV
      let f : X → ℝ := fun z => if e z ∈ V then 0 else -1
      have hm : IsLocalMin (f ∘ e.symm) (e x) := by
        show ∀ᶠ y in 𝓝 (e x), f (e.symm (e x)) ≤ f (e.symm y)
        filter_upwards [hV] with y hy
        simp [f, hy, mem_of_mem_nhds hV]
      have h2 : ∀ᶠ z in 𝓝 x, f x ≤ f z := (h f x).2 hm
      have hx : e x ∈ V := mem_of_mem_nhds hV
      show ∀ᶠ z in 𝓝 x, e z ∈ V
      filter_upwards [h2] with z hz
      by_contra hc
      simp only [f, hx, if_true, hc, if_false] at hz
      norm_num at hz
    · refine continuous_iff_continuousAt.2 fun y => ?_
      intro U hU
      let f : X → ℝ := fun z => if z ∈ U then 0 else -1
      have hU' : e.symm y ∈ U := mem_of_mem_nhds hU
      have hm : IsLocalMin f (e.symm y) := by
        show ∀ᶠ z in 𝓝 (e.symm y), f (e.symm y) ≤ f z
        filter_upwards [hU] with z hz
        simp [f, hz, hU']
      have h2 := (h f (e.symm y)).1 hm
      rw [Equiv.apply_symm_apply] at h2
      have h3 : ∀ᶠ w in 𝓝 y, f (e.symm y) ≤ f (e.symm w) := by
        have := h2
        simpa [IsLocalMin, IsMinFilter, Function.comp] using this
      show ∀ᶠ w in 𝓝 y, e.symm w ∈ U
      filter_upwards [h3] with w hw
      by_contra hc
      simp only [f, hU', if_true, hc, if_false] at hw
      norm_num at hw
  · rintro ⟨h1, h2⟩ f x
    let H : X ≃ₜ Y := ⟨e, h1, h2⟩
    have hn : 𝓝 (e x) = Filter.map e (𝓝 x) := (H.map_nhds_eq x).symm
    show (∀ᶠ z in 𝓝 x, f x ≤ f z) ↔ ∀ᶠ y in 𝓝 (e x), f (e.symm (e x)) ≤ f (e.symm y)
    rw [hn, Filter.eventually_map]
    simp
