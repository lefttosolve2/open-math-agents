import OMAStatements.S_mo_476945

open Topology

theorem OMA.solution : type_of% @OMA.S_mo_476945.main := by
  classical
  intro X Y _ _ e
  constructor
  · intro h
    constructor
    · rw [continuous_iff_continuousAt]
      intro x U hU
      let f : X → ℝ := fun x' => if e x' ∈ U then 1 else 0
      have hmin_y : IsLocalMin (f ∘ e.symm) (e x) := by
        show ∀ᶠ y in 𝓝 (e x), f (e.symm (e x)) ≤ f (e.symm y)
        filter_upwards [hU] with y hy
        simp [f, hy, mem_of_mem_nhds hU]
      have hmin_x : IsLocalMin f x := (h f x).mpr hmin_y
      have hxU : e x ∈ U := mem_of_mem_nhds hU
      rw [Filter.mem_map]
      filter_upwards [hmin_x] with x' hx'
      change e x' ∈ U
      by_contra hnot
      change f x ≤ f x' at hx'
      simp [f, hxU, hnot] at hx'; norm_num at hx'
    · rw [continuous_iff_continuousAt]
      intro y V hV
      let x := e.symm y
      let f : X → ℝ := fun x' => if x' ∈ V then 1 else 0
      have hmin_x : IsLocalMin f x := by
        show ∀ᶠ x' in 𝓝 x, f x ≤ f x'
        filter_upwards [hV] with x' hx'
        simp [f, x, hx', mem_of_mem_nhds hV]
      have hmin_y : IsLocalMin (f ∘ e.symm) (e x) := (h f x).mp hmin_x
      rw [e.apply_symm_apply] at hmin_y
      have hxV : x ∈ V := mem_of_mem_nhds hV
      rw [Filter.mem_map]
      filter_upwards [hmin_y] with y' hy'
      change e.symm y' ∈ V
      by_contra hnot
      change f (e.symm y) ≤ f (e.symm y') at hy'
      simp [f, x, hxV, hnot] at hy'; norm_num at hy'
  · rintro ⟨he, hes⟩ f x
    let h : X ≃ₜ Y := ⟨e, he, hes⟩
    have hmap : Filter.map e (𝓝 x) = 𝓝 (e x) := h.map_nhds_eq x
    change (∀ᶠ x' in 𝓝 x, f x ≤ f x') ↔ (∀ᶠ y in 𝓝 (e x), f (e.symm (e x)) ≤ f (e.symm y))
    rw [← hmap, Filter.eventually_map]
    simp
