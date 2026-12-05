import OMAStatements.S_mo_476945

open Filter Set
open scoped Topology

theorem OMA.solution : type_of% @OMA.S_mo_476945.main := by
  classical
  intro X Y _ _ e
  have encode {Z : Type} [TopologicalSpace Z] (U : Set Z) (z : Z) (hz : z ∈ U) :
      IsLocalMin (fun w => if w ∈ U then (1 : ℝ) else 0) z ↔ U ∈ 𝓝 z := by
    change (∀ᶠ w in 𝓝 z, (if z ∈ U then (1 : ℝ) else 0) ≤
      (if w ∈ U then 1 else 0)) ↔ _
    simp only [if_pos hz]
    apply eventually_congr
    exact Eventually.of_forall (fun w => by
      change ((1 : ℝ) ≤ (if w ∈ U then 1 else 0)) ↔ w ∈ U
      by_cases hw : w ∈ U <;> norm_num [hw])
  constructor
  · intro h
    refine ⟨continuous_def.2 fun V hV => isOpen_iff_mem_nhds.2 fun x hx => ?_,
      continuous_def.2 fun U hU => isOpen_iff_mem_nhds.2 fun y hy => ?_⟩
    · have hfa := (encode V (e x) hx).2 (hV.mem_nhds hx)
      have hfb : IsLocalMin (fun w => if w ∈ e ⁻¹' V then (1 : ℝ) else 0) x := by
        apply (h _ x).2
        simpa [Function.comp_def] using hfa
      exact (encode (e ⁻¹' V) x hx).1 hfb
    · have hfa := (encode U (e.symm y) hy).2 (hU.mem_nhds hy)
      have hfb := (h _ (e.symm y)).1 hfa
      exact (encode (e.symm ⁻¹' U) y hy).1 (by simpa [Function.comp_def] using hfb)
  · rintro ⟨he, hi⟩ f x
    constructor
    · intro hf
      have hh := (hi.continuousAt (x := e x)).tendsto.eventually
        (show ∀ᶠ y in 𝓝 (e.symm (e x)), f x ≤ f y by
          rw [e.symm_apply_apply]
          exact hf)
      simpa [IsLocalMin, IsMinFilter, Function.comp_def] using hh
    · intro hf
      have hh := (he.continuousAt (x := x)).tendsto.eventually hf
      simpa [IsLocalMin, IsMinFilter, Function.comp_def] using hh
