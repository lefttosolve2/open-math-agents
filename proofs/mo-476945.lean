import OMAStatements.S_mo_476945
open OMA.S_mo_476945
namespace OMAAux_S_mo_476945

theorem main_aux :
    ∀ (X Y : Type) [MetricSpace X] [MetricSpace Y] (e : X ≃ Y),
      (∀ (f : X → ℝ) (x : X), IsLocalMin f x ↔ IsLocalMin (f ∘ e.symm) (e x)) ↔
      Continuous e ∧ Continuous e.symm  := by
  intro X Y _ _ e
  classical
  have nb : ∀ (A : Type) [MetricSpace A] (U : Set A) (x : A), U ∈ nhds x →
      IsLocalMin (fun a => if a ∈ U then (0 : ℝ) else -1) x := by
    intro A _ U x hU
    have hx : x ∈ U := mem_of_mem_nhds hU
    filter_upwards [hU] with a ha
    rw [if_pos hx, if_pos ha]
  have back : ∀ (A : Type) [MetricSpace A] (U : Set A) (x : A), x ∈ U →
      IsLocalMin (fun a => if a ∈ U then (0 : ℝ) else -1) x → U ∈ nhds x := by
    intro A _ U x hx h
    refine Filter.mem_of_superset h fun a ha => ?_
    simp only [Set.mem_setOf_eq, if_pos hx] at ha
    by_contra hc
    rw [if_neg hc] at ha
    linarith
  constructor
  · intro h
    constructor
    · refine continuous_iff_continuousAt.mpr fun x V hV => ?_
      have h1 := nb Y V (e x) hV
      have e1 : (fun x => if e x ∈ V then (0 : ℝ) else -1) ∘ e.symm = fun y => if y ∈ V then (0 : ℝ) else -1 := by
        funext y
        simp only [Function.comp_apply, e.apply_symm_apply]
      have h2 := (h (fun x => if e x ∈ V then (0 : ℝ) else -1) x).mpr (e1 ▸ h1)
      exact back X (e ⁻¹' V) x (show e x ∈ V from mem_of_mem_nhds hV) h2
    · refine continuous_iff_continuousAt.mpr fun y U hU => ?_
      obtain ⟨x, rfl⟩ := e.surjective y
      rw [e.symm_apply_apply] at hU
      have h1 := (h _ x).mp (nb X U x hU)
      have e1 : (fun a => if a ∈ U then (0 : ℝ) else -1) ∘ e.symm = fun y => if y ∈ e.symm ⁻¹' U then (0 : ℝ) else -1 := rfl
      rw [e1] at h1
      exact back Y (e.symm ⁻¹' U) (e x) (by simpa using mem_of_mem_nhds hU) h1
  · rintro ⟨h1, h2⟩ f x
    constructor
    · intro h
      have : IsLocalMin f (e.symm (e x)) := by rwa [e.symm_apply_apply]
      exact this.comp_continuous h2.continuousAt
    · intro h
      have := h.comp_continuous (g := e) (b := x) h1.continuousAt
      have e1 : (f ∘ e.symm) ∘ e = f := by
        funext a
        simp only [Function.comp_apply, e.symm_apply_apply]
      rwa [e1] at this
end OMAAux_S_mo_476945

theorem OMA.solution : type_of% @OMA.S_mo_476945.main := by exact @OMAAux_S_mo_476945.main_aux
