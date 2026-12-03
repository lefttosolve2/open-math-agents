import OMAStatements.S_mo_476945

open Set Filter

namespace OMA.X_mo_476945

private noncomputable def test {X : Type} (U : Set X) (x : X) : ℝ := by
  classical
  exact if x ∈ U then 0 else -1

private theorem test_iff {X : Type} [TopologicalSpace X] {U : Set X} {x : X}
    (hx : x ∈ U) : IsLocalMin (test U) x ↔ U ∈ nhds x := by
  classical
  change (∀ᶠ y in nhds x, test U x ≤ test U y) ↔ _
  simp only [test,if_pos hx]
  refine eventually_congr (Eventually.of_forall fun y => ?_)
  change (0 ≤ (if y ∈ U then (0:ℝ) else -1)) ↔ y ∈ U
  by_cases hy : y ∈ U <;> norm_num [hy]

private theorem transport {X Y : Type} [TopologicalSpace X] [TopologicalSpace Y] (e : X ≃ Y)
    (h : ∀ f : X → ℝ, ∀ x, IsLocalMin f x ↔ IsLocalMin (f ∘ e.symm) (e x)) :
    Continuous e := by
  rw [continuous_iff_continuousAt]
  intro x
  change Filter.map e (nhds x) ≤ nhds (e x)
  intro V hV
  have hx : e x ∈ V := mem_of_mem_nhds hV
  have hcomp : test (e ⁻¹' V) ∘ e.symm = test V := by
    funext y
    classical
    have he : e.symm y ∈ e ⁻¹' V ↔ y ∈ V := by
      change e (e.symm y) ∈ V ↔ y ∈ V
      rw [e.apply_symm_apply]
    unfold test
    change (if e.symm y ∈ e ⁻¹' V then (0:ℝ) else -1) = (if y ∈ V then 0 else -1)
    by_cases hy : y ∈ V
    · rw [if_pos (he.mpr hy), if_pos hy]
    · rw [if_neg (fun h' => hy (he.mp h')), if_neg hy]
  have he := (h (test (e ⁻¹' V)) x).mpr (by rw [hcomp]; exact (test_iff hx).mpr hV)
  exact (test_iff (show x ∈ e ⁻¹' V from hx)).mp he

end OMA.X_mo_476945

open OMA.X_mo_476945 in
theorem OMA.solution : type_of% @OMA.S_mo_476945.main := by
  intro X Y _ _ e
  constructor
  · intro h
    refine ⟨transport e h, transport e.symm ?_⟩
    intro g y
    have he := (h (g ∘ e) (e.symm y)).symm
    simpa [Function.comp_def] using he
  · rintro ⟨h,h'⟩ f x
    constructor
    · intro hf
      change ∀ᶠ y in nhds x, f x ≤ f y at hf
      have he := (h'.continuousAt (x := e x)).tendsto
      have he' := he.eventually (by simpa using hf :
        ∀ᶠ y in nhds (e.symm (e x)), f x ≤ f y)
      simpa [IsLocalMin, IsMinFilter, Function.comp_def] using he'
    · intro hf
      change ∀ᶠ y in nhds (e x), f (e.symm (e x)) ≤ f (e.symm y) at hf
      have he := (h.continuousAt (x := x)).tendsto.eventually hf
      simpa [IsLocalMin, IsMinFilter] using he
