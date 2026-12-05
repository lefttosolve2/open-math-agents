import OMAStatements.S_mo_476945
import Mathlib

theorem OMA.solution : type_of% @OMA.S_mo_476945.main := by
  intro X Y _ _ e
  constructor
  · intro h
    have key : ∀ (S : Set X) (x : X), x ∈ S → (S ∈ nhds x ↔ e '' S ∈ nhds (e x)) := by
      intro S x hx
      classical
      have h1 := h (S.indicator (fun _ => (1 : ℝ))) x
      have e1 : IsLocalMin (S.indicator (fun _ => (1 : ℝ))) x ↔ S ∈ nhds x := by
        unfold IsLocalMin IsMinFilter
        constructor
        · intro hh
          filter_upwards [hh] with y hy
          by_contra hyS
          rw [Set.indicator_of_mem hx, Set.indicator_of_notMem hyS] at hy
          norm_num at hy
        · intro hh
          filter_upwards [hh] with y hy
          rw [Set.indicator_of_mem hx, Set.indicator_of_mem hy]
      have e2 : IsLocalMin ((S.indicator (fun _ => (1 : ℝ))) ∘ e.symm) (e x) ↔
          e '' S ∈ nhds (e x) := by
        unfold IsLocalMin IsMinFilter
        constructor
        · intro hh
          filter_upwards [hh] with y hy
          by_contra hyS
          have hn : e.symm y ∉ S := fun hmem => hyS ⟨e.symm y, hmem, by simp⟩
          simp only [Function.comp_apply, Equiv.symm_apply_apply] at hy
          rw [Set.indicator_of_mem hx, Set.indicator_of_notMem hn] at hy
          norm_num at hy
        · intro hh
          filter_upwards [hh] with y hy
          obtain ⟨z, hz, rfl⟩ := hy
          simp only [Function.comp_apply, Equiv.symm_apply_apply]
          rw [Set.indicator_of_mem hx, Set.indicator_of_mem hz]
      rw [← e1, ← e2]; exact h1
    constructor
    · rw [continuous_iff_continuousAt]
      intro x U hU
      have hx : e x ∈ U := mem_of_mem_nhds hU
      have h2 : e '' (e ⁻¹' U) = U := by
        ext y; constructor
        · rintro ⟨z, hz, rfl⟩; exact hz
        · intro hy; exact ⟨e.symm y, by simpa using hy, by simp⟩
      exact (key (e ⁻¹' U) x hx).2 (by rwa [h2])
    · rw [continuous_iff_continuousAt]
      intro y U hU
      have hx : e.symm y ∈ U := mem_of_mem_nhds hU
      have h3 := (key U (e.symm y) hx).1 hU
      rw [e.apply_symm_apply] at h3
      have h2 : e '' U = e.symm ⁻¹' U := by
        ext z; constructor
        · rintro ⟨w, hw, rfl⟩; simpa using hw
        · intro hz; exact ⟨e.symm z, hz, by simp⟩
      rw [h2] at h3
      exact h3
  · rintro ⟨hc, hcs⟩ f x
    unfold IsLocalMin IsMinFilter
    constructor
    · intro hh
      have ht : Filter.Tendsto e.symm (nhds (e x)) (nhds x) := by
        simpa using hcs.tendsto (e x)
      have h4 := ht.eventually hh
      simpa using h4
    · intro hh
      have ht : Filter.Tendsto e (nhds x) (nhds (e x)) := hc.tendsto x
      have h4 := ht.eventually hh
      simpa using h4
