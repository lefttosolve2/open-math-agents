import OMAStatements.S_mo_463338

namespace OMA.P_mo_463338
open OMA.S_mo_463338 Set MeasureTheory

theorem solution : ∀ (n d : ℕ) (hnd : n < d) (v : Fin n → (Fin d → ℝ)),
    interior {x : Fin d → ℝ | ‖x‖ ≤ 1 ∧
      ∃ c : Fin n → ℝ, (∀ i, 0 ≤ c i) ∧ x = ∑ i, c i • v i} = ∅ ∧
    volume {x : Fin d → ℝ | ‖x‖ ≤ 1 ∧
      ∃ c : Fin n → ℝ, (∀ i, 0 ≤ c i) ∧ x = ∑ i, c i • v i} = 0 := by
  intro n d hnd v
  set S : Set (Fin d → ℝ) := {x : Fin d → ℝ | ‖x‖ ≤ 1 ∧
    ∃ c : Fin n → ℝ, (∀ i, 0 ≤ c i) ∧ x = ∑ i, c i • v i}
  let W : Submodule ℝ (Fin d → ℝ) := Submodule.span ℝ (Set.range v)
  have hsub : S ⊆ (W : Set (Fin d → ℝ)) := by
    rintro x ⟨_, c, _, rfl⟩
    exact Submodule.sum_mem W fun i _ => Submodule.smul_mem W (c i) (Submodule.subset_span ⟨i, rfl⟩)
  have hne_top : W ≠ ⊤ := by
    intro htop
    have hrank : Module.finrank ℝ (Fin d → ℝ) ≤ n := by
      calc Module.finrank ℝ (Fin d → ℝ)
          = Module.finrank ℝ (⊤ : Submodule ℝ (Fin d → ℝ)) := (finrank_top ℝ _).symm
        _ = Module.finrank ℝ W := by rw [htop]
        _ ≤ Fintype.card (Fin n) := (finrank_span_le_card (Set.range v)).trans (by
            rw [Set.toFinset_range]
            exact Finset.card_image_le)
        _ = n := Fintype.card_fin n
    rw [Module.finrank_fin_fun] at hrank
    omega
  have hvolW : volume (W : Set (Fin d → ℝ)) = 0 := Measure.addHaar_submodule volume W hne_top
  have hvolS : volume S = 0 := measure_mono_null hsub hvolW
  refine ⟨?_, hvolS⟩
  by_contra hne
  obtain ⟨x, hx⟩ := Set.nonempty_iff_ne_empty.mpr hne
  have hpos : 0 < volume (interior S) := isOpen_interior.measure_pos volume ⟨x, hx⟩
  have hzero : volume (interior S) = 0 := measure_mono_null interior_subset hvolS
  rw [hzero] at hpos
  exact lt_irrefl 0 hpos

end OMA.P_mo_463338

theorem OMA.solution : type_of% @OMA.S_mo_463338.main := OMA.P_mo_463338.solution
