import OMAStatements.S_arxiv_2609_19692
import Mathlib

open Filter Topology in
theorem OMA.solution : type_of% @OMA.S_arxiv_2609_19692.main := by
  intro m n hm hmn
  obtain ⟨k, rfl⟩ : ∃ k, n = m + k := ⟨n - m, by omega⟩
  have hk : 0 < k := by omega
  have hsub : m + k - m = k := by omega
  rw [hsub]
  apply Set.Subset.antisymm
  · apply closure_minimal
    · rintro _ ⟨⟨x, y⟩, ⟨hx, hxy⟩, rfl⟩
      simp only [Set.mem_ofPred_eq] at hxy ⊢
      have hy : y ≠ 0 := by
        intro hy
        rw [hy, zero_pow (by omega)] at hxy
        exact hx (pow_eq_zero_iff (by omega) |>.mp hxy.symm)
      rw [div_pow, ← hxy, pow_add]
      field_simp
    · exact isClosed_eq (by fun_prop) (by fun_prop)
  · rintro ⟨a, b⟩ hab
    simp only [Set.mem_ofPred_eq] at hab
    by_cases hb : b = 0
    · subst hb
      have ha : a = 0 := by
        rw [zero_pow (by omega)] at hab
        exact pow_eq_zero_iff (by omega) |>.mp hab.symm
      subst ha
      let f : ℂ → ℂ × ℂ := fun t ↦ (t ^ k, t ^ (m + k))
      have hf : Tendsto f (𝓝[≠] 0) (𝓝 (0, 0)) := by
        have hc : Continuous f := by fun_prop
        have h0 : f 0 = (0, 0) := by
          simp only [f, zero_pow (by omega : k ≠ 0), zero_pow (by omega : m + k ≠ 0)]
        rw [← h0]
        exact (hc.tendsto 0).mono_left nhdsWithin_le_nhds
      apply mem_closure_of_tendsto hf
      apply eventually_nhdsWithin_of_forall
      intro t ht
      refine ⟨(t ^ m, t ^ (m + k)), ⟨pow_ne_zero _ ht, by ring⟩, ?_⟩
      simp only [f, Prod.mk.injEq, and_true]
      rw [pow_add, mul_div_cancel_left₀ _ (pow_ne_zero _ (show t ≠ 0 from ht))]
    · have ha : a ≠ 0 := by
        intro ha
        rw [ha, zero_pow (by omega)] at hab
        exact hb (pow_eq_zero_iff (by omega) |>.mp hab)
      apply subset_closure
      refine ⟨(b / a, b), ⟨div_ne_zero hb ha, ?_⟩, ?_⟩
      · simp only
        rw [div_pow, ← hab, pow_add]
        field_simp
      · simp only [Prod.mk.injEq, and_true]
        field_simp
