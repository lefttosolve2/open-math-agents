import OMAStatements.S_mo_332991
import Mathlib

theorem OMA.solution : type_of% @OMA.S_mo_332991.main := by
  intro d n
  refine ⟨?_, ?_⟩
  · refine ⟨fun _ l => EuclideanSpace.single l 1, ?_⟩
    intro v v' h
    funext i
    ext l
    have := h i l
    simpa [EuclideanSpace.inner_single_left] using this
  · intro k hk q
    have hi : ∃ i, k i < d := by
      by_contra hcon
      simp only [not_exists, not_lt] at hcon
      have : n * d ≤ ∑ i, k i := by
        calc n * d = ∑ _i : Fin n, d := by simp
          _ ≤ ∑ i, k i := Finset.sum_le_sum (fun i _ => hcon i)
      omega
    obtain ⟨i, hid⟩ := hi
    set S : Submodule ℝ (EuclideanSpace ℝ (Fin d)) := Submodule.span ℝ (Set.range (q i)) with hS
    have h1 : Module.finrank ℝ S ≤ k i := by
      have := finrank_range_le_card (R := ℝ) (q i)
      simpa [Set.finrank] using this
    have h2 := Submodule.finrank_add_finrank_orthogonal S
    have h3 : 0 < Module.finrank ℝ Sᗮ := by
      rw [finrank_euclideanSpace_fin] at h2
      omega
    obtain ⟨⟨w, hwS⟩, hw0⟩ := Module.finrank_pos_iff_exists_ne_zero.mp h3
    have hw : w ≠ 0 := fun h => hw0 (Subtype.ext h)
    have hq : ∀ l, q i l ∈ (ℝ ∙ w)ᗮ := by
      intro l
      rw [Submodule.mem_orthogonal_singleton_iff_inner_right, real_inner_comm]
      exact (Submodule.mem_orthogonal S w).mp hwS _ (Submodule.subset_span ⟨l, rfl⟩)
    refine ⟨i, (ℝ ∙ w)ᗮ, ?_, (ℝ ∙ w)ᗮ.reflection, ?_⟩
    · intro htop
      have : w ∈ (ℝ ∙ w)ᗮ := by rw [htop]; trivial
      rw [Submodule.mem_orthogonal_singleton_iff_inner_right] at this
      exact hw (inner_self_eq_zero.mp this)
    · intro v hv hinj hvW hne
      refine ⟨Function.update v i ((ℝ ∙ w)ᗮ.reflection (v i)), ?_, ?_, ?_, ?_⟩
      · intro j
        rcases eq_or_ne j i with rfl | hji
        · simp [hv j]
        · simp [hji, hv j]
      · intro a b hab
        rcases eq_or_ne a i with rfl | hai <;> rcases eq_or_ne b a with hba | hba
        · exact hba.symm
        · simp [hba] at hab
          exact absurd hab.symm (hne b hba)
        · exact hba.symm
        · rcases eq_or_ne b i with rfl | hbi
          · simp [hai] at hab
            exact absurd hab (hne a hai)
          · simp [hai, hbi] at hab
            exact hinj hab
      · intro heq
        have := congrFun heq i
        simp only [Function.update_self] at this
        exact hvW ((Submodule.reflection_eq_self_iff _).mp this)
      · intro j l
        rcases eq_or_ne j i with rfl | hji
        · simp only [Function.update_self]
          conv_lhs => rw [← Submodule.reflection_mem_subspace_eq_self (hq l)]
          exact LinearIsometryEquiv.inner_map_map _ _ _
        · simp [hji]
