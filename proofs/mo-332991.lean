import OMAStatements.S_mo_332991
open OMA.S_mo_332991
namespace OMAAux_S_mo_332991

theorem main_aux : ∀ (d n : ℕ),
    (∃ q : Fin n → Fin d → EuclideanSpace ℝ (Fin d),
      ∀ v v' : Fin n → EuclideanSpace ℝ (Fin d),
        (∀ i l, inner ℝ (q i l) (v' i) = inner ℝ (q i l) (v i)) → v' = v) ∧
    (∀ k : Fin n → ℕ, (∑ i, k i) < n * d →
      ∀ q : (i : Fin n) → Fin (k i) → EuclideanSpace ℝ (Fin d),
      ∃ i : Fin n, ∃ W : Submodule ℝ (EuclideanSpace ℝ (Fin d)), W ≠ ⊤ ∧
      ∃ R : EuclideanSpace ℝ (Fin d) ≃ₗᵢ[ℝ] EuclideanSpace ℝ (Fin d),
        ∀ v : Fin n → EuclideanSpace ℝ (Fin d), (∀ j, ‖v j‖ = 1) → Function.Injective v →
          v i ∉ W → (∀ j, j ≠ i → v j ≠ R (v i)) →
          ∃ v' : Fin n → EuclideanSpace ℝ (Fin d), (∀ j, ‖v' j‖ = 1) ∧ Function.Injective v' ∧
            v' ≠ v ∧ ∀ j (l : Fin (k j)), inner ℝ (q j l) (v' j) = inner ℝ (q j l) (v j))  := by
  intro d n
  constructor
  · refine ⟨fun _ l => EuclideanSpace.single l 1, ?_⟩
    intro v v' h
    funext i
    ext l
    have := h i l
    simpa [EuclideanSpace.inner_single_left] using this
  · intro k hk q
    have : ∃ i, k i < d := by
      by_contra hc
      push Not at hc
      have : ∑ _i : Fin n, d ≤ ∑ i, k i := Finset.sum_le_sum (fun i _ => hc i)
      simp at this
      omega
    obtain ⟨i, hi⟩ := this
    let S : Submodule ℝ (EuclideanSpace ℝ (Fin d)) := Submodule.span ℝ (Set.range (q i))
    have hS : S ≠ ⊤ := by
      intro h
      have h1 := finrank_range_le_card (R := ℝ) (q i)
      rw [Set.finrank] at h1
      change Module.finrank ℝ S ≤ _ at h1
      rw [h, finrank_top, finrank_euclideanSpace_fin, Fintype.card_fin] at h1
      omega
    have : Sᗮ ≠ ⊥ := by
      intro h
      exact hS (Submodule.orthogonal_eq_bot_iff.mp h)
    obtain ⟨u, hu, hu0⟩ := Submodule.exists_mem_ne_zero_of_ne_bot this
    refine ⟨i, (ℝ ∙ u)ᗮ, ?_, ((ℝ ∙ u)ᗮ).reflection, ?_⟩
    · intro h
      have : u ∈ (ℝ ∙ u)ᗮ := by rw [h]; trivial
      rw [Submodule.mem_orthogonal_singleton_iff_inner_right, inner_self_eq_zero] at this
      exact hu0 this
    intro v hv hinj hW hR
    set R := ((ℝ ∙ u)ᗮ).reflection with hRd
    have hne : R (v i) ≠ v i := by
      intro h
      exact hW ((Submodule.reflection_eq_self_iff _).mp h)
    have hq : ∀ l, inner ℝ (q i l) (R (v i)) = inner ℝ (q i l) (v i) := by
      intro l
      have h1 : q i l ∈ (ℝ ∙ u)ᗮ := by
        rw [Submodule.mem_orthogonal_singleton_iff_inner_right, real_inner_comm]
        have hm : q i l ∈ S := Submodule.subset_span (Set.mem_range_self l)
        exact Submodule.inner_right_of_mem_orthogonal hm hu
      have h2 : R (q i l) = q i l := Submodule.reflection_mem_subspace_eq_self h1
      conv_lhs => rw [← h2]
      exact R.inner_map_map _ _
    refine ⟨Function.update v i (R (v i)), ?_, ?_, ?_, ?_⟩
    · intro j
      by_cases hj : j = i
      · subst hj
        rw [Function.update_self, R.norm_map, hv]
      · rw [Function.update_of_ne hj, hv]
    · intro a b hab
      by_cases ha : a = i
      · by_cases hb : b = i
        · rw [ha, hb]
        · rw [ha, Function.update_self, Function.update_of_ne hb] at hab
          exact absurd hab.symm (hR b hb)
      · by_cases hb : b = i
        · rw [hb, Function.update_self, Function.update_of_ne ha] at hab
          exact absurd hab (hR a ha)
        · rw [Function.update_of_ne ha, Function.update_of_ne hb] at hab
          exact hinj hab
    · intro h
      have := congrFun h i
      rw [Function.update_self] at this
      exact hne this
    · intro j l
      by_cases hj : j = i
      · subst hj
        rw [Function.update_self]
        exact hq l
      · rw [Function.update_of_ne hj]
end OMAAux_S_mo_332991

theorem OMA.solution : type_of% @OMA.S_mo_332991.main := by exact @OMAAux_S_mo_332991.main_aux
