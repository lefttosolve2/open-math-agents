import OMAStatements.S_mo_332991
import Mathlib

theorem OMA.solution : type_of% @OMA.S_mo_332991.main := by
  intro d n
  constructor
  · refine ⟨fun _ l => EuclideanSpace.single l (1:ℝ), ?_⟩
    intro v v' h
    funext i
    ext l
    have h1 := h i l
    simpa [EuclideanSpace.inner_single_left] using h1
  · intro k hk q
    obtain ⟨i, -, hi⟩ : ∃ i ∈ Finset.univ, k i < d := by
      apply Finset.exists_lt_of_sum_lt
      simpa [mul_comm] using hk
    obtain ⟨K, hKdef⟩ : ∃ K : Submodule ℝ (EuclideanSpace ℝ (Fin d)),
        K = Submodule.span ℝ (Set.range (q i)) := ⟨_, rfl⟩
    have hK : K ≠ ⊤ := by
      intro hK
      have h1 : Module.finrank ℝ K ≤ k i := by
        have h2 := finrank_range_le_card (R := ℝ) (q i)
        rw [hKdef]
        simpa [Set.finrank] using h2
      rw [hK, finrank_top, finrank_euclideanSpace_fin] at h1
      omega
    have hq : ∀ l : Fin (k i), K.reflection (q i l) = q i l := by
      intro l
      apply Submodule.reflection_mem_subspace_eq_self
      rw [hKdef]
      exact Submodule.subset_span ⟨l, rfl⟩
    refine ⟨i, K, hK, K.reflection, ?_⟩
    intro v hv hinj hvi hne
    have key : ∀ l : Fin (k i), inner ℝ (q i l) (K.reflection (v i)) = inner ℝ (q i l) (v i) := by
      intro l
      conv_lhs => rw [← hq l]
      exact LinearIsometryEquiv.inner_map_map _ _ _
    refine ⟨Function.update v i (K.reflection (v i)), ?_, ?_, ?_, ?_⟩
    · intro j
      by_cases hj : j = i
      · rw [hj, Function.update_self, LinearIsometryEquiv.norm_map]
        exact hv i
      · rw [Function.update_of_ne hj]
        exact hv j
    · intro a b hab
      by_cases ha : a = i <;> by_cases hb : b = i
      · rw [ha, hb]
      · rw [ha, Function.update_self, Function.update_of_ne hb] at hab
        exact absurd hab.symm (hne b hb)
      · rw [hb, Function.update_self, Function.update_of_ne ha] at hab
        exact absurd hab (hne a ha)
      · rw [Function.update_of_ne ha, Function.update_of_ne hb] at hab
        exact hinj hab
    · intro h
      have h1 := congrFun h i
      rw [Function.update_self] at h1
      exact hvi ((Submodule.reflection_eq_self_iff _).mp h1)
    · intro j l
      by_cases hj : j = i
      · subst hj
        rw [Function.update_self]
        exact key l
      · rw [Function.update_of_ne hj]
