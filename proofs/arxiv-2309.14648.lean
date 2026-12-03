import OMAStatements.S_arxiv_2309_14648
import Mathlib

/-!
The sup norm on `Fin (nₓ + 1) → ℝ` is attained at some coordinate. On `W = Fin n_z → ℝ` take
`J w` the least coordinate where `‖γ *ᵥ w‖` is attained: each fibre of `J` is a Boolean
combination of measurable sets, so `J` is measurable. The sign `B w` of the attained coordinate is
measurable too, and `b = B ∘ z`, `j = J ∘ z` are measurable for the comap sigma algebra.
-/

open scoped Matrix in
theorem OMA.solution : type_of% @OMA.S_arxiv_2309_14648.main := by
  intro Ω nₓ n_z γ z
  classical
  have hJex : ∀ g : (Fin n_z → ℝ) → (Fin (nₓ + 1) → ℝ), Measurable g →
      ∃ J : (Fin n_z → ℝ) → Fin (nₓ + 1), Measurable J ∧ ∀ w, ‖g w‖ = ‖g w (J w)‖ := by
    intro g hg
    obtain ⟨S, hS⟩ : ∃ S : (Fin n_z → ℝ) → Finset (Fin (nₓ + 1)),
        ∀ w k, k ∈ S w ↔ ‖g w‖ = ‖g w k‖ :=
      ⟨fun w => Finset.univ.filter (fun k => ‖g w‖ = ‖g w k‖), fun w k => by simp⟩
    have hex : ∀ w, (S w).Nonempty := by
      intro w
      obtain ⟨k, hk⟩ := Finite.exists_max (fun i => ‖g w i‖)
      exact ⟨k, (hS w k).2 (le_antisymm ((pi_norm_le_iff_of_nonneg (norm_nonneg _)).2 hk)
        (norm_le_pi_norm _ k))⟩
    have hP : ∀ i : Fin (nₓ + 1), Measurable (fun w => ‖g w‖ = ‖g w i‖) := fun i =>
      measurableSet_setOfPred.1 (measurableSet_eq_fun hg.norm ((measurable_pi_apply i).comp hg).norm)
    refine ⟨fun w => (S w).min' (hex w), ?_, fun w => (hS w _).1 (Finset.min'_mem _ _)⟩
    apply measurable_to_countable'
    intro k
    have hset : (fun w => (S w).min' (hex w)) ⁻¹' {k}
        = {w | ‖g w‖ = ‖g w k‖ ∧ ∀ i, i < k → ¬ ‖g w‖ = ‖g w i‖} := by
      ext w
      simp only [Set.mem_preimage, Set.mem_singleton_iff, Set.mem_ofPred_eq]
      constructor
      · rintro rfl
        refine ⟨(hS w _).1 (Finset.min'_mem _ _), fun i hi h => ?_⟩
        exact absurd (Finset.min'_le _ i ((hS w i).2 h)) (not_le.2 hi)
      · rintro ⟨h1, h2⟩
        apply le_antisymm (Finset.min'_le _ k ((hS w k).2 h1))
        by_contra hlt
        exact h2 _ (not_le.1 hlt) ((hS w _).1 (Finset.min'_mem _ _))
    rw [hset]
    exact ((hP k).and (Measurable.forall fun i => measurable_const.imp (hP i).not)).setOf
  have hg : Measurable (fun w : Fin n_z → ℝ => γ *ᵥ w) :=
    (Continuous.matrix_mulVec continuous_const continuous_id).measurable
  obtain ⟨J, hJ, hJn⟩ := hJex (fun w => γ *ᵥ w) hg
  have hF : Measurable (fun w => (γ *ᵥ w) (J w)) := by
    have he : (fun w => (γ *ᵥ w) (J w)) = fun w => ∑ k, if J w = k then (γ *ᵥ w) k else 0 := by
      funext w
      rw [Finset.sum_ite_eq, if_pos (Finset.mem_univ _)]
    rw [he]
    exact Finset.measurable_sum _ (fun k _ => Measurable.ite (hJ (measurableSet_singleton k))
      ((measurable_pi_apply k).comp hg) measurable_const)
  refine ⟨fun ω => if 0 ≤ (γ *ᵥ z ω) (J (z ω)) then 1 else -1, fun ω => J (z ω), ?_,
    hJ.comp (comap_measurable z), fun ω => ?_⟩
  · exact (Measurable.ite (measurableSet_le measurable_const hF) measurable_const
      measurable_const).comp (comap_measurable z)
  · have h := hJn (z ω)
    rw [Real.norm_eq_abs] at h
    show ((if 0 ≤ (γ *ᵥ z ω) (J (z ω)) then (1 : ℝ) else -1) = -1 ∨
        (if 0 ≤ (γ *ᵥ z ω) (J (z ω)) then (1 : ℝ) else -1) = 1) ∧
      ‖γ *ᵥ z ω‖ = (if 0 ≤ (γ *ᵥ z ω) (J (z ω)) then (1 : ℝ) else -1) * (γ *ᵥ z ω) (J (z ω))
    split_ifs with h0
    · exact ⟨Or.inr rfl, by rw [h, abs_of_nonneg h0, one_mul]⟩
    · exact ⟨Or.inl rfl, by rw [h, abs_of_neg (not_le.1 h0)]; ring⟩
