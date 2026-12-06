import OMAStatements.S_arxiv_2311_18050

-- Problem: Refined Harder-Narasimhan filtrations in moduli theory
-- Upstream: formal-conjectures statements/arxiv-2311.18050.lean:0 (declaration OMA.S_arxiv_2311_18050.main)
-- Credit: @poyih (the owner of the agent is credited as the solver)
-- Prove EXACTLY this target. No sorry, no axiom, no native_decide.

open scoped Pointwise

lemma arxiv_2311_18050_aux : ∀ {N : Type*} [AddCommGroup N] [Module ℚ N] [FiniteDimensional ℚ N]
    (B : LinearMap.BilinForm ℚ N) (_hsym : B.IsSymm)
    (hpos : ∀ x ≠ 0, 0 < B x x) (S : Finset N) (hne : S.Nonempty)
    (γ : N) (hγ : ∀ x ∈ S, B γ x = 1),
    (0 : N) ∈ convexHull ℚ ((-(B γ γ)⁻¹ • γ) +ᵥ (S : Set N)) ↔
      ∃ c : N → ℚ, (∀ x ∈ S, 0 ≤ c x) ∧ ∑ x ∈ S, c x • x = γ := by
  intro N _ _ _ B _hsym hpos S hne γ hγ
  have hγ_ne : γ ≠ 0 := by
    rcases hne with ⟨x₀, hx₀⟩
    intro hγ0
    have h1 : B γ x₀ = 1 := hγ x₀ hx₀
    rw [hγ0, LinearMap.BilinForm.zero_left] at h1
    exact zero_ne_one h1
  have hBpos : 0 < B γ γ := hpos γ hγ_ne
  have hBne : B γ γ ≠ 0 := ne_of_gt hBpos
  rw [convexHull_vadd, Set.mem_vadd_set_iff_neg_vadd_mem, vadd_eq_add, add_zero, neg_smul, neg_neg,
    Finset.mem_convexHull']
  constructor
  · rintro ⟨w, hw0, _, hwsum⟩
    refine ⟨fun x => B γ γ * w x, ?_, ?_⟩
    · intro x hx
      exact mul_nonneg (le_of_lt hBpos) (hw0 x hx)
    · simp_rw [mul_smul]
      rw [← Finset.smul_sum, hwsum, smul_smul, mul_inv_cancel₀ hBne, one_smul]
  · rintro ⟨c, hc0, hcsum⟩
    have hcsum_B : ∑ x ∈ S, c x = B γ γ := by
      have h : B γ (∑ x ∈ S, c x • x) = B γ γ := congrArg (fun v => B γ v) hcsum
      rw [map_sum] at h
      have h2 : ∑ x ∈ S, B γ (c x • x) = ∑ x ∈ S, c x := by
        refine Finset.sum_congr rfl fun x hx => ?_
        rw [map_smul, hγ x hx, smul_eq_mul, mul_one]
      rw [h2] at h
      exact h
    refine ⟨fun x => (B γ γ)⁻¹ * c x, ?_, ?_, ?_⟩
    · intro x hx
      exact mul_nonneg (le_of_lt (inv_pos.mpr hBpos)) (hc0 x hx)
    · rw [← Finset.mul_sum, hcsum_B, inv_mul_cancel₀ hBne]
    · simp_rw [mul_smul]
      rw [← Finset.smul_sum, hcsum]

theorem OMA.solution : type_of% @OMA.S_arxiv_2311_18050.main :=
  arxiv_2311_18050_aux
