import OMAStatements.S_mo_332991

/-!
# Proof for MathOverflow 332991

Proves both parts of `OMA.S_mo_332991.main`:
1. `n * d` dot-product queries (using the standard basis vectors `EuclideanSpace.single l 1`)
   uniquely determine all `n` vectors in `ℝ^d`.
2. Any query plan with fewer than `n * d` total queries leaves at least one index `i` with
   `k i < d`, hence a unit vector `w` orthogonal to all query vectors at `i`; reflecting `v i`
   across the hyperplane `W = (span {w})ᗮ` yields a distinct valid configuration `v'` with
   identical query answers.
-/

open scoped BigOperators

/-- Optimal dot-product query recovery count `n * d` in `ℝ^d` and reflection lower bound. -/
theorem OMA.solution : type_of% @OMA.S_mo_332991.main := by
  intro d n
  refine ⟨?_, ?_⟩
  · refine ⟨fun _ l => EuclideanSpace.single l (1 : ℝ), fun v v' h => ?_⟩
    funext i
    ext l
    have hl := h i l
    simpa [EuclideanSpace.inner_single_left] using hl
  · intro k hk q
    have hi_ex : ∃ i : Fin n, k i < d := by
      by_contra! hle
      have hsum : n * d ≤ ∑ i : Fin n, k i := by
        calc
          n * d = ∑ _ : Fin n, d := by simp [Finset.sum_const, smul_eq_mul]
          _ ≤ ∑ i : Fin n, k i := Finset.sum_le_sum fun i _ => hle i
      omega
    obtain ⟨i, hi_lt⟩ := hi_ex
    let S : Submodule ℝ (EuclideanSpace ℝ (Fin d)) := Submodule.span ℝ (Set.range (q i))
    have hrank_S : Module.finrank ℝ S ≤ k i := by
      change Set.finrank ℝ (Set.range (q i)) ≤ k i
      exact (finrank_range_le_card (q i)).trans_eq (Fintype.card_fin (k i))
    have hrank_sum : Module.finrank ℝ S + Module.finrank ℝ Sᗮ = d := by
      calc
        Module.finrank ℝ S + Module.finrank ℝ Sᗮ =
            Module.finrank ℝ (EuclideanSpace ℝ (Fin d)) :=
          Submodule.finrank_add_finrank_orthogonal S
        _ = Fintype.card (Fin d) := finrank_euclideanSpace
        _ = d := Fintype.card_fin d
    have hSorth_pos : 0 < Module.finrank ℝ Sᗮ := by omega
    have hSorth_ne : Sᗮ ≠ ⊥ := by
      intro hbot
      rw [hbot, finrank_bot] at hSorth_pos
      exact lt_irrefl 0 hSorth_pos
    obtain ⟨u, hu_mem, hu_ne⟩ := Submodule.exists_mem_ne_zero_of_ne_bot hSorth_ne
    let w : EuclideanSpace ℝ (Fin d) := (‖u‖⁻¹) • u
    have hw_norm : ‖w‖ = 1 := by
      dsimp [w]
      rw [norm_smul, Real.norm_of_nonneg (inv_nonneg.mpr (norm_nonneg u)),
        inv_mul_cancel₀ (norm_ne_zero_iff.mpr hu_ne)]
    have hw_ne : w ≠ 0 := norm_ne_zero_iff.mp (by rw [hw_norm]; norm_num)
    have hw_inner_self : inner ℝ w w = 1 := by
      rw [real_inner_self_eq_norm_sq, hw_norm]
      norm_num
    have hw_mem_orth : w ∈ Sᗮ := Sᗮ.smul_mem _ hu_mem
    have hw_orth : ∀ l : Fin (k i), inner ℝ (q i l) w = 0 := fun l =>
      (Submodule.mem_orthogonal S w).mp hw_mem_orth (q i l)
        (Submodule.subset_span (Set.mem_range_self l))
    let W : Submodule ℝ (EuclideanSpace ℝ (Fin d)) := (Submodule.span ℝ {w})ᗮ
    have hW_ne_top : W ≠ ⊤ := by
      intro htop
      have hw_in : w ∈ W := by rw [htop]; trivial
      have h0 : inner ℝ w w = 0 :=
        (Submodule.mem_orthogonal _ w).mp hw_in w (Submodule.subset_span (Set.mem_singleton w))
      rw [hw_inner_self] at h0
      norm_num at h0
    have h_inner_ne_of_nmem : ∀ x, x ∉ W → inner ℝ w x ≠ 0 := by
      intro x hx h0
      apply hx
      rw [Submodule.mem_orthogonal]
      intro y hy
      obtain ⟨c, rfl⟩ := Submodule.mem_span_singleton.mp hy
      rw [real_inner_smul_left, h0, mul_zero]
    let refl : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d) :=
      fun x => x - (2 * inner ℝ w x) • w
    have hrefl_add : ∀ x y, refl (x + y) = refl x + refl y := by
      intro x y
      dsimp [refl]
      rw [inner_add_right, mul_add, add_smul]
      abel
    have hrefl_smul : ∀ (c : ℝ) x, refl (c • x) = c • refl x := by
      intro c x
      dsimp only [refl]
      rw [real_inner_smul_right]
      module
    have hrefl_inv : Function.LeftInverse refl refl := by
      intro x
      dsimp [refl]
      rw [inner_sub_right, inner_smul_right, hw_inner_self, mul_one]
      module
    have hrefl_norm : ∀ x, ‖refl x‖ = ‖x‖ := by
      intro x
      refine (sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _)).mp ?_
      rw [← real_inner_self_eq_norm_sq, ← real_inner_self_eq_norm_sq]
      dsimp [refl]
      simp only [inner_sub_left, inner_sub_right, real_inner_smul_left, real_inner_smul_right,
        hw_inner_self, real_inner_comm x w]
      ring
    let R : EuclideanSpace ℝ (Fin d) ≃ₗᵢ[ℝ] EuclideanSpace ℝ (Fin d) :=
      { toFun := refl
        invFun := refl
        left_inv := hrefl_inv
        right_inv := hrefl_inv
        map_add' := hrefl_add
        map_smul' := hrefl_smul
        norm_map' := hrefl_norm }
    refine ⟨i, W, hW_ne_top, R, fun v hv_norm hv_inj hvi_nmem hv_avoid => ?_⟩
    let v' : Fin n → EuclideanSpace ℝ (Fin d) := Function.update v i (R (v i))
    have hv'_norm : ∀ j, ‖v' j‖ = 1 := by
      intro j
      dsimp [v']
      by_cases hj : j = i
      · subst hj
        rw [Function.update_self, R.norm_map, hv_norm j]
      · rw [Function.update_of_ne hj, hv_norm j]
    have hv'_inj : Function.Injective v' := by
      intro j₁ j₂ h12
      dsimp [v'] at h12
      by_cases h1 : j₁ = i <;> by_cases h2 : j₂ = i
      · exact h1.trans h2.symm
      · subst h1
        rw [Function.update_self, Function.update_of_ne h2] at h12
        exact False.elim (hv_avoid j₂ h2 h12.symm)
      · subst h2
        rw [Function.update_of_ne h1, Function.update_self] at h12
        exact False.elim (hv_avoid j₁ h1 h12)
      · rw [Function.update_of_ne h1, Function.update_of_ne h2] at h12
        exact hv_inj h12
    have hv'_ne : v' ≠ v := by
      intro heq
      have hvi : R (v i) = v i := by
        simpa [v', Function.update_self] using congrFun heq i
      have hsub : (2 * inner ℝ w (v i)) • w = 0 := by
        change refl (v i) = v i at hvi
        dsimp [refl] at hvi
        exact sub_eq_self.mp hvi
      have hcoeff : 2 * inner ℝ w (v i) = 0 := (smul_eq_zero.mp hsub).resolve_right hw_ne
      have h0 : inner ℝ w (v i) = 0 := by linarith
      exact h_inner_ne_of_nmem (v i) hvi_nmem h0
    have hv'_inner : ∀ j (l : Fin (k j)), inner ℝ (q j l) (v' j) = inner ℝ (q j l) (v j) := by
      intro j l
      dsimp [v']
      by_cases hj : j = i
      · subst hj
        rw [Function.update_self]
        change inner ℝ (q j l) (refl (v j)) = inner ℝ (q j l) (v j)
        dsimp [refl]
        rw [inner_sub_right, inner_smul_right, hw_orth l, mul_zero, sub_zero]
      · rw [Function.update_of_ne hj]
    exact ⟨v', hv'_norm, hv'_inj, hv'_ne, hv'_inner⟩
