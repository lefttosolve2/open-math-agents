import OMAStatements.S_mo_42806

theorem OMA.solution : type_of% @OMA.S_mo_42806.main := by
  intro n C
  set W : Submodule ℝ (Fin n → ℝ) := Submodule.span ℝ (C : Set (Fin n → ℝ))
  set d : ℕ := Module.finrank ℝ W
  let S : Set W := {w : W | w.1 ∈ C}
  have hspanS : Submodule.span ℝ S = ⊤ := by
    apply Submodule.map_injective_of_injective W.injective_subtype
    rw [Submodule.map_span, Submodule.map_top, Submodule.range_subtype]
    have himg : W.subtype '' S = (C : Set (Fin n → ℝ)) := by
      ext y
      constructor
      · rintro ⟨w, hw, rfl⟩
        exact hw
      · intro hy
        exact ⟨⟨y, Submodule.subset_span hy⟩, hy, rfl⟩
    rw [himg]
  obtain ⟨b, hbS, hspanb, hlib⟩ := exists_linearIndependent ℝ S
  rw [hspanS] at hspanb
  let B0 : Module.Basis b ℝ W := Module.Basis.mk hlib (by rw [Subtype.range_coe]; exact hspanb.ge)
  have : Finite b := B0.finite_index_of_rank_lt_aleph0 (Module.rank_lt_aleph0 ℝ W)
  have : Fintype b := Fintype.ofFinite b
  have hcard : Fintype.card b = d := (Module.finrank_eq_card_basis B0).symm
  let e : Fin d ≃ b := (Fintype.equivFinOfCardEq hcard).symm
  let B : Module.Basis (Fin d) ℝ W := B0.reindex e.symm
  let M : (Fin d → C) → Matrix (Fin d) (Fin d) ℝ :=
    fun v i j => B.repr ⟨(v j).1, Submodule.subset_span (v j).2⟩ i
  let v₀ : Fin d → C := fun j => ⟨(e j).1.1, hbS (e j).2⟩
  have hMv₀ : M v₀ = 1 := by
    ext i j
    have hBj : (⟨(v₀ j).1, Submodule.subset_span (v₀ j).2⟩ : W) = B j := by
      apply Subtype.ext
      simp [v₀, B, B0, e]
    simp only [M, hBj, B.repr_self, Matrix.one_apply]
    by_cases h : i = j
    · subst h; simp
    · simp [h]
  have hne : (Finset.univ : Finset (Fin d → C)).Nonempty := ⟨v₀, Finset.mem_univ v₀⟩
  obtain ⟨v, _, hvmax⟩ := Finset.exists_max_image Finset.univ (fun u => |(M u).det|) hne
  have hdet_pos : 0 < |(M v).det| := by
    have h1 : |(M v₀).det| ≤ |(M v).det| := hvmax v₀ (Finset.mem_univ v₀)
    rw [hMv₀, Matrix.det_one, abs_one] at h1
    linarith
  have hdet_ne : (M v).det ≠ 0 := abs_pos.mp hdet_pos
  let I : Finset (Fin n → ℝ) := Finset.univ.image (fun j : Fin d => (v j).1)
  refine ⟨I, Finset.image_subset_iff.mpr (fun j _ => (v j).2), ?_, ?_⟩
  · calc
      I.card ≤ (Finset.univ : Finset (Fin d)).card := Finset.card_image_le
      _ = d := Fintype.card_fin d
  · intro x x' α hα hI y hy
    let bvec : Fin d → ℝ := fun i => B.repr ⟨y, Submodule.subset_span hy⟩ i
    let c : Fin d → ℝ := ((M v).det)⁻¹ • (M v).cramer bvec
    have hmul : (M v).mulVec c = bvec := by
      simp only [c, Matrix.mulVec_smul, Matrix.mulVec_cramer]
      rw [smul_smul, inv_mul_cancel₀ hdet_ne, one_smul]
    have hy_eq : ∑ j : Fin d, c j • (v j).1 = y := by
      have hw_eq : ∑ j : Fin d, c j • (⟨(v j).1, Submodule.subset_span (v j).2⟩ : W) =
          ⟨y, Submodule.subset_span hy⟩ := by
        apply B.repr.injective
        ext i
        have hi := congr_fun hmul i
        simp only [Matrix.mulVec, dotProduct, M, bvec] at hi
        rw [map_sum, Finsupp.finsetSum_apply]
        simp_rw [map_smul, Finsupp.smul_apply, smul_eq_mul, mul_comm (c _)]
        exact hi
      simpa using congr_arg Subtype.val hw_eq
    have hc_le : ∀ j : Fin d, |c j| ≤ 1 := by
      intro j
      have hupd : (M v).updateCol j bvec = M (Function.update v j ⟨y, hy⟩) := by
        ext i k
        by_cases hk : k = j
        · subst hk; simp [Matrix.updateCol, M, bvec]
        · simp [Matrix.updateCol, M, hk]
      have hcj : c j = ((M v).det)⁻¹ * (M (Function.update v j ⟨y, hy⟩)).det := by
        simp only [c, Pi.smul_apply, smul_eq_mul, Matrix.cramer_apply, hupd]
      rw [hcj, abs_mul, abs_inv]
      have hle := hvmax (Function.update v j ⟨y, hy⟩) (Finset.mem_univ _)
      rw [inv_mul_le_iff₀ hdet_pos, mul_one]
      exact hle
    have hdot : y ⬝ᵥ x - y ⬝ᵥ x' = ∑ j : Fin d, c j * ((v j).1 ⬝ᵥ x - (v j).1 ⬝ᵥ x') := by
      rw [← dotProduct_sub, ← hy_eq, sum_dotProduct]
      refine Finset.sum_congr rfl fun j _ => ?_
      rw [smul_dotProduct, smul_eq_mul, dotProduct_sub]
    rw [hdot]
    calc
      |∑ j : Fin d, c j * ((v j).1 ⬝ᵥ x - (v j).1 ⬝ᵥ x')|
          ≤ ∑ j : Fin d, |c j * ((v j).1 ⬝ᵥ x - (v j).1 ⬝ᵥ x')| :=
        Finset.abs_sum_le_sum_abs _ _
      _ = ∑ j : Fin d, |c j| * |(v j).1 ⬝ᵥ x - (v j).1 ⬝ᵥ x'| := by
        simp_rw [abs_mul]
      _ ≤ ∑ _j : Fin d, (1 : ℝ) * α := by
        refine Finset.sum_le_sum fun j _ => ?_
        have hmem : (v j).1 ∈ I := Finset.mem_image_of_mem _ (Finset.mem_univ j)
        exact mul_le_mul (hc_le j) (hI _ hmem) (abs_nonneg _) zero_le_one
      _ = (d : ℝ) * α := by
        simp
