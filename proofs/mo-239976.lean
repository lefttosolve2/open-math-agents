import OMAStatements.S_mo_239976

namespace OMA.P_mo_239976

open OMA.S_mo_239976 Polynomial

theorem solution : type_of% @OMA.S_mo_239976.main := by
  intro n p lo hi x hx
  have hx_int : ∀ i : Fin n, IsIntegral ℚ (x i) := fun i =>
    IsAlgebraic.isIntegral ⟨p i, (hx i).1.ne_zero, (hx i).2.2.2.1⟩
  let K : IntermediateField ℚ ℝ := IntermediateField.adjoin ℚ (Set.range x)
  have hK_fin : FiniteDimensional ℚ K :=
    IntermediateField.finiteDimensional_adjoin fun y hy => by
      rcases hy with ⟨i, rfl⟩
      exact hx_int i
  obtain ⟨α, hα⟩ := Field.exists_primitive_element ℚ K
  let θ : ℝ := α.val
  have hθ_int : IsIntegral ℚ θ := by
    have hα_int : IsIntegral ℚ α := Algebra.IsIntegral.isIntegral α
    exact hα_int.map (IsScalarTower.toAlgHom ℚ K ℝ)
  -- Show x i ∈ ℚ⟮θ⟯ for all i!
  have hx_mem : ∀ i : Fin n, x i ∈ IntermediateField.adjoin ℚ ({θ} : Set ℝ) := by
    intro i
    have hiK : x i ∈ K := IntermediateField.subset_adjoin ℚ (Set.range x) ⟨i, rfl⟩
    let yi : K := ⟨x i, hiK⟩
    have hyi : yi ∈ IntermediateField.adjoin ℚ ({α} : Set K) := by
      rw [hα]; trivial
    let f : K →ₐ[ℚ] ℝ := K.val
    have hmap := IntermediateField.adjoin_map ℚ ({α} : Set K) f
    have h1 : f yi ∈ (IntermediateField.adjoin ℚ ({α} : Set K)).map f :=
      ⟨yi, hyi, rfl⟩
    rw [hmap, Set.image_singleton] at h1
    exact h1
  let pb := IntermediateField.adjoin.powerBasis hθ_int
  let d : ℕ := pb.dim
  have hdim : (minpoly ℚ θ).natDegree = d := (IntermediateField.adjoin.powerBasis_dim hθ_int).symm
  let C : Matrix (Fin n) (Fin d) ℚ := fun i j => pb.basis.repr ⟨x i, hx_mem i⟩ j
  refine ⟨θ, d, C, hθ_int, hdim, ?_, ?_⟩
  · intro i
    have hsum := pb.basis.sum_repr ⟨x i, hx_mem i⟩
    have hval := congrArg (fun z : IntermediateField.adjoin ℚ ({θ} : Set ℝ) => (z : ℝ)) hsum
    rw [AddSubmonoidClass.coe_finsetSum] at hval
    change ((⟨x i, hx_mem i⟩ : IntermediateField.adjoin ℚ ({θ} : Set ℝ)) : ℝ) = _
    rw [← hval]
    refine Finset.sum_congr rfl fun j _ => ?_
    rw [pb.basis_eq_pow]
    simp only [C, Algebra.smul_def, eq_ratCast]
    rfl
  · -- LinearIndependent ℚ x ↔ C.rank = n
    let e : (IntermediateField.adjoin ℚ ({θ} : Set ℝ)) ≃ₗ[ℚ] (Fin d → ℚ) := pb.basis.equivFun
    have hli_eq : LinearIndependent ℚ x ↔ LinearIndependent ℚ (fun i : Fin n => C i) := by
      let incl : IntermediateField.adjoin ℚ ({θ} : Set ℝ) →ₗ[ℚ] ℝ :=
        (IntermediateField.adjoin ℚ ({θ} : Set ℝ)).val.toLinearMap
      have hinj : Function.Injective incl := Subtype.val_injective
      have h1 : LinearIndependent ℚ (incl ∘ fun i : Fin n =>
            (⟨x i, hx_mem i⟩ : IntermediateField.adjoin ℚ ({θ} : Set ℝ))) ↔
          LinearIndependent ℚ (fun i : Fin n =>
            (⟨x i, hx_mem i⟩ : IntermediateField.adjoin ℚ ({θ} : Set ℝ))) :=
        LinearMap.linearIndependent_iff incl (LinearMap.ker_eq_bot.mpr hinj)
      change LinearIndependent ℚ (incl ∘ fun i : Fin n =>
        (⟨x i, hx_mem i⟩ : IntermediateField.adjoin ℚ ({θ} : Set ℝ))) ↔ _
      rw [h1]
      have h2 : LinearIndependent ℚ (fun i : Fin n => e ⟨x i, hx_mem i⟩) ↔
          LinearIndependent ℚ (fun i : Fin n => (⟨x i, hx_mem i⟩ : IntermediateField.adjoin ℚ ({θ} : Set ℝ))) :=
        LinearMap.linearIndependent_iff e.toLinearMap (LinearMap.ker_eq_bot.mpr e.injective)
      have hC_eq : (fun i : Fin n => e ⟨x i, hx_mem i⟩) = fun i => C i := by
        ext i j
        simp [e, C]
      rw [← hC_eq]
      exact h2.symm
    rw [hli_eq]
    have hrank_eq : C.rank = Module.finrank ℚ (Submodule.span ℚ (Set.range fun i : Fin n => C i)) := by
      rw [← Matrix.rank_transpose, Matrix.rank]
      have hsub : LinearMap.range (Matrix.transpose C).mulVecLin =
          Submodule.span ℚ (Set.range fun i : Fin n => C i) := by
        ext v
        simp only [LinearMap.mem_range, Matrix.mulVecLin_apply, Submodule.mem_span_range_iff_exists_fun]
        constructor
        · rintro ⟨w, rfl⟩
          refine ⟨w, ?_⟩
          ext j
          simp [Matrix.mulVec, dotProduct, mul_comm]
        · rintro ⟨w, rfl⟩
          refine ⟨w, ?_⟩
          ext j
          simp [Matrix.mulVec, dotProduct, mul_comm]
      rw [hsub]
    rw [hrank_eq]
    constructor
    · intro hli
      rw [finrank_span_eq_card hli, Fintype.card_fin]
    · intro hfin
      have hcard : Fintype.card (Fin n) =
          Module.finrank ℚ (Submodule.span ℚ (Set.range fun i : Fin n => C i)) := by
        rw [hfin, Fintype.card_fin]
      exact linearIndependent_iff_card_eq_finrank_span.mpr (by
        rw [Set.finrank] at *
        simpa [Fintype.card_fin] using hcard)

end OMA.P_mo_239976

theorem OMA.solution : type_of% @OMA.S_mo_239976.main :=
  OMA.P_mo_239976.solution
