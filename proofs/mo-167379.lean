import OMAStatements.S_mo_167379
open Matrix
open OMA.S_mo_167379
namespace OMAAux_S_mo_167379

theorem main_aux : ∀ (m n : ℕ) (M : Matrix (Fin m) (Fin n) ℝ)
    (edge : Fin m → Fin n → Prop),
    (∃ P : Matrix (Fin m) (Fin m) ℝ, IsUnit P ∧
      ∀ i j, edge i j ↔ (P * M) i j ≠ 0) ↔
    (∃ rows : Fin m → Fin n → ℝ,
      (∀ i j, edge i j ↔ rows i j ≠ 0) ∧
      Submodule.span ℝ (Set.range rows) = Submodule.span ℝ (Set.range M.row))  := by
  intro m n M edge
  constructor
  · rintro ⟨P, hP, h⟩
    refine ⟨(P * M).row, fun i j => h i j, ?_⟩
    have le : ∀ (A B : Matrix (Fin m) (Fin m) ℝ) (N : Matrix (Fin m) (Fin n) ℝ),
        Submodule.span ℝ (Set.range (B * N).row) ≤ Submodule.span ℝ (Set.range N.row) := by
      intro _ B N
      rw [Submodule.span_le]
      rintro _ ⟨i, rfl⟩
      have e : (B * N).row i = ∑ k, B i k • N.row k := by
        funext j
        simp [Matrix.row, Matrix.mul_apply, Finset.sum_apply]
      rw [e]
      exact Submodule.sum_mem _ fun k _ => Submodule.smul_mem _ _ (Submodule.subset_span ⟨k, rfl⟩)
    refine le_antisymm (le P P M) ?_
    obtain ⟨u, rfl⟩ := hP
    have := le (u : Matrix (Fin m) (Fin m) ℝ) ((u⁻¹ : (Matrix (Fin m) (Fin m) ℝ)ˣ) : Matrix (Fin m) (Fin m) ℝ)
      ((u : Matrix (Fin m) (Fin m) ℝ) * M)
    rwa [← Matrix.mul_assoc, Units.inv_mul, Matrix.one_mul] at this
  · rintro ⟨rows, pat, span⟩
    have swap : ∀ (φ ψ : (Fin m → ℝ) →ₗ[ℝ] (Fin n → ℝ)), LinearMap.range ψ = LinearMap.range φ →
        ∃ α : (Fin m → ℝ) ≃ₗ[ℝ] (Fin m → ℝ), ∀ c, φ (α c) = ψ c := by
      intro φ ψ hr
      obtain ⟨Cφ, hφ⟩ := Submodule.exists_isCompl (LinearMap.ker φ)
      obtain ⟨Cψ, hψ⟩ := Submodule.exists_isCompl (LinearMap.ker ψ)
      let eφ : Cφ ≃ₗ[ℝ] LinearMap.range φ :=
        (Submodule.quotientEquivOfIsCompl _ _ hφ).symm.trans φ.quotKerEquivRange
      let eψ : Cψ ≃ₗ[ℝ] LinearMap.range ψ :=
        (Submodule.quotientEquivOfIsCompl _ _ hψ).symm.trans ψ.quotKerEquivRange
      have vφ : ∀ x : Cφ, (eφ x : Fin n → ℝ) = φ x := fun x => by
        simp [eφ, LinearMap.quotKerEquivRange_apply_mk]
      have vψ : ∀ x : Cψ, (eψ x : Fin n → ℝ) = ψ x := fun x => by
        simp [eψ, LinearMap.quotKerEquivRange_apply_mk]
      let β : Cψ ≃ₗ[ℝ] Cφ := eψ.trans ((LinearEquiv.ofEq _ _ hr).trans eφ.symm)
      have dim : Module.finrank ℝ (LinearMap.ker ψ) = Module.finrank ℝ (LinearMap.ker φ) := by
        have h1 := LinearMap.finrank_range_add_finrank_ker φ
        have h2 := LinearMap.finrank_range_add_finrank_ker ψ
        rw [hr] at h2
        omega
      let γ : LinearMap.ker ψ ≃ₗ[ℝ] LinearMap.ker φ := LinearEquiv.ofFinrankEq _ _ dim
      let α : (Fin m → ℝ) ≃ₗ[ℝ] (Fin m → ℝ) :=
        (Submodule.prodEquivOfIsCompl _ _ hψ).symm.trans
          ((γ.prodCongr β).trans (Submodule.prodEquivOfIsCompl _ _ hφ))
      refine ⟨α, fun c => ?_⟩
      obtain ⟨⟨k, x⟩, rfl⟩ := (Submodule.prodEquivOfIsCompl _ _ hψ).surjective c
      have e : α (Submodule.prodEquivOfIsCompl _ _ hψ (k, x)) = (γ k : Fin m → ℝ) + (β x : Fin m → ℝ) := by
        simp only [α, LinearEquiv.trans_apply, LinearEquiv.symm_apply_apply, LinearEquiv.prodCongr_apply]
        rw [Submodule.coe_prodEquivOfIsCompl']
      rw [e, Submodule.coe_prodEquivOfIsCompl', map_add, map_add, LinearMap.mem_ker.mp (γ k).2,
        LinearMap.mem_ker.mp k.2, zero_add, zero_add, ← vφ]
      have h1 : eφ (β x) = LinearEquiv.ofEq _ _ hr (eψ x) := by
        simp only [β, LinearEquiv.trans_apply, LinearEquiv.apply_symm_apply]
      rw [h1]
      exact vψ x
    have rg : ∀ N : Matrix (Fin m) (Fin n) ℝ, LinearMap.range N.vecMulLinear = Submodule.span ℝ (Set.range N.row) :=
      fun N => range_vecMulLinear N
    obtain ⟨α, hα⟩ := swap M.vecMulLinear (Matrix.of rows).vecMulLinear (by
      rw [rg, rg]
      exact span)
    let P : Matrix (Fin m) (Fin m) ℝ := Matrix.of fun i => α (Pi.single i 1)
    have key : P * M = Matrix.of rows := by
      ext i j
      have h := congrFun (hα (Pi.single i 1)) j
      simp only [Matrix.vecMulLinear_apply, Matrix.single_one_vecMul] at h
      rw [Matrix.mul_apply]
      exact h
    refine ⟨P, ?_, fun i j => ?_⟩
    · apply Matrix.linearIndependent_rows_iff_isUnit.mp
      have : P.row = fun i => α (Pi.basisFun ℝ (Fin m) i) := by
        funext i
        rw [Pi.basisFun_apply]
        rfl
      rw [this]
      exact (Pi.basisFun ℝ (Fin m)).linearIndependent.map' α.toLinearMap α.ker
    · rw [key]
      exact pat i j
end OMAAux_S_mo_167379

theorem OMA.solution : type_of% @OMA.S_mo_167379.main := by exact @OMAAux_S_mo_167379.main_aux
