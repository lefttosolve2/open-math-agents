import Mathlib

/-!
# Decomposing Schur functor applied to a tensor product

Source: https://mathoverflow.net/questions/338767
Credit: @kent234535

For a positive integer `m` and any complex vector space `W`, let
`λ = (2, 2, ..., 2, 1)` be the partition of `2m - 1` with `m` parts
(`m - 1` parts equal to `2` and one part equal to `1`). Acting by
`SL(2m - 1, ℂ)` on the first factor of `ℂ^{2m - 1} ⊗ W`, the
`SL(2m - 1, ℂ)`-invariant subspace of the Schur functor
`S^λ(ℂ^{2m - 1} ⊗ W)` is naturally isomorphic to `S^{m, m - 1}(W)`
(with `(1, 0)` interpreted as `(1)` when `m = 1`).
-/

namespace OMA.S_mo_338767

open scoped TensorProduct

/-- The row lengths `(2, ..., 2, 1)` with `m` parts (for `m ≥ 1`). -/
def leftPartition (m : ℕ) : List ℕ :=
  List.replicate (m - 1) 2 ++ if m = 0 then [] else [1]

/-- The transpose row lengths `(m, m - 1)` (or `[1]` when `m = 1`). -/
def rightPartition (m : ℕ) : List ℕ :=
  if m ≤ 1 then (if m = 0 then [] else [1]) else [m, m - 1]

/-- The Young diagram of shape `(2, ..., 2, 1)` with `m` rows. -/
def leftDiagram (m : ℕ) : YoungDiagram :=
  YoungDiagram.ofRowLens (leftPartition m) (by
    unfold leftPartition
    split_ifs with hm
    · simp [hm, List.sortedGE_iff_pairwise]
    · rw [List.sortedGE_iff_pairwise, List.pairwise_append]
      refine ⟨List.pairwise_replicate.mpr (Or.inr le_rfl),
        List.pairwise_singleton _ _, ?_⟩
      intro a ha b hb
      rw [List.mem_replicate] at ha
      rw [List.mem_singleton] at hb
      omega)

/-- The Young diagram of shape `(m, m - 1)` (with trailing zero omitted when `m = 1`). -/
def rightDiagram (m : ℕ) : YoungDiagram :=
  YoungDiagram.ofRowLens (rightPartition m) (by
    unfold rightPartition
    split_ifs with h1 h0 <;> simp [List.sortedGE_iff_pairwise])

/-- Cell permutations preserving each row of `μ`. -/
def rowStab (μ : YoungDiagram) : Subgroup (Equiv.Perm μ.cells) where
  carrier := { σ | ∀ c : μ.cells, (σ c).1.1 = c.1.1 }
  mul_mem' {a b} ha hb c := (ha (b c)).trans (hb c)
  one_mem' _ := rfl
  inv_mem' {σ} h c := by simpa using (h (σ⁻¹ c)).symm

/-- Cell permutations preserving each column of `μ`. -/
def colStab (μ : YoungDiagram) : Subgroup (Equiv.Perm μ.cells) where
  carrier := { σ | ∀ c : μ.cells, (σ c).1.2 = c.1.2 }
  mul_mem' {a b} ha hb c := (ha (b c)).trans (hb c)
  one_mem' _ := rfl
  inv_mem' {σ} h c := by simpa using (h (σ⁻¹ c)).symm

/-- Permutation action of `Equiv.Perm μ.cells` on `⨂[ℂ] _ : μ.cells, U`. -/
noncomputable def permAction (μ : YoungDiagram) (U : Type*) [AddCommGroup U] [Module ℂ U]
    (σ : Equiv.Perm μ.cells) :
    (⨂[ℂ] _ : μ.cells, U) →ₗ[ℂ] (⨂[ℂ] _ : μ.cells, U) :=
  (PiTensorProduct.reindex ℂ (fun _ : μ.cells ↦ U) σ).toLinearMap

/-- The row symmetrizer on `⨂[ℂ] _ : μ.cells, U`. -/
noncomputable def rowSymm (μ : YoungDiagram) (U : Type*) [AddCommGroup U] [Module ℂ U] :
    (⨂[ℂ] _ : μ.cells, U) →ₗ[ℂ] (⨂[ℂ] _ : μ.cells, U) :=
  ∑ p ∈ Finset.univ.filter (fun σ : Equiv.Perm μ.cells => ∀ c : μ.cells, (σ c).1.1 = c.1.1),
    permAction μ U p

/-- The column antisymmetrizer on `⨂[ℂ] _ : μ.cells, U`. -/
noncomputable def colAlt (μ : YoungDiagram) (U : Type*) [AddCommGroup U] [Module ℂ U] :
    (⨂[ℂ] _ : μ.cells, U) →ₗ[ℂ] (⨂[ℂ] _ : μ.cells, U) :=
  ∑ q ∈ Finset.univ.filter (fun σ : Equiv.Perm μ.cells => ∀ c : μ.cells, (σ c).1.2 = c.1.2),
    ((Equiv.Perm.sign q : ℤ) : ℂ) • permAction μ U q

/-- The Young symmetrizer `a_μ ∘ b_μ`. -/
noncomputable def youngSymm (μ : YoungDiagram) (U : Type*) [AddCommGroup U] [Module ℂ U] :
    (⨂[ℂ] _ : μ.cells, U) →ₗ[ℂ] (⨂[ℂ] _ : μ.cells, U) :=
  (rowSymm μ U).comp (colAlt μ U)

/-- The Schur functor `S^μ(U)` defined as the range of the Young symmetrizer. -/
noncomputable def schurFunctor (μ : YoungDiagram) (U : Type*) [AddCommGroup U] [Module ℂ U] :
    Submodule ℂ (⨂[ℂ] _ : μ.cells, U) :=
  LinearMap.range (youngSymm μ U)

/-- Functorial action of a linear map `f : U →ₗ[ℂ] U'` on `S^μ`. -/
noncomputable def schurMap (μ : YoungDiagram) {U U' : Type*}
    [AddCommGroup U] [Module ℂ U] [AddCommGroup U'] [Module ℂ U']
    (f : U →ₗ[ℂ] U') : schurFunctor μ U →ₗ[ℂ] schurFunctor μ U' :=
  (PiTensorProduct.map (fun _ : μ.cells ↦ f)).restrict fun x hx ↦ by
    rcases hx with ⟨y, rfl⟩
    refine ⟨PiTensorProduct.map (fun _ ↦ f) y, ?_⟩
    have hperm (σ : Equiv.Perm μ.cells) :
        PiTensorProduct.map (fun _ ↦ f) ∘ₗ permAction μ U σ =
          permAction μ U' σ ∘ₗ PiTensorProduct.map (fun _ ↦ f) :=
      PiTensorProduct.map_comp_reindex_eq (fun _ ↦ f) σ
    have hrow :
        PiTensorProduct.map (fun _ ↦ f) ∘ₗ rowSymm μ U =
          rowSymm μ U' ∘ₗ PiTensorProduct.map (fun _ ↦ f) := by
      apply LinearMap.ext
      intro z
      simp only [LinearMap.comp_apply, rowSymm, LinearMap.sum_apply, map_sum]
      refine Finset.sum_congr rfl fun p _ ↦ ?_
      exact LinearMap.congr_fun (hperm p) z
    have hcol :
        PiTensorProduct.map (fun _ ↦ f) ∘ₗ colAlt μ U =
          colAlt μ U' ∘ₗ PiTensorProduct.map (fun _ ↦ f) := by
      apply LinearMap.ext
      intro z
      simp only [LinearMap.comp_apply, colAlt, LinearMap.sum_apply, LinearMap.smul_apply,
        map_sum, map_smul]
      refine Finset.sum_congr rfl fun q _ ↦ ?_
      congr 1
      exact LinearMap.congr_fun (hperm q) z
    have hcomm :
        PiTensorProduct.map (fun _ ↦ f) ∘ₗ youngSymm μ U =
          youngSymm μ U' ∘ₗ PiTensorProduct.map (fun _ ↦ f) := by
      rw [youngSymm, youngSymm, ← LinearMap.comp_assoc, hrow, LinearMap.comp_assoc, hcol,
        ← LinearMap.comp_assoc]
    exact (LinearMap.congr_fun hcomm y).symm

/-- Action of `SL(2m - 1, ℂ)` on `S^{(2,...,2,1)}(ℂ^{2m-1} ⊗ W)`. -/
noncomputable def slAction (m : ℕ) (W : Type*) [AddCommGroup W] [Module ℂ W]
    (g : Matrix.SpecialLinearGroup (Fin (2 * m - 1)) ℂ) :
    schurFunctor (leftDiagram m) ((Fin (2 * m - 1) → ℂ) ⊗[ℂ] W) →ₗ[ℂ]
      schurFunctor (leftDiagram m) ((Fin (2 * m - 1) → ℂ) ⊗[ℂ] W) :=
  schurMap (leftDiagram m) (TensorProduct.map (Matrix.mulVecLin g.1) LinearMap.id)

/-- The `SL(2m - 1, ℂ)`-invariant subspace of `S^{(2,...,2,1)}(ℂ^{2m-1} ⊗ W)`. -/
noncomputable def slInvariants (m : ℕ) (W : Type*) [AddCommGroup W] [Module ℂ W] :
    Submodule ℂ (schurFunctor (leftDiagram m) ((Fin (2 * m - 1) → ℂ) ⊗[ℂ] W)) where
  carrier := { x | ∀ g : Matrix.SpecialLinearGroup (Fin (2 * m - 1)) ℂ, slAction m W g x = x }
  zero_mem' _ := map_zero _
  add_mem' hx hy g := by rw [map_add, hx g, hy g]
  smul_mem' c x hx g := by rw [map_smul, hx g]

/-- Induced natural map on `SL(2m - 1, ℂ)`-invariants from `f : W →ₗ[ℂ] W'`. -/
noncomputable def slInvariantsMap (m : ℕ) {W W' : Type*}
    [AddCommGroup W] [Module ℂ W] [AddCommGroup W'] [Module ℂ W']
    (f : W →ₗ[ℂ] W') : slInvariants m W →ₗ[ℂ] slInvariants m W' :=
  LinearMap.restrict (schurMap (leftDiagram m) (TensorProduct.map LinearMap.id f))
    fun x hx g ↦ by
      have hcomm :
          schurMap (leftDiagram m) (TensorProduct.map LinearMap.id f) (slAction m W g x) =
            slAction m W' g (schurMap (leftDiagram m) (TensorProduct.map LinearMap.id f) x) := by
        apply Subtype.ext
        simp only [slAction, schurMap, LinearMap.coe_restrict_apply]
        rw [← LinearMap.comp_apply, ← LinearMap.comp_apply,
          ← PiTensorProduct.map_comp, ← PiTensorProduct.map_comp]
        refine LinearMap.congr_fun (congrArg PiTensorProduct.map (funext fun _ ↦ ?_)) x.1
        simp only [← TensorProduct.map_comp, LinearMap.id_comp, LinearMap.comp_id]
      have hgx : slAction m W g x = x := hx g
      exact hcomm.symm.trans (congrArg _ hgx)

/-- For every `m ≥ 1`, taking `SL(2m - 1, ℂ)`-invariants of
`S^{(2,...,2,1)}(ℂ^{2m-1} ⊗ W)` is naturally isomorphic to `S^{(m, m-1)}(W)`. -/
theorem main :
    ∀ (m : ℕ), 0 < m →
      ∃ (e : ∀ (W : Type) [AddCommGroup W] [Module ℂ W],
          slInvariants m W ≃ₗ[ℂ] schurFunctor (rightDiagram m) W),
        ∀ (W W' : Type) [AddCommGroup W] [Module ℂ W] [AddCommGroup W'] [Module ℂ W']
          (f : W →ₗ[ℂ] W'),
          (e W').toLinearMap.comp (slInvariantsMap m f) =
            (schurMap (rightDiagram m) f).comp (e W).toLinearMap := by
  sorry

end OMA.S_mo_338767
