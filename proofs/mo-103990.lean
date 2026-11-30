import OMAStatements.S_mo_103990

/-!
Proof of the weighted row sup-norm maximization formula under orthogonal mixing.
The upper bound follows from trace invariance across orthonormal bases and
Cauchy-Schwarz in the singular-value eigenbasis; attainment extends the
normalized image of positive singular-value eigenvectors to an orthonormal basis.
-/

noncomputable section

namespace OMA.P_mo_103990

open scoped BigOperators
open OMA.S_mo_103990

private lemma selectedMap_basisFun {k n : ℕ} (a : Fin (n+1) → Space k) (w : Fin k → ℝ)
    (c : Choice k n) (i : Fin k) :
    selectedMap a w c (EuclideanSpace.basisFun (Fin k) ℝ i) = vector a w c i := by
  simp [selectedMap]

private lemma sum_inner_apply_eq {k : ℕ} (b₁ b₂ : OrthonormalBasis (Fin k) ℝ (Space k))
    (L : Space k →ₗ[ℝ] Space k) :
    ∑ i : Fin k, inner ℝ (b₁ i) (L (b₁ i)) = ∑ j : Fin k, inner ℝ (b₂ j) (L (b₂ j)) := by
  calc
    ∑ i : Fin k, inner ℝ (b₁ i) (L (b₁ i))
      = ∑ i : Fin k, inner ℝ (∑ j : Fin k, inner ℝ (b₂ j) (b₁ i) • b₂ j)
          (L (∑ l : Fin k, inner ℝ (b₂ l) (b₁ i) • b₂ l)) := by
        refine Finset.sum_congr rfl fun i _ => ?_
        rw [b₂.sum_repr' (b₁ i)]
    _ = ∑ i : Fin k, ∑ j : Fin k, ∑ l : Fin k,
          inner ℝ (b₂ j) (b₁ i) * (inner ℝ (b₂ l) (b₁ i) * inner ℝ (b₂ j) (L (b₂ l))) := by
        refine Finset.sum_congr rfl fun i _ => ?_
        simp_rw [map_sum, map_smul, sum_inner, inner_sum, inner_smul_left, inner_smul_right,
          conj_trivial]
    _ = ∑ j : Fin k, ∑ l : Fin k,
          (∑ i : Fin k, inner ℝ (b₂ j) (b₁ i) * inner ℝ (b₁ i) (b₂ l)) *
            inner ℝ (b₂ j) (L (b₂ l)) := by
        rw [Finset.sum_comm]
        refine Finset.sum_congr rfl fun j _ => ?_
        rw [Finset.sum_comm]
        refine Finset.sum_congr rfl fun l _ => ?_
        rw [Finset.sum_mul]
        refine Finset.sum_congr rfl fun i _ => ?_
        rw [real_inner_comm (b₂ l) (b₁ i)]
        ring
    _ = ∑ j : Fin k, ∑ l : Fin k,
          inner ℝ (b₂ j) (b₂ l) * inner ℝ (b₂ j) (L (b₂ l)) := by
        refine Finset.sum_congr rfl fun j _ => Finset.sum_congr rfl fun l _ => ?_
        rw [b₁.sum_inner_mul_inner (b₂ j) (b₂ l)]
    _ = ∑ j : Fin k, inner ℝ (b₂ j) (L (b₂ j)) := by
        refine Finset.sum_congr rfl fun j _ => ?_
        have h_orth := orthonormal_iff_ite.mp b₂.orthonormal j
        simp [h_orth]

private lemma sum_inner_isometry_eq {k : ℕ} (U : Space k ≃ₗᵢ[ℝ] Space k)
    (T : Space k →ₗ[ℝ] Space k) (b₁ b₂ : OrthonormalBasis (Fin k) ℝ (Space k)) :
    ∑ i : Fin k, inner ℝ (U (b₁ i)) (T (b₁ i)) =
      ∑ j : Fin k, inner ℝ (U (b₂ j)) (T (b₂ j)) := by
  let L : Space k →ₗ[ℝ] Space k := U.symm.toLinearEquiv.toLinearMap.comp T
  have hL : ∀ x : Space k, inner ℝ (U x) (T x) = inner ℝ x (L x) := fun x => by
    calc
      inner ℝ (U x) (T x) = inner ℝ (U x) (U (U.symm (T x))) := by simp
      _ = inner ℝ x (U.symm (T x)) := U.inner_map_map x (U.symm (T x))
      _ = inner ℝ x (L x) := rfl
  simp_rw [hL]
  exact sum_inner_apply_eq b₁ b₂ L

private lemma inner_apply_eigenvectorBasis {k : ℕ} (T : Space k →ₗ[ℝ] Space k)
    (i j : Fin k) :
    let hk : Module.finrank ℝ (Space k) = k := finrank_euclideanSpace_fin
    let v : OrthonormalBasis (Fin k) ℝ (Space k) := T.isSymmetric_adjoint_comp_self.eigenvectorBasis hk
    inner ℝ (T (v i)) (T (v j)) = if i = j then T.singularValues i.val ^ 2 else 0 := by
  intro hk v
  let hT := T.isSymmetric_adjoint_comp_self
  have hadj : inner ℝ (T (v i)) (T (v j)) = inner ℝ ((LinearMap.adjoint T ∘ₗ T) (v i)) (v j) := by
    simp [LinearMap.adjoint_inner_left]
  rw [hadj, hT.apply_eigenvectorBasis hk i, inner_smul_left, conj_trivial]
  rw [orthonormal_iff_ite.mp v.orthonormal i j]
  rw [← T.sq_singularValues_fin hk i]
  split_ifs <;> simp

private lemma norm_apply_eigenvectorBasis {k : ℕ} (T : Space k →ₗ[ℝ] Space k) (j : Fin k) :
    let hk : Module.finrank ℝ (Space k) = k := finrank_euclideanSpace_fin
    let v : OrthonormalBasis (Fin k) ℝ (Space k) := T.isSymmetric_adjoint_comp_self.eigenvectorBasis hk
    ‖T (v j)‖ = T.singularValues j.val := by
  intro hk v
  have hsq : ‖T (v j)‖ ^ 2 = T.singularValues j.val ^ 2 := by
    rw [← real_inner_self_eq_norm_sq]
    simpa using inner_apply_eigenvectorBasis T j j
  exact (sq_eq_sq₀ (norm_nonneg _) (T.singularValues_nonneg j.val)).mp hsq

private lemma sum_inner_le_sum_singularValues {k : ℕ} (U : Space k ≃ₗᵢ[ℝ] Space k)
    (T : Space k →ₗ[ℝ] Space k) :
    ∑ i : Fin k, inner ℝ (U (EuclideanSpace.basisFun (Fin k) ℝ i))
      (T (EuclideanSpace.basisFun (Fin k) ℝ i)) ≤ ∑ j : Fin k, T.singularValues j.val := by
  let hk : Module.finrank ℝ (Space k) = k := finrank_euclideanSpace_fin
  let v : OrthonormalBasis (Fin k) ℝ (Space k) := T.isSymmetric_adjoint_comp_self.eigenvectorBasis hk
  rw [sum_inner_isometry_eq U T (EuclideanSpace.basisFun (Fin k) ℝ) v]
  refine Finset.sum_le_sum fun j _ => ?_
  calc
    inner ℝ (U (v j)) (T (v j)) ≤ ‖U (v j)‖ * ‖T (v j)‖ := real_inner_le_norm _ _
    _ = ‖v j‖ * T.singularValues j.val := by rw [U.norm_map, norm_apply_eigenvectorBasis T j]
    _ = T.singularValues j.val := by rw [v.orthonormal.1 j, one_mul]

private lemma exists_isometry_sum_inner_eq_sum_singularValues {k : ℕ}
    (T : Space k →ₗ[ℝ] Space k) :
    ∃ U : Space k ≃ₗᵢ[ℝ] Space k,
      ∑ i : Fin k, inner ℝ (U (EuclideanSpace.basisFun (Fin k) ℝ i))
        (T (EuclideanSpace.basisFun (Fin k) ℝ i)) = ∑ j : Fin k, T.singularValues j.val := by
  let hk : Module.finrank ℝ (Space k) = k := finrank_euclideanSpace_fin
  let v : OrthonormalBasis (Fin k) ℝ (Space k) := T.isSymmetric_adjoint_comp_self.eigenvectorBasis hk
  let σ : Fin k → ℝ := fun j => T.singularValues j.val
  let s : Set (Fin k) := {j | σ j ≠ 0}
  let w : Fin k → Space k := fun j => (σ j)⁻¹ • T (v j)
  have hw : Orthonormal ℝ (s.domRestrict w) := by
    rw [orthonormal_iff_ite]
    intro i j
    simp only [Set.domRestrict_apply, w, inner_smul_left, inner_smul_right, conj_trivial]
    rw [inner_apply_eigenvectorBasis T i.1 j.1]
    by_cases hij : i = j
    · subst hij
      have hne : T.singularValues i.1.val ≠ 0 := i.2
      simp only [↓reduceIte, σ]
      field_simp [hne]
    · have hne : i.1 ≠ j.1 := fun heq => hij (Subtype.ext heq)
      simp [hij, hne]
  obtain ⟨u, hu⟩ := hw.exists_orthonormalBasis_extension_of_card_eq (by simp [hk])
  have hTv : ∀ j : Fin k, T (v j) = σ j • u j := by
    intro j
    by_cases hj : σ j = 0
    · have hnorm : ‖T (v j)‖ = 0 := by
        rw [norm_apply_eigenvectorBasis T j]
        exact hj
      rw [norm_eq_zero.mp hnorm, hj, zero_smul]
    · have hj' : j ∈ s := hj
      rw [hu j hj', smul_smul, mul_inv_cancel₀ hj, one_smul]
  let U : Space k ≃ₗᵢ[ℝ] Space k := v.equiv u (Equiv.refl (Fin k))
  refine ⟨U, ?_⟩
  rw [sum_inner_isometry_eq U T (EuclideanSpace.basisFun (Fin k) ℝ) v]
  refine Finset.sum_congr rfl fun j _ => ?_
  have hUv : U (v j) = u j := by simp [U]
  rw [hUv, hTv j, inner_smul_right, (orthonormal_iff_ite.mp u.orthonormal j j)]
  simp [σ]

end OMA.P_mo_103990

theorem OMA.solution : type_of% @OMA.S_mo_103990.main := by
  intro k n a w hw
  let e := EuclideanSpace.basisFun (Fin k) ℝ
  let M : ℝ := Finset.univ.sup' Finset.univ_nonempty
    (fun c : OMA.S_mo_103990.Choice k n =>
      ∑ i : Fin k, (OMA.S_mo_103990.selectedMap a w c).singularValues i.val)
  have h_upper : ∀ U : OMA.S_mo_103990.Space k ≃ₗᵢ[ℝ] OMA.S_mo_103990.Space k,
      OMA.S_mo_103990.score a w U ≤ M := by
    intro U
    have hex : ∀ i : Fin k, ∃ j : Fin (n + 1),
        Finset.univ.sup' Finset.univ_nonempty (fun j' => |inner ℝ (U (e i)) (a j')|) =
          |inner ℝ (U (e i)) (a j)| := fun i => by
      obtain ⟨j, _, hj⟩ := Finset.exists_mem_eq_sup' Finset.univ_nonempty
        (fun j' : Fin (n + 1) => |inner ℝ (U (e i)) (a j')|)
      exact ⟨j, hj⟩
    let jfun : Fin k → Fin (n + 1) := fun i => Classical.choose (hex i)
    let bfun : Fin k → Bool := fun i => decide (0 ≤ inner ℝ (U (e i)) (a (jfun i)))
    let c : OMA.S_mo_103990.Choice k n := fun i => (jfun i, bfun i)
    have hscore : OMA.S_mo_103990.score a w U =
        ∑ i : Fin k, inner ℝ (U (e i)) (OMA.S_mo_103990.selectedMap a w c (e i)) := by
      unfold OMA.S_mo_103990.score
      refine Finset.sum_congr rfl fun i _ => ?_
      rw [OMA.P_mo_103990.selectedMap_basisFun, Classical.choose_spec (hex i)]
      unfold OMA.S_mo_103990.vector
      dsimp only [c, bfun]
      by_cases hnonneg : 0 ≤ inner ℝ (U (e i)) (a (jfun i))
      · simp only [hnonneg, decide_true, ↓reduceIte, inner_smul_right]
        rw [abs_of_nonneg hnonneg, mul_comm]
      · have hneg : inner ℝ (U (e i)) (a (jfun i)) < 0 := lt_of_not_ge hnonneg
        simp only [hnonneg, decide_false, Bool.false_eq_true, ↓reduceIte, inner_smul_right]
        rw [abs_of_neg hneg]
        change w i * (-inner ℝ (U (e i)) (a (jfun i))) = (-w i) * inner ℝ (U (e i)) (a (jfun i))
        ring
    rw [hscore]
    exact (OMA.P_mo_103990.sum_inner_le_sum_singularValues U (OMA.S_mo_103990.selectedMap a w c)).trans
      (Finset.le_sup' (fun c' : OMA.S_mo_103990.Choice k n =>
        ∑ i : Fin k, (OMA.S_mo_103990.selectedMap a w c').singularValues i.val)
        (Finset.mem_univ c))
  have h_mem : M ∈ Set.range (OMA.S_mo_103990.score a w) := by
    obtain ⟨c₀, _, hc₀⟩ := Finset.exists_mem_eq_sup' Finset.univ_nonempty
      (fun c : OMA.S_mo_103990.Choice k n =>
        ∑ i : Fin k, (OMA.S_mo_103990.selectedMap a w c).singularValues i.val)
    obtain ⟨U, hU⟩ := OMA.P_mo_103990.exists_isometry_sum_inner_eq_sum_singularValues
      (OMA.S_mo_103990.selectedMap a w c₀)
    refine ⟨U, ?_⟩
    have hM_le : M ≤ OMA.S_mo_103990.score a w U := by
      dsimp only [M]
      rw [hc₀, ← hU]
      unfold OMA.S_mo_103990.score
      refine Finset.sum_le_sum fun i _ => ?_
      rw [OMA.P_mo_103990.selectedMap_basisFun]
      unfold OMA.S_mo_103990.vector
      have hsup : |inner ℝ (U (e i)) (a (c₀ i).1)| ≤
          Finset.univ.sup' Finset.univ_nonempty (fun j => |inner ℝ (U (e i)) (a j)|) :=
        Finset.le_sup' (fun j => |inner ℝ (U (e i)) (a j)|) (Finset.mem_univ (c₀ i).1)
      cases hbit : (c₀ i).2
      · simp only [Bool.false_eq_true, ↓reduceIte, inner_smul_right]
        calc
          (-w i) * inner ℝ (U (e i)) (a (c₀ i).1)
            = w i * (-inner ℝ (U (e i)) (a (c₀ i).1)) := by ring
          _ ≤ w i * |inner ℝ (U (e i)) (a (c₀ i).1)| :=
            mul_le_mul_of_nonneg_left (neg_le_abs _) (hw i)
          _ ≤ w i * Finset.univ.sup' Finset.univ_nonempty (fun j => |inner ℝ (U (e i)) (a j)|) :=
            mul_le_mul_of_nonneg_left hsup (hw i)
      · simp only [↓reduceIte, inner_smul_right]
        calc
          w i * inner ℝ (U (e i)) (a (c₀ i).1)
            ≤ w i * |inner ℝ (U (e i)) (a (c₀ i).1)| :=
              mul_le_mul_of_nonneg_left (le_abs_self _) (hw i)
          _ ≤ w i * Finset.univ.sup' Finset.univ_nonempty (fun j => |inner ℝ (U (e i)) (a j)|) :=
              mul_le_mul_of_nonneg_left hsup (hw i)
    exact le_antisymm (h_upper U) hM_le
  exact ⟨h_mem, by rintro _ ⟨U, rfl⟩; exact h_upper U⟩
