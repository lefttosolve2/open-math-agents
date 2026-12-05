import OMAStatements.S_mo_478118
import Mathlib

open Matrix
open scoped Matrix.Norms.Elementwise
open OMA.S_mo_478118

namespace OMA.H478118

instance permAction (n : ℕ) : MulAction (Equiv.Perm (Fin n)) (InvertibleMatrix n) where
  smul σ A := permute σ A
  one_smul A := by apply Subtype.ext; rfl
  mul_smul σ τ A := by apply Subtype.ext; rfl

lemma smul_def {n : ℕ} (σ : Equiv.Perm (Fin n)) (A : InvertibleMatrix n) :
    σ • A = permute σ A := rfl

lemma permute_val {n : ℕ} (σ : Equiv.Perm (Fin n)) (A : InvertibleMatrix n) :
    (permute σ A).val = A.val.submatrix σ.symm id := rfl

lemma continuous_permute {n : ℕ} (σ : Equiv.Perm (Fin n)) :
    Continuous (permute σ : InvertibleMatrix n → InvertibleMatrix n) := by
  apply Continuous.subtype_mk
  exact continuous_subtype_val.matrix_submatrix _ _

instance permContinuous (n : ℕ) :
    ContinuousConstSMul (Equiv.Perm (Fin n)) (InvertibleMatrix n) where
  continuous_const_smul σ := continuous_permute σ

instance permCancel (n : ℕ) : IsCancelSMul (Equiv.Perm (Fin n)) (InvertibleMatrix n) := by
  rw [isCancelSMul_iff_eq_one_of_smul_eq]
  intro σ A h
  by_contra hne
  obtain ⟨i, hi⟩ : ∃ i, σ i ≠ i := by
    by_contra hall
    push Not at hall
    exact hne (Equiv.ext hall)
  apply A.property
  have hi' : σ.symm (σ i) ≠ σ i := by simpa using hi.symm
  apply Matrix.det_zero_of_row_eq hi'
  have h2 : (permute σ A).val = A.val := congrArg Subtype.val h
  rw [permute_val] at h2
  exact congrFun h2 (σ i)

lemma rowSetoid_eq (n : ℕ) :
    rowSetoid n = MulAction.orbitRel (Equiv.Perm (Fin n)) (InvertibleMatrix n) := by
  ext A B
  rw [MulAction.orbitRel_apply, MulAction.mem_orbit_iff]
  constructor
  · rintro ⟨σ, rfl⟩
    exact ⟨σ⁻¹, inv_smul_smul σ A⟩
  · rintro ⟨σ, rfl⟩
    exact ⟨σ⁻¹, inv_smul_smul σ B⟩

lemma isOpen_det_ne (n : ℕ) : IsOpen {A : Mat n | A.det ≠ 0} :=
  isOpen_ne_fun (continuous_id.matrix_det) continuous_const

instance lcMat (n : ℕ) : LocallyCompactSpace (Mat n) :=
  inferInstanceAs (LocallyCompactSpace (Fin n → Fin n → ℝ))

instance scMat (n : ℕ) : SecondCountableTopology (Mat n) :=
  inferInstanceAs (SecondCountableTopology (Fin n → Fin n → ℝ))

instance lc (n : ℕ) : LocallyCompactSpace (InvertibleMatrix n) :=
  (isOpen_det_ne n).locallyCompactSpace

instance scInv (n : ℕ) : SecondCountableTopology (InvertibleMatrix n) :=
  TopologicalSpace.Subtype.secondCountableTopology {A : Mat n | A.det ≠ 0}

lemma quotCov (n : ℕ) :
    IsQuotientCoveringMap (Quotient.mk (rowSetoid n)) (Equiv.Perm (Fin n)) := by
  rw [rowSetoid_eq]
  exact isQuotientCoveringMap_quotientMk_of_properlyDiscontinuousSMul

lemma t2quot (n : ℕ) : T2Space (Quotient (rowSetoid n)) := by
  rw [rowSetoid_eq]
  infer_instance

lemma scquot (n : ℕ) : SecondCountableTopology (Quotient (rowSetoid n)) := by
  rw [rowSetoid_eq]
  exact ContinuousConstSMul.secondCountableTopology

lemma finrank_mat (n : ℕ) : Module.finrank ℝ (Mat n) = n * n := by
  simp [Module.finrank_matrix]

lemma locHomeo (n : ℕ) : IsLocalHomeomorph (Quotient.mk (rowSetoid n)) :=
  (quotCov n).isCoveringMap.isLocalHomeomorph

instance neInv (n : ℕ) : Nonempty (InvertibleMatrix n) := ⟨⟨1, by simp⟩⟩

lemma isOpenEmbedding_val (n : ℕ) :
    Topology.IsOpenEmbedding (Subtype.val : InvertibleMatrix n → Mat n) :=
  (isOpen_det_ne n).isOpenEmbedding_subtypeVal

noncomputable def chart0 (n : ℕ) : OpenPartialHomeomorph (InvertibleMatrix n) (Mat n) :=
  (isOpenEmbedding_val n).toOpenPartialHomeomorph Subtype.val

lemma chart0_apply {n : ℕ} (A : InvertibleMatrix n) : chart0 n A = A.val := rfl

lemma chart0_source (n : ℕ) : (chart0 n).source = Set.univ :=
  Topology.IsOpenEmbedding.toOpenPartialHomeomorph_source _ _

noncomputable def chartAtPt (n : ℕ) (A : InvertibleMatrix n) :
    OpenPartialHomeomorph (Quotient (rowSetoid n)) (Mat n) :=
  ((locHomeo n).localInverseAt A).trans (chart0 n)

noncomputable def quotCharted (n : ℕ) : ChartedSpace (Mat n) (Quotient (rowSetoid n)) where
  atlas := {e | ∃ A : InvertibleMatrix n, e = chartAtPt n A}
  chartAt q := chartAtPt n q.out
  mem_chart_source q := by
    have h1 : Quotient.mk (rowSetoid n) q.out ∈ ((locHomeo n).localInverseAt q.out).source :=
      (locHomeo n).apply_self_mem_localInverseAt_source
    rw [Quotient.out_eq] at h1
    simp [chartAtPt, chart0_source, h1]
  chart_mem_atlas q := ⟨q.out, rfl⟩

lemma contDiff_submatrix {n : ℕ} (σ : Equiv.Perm (Fin n)) :
    ContDiff ℝ ⊤ (fun Y : Mat n => Y.submatrix σ.symm id) :=
  ((Matrix.reindexLinearEquiv ℝ ℝ σ (Equiv.refl (Fin n))).toLinearMap.toContinuousLinearMap).contDiff

lemma mk_permute {n : ℕ} (σ : Equiv.Perm (Fin n)) (A : InvertibleMatrix n) :
    Quotient.mk (rowSetoid n) (permute σ A) = Quotient.mk (rowSetoid n) A :=
  (Quotient.sound (s := rowSetoid n) ⟨σ, rfl⟩).symm

lemma transition_smooth (n : ℕ) (A B : InvertibleMatrix n) :
    ContDiffOn ℝ ⊤ ((chartAtPt n A).symm.trans (chartAtPt n B))
      ((chartAtPt n A).symm.trans (chartAtPt n B)).source := by
  have hf := locHomeo n
  have hval : ∀ Y, ((chartAtPt n A).symm.trans (chartAtPt n B)) Y
      = (hf.localInverseAt B (Quotient.mk (rowSetoid n) ((chart0 n).symm Y))).val := by
    intro Y
    simp [chartAtPt, chart0_apply]
  have hsrc : ∀ Y ∈ ((chartAtPt n A).symm.trans (chartAtPt n B)).source,
      Y ∈ (chart0 n).target ∧
        Quotient.mk (rowSetoid n) ((chart0 n).symm Y) ∈ (hf.localInverseAt B).source := by
    intro Y hY
    simp [chartAtPt, chart0_source] at hY
    exact ⟨hY.1.1, hY.2⟩
  intro X hX
  obtain ⟨hXt, hXs⟩ := hsrc X hX
  obtain ⟨σ, hσ⟩ : ∃ σ : Equiv.Perm (Fin n), permute σ ((chart0 n).symm X)
      = hf.localInverseAt B (Quotient.mk (rowSetoid n) ((chart0 n).symm X)) :=
    Quotient.exact (hf.apply_localInverseAt_of_mem hXs).symm
  have key : ∀ Y ∈ ((chart0 n).target ∩
      (chart0 n).symm ⁻¹' (permute σ ⁻¹' (hf.localInverseAt B).target)) ∩
      ((chartAtPt n A).symm.trans (chartAtPt n B)).source,
      ((chartAtPt n A).symm.trans (chartAtPt n B)) Y = Y.submatrix σ.symm id := by
    rintro Y ⟨⟨hYt, hYσ⟩, hY⟩
    obtain ⟨-, hYs⟩ := hsrc Y hY
    have h1 : hf.localInverseAt B (Quotient.mk (rowSetoid n) ((chart0 n).symm Y))
        = permute σ ((chart0 n).symm Y) := by
      apply hf.injOn_localInverseAt_target ((hf.localInverseAt B).map_source hYs) hYσ
      rw [hf.apply_localInverseAt_of_mem hYs, mk_permute]
    rw [hval, h1, permute_val]
    have h2 : ((chart0 n).symm Y).val = Y := (chart0 n).right_inv hYt
    rw [h2]
  have hopen : IsOpen ((chart0 n).target ∩
      (chart0 n).symm ⁻¹' (permute σ ⁻¹' (hf.localInverseAt B).target)) :=
    (chart0 n).isOpen_inter_preimage_symm
      ((hf.localInverseAt B).open_target.preimage (continuous_permute σ))
  have hXmem : X ∈ (chart0 n).target ∩
      (chart0 n).symm ⁻¹' (permute σ ⁻¹' (hf.localInverseAt B).target) := by
    refine ⟨hXt, ?_⟩
    show permute σ ((chart0 n).symm X) ∈ (hf.localInverseAt B).target
    rw [hσ]
    exact (hf.localInverseAt B).map_source hXs
  refine (contDiff_submatrix σ).contDiffWithinAt.congr_of_eventuallyEq ?_ (key X ⟨hXmem, hX⟩)
  exact mem_nhdsWithin.mpr ⟨_, hopen, hXmem, key⟩

end OMA.H478118

theorem OMA.solution : type_of% @OMA.S_mo_478118.main := by
  intro n
  refine ⟨(OMA.H478118.quotCov n).isCoveringMap, OMA.H478118.t2quot n, OMA.H478118.scquot n,
    OMA.H478118.finrank_mat n, OMA.H478118.quotCharted n, ?_⟩
  rintro e ⟨A, rfl⟩ e' ⟨B, rfl⟩
  exact OMA.H478118.transition_smooth n A B
