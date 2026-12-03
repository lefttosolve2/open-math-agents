import OMAStatements.S_mo_478118

open Filter Set Topology
open scoped Matrix.Norms.Elementwise

namespace OMA.X_mo_478118

open OMA.S_mo_478118

abbrev Q (n : ℕ) := Quotient (rowSetoid n)

abbrev P (n : ℕ) := Equiv.Perm (Fin n)

abbrev q {n : ℕ} : InvertibleMatrix n → Q n := Quotient.mk (rowSetoid n)

def rowMap {n : ℕ} (σ : P n) (A : Mat n) : Mat n :=
  A.submatrix σ.symm id

instance permAction (n : ℕ) : MulAction (P n) (InvertibleMatrix n) where
  smul := permute
  one_smul _ := Subtype.ext rfl
  mul_smul _ _ _ := Subtype.ext rfl

lemma smul_coe {n : ℕ} (σ : P n) (A : InvertibleMatrix n) :
    ((σ • A : InvertibleMatrix n) : Mat n) = rowMap σ A := rfl

lemma rowSmooth {n : ℕ} (σ : P n) : ContDiff ℝ ⊤ (rowMap σ) := by
  change ContDiff ℝ ⊤ (fun A : Mat n ↦ fun i j ↦ A (σ.symm i) j)
  exact contDiff_pi.2 fun i ↦ contDiff_pi.2 fun j ↦
    (contDiff_apply ℝ ℝ j).comp (contDiff_apply ℝ (Fin n → ℝ) (σ.symm i))

instance permContinuous (n : ℕ) : ContinuousConstSMul (P n) (InvertibleMatrix n) where
  continuous_const_smul σ := ((rowSmooth σ).continuous.comp continuous_subtype_val).subtype_mk _

instance permFree (n : ℕ) : IsCancelSMul (P n) (InvertibleMatrix n) := by
  rw [isCancelSMul_iff_eq_one_of_smul_eq]
  intro σ A hA
  have rows : Function.Injective (A.val : Fin n → Fin n → ℝ) := by
    intro i j hij
    by_contra h
    exact A.property (Matrix.det_zero_of_row_eq h hij)
  apply inv_injective
  apply Equiv.ext
  intro i
  exact rows (congrArg (fun B : InvertibleMatrix n ↦ B.val i) hA)

lemma invertibles_open (n : ℕ) : IsOpen {A : Mat n | A.det ≠ 0} :=
  isClosed_singleton.isOpen_compl.preimage continuous_id.matrix_det

instance invertiblesLocallyCompact (n : ℕ) : LocallyCompactSpace (InvertibleMatrix n) := by
  let : LocallyCompactSpace (Mat n) := by
    change LocallyCompactSpace (Fin n → Fin n → ℝ)
    infer_instance
  exact (invertibles_open n).locallyCompactSpace

instance invertiblesSecondCountable (n : ℕ) : SecondCountableTopology (InvertibleMatrix n) := by
  let : SecondCountableTopology (Mat n) := by
    change SecondCountableTopology (Fin n → Fin n → ℝ)
    infer_instance
  exact TopologicalSpace.Subtype.secondCountableTopology _

instance invertiblesNonempty (n : ℕ) : Nonempty (InvertibleMatrix n) :=
  ⟨⟨1, by simp⟩⟩

lemma q_orbit {n : ℕ} {A B : InvertibleMatrix n} :
    q A = q B ↔ A ∈ MulAction.orbit (P n) B := by
  rw [MulAction.mem_orbit_iff, Quotient.eq]
  constructor
  · rintro ⟨σ, hσ⟩
    refine ⟨σ⁻¹, ?_⟩
    change σ • A = B at hσ
    simp [← hσ, smul_smul]
  · rintro ⟨σ, hσ⟩
    refine ⟨σ⁻¹, ?_⟩
    change σ⁻¹ • A = B
    simp [← hσ, smul_smul]

lemma rowSetoid_eq (n : ℕ) :
    rowSetoid n = MulAction.orbitRel (P n) (InvertibleMatrix n) := by
  ext A B
  rw [MulAction.orbitRel_apply, ← q_orbit]
  exact Quotient.eq.symm

lemma cover (n : ℕ) : IsQuotientCoveringMap (@q n) (P n) :=
  isQuotientMap_quotient_mk'.isQuotientCoveringMap_of_properlyDiscontinuousSMul q_orbit

noncomputable def incl (n : ℕ) : OpenPartialHomeomorph (InvertibleMatrix n) (Mat n) :=
  (invertibles_open n).isOpenEmbedding_subtypeVal.toOpenPartialHomeomorph Subtype.val

lemma incl_apply {n : ℕ} (A : InvertibleMatrix n) : incl n A = A.val := rfl

lemma incl_source (n : ℕ) : (incl n).source = univ := rfl

noncomputable def inverseAt {n : ℕ} (A : InvertibleMatrix n) :
    OpenPartialHomeomorph (Q n) (InvertibleMatrix n) :=
  (cover n).isCoveringMap.isLocalHomeomorph.localInverseAt A

lemma inverseAt_apply_eq {n : ℕ} {A : InvertibleMatrix n} {z : Q n}
    (hz : z ∈ (inverseAt A).source) :
    q (inverseAt A z) = z :=
  (cover n).isCoveringMap.isLocalHomeomorph.apply_localInverseAt_of_mem hz

lemma inverseAt_source {n : ℕ} (A : InvertibleMatrix n) :
    q A ∈ (inverseAt A).source :=
  (cover n).isCoveringMap.isLocalHomeomorph.apply_self_mem_localInverseAt_source (x := A)

noncomputable def chart {n : ℕ} (A : InvertibleMatrix n) :
    OpenPartialHomeomorph (Q n) (Mat n) := (inverseAt A).trans (incl n)

lemma chart_source {n : ℕ} (A : InvertibleMatrix n) :
    (chart A).source = (inverseAt A).source := by
  simp [chart, incl_source]

lemma chart_eq_val {n : ℕ} (A : InvertibleMatrix n) (z : Q n) :
    chart A z = (inverseAt A z).val := rfl

lemma quotient_chart {n : ℕ} {A : InvertibleMatrix n} {z : Q n}
    (hz : z ∈ (chart A).source) : q (inverseAt A z) = z :=
  inverseAt_apply_eq (chart_source A ▸ hz)

lemma chart_orbit {n : ℕ} {A B : InvertibleMatrix n} {z : Q n}
    (hzA : z ∈ (chart A).source) (hzB : z ∈ (chart B).source) :
    ∃ σ : P n, rowMap σ (chart A z) = chart B z := by
  obtain ⟨σ, hσ⟩ := (MulAction.mem_orbit_iff.mp
    (q_orbit.mp ((quotient_chart hzB).trans (quotient_chart hzA).symm)))
  exact ⟨σ, congrArg Subtype.val hσ⟩

lemma same_chart_image {n : ℕ} {A B : InvertibleMatrix n} {M : Mat n}
    {σ : P n} (hM : M ∈ (chart A).target) (hσM : rowMap σ M ∈ (chart B).target) :
    (chart B) ((chart A).symm M) = rowMap σ M := by
  let z := (chart A).symm M
  let z' := (chart B).symm (rowMap σ M)
  have hz : z ∈ (chart A).source := (chart A).map_target hM
  have hz' : z' ∈ (chart B).source := (chart B).map_target hσM
  have einv : σ • inverseAt A z = inverseAt B z' := by
    apply Subtype.ext
    change rowMap σ (chart A z) = chart B z'
    rw [(chart A).right_inv hM, (chart B).right_inv hσM]
  have heq : z = z' := by
    calc
      z = q (inverseAt A z) := (quotient_chart hz).symm
      _ = q (σ • inverseAt A z) := (cover n).map_smul σ |>.symm
      _ = q (inverseAt B z') := congrArg q einv
      _ = z' := quotient_chart hz'
  rw [show (chart A).symm M = z from rfl, heq]
  exact (chart B).right_inv hσM

set_option maxHeartbeats 2000000 in
lemma smooth_transition {n : ℕ} (A B : InvertibleMatrix n) :
    ContDiffOn ℝ ⊤ ((chart A).symm.trans (chart B))
      ((chart A).symm.trans (chart B)).source := by
  intro M hM
  have hM1 : M ∈ (chart A).target := hM.1
  have hM2 : (chart A).symm M ∈ (chart B).source := hM.2
  obtain ⟨σ, hσ⟩ := chart_orbit ((chart A).map_target hM1) hM2
  rw [(chart A).right_inv hM1] at hσ
  have hσM : rowMap σ M ∈ (chart B).target := hσ ▸ (chart B).map_source hM2
  have hnear₁ : ∀ᶠ N in 𝓝 M, N ∈ (chart A).target :=
    (chart A).open_target.mem_nhds hM1
  have hnear₂ : ∀ᶠ N in 𝓝 M, rowMap σ N ∈ (chart B).target :=
    (rowSmooth σ).continuous.continuousAt ((chart B).open_target.mem_nhds hσM)
  have hnear := hnear₁.and hnear₂
  have heq : (fun N ↦ chart B ((chart A).symm N)) =ᶠ[𝓝 M] rowMap σ :=
    hnear.mono fun N hN ↦ same_chart_image (A := A) (B := B) (σ := σ) (M := N) hN.1 hN.2
  change ContDiffWithinAt ℝ ⊤ (fun N ↦ chart B ((chart A).symm N))
    ((chart A).symm.trans (chart B)).source M
  exact (rowSmooth σ).contDiffWithinAt.congr_of_eventuallyEq_of_mem (heq.filter_mono nhdsWithin_le_nhds) hM

theorem quotient_manifold (n : ℕ) :
    IsCoveringMap (Quotient.mk (rowSetoid n)) ∧
    T2Space (Q n) ∧ SecondCountableTopology (Q n) ∧
    Module.finrank ℝ (Mat n) = n * n ∧
    ∃ C : ChartedSpace (Mat n) (Q n),
      ∀ e ∈ C.atlas, ∀ e' ∈ C.atlas,
        ContDiffOn ℝ ⊤ (e.symm.trans e') (e.symm.trans e').source := by
  refine ⟨(cover n).isCoveringMap, ?_, ?_, ?_, ?_⟩
  · change T2Space (Quotient (rowSetoid n))
    rw [rowSetoid_eq]
    infer_instance
  · exact TopologicalSpace.Quotient.secondCountableTopology (cover n).isCoveringMap.isOpenMap
  · simp [Mat, Module.finrank_matrix]
  · let A (z : Q n) : InvertibleMatrix n := Quotient.out z
    let C : ChartedSpace (Mat n) (Q n) :=
      { atlas := Set.range (@chart n)
        chartAt := fun z ↦ chart (A z)
        mem_chart_source := fun z ↦ by
          rw [chart_source]
          have hz : q (A z) = z := Quotient.out_eq z
          simpa only [hz] using inverseAt_source (A z)
        chart_mem_atlas := fun z ↦ ⟨A z, rfl⟩ }
    refine ⟨C, ?_⟩
    rintro _ ⟨A, rfl⟩ _ ⟨B, rfl⟩
    exact smooth_transition A B

end OMA.X_mo_478118

theorem OMA.solution : type_of% @OMA.S_mo_478118.main := by
  exact OMA.X_mo_478118.quotient_manifold
