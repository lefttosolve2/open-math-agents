import OMAStatements.S_mo_478118

open Matrix Filter Set Topology MulAction OMA.S_mo_478118
open scoped Matrix.Norms.Elementwise

theorem OMA.solution : type_of% @OMA.S_mo_478118.main := by
  intro n
  have hOpen : IsOpen {A : Mat n | A.det ≠ 0} :=
    isClosed_singleton.isOpen_compl.preimage continuous_id.matrix_det
  letI : LocallyCompactSpace (Mat n) := by
    change LocallyCompactSpace (Fin n → Fin n → ℝ)
    infer_instance
  letI : LocallyCompactSpace (InvertibleMatrix n) := hOpen.locallyCompactSpace
  letI : Nonempty (InvertibleMatrix n) := ⟨⟨1, by simp⟩⟩
  letI : MulAction (Equiv.Perm (Fin n)) (InvertibleMatrix n) := {
    smul := permute
    one_smul A := Subtype.ext rfl
    mul_smul _ _ _ := Subtype.ext rfl
  }
  letI : ContinuousConstSMul (Equiv.Perm (Fin n)) (InvertibleMatrix n) := {
    continuous_const_smul σ := by
      apply Continuous.subtype_mk
      change Continuous (fun A : InvertibleMatrix n => (A.val.submatrix σ.symm id : Mat n))
      exact continuous_matrix fun i j => (continuous_apply j).comp
        (show Continuous (fun A : InvertibleMatrix n => A.val (σ.symm i)) from
          (continuous_apply (σ.symm i)).comp (continuous_subtype_val :
            Continuous (Subtype.val : InvertibleMatrix n → Mat n)))
  }
  letI : IsCancelSMul (Equiv.Perm (Fin n)) (InvertibleMatrix n) := {
    right_cancel' σ τ A h := by
      suffices hSymm : σ.symm = τ.symm by simpa using congrArg Equiv.symm hSymm
      ext i
      by_contra hne
      have hr : ∀ j, A.val (σ.symm i) j = A.val (τ.symm i) j := fun j =>
        congrArg (fun B : InvertibleMatrix n => B.val i j) h
      exact A.property (Matrix.det_zero_of_row_eq (fun he => hne (congrArg Fin.val he)) (funext hr))
  }
  have hq : IsQuotientCoveringMap (Quotient.mk (rowSetoid n)) (Equiv.Perm (Fin n)) := by
    apply isQuotientMap_quotient_mk'.isQuotientCoveringMap_of_properlyDiscontinuousSMul
    intro A B
    change Quotient.mk (rowSetoid n) A = Quotient.mk (rowSetoid n) B ↔ _
    rw [Quotient.eq]
    change (∃ σ : Equiv.Perm (Fin n), permute σ A = B) ↔
      ∃ σ : Equiv.Perm (Fin n), permute σ B = A
    exact ⟨(rowSetoid n).iseqv.symm, (rowSetoid n).iseqv.symm⟩
  let E := Mat n
  let X := InvertibleMatrix n
  let Y := Quotient (rowSetoid n)
  let q : X → Y := Quotient.mk _
  have hLocal := hq.isCoveringMap.isLocalHomeomorph
  have hEmb : IsOpenEmbedding (Subtype.val : X → E) := hOpen.isOpenEmbedding_subtypeVal
  let e₀ := hEmb.toOpenPartialHomeomorph (Subtype.val : X → E)
  have he₀ : e₀.source = univ := IsOpenEmbedding.toOpenPartialHomeomorph_source _ _
  letI : ChartedSpace E X := e₀.singletonChartedSpace he₀
  obtain ⟨r, hr⟩ := (Quotient.mk_surjective (s := rowSetoid n)).hasRightInverse
  let C := hLocal.chartedSpaceOfRightInverse hr (H := E)
  let S (y : Y) := hLocal.localInverseAt (r y)
  have hDiff (σ : Equiv.Perm (Fin n)) :
      ContDiff ℝ ⊤ (fun A : E => A.submatrix σ.symm id) := by
    let L : E →ₗ[ℝ] E :=
      { toFun := fun A => A.submatrix σ.symm id
        map_add' := fun _ _ => rfl
        map_smul' := fun _ _ => rfl }
    exact L.toContinuousLinearMap.contDiff
  have hRow : (orbitRel (Equiv.Perm (Fin n)) X) = rowSetoid n := by
    ext a b
    change (∃ σ : Equiv.Perm (Fin n), permute σ b = a) ↔
      ∃ σ : Equiv.Perm (Fin n), permute σ a = b
    exact ⟨(rowSetoid n).iseqv.symm, (rowSetoid n).iseqv.symm⟩
  have hT2 : T2Space Y := by
    let P (s : Setoid X) := T2Space (Quotient s)
    exact Eq.mp (congrArg P hRow) (by dsimp [P]; infer_instance)
  have hCount : SecondCountableTopology Y := by
    let P (s : Setoid X) := SecondCountableTopology (Quotient s)
    apply Eq.mp (congrArg P hRow)
    letI : SecondCountableTopology X := by
      change SecondCountableTopology {x : (Fin n → Fin n → ℝ) // (Matrix.det x) ≠ 0}
      infer_instance
    exact ContinuousConstSMul.secondCountableTopology
  refine ⟨hq.isCoveringMap, hT2, hCount, by simp [Mat, Module.finrank_matrix], C, ?_⟩
  intro e he e' he'
  obtain ⟨a, rfl⟩ := he
  obtain ⟨b, rfl⟩ := he'
  let A := (S a).trans e₀
  let B := (S b).trans e₀
  let T := A.symm.trans B
  change ContDiffOn ℝ ⊤ T T.source
  intro x hx
  have hBranch (z : E) (hz : z ∈ T.source) :
      ∃ σ : Equiv.Perm (Fin n), T z = z.submatrix σ.symm id := by
    have hzA : z ∈ A.target := hz.1
    have hzB : A.symm z ∈ B.source := hz.2
    have hsa : A.symm z ∈ (S a).source :=
      (A.map_target hzA).1
    have hsb : A.symm z ∈ (S b).source := hzB.1
    have hEq : q (S a (A.symm z)) = q (S b (A.symm z)) :=
      ((hLocal.apply_localInverseAt_of_mem hsa)).trans
        (hLocal.apply_localInverseAt_of_mem hsb).symm
    change Quotient.mk (rowSetoid n) _ = Quotient.mk (rowSetoid n) _ at hEq
    obtain ⟨σ, hp⟩ := Quotient.exact hEq
    have hp' := congrArg (Subtype.val : X → E) hp
    have hza : (S a (A.symm z)).val = z := A.right_inv hzA
    change (S a (A.symm z)).val.submatrix σ.symm id = (S b (A.symm z)).val at hp'
    refine ⟨σ, ?_⟩
    change (e₀ (S b (A.symm z))) = z.submatrix σ.symm id
    change (S b (A.symm z)).val = z.submatrix σ.symm id
    exact hp'.symm.trans (congrArg (fun M : E => M.submatrix σ.symm id) hza)
  obtain ⟨σ, hσ⟩ := hBranch x hx
  have hxA : x ∈ A.target := hx.1
  let p : X := S a (A.symm x)
  have hp : p.val = x := A.right_inv hxA
  have hne (τ : Equiv.Perm (Fin n)) (ht : τ ≠ σ) :
      T x ≠ x.submatrix τ.symm id := by
    intro heq
    apply ht
    apply IsCancelSMul.right_cancel' τ σ p
    apply Subtype.ext
    change p.val.submatrix τ.symm id = p.val.submatrix σ.symm id
    rw [hp, ← heq, ← hσ]
  have hEventually : ∀ᶠ z in 𝓝 x, ∀ τ : Equiv.Perm (Fin n), τ ≠ σ →
      T z ≠ z.submatrix τ.symm id := by
    apply Filter.eventually_all.mpr
    intro τ
    by_cases ht : τ = σ
    · simp [ht]
    · have hc : ContinuousAt (fun z : E => T z - z.submatrix τ.symm id) x :=
        (T.continuousAt hx).sub (hDiff τ).continuous.continuousAt
      exact (hc.eventually_ne (sub_ne_zero.mpr (hne τ ht))).mono
        fun _ hz _ => sub_ne_zero.mp hz
  have hSame : (fun z : E => z.submatrix σ.symm id) =ᶠ[𝓝[T.source] x] T := by
    filter_upwards [hEventually.filter_mono nhdsWithin_le_nhds,
      self_mem_nhdsWithin (s := T.source) (a := x)] with z hz hzs
    obtain ⟨τ, hτ⟩ := hBranch z hzs
    have heq : τ = σ := by
      by_contra hn
      exact hz τ hn hτ
    exact heq ▸ hτ.symm
  exact (hDiff σ).contDiffWithinAt.congr_of_eventuallyEq_of_mem hSame.symm hx
