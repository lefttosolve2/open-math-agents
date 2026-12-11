import OMAStatements.S_mo_442287

/- Crux. For every complete complex inner product space H and every orthonormal
sequence e : ℕ → H, the complex seminorm
  q(T) = ∑' n : ℕ, (1 / 2 : ℝ)^n * ‖⟪e n, T (e n)⟫_ℂ‖
on bounded operators T : H →L[ℂ] H is WOT-continuous on every closed
operator-norm ball centered at zero, and is discontinuous in the topology
induced by every family (f_i : (H →L[ℂ] H) →ₗ[ℂ] ℂ) indexed by any type I.
The positive weights detect every diagonal entry, while a finite family of
linear tests has a nontrivial common kernel on any larger diagonal subspace. -/

open OMA.S_mo_442287
open scoped InnerProductSpace Topology
open Topology Filter Set InnerProductSpace

noncomputable section

universe u
variable {H : Type u} [NormedAddCommGroup H] [InnerProductSpace ℂ H]

private theorem weightSummable : Summable (fun n : ℕ => (1 / 2 : ℝ) ^ n) :=
  summable_geometric_of_lt_one (by norm_num) (by norm_num)

private theorem diagonalBound {e : ℕ → H} (he : Orthonormal ℂ e) (T : (H →L[ℂ] H)) (n : ℕ) :
    ‖⟪e n, T (e n)⟫_ℂ‖ ≤ ‖T‖ := by
  calc
    _ ≤ ‖e n‖ * ‖T (e n)‖ := norm_inner_le_norm _ _
    _ ≤ ‖e n‖ * (‖T‖ * ‖e n‖) :=
      mul_le_mul_of_nonneg_left (T.le_opNorm _) (norm_nonneg _)
    _ = ‖T‖ := by simp [he.norm_eq_one n]

private theorem diagonalSummable {e : ℕ → H} (he : Orthonormal ℂ e) (T : (H →L[ℂ] H)) :
    Summable (fun n : ℕ => (1 / 2 : ℝ)^n * ‖⟪e n, T (e n)⟫_ℂ‖) :=
  (weightSummable.mul_right ‖T‖).of_nonneg_of_le
    (fun _ => by positivity)
    (fun n => mul_le_mul_of_nonneg_left (diagonalBound he T n) (by positivity))

private def diagonalSeminorm {e : ℕ → H} (he : Orthonormal ℂ e) : Seminorm ℂ (H →L[ℂ] H) where
  toFun T := ∑' n : ℕ, (1 / 2 : ℝ)^n * ‖⟪e n, T (e n)⟫_ℂ‖
  map_zero' := by simp
  neg' T := by simp
  add_le' T S := by
    rw [← (diagonalSummable he T).tsum_add (diagonalSummable he S)]
    apply (diagonalSummable he (T + S)).tsum_le_tsum _
      ((diagonalSummable he T).add (diagonalSummable he S))
    intro n
    simp only [ContinuousLinearMap.add_apply, inner_add_right, ← mul_add]
    exact mul_le_mul_of_nonneg_left (norm_add_le _ _) (by positivity)
  smul' c T := by
    rw [← tsum_mul_left]
    congr 1
    ext n
    simp only [ContinuousLinearMap.smul_apply, inner_smul_right, norm_mul]
    ring

private theorem diagonalContinuousOn [CompleteSpace H] {e : ℕ → H}
    (he : Orthonormal ℂ e) (r : ℝ) :
    @ContinuousOn (H →L[ℂ] H) ℝ (weakOperatorTopology H) _ (diagonalSeminorm he)
      (Metric.closedBall 0 r) := by
  let b : Set (H →L[ℂ] H) := Metric.closedBall 0 r
  letI : TopologicalSpace (H →L[ℂ] H) := weakOperatorTopology H
  change ContinuousOn (fun T : (H →L[ℂ] H) => ∑' n : ℕ, (1 / 2 : ℝ)^n * ‖⟪e n, T (e n)⟫_ℂ‖) b
  refine continuousOn_tsum (u := fun n => (1 / 2 : ℝ)^n * r) (fun n => ?_)
    (weightSummable.mul_right r) (fun n T hT => ?_)
  · have h :
        Continuous (fun T : (H →L[ℂ] H) => (ContinuousLinearMapWOT.ofCLM T : H →WOT[ℂ] H)) :=
      continuous_induced_dom
    exact (continuous_const.mul
      (ContinuousLinearMapWOT.continuous_inner_apply h (e n) (e n)).norm).continuousOn
  · rw [Real.norm_of_nonneg (by positivity)]
    exact mul_le_mul_of_nonneg_left ((diagonalBound he T n).trans
      (mem_closedBall_zero_iff.mp hT)) (by positivity)

private theorem diagonal_noncontinuous {e : ℕ → H} (he : Orthonormal ℂ e)
    {I : Type*} (f : (H →L[ℂ] H) →ₗ[ℂ] I → ℂ) :
    ¬ @Continuous (H →L[ℂ] H) ℝ (.induced f inferInstance) _ (diagonalSeminorm he) := by
  classical
  letI : TopologicalSpace (H →L[ℂ] H) := .induced f inferInstance
  intro hq
  let p : I → Seminorm ℂ (I → ℂ) := fun i =>
    (normSeminorm ℂ ℂ).comp (LinearMap.proj i)
  have hp : WithSeminorms p :=
    withSeminorms_pi (fun _ : I => norm_withSeminorms ℂ ℂ) |>.congr_equiv
      (Equiv.sigmaUnique I (fun _ => Fin 1)).symm
  obtain ⟨s, C, _, hs⟩ := Seminorm.bound_comp_of_isInducing hq hp
    (show IsInducing f from ⟨rfl⟩)
  -- More diagonal coefficients than tests give a nonzero vector in their common kernel.
  let n := s.card + 1
  let P : (Fin n → ℂ) →ₗ[ℂ] (H →L[ℂ] H) :=
    { toFun := fun a => ∑ j : Fin n, a j • rankOne ℂ (e j) (e j)
      map_add' := fun a b => by simp [add_smul, Finset.sum_add_distrib]
      map_smul' := fun c a => by simp [Finset.smul_sum, mul_smul] }
  let g : (Fin n → ℂ) →ₗ[ℂ] (s → ℂ) :=
    (LinearMap.pi fun i : s => (LinearMap.proj (↑i : I)).comp f).comp P
  have hng : ¬ Function.Injective g := by
    intro hg
    have h := LinearMap.finrank_le_finrank_of_injective hg
    simp only [Module.finrank_pi, Fintype.card_fin, Fintype.card_coe] at h
    omega
  have hex : ∃ a, g a = 0 ∧ a ≠ 0 := by
    by_contra! h
    exact hng ((injective_iff_map_eq_zero g).mpr h)
  obtain ⟨a, hga, ha⟩ := hex
  have hzero (i : s) : f (P a) i = 0 := congrFun hga i
  have hsup : (s.sup p) (f (P a)) = 0 := by
    apply le_antisymm _ (apply_nonneg _ _)
    exact Seminorm.finset_sup_apply_le (le_refl 0) fun i hi => by simp [p, hzero ⟨i, hi⟩]
  have hqzero : diagonalSeminorm he (P a) = 0 := by
    apply le_antisymm _ (apply_nonneg _ _)
    simpa [Seminorm.comp_apply, Seminorm.smul_apply, hsup] using hs (P a)
  apply ha
  ext j
  have hj : (1 / 2 : ℝ)^(j : ℕ) * ‖⟪e j, P a (e j)⟫_ℂ‖ ≤ 0 := by
    have hh := (diagonalSummable he (P a)).le_tsum (j : ℕ)
      (fun k _ => by positivity)
    exact hh.trans (le_of_eq hqzero)
  have hentry : ⟪e j, P a (e j)⟫_ℂ = a j := by
    simp only [P, LinearMap.coe_mk, AddHom.coe_mk, ContinuousLinearMap.sum_apply,
      ContinuousLinearMap.smul_apply, rankOne_apply, inner_sum, inner_smul_right]
    rw [Finset.sum_eq_single j]
    · simp [he.norm_eq_one]
    · intro k _ hkj
      have hne : (k : ℕ) ≠ (j : ℕ) := fun h => hkj (Fin.ext h)
      simp [orthonormal_iff_ite.mp he, hne]
    · simp
  rw [hentry] at hj
  change a j = 0
  by_contra hn
  exact (not_lt_of_ge hj) (mul_pos (by positivity) (norm_pos_iff.mpr hn))

private def wotEquiv : (H →L[ℂ] H) ≃ₗ[ℂ] (H →WOT[ℂ] H) :=
  (ContinuousLinearMapWOT.linearEquiv ℂ).symm

private theorem wotHaus : @T2Space (H →L[ℂ] H) (weakOperatorTopology H) := by
  letI : TopologicalSpace (H →L[ℂ] H) := weakOperatorTopology H
  exact (show IsEmbedding (wotEquiv (H := H)) from
    ⟨⟨rfl⟩, wotEquiv.injective⟩).t2Space

private theorem wotAdd : @IsTopologicalAddGroup (H →L[ℂ] H) (weakOperatorTopology H) _ :=
  topologicalAddGroup_induced wotEquiv.toLinearMap

private theorem wotSmul : @ContinuousSMul ℂ (H →L[ℂ] H) _ _ (weakOperatorTopology H) :=
  continuousSMul_induced wotEquiv.toLinearMap

private theorem wotLocallyConvex :
    @LocallyConvexSpace ℝ (H →L[ℂ] H) _ _ _ _ (weakOperatorTopology H) :=
  LocallyConvexSpace.induced (wotEquiv.toLinearMap.restrictScalars ℝ)

private theorem wotCompact [CompleteSpace H] :
    @IsCompact (H →L[ℂ] H) (weakOperatorTopology H) (Metric.closedBall 0 1) := by
  -- Riesz identifies every column of an operator with a weak-star functional.
  let D : H ≃ₗ⋆[ℂ] WeakDual ℂ H :=
    (toDual ℂ H).toLinearEquiv.trans StrongDual.toWeakDual
  let F : (H →L[ℂ] H) → (H → WeakDual ℂ H) := fun T x => D (T x)
  have hF (T : H →L[ℂ] H) (x y : H) : F T x y = ⟪T x, y⟫_ℂ := rfl
  have ht : weakOperatorTopology H = TopologicalSpace.induced F inferInstance := by
    apply le_antisymm
    · letI : TopologicalSpace (H →L[ℂ] H) := weakOperatorTopology H
      apply continuous_iff_le_induced.mp
      refine continuous_pi fun x => WeakDual.continuous_of_continuous_eval fun y => ?_
      have hc : Continuous (wotEquiv (H := H)) := continuous_induced_dom
      have h := Complex.continuous_conj.comp
        (ContinuousLinearMapWOT.continuous_inner_apply hc x y)
      change Continuous (fun T : H →L[ℂ] H => starRingEnd ℂ (⟪y, T x⟫_ℂ)) at h
      simpa only [hF, inner_conj_symm] using h
    · letI : TopologicalSpace (H →L[ℂ] H) := TopologicalSpace.induced F inferInstance
      apply continuous_iff_le_induced.mp
      apply ContinuousLinearMapWOT.continuous_iff.mpr
      intro x y
      have hc : Continuous F := continuous_induced_dom
      have h := (WeakDual.eval_continuous y).comp ((continuous_apply x).comp hc)
      change Continuous (fun T => F T x y) at h
      simp only [hF] at h
      change Continuous (fun T : H →L[ℂ] H => ⟪y, T x⟫_ℂ)
      have hh := Complex.continuous_conj.comp h
      change Continuous (fun T : H →L[ℂ] H => starRingEnd ℂ (⟪T x, y⟫_ℂ)) at hh
      simpa only [inner_conj_symm] using hh
  rw [ht]
  letI : TopologicalSpace (H →L[ℂ] H) := TopologicalSpace.induced F inferInstance
  rw [(show IsInducing F from ⟨rfl⟩).isCompact_iff]
  -- The image of the unit ball cuts out the semilinearity equations in a product
  -- of weak-star compact balls.
  let b : H → Set (WeakDual ℂ H) := fun x => WeakDual.toStrongDual ⁻¹' Metric.closedBall 0 ‖x‖
  let K : Set (H → WeakDual ℂ H) :=
    {g | (∀ x y, g (x + y) = g x + g y) ∧ (∀ (c : ℂ) x, g (c • x) = star c • g x)}
  have hK : IsClosed K := by
    have hEq : K = (⋂ x : H, ⋂ y : H, {g | g (x + y) = g x + g y}) ∩
        (⋂ c : ℂ, ⋂ x : H, {g | g (c • x) = star c • g x}) := by
      ext g
      simp [K]
    rw [hEq]
    exact (isClosed_iInter fun x => isClosed_iInter fun y =>
      isClosed_eq (continuous_apply (x + y)) ((continuous_apply x).add (continuous_apply y))).inter
      (isClosed_iInter fun c => isClosed_iInter fun x =>
        isClosed_eq (continuous_apply (c • x)) ((continuous_apply x).const_smul (star c)))
  have hNorm (x : H) : ‖WeakDual.toStrongDual (D x)‖ = ‖x‖ :=
    (toDual ℂ H).norm_map x
  have hImage : F '' Metric.closedBall 0 1 = Set.pi univ b ∩ K := by
    ext g
    constructor
    · rintro ⟨T, hT, rfl⟩
      refine ⟨fun x _ => ?_, ⟨fun x y => ?_, fun c x => ?_⟩⟩
      · apply mem_closedBall_zero_iff.mpr
        change ‖WeakDual.toStrongDual (D (T x))‖ ≤ ‖x‖
        rw [hNorm]
        exact T.le_of_opNorm_le (mem_closedBall_zero_iff.mp hT) x |>.trans_eq (one_mul _)
      · simp [F]
      · change D (T (c • x)) = (starRingEnd ℂ c) • D (T x)
        rw [map_smul, map_smulₛₗ]
    · rintro ⟨hb, ha, hs⟩
      let L : H →ₗ[ℂ] H :=
        { toFun := fun x => D.symm (g x)
          map_add' := fun x y => by simp [ha]
          map_smul' := fun c x => by
            change D.symm (g (c • x)) = c • D.symm (g x)
            rw [hs, map_smulₛₗ]
            simp }
      have hL (x : H) : ‖L x‖ ≤ ‖x‖ := by
        have hx : ‖WeakDual.toStrongDual (g x)‖ ≤ ‖x‖ :=
          mem_closedBall_zero_iff.mp (hb x (mem_univ x))
        change ‖D.symm (g x)‖ ≤ ‖x‖
        rw [← hNorm (D.symm (g x)), D.apply_symm_apply]
        exact hx
      let T := L.mkContinuous 1 (by simpa only [one_mul] using hL)
      refine ⟨T, mem_closedBall_zero_iff.mpr (L.mkContinuous_norm_le (by norm_num) _), ?_⟩
      funext x
      change D (D.symm (g x)) = g x
      exact D.apply_symm_apply _
  rw [hImage]
  exact (isCompact_univ_pi fun x => WeakDual.isCompact_closedBall
    (0 : StrongDual ℂ H) ‖x‖).of_isClosed_subset
    ((isClosed_set_pi fun x _ => WeakDual.isClosed_closedBall (0 : StrongDual ℂ H) ‖x‖).inter hK)
    inter_subset_left

private theorem ultraweakSummable (p : UltraweakTest H) (T : H →L[ℂ] H) :
    Summable (fun n => ⟪p.val.2 n, T (p.val.1 n)⟫_ℂ) := by
  refine Summable.of_norm_bounded
    ((p.property.1.add p.property.2).mul_left ‖T‖) (fun n => ?_)
  calc
    _ ≤ ‖p.val.2 n‖ * ‖T (p.val.1 n)‖ := norm_inner_le_norm _ _
    _ ≤ ‖p.val.2 n‖ * (‖T‖ * ‖p.val.1 n‖) :=
      mul_le_mul_of_nonneg_left (T.le_opNorm _) (norm_nonneg _)
    _ = ‖T‖ * (‖p.val.2 n‖ * ‖p.val.1 n‖) := by ring
    _ ≤ _ := mul_le_mul_of_nonneg_left
      (by nlinarith [sq_nonneg (‖p.val.2 n‖ - ‖p.val.1 n‖),
        mul_nonneg (norm_nonneg (p.val.2 n)) (norm_nonneg (p.val.1 n))])
      (norm_nonneg _)

private def ultraweakMap : (H →L[ℂ] H) →ₗ[ℂ] (UltraweakTest H → ℂ) where
  toFun T p := ∑' n, ⟪p.val.2 n, T (p.val.1 n)⟫_ℂ
  map_add' T S := by
    ext p
    simp only [Pi.add_apply, ContinuousLinearMap.add_apply, inner_add_right]
    exact (ultraweakSummable p T).tsum_add (ultraweakSummable p S)
  map_smul' c T := by
    ext p
    simp only [RingHom.id_apply, Pi.smul_apply, smul_eq_mul,
      ContinuousLinearMap.smul_apply, inner_smul_right, tsum_mul_left]

private theorem ultraweakMap_injective :
    Function.Injective (ultraweakMap (H := H)) := by
  classical
  intro T S h
  ext x
  apply ext_inner_left ℂ
  intro y
  let p : UltraweakTest H :=
    ⟨(fun n => if n = 0 then x else 0, fun n => if n = 0 then y else 0),
      ⟨summable_of_ne_finset_zero (s := {0}) (by aesop),
       summable_of_ne_finset_zero (s := {0}) (by aesop)⟩⟩
  have ht (R : H →L[ℂ] H) : ultraweakMap R p = ⟪y, R x⟫_ℂ := by
    change (∑' n, ⟪p.val.2 n, R (p.val.1 n)⟫_ℂ) = _
    rw [tsum_eq_single 0]
    · simp [p]
    · intro n hn
      simp [p, hn]
  simpa only [ht] using congrFun h p

private theorem finite_ultraweak [FiniteDimensional ℂ H]
    {τ : TopologicalSpace (H →L[ℂ] H)} (hτ : IsAdmissible H τ) :
    τ = ultraweakTopology H := by
  have hτmodule : @IsModuleTopology ℂ _ (H →L[ℂ] H) _ _ τ := by
    letI : TopologicalSpace (H →L[ℂ] H) := τ
    letI : IsTopologicalAddGroup (H →L[ℂ] H) := hτ.2.2.1
    letI : ContinuousSMul ℂ (H →L[ℂ] H) := hτ.2.2.2.1
    letI : T2Space (H →L[ℂ] H) := t2Space_antitone hτ.1 wotHaus
    exact isModuleTopologyOfFiniteDimensional
  have hu : @IsModuleTopology ℂ _ (H →L[ℂ] H) _ _ (ultraweakTopology H) := by
    letI : TopologicalSpace (H →L[ℂ] H) := ultraweakTopology H
    letI : IsTopologicalAddGroup (H →L[ℂ] H) := topologicalAddGroup_induced ultraweakMap
    letI : ContinuousSMul ℂ (H →L[ℂ] H) := continuousSMul_induced ultraweakMap
    letI : T2Space (H →L[ℂ] H) :=
      (show IsEmbedding (ultraweakMap (H := H)) from ⟨⟨rfl⟩, ultraweakMap_injective⟩).t2Space
    exact isModuleTopologyOfFiniteDimensional
  exact hτmodule.eq_moduleTopology'.trans hu.eq_moduleTopology'.symm


private theorem induced_agree {X : Type*} {t w : TopologicalSpace X} {K : Set X}
    (hw : @T2Space X w) (hle : t ≤ w) (hc : @IsCompact X t K) :
    t.induced (Subtype.val : K → X) = w.induced (Subtype.val : K → X) := by
  letI : TopologicalSpace X := w
  letI : T2Space X := hw
  letI : TopologicalSpace K := t.induced Subtype.val
  letI : CompactSpace K := (@isCompact_iff_compactSpace X t K).mp hc
  have h : Continuous (Subtype.val : K → X) :=
    continuous_iff_le_induced.mpr (induced_mono hle)
  exact (h.isClosedEmbedding Subtype.val_injective).isEmbedding.eq_induced

private theorem finestAdmissible [CompleteSpace H] :
    ∃ τ : TopologicalSpace (H →L[ℂ] H),
      IsAdmissible H τ ∧ ∀ σ, IsAdmissible H σ → τ ≤ σ := by
  let B := H →L[ℂ] H
  let w := weakOperatorTopology H
  let b : Set B := Metric.closedBall 0 1
  have hw : IsAdmissible H w := ⟨le_rfl, wotCompact, wotAdd, wotSmul, wotLocallyConvex⟩
  let I := {t : TopologicalSpace B // IsAdmissible H t}
  letI : Nonempty I := ⟨⟨w, hw⟩⟩
  -- Each admissible topology induces the WOT topology on the ball.
  let t : TopologicalSpace B := ⨅ i : I, i.val
  have hle (i : I) : t ≤ i.val := iInf_le _ i
  have hball : t.induced (Subtype.val : b → B) = w.induced (Subtype.val : b → B) := by
    change (⨅ i : I, i.val).induced _ = _
    rw [induced_iInf]
    simp_rw [show ∀ i : I, i.val.induced (Subtype.val : b → B) =
        w.induced (Subtype.val : b → B) from
      fun i => induced_agree wotHaus i.property.1 i.property.2.1]
    simp
  have hcompact : @IsCompact B t b := by
    apply (@isCompact_iff_compactSpace B t b).mpr
    change @CompactSpace b (t.induced Subtype.val)
    rw [hball]
    exact (@isCompact_iff_compactSpace B w b).mp wotCompact
  refine ⟨t, ⟨hle ⟨w, hw⟩, hcompact, ?_, ?_, ?_⟩, fun σ hσ => hle ⟨σ, hσ⟩⟩
  · exact topologicalAddGroup_iInf fun i : I => i.property.2.2.1
  · exact continuousSMul_iInf fun i : I => i.property.2.2.2.1
  · exact LocallyConvexSpace.iInf fun i : I => i.property.2.2.2.2

private abbrev seminormTopology (q : Seminorm ℂ (H →L[ℂ] H)) :
    TopologicalSpace (H →L[ℂ] H) :=
  q.toSeminormedAddCommGroup.toUniformSpace.toTopologicalSpace

private theorem diagonalAdmissible [CompleteSpace H] {e : ℕ → H} (he : Orthonormal ℂ e) :
    ∃ t : TopologicalSpace (H →L[ℂ] H),
      IsAdmissible H t ∧ @Continuous (H →L[ℂ] H) ℝ t _ (diagonalSeminorm he) := by
  let B := H →L[ℂ] H
  let b : Set B := Metric.closedBall 0 1
  let w := weakOperatorTopology H
  let q := diagonalSeminorm he
  let t := w ⊓ seminormTopology q
  letI : TopologicalSpace b := w.induced Subtype.val
  letI : CompactSpace b := (@isCompact_iff_compactSpace B w b).mp wotCompact
  -- Differences of points in the unit ball lie in the ball of radius two.
  have hd : Continuous (fun S : b × b => q ((S.1 : B) - (S.2 : B))) := by
    letI : TopologicalSpace B := w
    letI : IsTopologicalAddGroup B := wotAdd
    have hval : Continuous (Subtype.val : b → B) := continuous_induced_dom
    have hc := (hval.comp continuous_fst).sub (hval.comp continuous_snd)
    refine (diagonalContinuousOn he 2).comp_continuous hc fun S => ?_
    apply mem_closedBall_zero_iff.mpr
    exact (norm_sub_le _ _).trans
      (by linarith [mem_closedBall_zero_iff.mp S.1.property,
        mem_closedBall_zero_iff.mp S.2.property])
  have hvalq : @Continuous b B _ (seminormTopology q) Subtype.val := by
    letI : SeminormedAddCommGroup B := q.toSeminormedAddCommGroup
    letI : PseudoMetricSpace B := q.toSeminormedAddCommGroup.toPseudoMetricSpace
    apply (@continuous_iff_continuous_dist B b _ _ Subtype.val).mpr
    simp_rw [@dist_eq_norm B q.toSeminormedAddCommGroup]
    exact hd
  have hcont : @Continuous b B _ t Subtype.val :=
    continuous_inf_rng.mpr ⟨continuous_induced_dom, hvalq⟩
  have hcompact : @IsCompact B t b := by
    have himage : (Subtype.val : b → B) '' univ = b := by
      ext x
      simp
    exact himage ▸ isCompact_univ.image hcont
  have htq : (letI : TopologicalSpace B := seminormTopology q
      IsTopologicalAddGroup B ∧ ContinuousSMul ℂ B ∧ LocallyConvexSpace ℝ B) := by
    letI : SeminormedAddCommGroup B := q.toSeminormedAddCommGroup
    letI hN : @NormedSpace ℂ B _ q.toSeminormedAddCommGroup :=
      ⟨fun a v => le_of_eq (map_smul_eq_mul q a v)⟩
    letI : NormedSpace ℝ B := NormedSpace.restrictScalars ℝ ℂ B
    letI : TopologicalSpace B := seminormTopology q
    refine ⟨inferInstance, ?_, inferInstance⟩
    exact @IsBoundedSMul.continuousSMul ℂ B _ q.toSeminormedAddCommGroup.toPseudoMetricSpace
      _ _ _ (@NormedSpace.toIsBoundedSMul ℂ B _ q.toSeminormedAddCommGroup hN)
  refine ⟨t, ⟨inf_le_left, hcompact, ?_, ?_, ?_⟩, ?_⟩
  · exact topologicalAddGroup_inf wotAdd htq.1
  · exact @continuousSMul_inf ℂ B _ _ w (seminormTopology q) wotSmul htq.2.1
  · exact LocallyConvexSpace.inf wotLocallyConvex htq.2.2
  · have hq : @Continuous B ℝ (seminormTopology q) _ (fun x : B => q x) :=
      @continuous_norm B q.toSeminormedAddCommGroup.toSeminormedAddGroup
    exact continuous_inf_dom_right (t₁ := w) hq

private theorem exists_orthonormal (h : ¬ FiniteDimensional ℂ H) :
    ∃ e : ℕ → H, Orthonormal ℂ e := by
  let I := Module.Basis.ofVectorSpaceIndex ℂ H
  let b : Module.Basis I ℂ H := Module.Basis.ofVectorSpace ℂ H
  letI : Infinite I := not_finite_iff_infinite.mp fun hfin => by
    letI : Finite I := hfin
    exact h (Module.Finite.of_basis b)
  let k := Infinite.natEmbedding I
  exact ⟨gramSchmidtNormed ℂ (b ∘ k),
    gramSchmidtNormed_orthonormal (b.linearIndependent.comp k k.injective)⟩

theorem OMA.solution : type_of% @OMA.S_mo_442287.main := by
  intro H _ _ _
  constructor
  · rintro ⟨τ, hτ, hne, _⟩ hfin
    letI : FiniteDimensional ℂ H := hfin
    exact hne (finite_ultraweak hτ)
  · intro hinf
    obtain ⟨e, he⟩ := exists_orthonormal hinf
    obtain ⟨t, ht, hmin⟩ := finestAdmissible (H := H)
    obtain ⟨σ, hσ, hq⟩ := diagonalAdmissible he
    refine ⟨t, ht, ?_, fun ρ hρ hle => le_antisymm hle (hmin ρ hρ)⟩
    intro heq
    have h := continuous_le_dom (hmin σ hσ) hq
    rw [heq] at h
    exact diagonal_noncontinuous he ultraweakMap h
