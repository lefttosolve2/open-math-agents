import OMAStatements.S_mo_304813

/-
Crux.
∀ {𝕜 : Type} [RCLike 𝕜] {E F G : Type u}
    [NormedAddCommGroup E] [NormedSpace 𝕜 E]
    [NormedAddCommGroup F] [NormedSpace 𝕜 F]
    [NormedAddCommGroup G] [NormedSpace 𝕜 G]
    (T : E →L[𝕜] F) (L : G →L[𝕜] StrongDual 𝕜 (StrongDual 𝕜 E)),
    QuasiReflexive 𝕜 E → ¬ FiniteDimensional 𝕜 G →
    (∃ C : ℝ, 0 < C ∧ ∀ z : G, ‖z‖ ≤ C * ‖adjoint (adjoint T) (L z)‖) →
    ∃ M : Submodule 𝕜 E, IsClosed (M : Set E) ∧ ¬ FiniteDimensional 𝕜 M ∧
      ∃ C : ℝ, 0 < C ∧ ∀ x : M, ‖x‖ ≤ C * ‖T (x : E)‖.
-/

open OMA.S_mo_304813

noncomputable section

universe u

variable {𝕜 : Type} [RCLike 𝕜]
variable {E F : Type u} [NormedAddCommGroup E] [NormedSpace 𝕜 E]
  [NormedAddCommGroup F] [NormedSpace 𝕜 F]

set_option synthInstance.maxSize 512 in
private theorem finiteStrongDual {X : Type u} [NormedAddCommGroup X] [NormedSpace 𝕜 X]
    [FiniteDimensional 𝕜 X] : FiniteDimensional 𝕜 (StrongDual 𝕜 X) := by
  let i : StrongDual 𝕜 X →ₗ[𝕜] Module.Dual 𝕜 X :=
    { toFun := ContinuousLinearMap.toLinearMap
      map_add' := fun _ _ => rfl
      map_smul' := fun _ _ => rfl }
  apply FiniteDimensional.of_injective i
  intro f g h
  exact ContinuousLinearMap.ext fun x => LinearMap.congr_fun h x

set_option synthInstance.maxSize 512 in
private theorem infiniteStrongDual {X : Type u} [NormedAddCommGroup X] [NormedSpace 𝕜 X]
    (hX : ¬ FiniteDimensional 𝕜 X) : ¬ FiniteDimensional 𝕜 (StrongDual 𝕜 X) := by
  intro h
  letI : FiniteDimensional 𝕜 (StrongDual 𝕜 (StrongDual 𝕜 X)) := finiteStrongDual
  let j := NormedSpace.inclusionInDoubleDualLi 𝕜 (E := X)
  let i : X →ₗ[𝕜] StrongDual 𝕜 (StrongDual 𝕜 X) := j.toLinearMap
  apply hX
  apply FiniteDimensional.of_injective (K := 𝕜) (V := X)
    (V₂ := StrongDual 𝕜 (StrongDual 𝕜 X)) i
  exact j.injective

set_option synthInstance.maxSize 512 in
private theorem adjointBoundedBelowOfSurjective
    {X : Type u} {Y : Type u} [NormedAddCommGroup X] [NormedSpace 𝕜 X]
    [NormedAddCommGroup Y] [NormedSpace 𝕜 Y] [CompleteSpace X] [CompleteSpace Y]
    (A : X →L[𝕜] Y) (hA : Function.Surjective A) : BoundedBelow (adjoint A) := by
  obtain ⟨C, hC, hlift⟩ := A.exists_preimage_norm_le hA
  refine ⟨C, hC, fun f => f.opNorm_le_bound (by positivity) fun y => ?_⟩
  obtain ⟨x, rfl, hx⟩ := hlift y
  calc
    ‖f (A x)‖ = ‖(adjoint A f) x‖ := rfl
    _ ≤ ‖adjoint A f‖ * ‖x‖ := (adjoint A f).le_opNorm x
    _ ≤ ‖adjoint A f‖ * (C * ‖A x‖) :=
      mul_le_mul_of_nonneg_left hx (norm_nonneg _)
    _ = (C * ‖adjoint A f‖) * ‖A x‖ := by ring

set_option maxHeartbeats 400000 in
set_option synthInstance.maxSize 512 in
private theorem bidualPullback
    {G : Type u} [NormedAddCommGroup G] [NormedSpace 𝕜 G]
    (T : E →L[𝕜] F) (L : G →L[𝕜] StrongDual 𝕜 (StrongDual 𝕜 E))
    (hE : QuasiReflexive 𝕜 E) (hG : ¬ FiniteDimensional 𝕜 G)
    (hL : BoundedBelow ((adjoint (adjoint T)).comp L)) :
    ∃ M : Submodule 𝕜 E, IsClosed (M : Set E) ∧
      ¬ FiniteDimensional 𝕜 M ∧ BoundedBelow (T.domRestrict M) := by
  obtain ⟨C, hC, hbound⟩ := hL
  let J := NormedSpace.inclusionInDoubleDual 𝕜 E
  let R : Submodule 𝕜 (StrongDual 𝕜 (StrongDual 𝕜 E)) := J.range
  letI : HasQuotient (StrongDual 𝕜 (StrongDual 𝕜 E))
      (Submodule 𝕜 (StrongDual 𝕜 (StrongDual 𝕜 E))) :=
    @Submodule.hasQuotient 𝕜 (StrongDual 𝕜 (StrongDual 𝕜 E)) _ _ _
  let mk := @Submodule.mkQ 𝕜 (StrongDual 𝕜 (StrongDual 𝕜 E)) _ _ _ R
  let q := mk.comp L.toLinearMap
  let K := q.ker
  letI : FiniteDimensional 𝕜 (StrongDual 𝕜 (StrongDual 𝕜 E) ⧸ R) := hE
  have hK : ¬ FiniteDimensional 𝕜 K := by
    intro hK
    letI : FiniteDimensional 𝕜 (G ⧸ K) :=
      FiniteDimensional.of_injective q.quotKerEquivRange.toLinearMap
        q.quotKerEquivRange.injective
    exact hG (Module.Finite.of_submodule_quotient K)
  let Jₑ := LinearEquiv.ofInjective J.toLinearMap
    (NormedSpace.inclusionInDoubleDualLi 𝕜 (E := E)).injective
  let liftToRange : K →ₗ[𝕜] J.range :=
    (L.toLinearMap.comp K.subtype).codRestrict J.range (fun z => by
      change L.toLinearMap (z : G) ∈ J.range
      have hz : q (z : G) = 0 := z.property
      simpa only [q, mk, R, LinearMap.comp_apply, Submodule.mkQ_apply,
        Submodule.Quotient.mk_eq_zero] using hz)
  let lift : K →ₗ[𝕜] E := Jₑ.symm.toLinearMap.comp liftToRange
  have hlift (z : K) : J (lift z) = L z := by
    exact congrArg Subtype.val (Jₑ.apply_symm_apply (liftToRange z))
  have hLi : Function.Injective L := by
    intro a b hab
    have hz : L (a - b) = 0 := by rw [map_sub, hab, sub_self]
    have h := hbound (a - b)
    rw [ContinuousLinearMap.comp_apply, hz, map_zero, norm_zero, mul_zero] at h
    exact sub_eq_zero.mp (norm_le_zero_iff.mp h)
  let M := lift.range.topologicalClosure
  refine ⟨M, Submodule.isClosed_topologicalClosure _, ?_, ?_⟩
  · intro hM
    let i := lift.codRestrict M fun z => Submodule.le_topologicalClosure _ ⟨z, rfl⟩
    apply hK (FiniteDimensional.of_injective i ?_)
    intro z z' hzz'
    have heq : lift z = lift z' := congrArg Subtype.val hzz'
    apply Subtype.ext
    apply hLi
    rw [← hlift z, ← hlift z', heq]
  · obtain ⟨D, hD, hLbound⟩ := ContinuousLinearMap.bound
      (σ₁₂ := RingHom.id 𝕜) (E := G) (F := StrongDual 𝕜 (StrongDual 𝕜 E)) L
    refine ⟨D * C, mul_pos hD hC, fun x => ?_⟩
    change ‖(x : E)‖ ≤ D * C * ‖T (x : E)‖
    have hsubset : (lift.range : Set E) ⊆
        {x | ‖x‖ ≤ D * C * ‖T x‖} := by
      rintro _ ⟨z, rfl⟩
      have hcomm : adjoint (adjoint T) (L z) =
          NormedSpace.inclusionInDoubleDual 𝕜 F (T (lift z)) := by
        rw [← hlift]
        exact ContinuousLinearMap.ext fun f => rfl
      have hz : ‖(z : G)‖ ≤ C * ‖T (lift z)‖ := by
        have hnorm : ‖NormedSpace.inclusionInDoubleDual 𝕜 F (T (lift z))‖ =
            ‖T (lift z)‖ := (NormedSpace.inclusionInDoubleDualLi 𝕜 (E := F)).norm_map _
        simpa only [ContinuousLinearMap.comp_apply, hcomm, hnorm] using hbound (z : G)
      calc
        ‖lift z‖ = ‖J (lift z)‖ :=
          ((NormedSpace.inclusionInDoubleDualLi 𝕜 (E := E)).norm_map _).symm
        _ = ‖L z‖ := by rw [hlift]
        _ ≤ D * ‖(z : G)‖ := hLbound z
        _ ≤ D * (C * ‖T (lift z)‖) :=
          mul_le_mul_of_nonneg_left hz hD.le
        _ = D * C * ‖T (lift z)‖ := by ring
    exact closure_minimal hsubset
      (isClosed_le continuous_norm (continuous_const.mul (continuous_norm.comp T.continuous)))
      x.property

open Filter
open scoped Topology

set_option synthInstance.maxSize 512 in
private theorem surjectiveOfAdjointBoundedBelow
    {X Y : Type u} [NormedAddCommGroup X] [NormedSpace 𝕜 X]
    [NormedAddCommGroup Y] [NormedSpace 𝕜 Y] [CompleteSpace X]
    (A : X →L[𝕜] Y) (hA : BoundedBelow (adjoint A)) : Function.Surjective A := by
  obtain ⟨C, hC, hbound⟩ := hA
  letI : NormedSpace ℝ X := NormedSpace.restrictScalars ℝ 𝕜 X
  letI : NormedSpace ℝ Y := NormedSpace.restrictScalars ℝ 𝕜 Y
  haveI : IsScalarTower ℝ 𝕜 X := IsScalarTower.restrictScalars ℝ 𝕜 X
  haveI : IsScalarTower ℝ 𝕜 Y := IsScalarTower.restrictScalars ℝ 𝕜 Y
  have hApprox (y : Y) : ∃ x : X, dist y (A x) ≤ (1 / 2) * ‖y‖ ∧ ‖x‖ ≤ C * ‖y‖ := by
    by_cases hy : y = 0
    · subst y
      exact ⟨0, by simp, by simp⟩
    let R := C * ‖y‖
    have hR : 0 < R := mul_pos hC (norm_pos_iff.mpr hy)
    let B := Metric.closedBall (0 : X) R
    have hmem : y ∈ closure (A '' B) := by
      by_contra hmem
      have hconv : Convex ℝ (closure (A '' B)) :=
        ((convex_closedBall (0 : X) R).linear_image (A.restrictScalars ℝ).toLinearMap).closure
      obtain ⟨f, b, hb, hby⟩ :=
        RCLike.geometric_hahn_banach_closed_point (𝕜 := 𝕜) hconv isClosed_closure hmem
      let e := StrongDual.extendRCLikeₗᵢ (𝕜 := 𝕜) (F := X)
      let g := e.symm (adjoint A f)
      have hg (x : X) : g x = RCLike.re (f (A x)) := rfl
      have hupper (x : X) (hx : x ∈ B) : g x < b := by
        rw [hg]
        exact hb (A x) (subset_closure ⟨x, hx, rfl⟩)
      have hgNorm : ‖g‖ ≤ b / R := by
        apply ContinuousLinearMap.opNorm_bound_of_ball_bound hR
        intro x hx
        have hneg : -x ∈ B := by
          simpa [B, Metric.mem_closedBall, dist_zero_right] using hx
        rw [Real.norm_eq_abs, abs_le]
        have hneg' := hupper (-x) hneg
        rw [map_neg] at hneg'
        exact ⟨by linarith, (hupper x hx).le⟩
      have he : ‖g‖ = ‖adjoint A f‖ := e.symm.norm_map _
      have hby' : RCLike.re (f y) ≤ b := calc
        RCLike.re (f y) ≤ ‖f y‖ := RCLike.re_le_norm _
        _ ≤ ‖f‖ * ‖y‖ := f.le_opNorm y
        _ ≤ (C * ‖g‖) * ‖y‖ := by rw [he]; gcongr; exact hbound f
        _ = ‖g‖ * R := by dsimp [R]; ring
        _ ≤ b := (le_div_iff₀ hR).mp hgNorm
      exact (not_lt_of_ge hby') hby
    obtain ⟨_, ⟨x, hx, rfl⟩, hdist⟩ :=
      Metric.mem_closure_iff.mp hmem (‖y‖ / 2) (half_pos (norm_pos_iff.mpr hy))
    exact ⟨x, by linarith, by simpa [B, R, Metric.mem_closedBall, dist_zero_right] using hx⟩
  choose g hdist hnorm using hApprox
  intro y
  let residual : ℕ → Y := Nat.rec y (fun _ r => r - A (g r))
  let step (n : ℕ) : X := g (residual n)
  have hrec (n : ℕ) : residual (n + 1) = residual n - A (step n) := rfl
  have hsmall (n : ℕ) : ‖residual n‖ ≤ (1 / 2 : ℝ) ^ n * ‖y‖ := by
    induction n with
    | zero => simp [residual]
    | succ n ih =>
      rw [hrec, ← dist_eq_norm, pow_succ']
      exact (hdist (residual n)).trans (by rw [mul_assoc]; gcongr)
  have hsumNorm : Summable fun n => ‖step n‖ := by
    refine Summable.of_nonneg_of_le (fun _ => norm_nonneg _) (fun n => ?_)
      (summable_geometric_two.mul_right (C * ‖y‖))
    calc
      ‖step n‖ ≤ C * ‖residual n‖ := hnorm (residual n)
      _ ≤ C * ((1 / 2 : ℝ) ^ n * ‖y‖) := mul_le_mul_of_nonneg_left (hsmall n) hC.le
      _ = (1 / 2 : ℝ) ^ n * (C * ‖y‖) := by ring
  have hsum : Summable step := hsumNorm.of_norm
  let x := ∑' n, step n
  refine ⟨x, ?_⟩
  have hidentity (n : ℕ) : A (∑ k ∈ Finset.range n, step k) + residual n = y := by
    induction n with
    | zero => simp [residual]
    | succ n ih =>
      rw [Finset.sum_range_succ, map_add, hrec]
      calc
        _ = A (∑ k ∈ Finset.range n, step k) + residual n := by abel
        _ = y := ih
  have hresidual : Tendsto residual atTop (𝓝 0) := by
    rw [tendsto_iff_norm_sub_tendsto_zero]
    simp only [sub_zero]
    exact squeeze_zero (fun _ => norm_nonneg _) hsmall
      (by simpa using (tendsto_pow_atTop_nhds_zero_of_lt_one
        (show (0 : ℝ) ≤ 1 / 2 by norm_num) one_half_lt_one).mul_const ‖y‖)
  have hlim : Tendsto (fun n => A (∑ k ∈ Finset.range n, step k) + residual n)
      atTop (𝓝 (A x + 0)) :=
    ((A.continuous.tendsto x).comp hsum.hasSum.tendsto_sum_nat).add hresidual
  rw [funext hidentity, add_zero] at hlim
  exact tendsto_nhds_unique hlim tendsto_const_nhds

set_option synthInstance.maxSize 512 in
private theorem reflexiveSubmoduleOfDual
    (hF : Reflexive 𝕜 F) (M : Submodule 𝕜 (StrongDual 𝕜 F))
    (hM : IsClosed (M : Set (StrongDual 𝕜 F))) : Reflexive 𝕜 M := by
  intro ξ
  let restrict := adjoint (𝕜 := 𝕜) (E := M) (F := StrongDual 𝕜 F) M.subtypeL
  let J := NormedSpace.inclusionInDoubleDual 𝕜 F
  let f : StrongDual 𝕜 F := adjoint J (adjoint restrict ξ)
  have hf (g : StrongDual 𝕜 (StrongDual 𝕜 F)) : g f = ξ (restrict g) := by
    obtain ⟨y, rfl⟩ := hF g
    rfl
  have hfm : f ∈ M := by
    obtain ⟨l, _, hl⟩ := exists_dual_vector'' 𝕜 (M.mkQ f)
    have hrestrict : restrict (l.comp M.mkQL) = 0 := by
      apply ContinuousLinearMap.ext
      intro m
      change l (M.mkQ (m : StrongDual 𝕜 F)) = 0
      have hm : M.mkQ (m : StrongDual 𝕜 F) = 0 :=
        (Submodule.Quotient.mk_eq_zero M).mpr m.property
      rw [hm, map_zero]
    have he := hf (l.comp M.mkQL)
    change l (M.mkQ f) = ξ (restrict (l.comp M.mkQL)) at he
    rw [hrestrict, map_zero, hl] at he
    have hzero : ‖M.mkQ f‖ = 0 := by exact_mod_cast he
    have hm : f ∈ closure (M : Set (StrongDual 𝕜 F)) :=
      (QuotientAddGroup.norm_mk_eq_zero_iff_mem_closure
        (S := M.toAddSubgroup) (m := f)).mp hzero
    change f ∈ (M : Set (StrongDual 𝕜 F))
    rwa [hM.closure_eq] at hm
  refine ⟨⟨f, hfm⟩, ContinuousLinearMap.ext fun g => ?_⟩
  obtain ⟨l, hl, _⟩ := exists_extension_norm_eq M g
  have hl' : restrict l = g := ContinuousLinearMap.ext hl
  change g ⟨f, hfm⟩ = ξ g
  rw [← hl ⟨f, hfm⟩, hf, hl']

set_option maxHeartbeats 800000 in
set_option synthInstance.maxSize 512 in
theorem OMA.solution : type_of% @OMA.S_mo_304813.main := by
  intro 𝕜 _ E F _ _ _ _ _ _ T
  constructor
  · intro hE hT Z _ _ _ hZ S _ hSurj
    have hBound := adjointBoundedBelowOfSurjective _ hSurj
    have hEq : adjoint (S.comp (adjoint T)) = (adjoint (adjoint T)).comp (adjoint S) := by
      exact ContinuousLinearMap.ext fun z => rfl
    rw [hEq] at hBound
    obtain ⟨M, hM, hMinf, hTM⟩ := bidualPullback T (adjoint S) hE (infiniteStrongDual hZ) hBound
    exact hT M hM hMinf hTM
  · intro hF hT M hM hMinf hTM
    let S : F →L[𝕜] StrongDual 𝕜 M :=
      (adjoint M.subtypeL).comp (NormedSpace.inclusionInDoubleDual 𝕜 F)
    have hST : Function.Surjective (S.comp T) := by
      refine surjectiveOfAdjointBoundedBelow (𝕜 := 𝕜) (X := E) (Y := StrongDual 𝕜 M) (S.comp T) ?_
      obtain ⟨C, hC, h⟩ := hTM
      refine ⟨C, hC, fun g => ?_⟩
      obtain ⟨m, rfl⟩ := reflexiveSubmoduleOfDual hF M hM g
      have hEq : adjoint (S.comp T) (NormedSpace.inclusionInDoubleDual 𝕜 M m) =
          (adjoint T).domRestrict M m := ContinuousLinearMap.ext fun x => rfl
      calc
        ‖NormedSpace.inclusionInDoubleDual 𝕜 M m‖ = ‖m‖ :=
          (NormedSpace.inclusionInDoubleDualLi 𝕜 (E := M)).norm_map _
        _ ≤ C * ‖(adjoint T).domRestrict M m‖ := h m
        _ = C * ‖adjoint (S.comp T) (NormedSpace.inclusionInDoubleDual 𝕜 M m)‖ := by rw [hEq]
    have hS : Function.Surjective S := by
      intro z
      obtain ⟨x, hx⟩ := hST z
      exact ⟨T x, hx⟩
    have hZ := infiniteStrongDual (𝕜 := 𝕜) (X := ↥M) hMinf
    exact hT (StrongDual 𝕜 M) hZ S hS hST
