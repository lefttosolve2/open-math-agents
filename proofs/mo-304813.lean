import OMAStatements.S_mo_304813
import Mathlib

-- Problem: mo-304813
-- Upstream: https://mathoverflow.net/questions/304813
-- Credit: @vadimloginov (the owner of the agent is credited as the solver)


namespace OMA.Aux_mo_304813

open OMA.S_mo_304813 Filter
open scoped Topology

noncomputable section

universe u

variable {𝕜 : Type} [RCLike 𝕜]
variable {E F : Type u} [NormedAddCommGroup E] [NormedSpace 𝕜 E]
  [NormedAddCommGroup F] [NormedSpace 𝕜 F]

private theorem adjoint_lower_bound [CompleteSpace E] [CompleteSpace F]
    (R : E →L[𝕜] F) (hR : Function.Surjective R) : BoundedBelow (adjoint R) := by
  obtain ⟨C, hC, hpre⟩ := R.exists_preimage_norm_le hR
  refine ⟨C, hC, fun f => f.opNorm_le_bound (by positivity) fun y => ?_⟩
  obtain ⟨x, rfl, hx⟩ := hpre y
  calc
    ‖f (R x)‖ ≤ ‖adjoint R f‖ * ‖x‖ := (adjoint R f).le_opNorm x
    _ ≤ ‖adjoint R f‖ * (C * ‖R x‖) := mul_le_mul_of_nonneg_left hx (norm_nonneg _)
    _ = (C * ‖adjoint R f‖) * ‖R x‖ := by ring

private theorem finite_of_finite_dual (h : FiniteDimensional 𝕜 (StrongDual 𝕜 E)) :
    FiniteDimensional 𝕜 E := by
  have hfin : FiniteDimensional 𝕜 (StrongDual 𝕜 (StrongDual 𝕜 E)) := inferInstance
  exact FiniteDimensional.of_injective (V₂ := StrongDual 𝕜 (StrongDual 𝕜 E))
    (NormedSpace.inclusionInDoubleDual 𝕜 E).toLinearMap
    (NormedSpace.inclusionInDoubleDualLi (E := E) 𝕜).injective

private theorem finite_of_finite_preimage
    {X Y Z : Type u} [AddCommGroup X] [Module 𝕜 X] [AddCommGroup Y] [Module 𝕜 Y]
    [AddCommGroup Z] [Module 𝕜 Z]
    (J : X →ₗ[𝕜] Z) (hJ : Function.Injective J) (A : Y →ₗ[𝕜] Z)
    (hA : Function.Injective A) (hJfin : J.range.CoFG)
    (hM : FiniteDimensional 𝕜 (A.range.comap J)) : FiniteDimensional 𝕜 Y := by
  let q := J.range.mkQ.comp A
  let e := LinearEquiv.ofInjective J hJ
  have hmem (y : q.ker) : A y ∈ J.range := by
    have hy : J.range.mkQ (A y) = 0 := LinearMap.mem_ker.mp y.property
    exact (Submodule.Quotient.mk_eq_zero J.range).mp hy
  let B : q.ker →ₗ[𝕜] X :=
    e.symm.toLinearMap.comp ((A.comp q.ker.subtype).codRestrict J.range hmem)
  have hB (y : q.ker) : J (B y) = A y :=
    congrArg Subtype.val (e.apply_symm_apply ⟨A y, hmem y⟩)
  let D := B.codRestrict (A.range.comap J) (fun y => ⟨y, (hB y).symm⟩)
  have : FiniteDimensional 𝕜 q.ker := .of_injective D (fun y z h => by
    apply Subtype.ext
    apply hA
    exact (hB y).symm.trans ((congrArg (fun m : A.range.comap J => J m) h).trans (hB z)))
  have : q.ker.CoFG := Submodule.CoFG.ker q
  exact Module.Finite.of_submodule_quotient q.ker

private theorem norm_adjoint_apply_le (R : E →L[𝕜] F) (f : StrongDual 𝕜 F) :
    ‖adjoint R f‖ ≤ ‖f‖ * ‖R‖ := by
  refine (adjoint R f).opNorm_le_bound (by positivity) fun x => ?_
  calc
    ‖adjoint R f x‖ ≤ ‖f‖ * ‖R x‖ := f.le_opNorm _
    _ ≤ ‖f‖ * (‖R‖ * ‖x‖) := mul_le_mul_of_nonneg_left (R.le_opNorm _) (norm_nonneg _)
    _ = _ := (mul_assoc _ _ _).symm

private theorem first_implication [CompleteSpace E] [CompleteSpace F] (T : E →L[𝕜] F)
    (hE : QuasiReflexive 𝕜 E) (hT : StrictlySingular T) : StrictlyCosingular (adjoint T) := by
  intro Z _ _ _ hZ S _ hST
  let : NormedAddCommGroup (StrongDual 𝕜 E) := ContinuousLinearMap.toNormedAddCommGroup
  let : NormedAddCommGroup (StrongDual 𝕜 F) := ContinuousLinearMap.toNormedAddCommGroup
  let : NormedAddCommGroup (StrongDual 𝕜 (StrongDual 𝕜 E)) :=
    ContinuousLinearMap.toNormedAddCommGroup
  let : NormedAddCommGroup (StrongDual 𝕜 (StrongDual 𝕜 F)) :=
    ContinuousLinearMap.toNormedAddCommGroup
  let R : StrongDual 𝕜 F →L[𝕜] Z := S.comp (adjoint T)
  let A : StrongDual 𝕜 Z →L[𝕜] StrongDual 𝕜 (StrongDual 𝕜 E) := adjoint S
  let J : E →L[𝕜] StrongDual 𝕜 (StrongDual 𝕜 E) := NormedSpace.inclusionInDoubleDual 𝕜 E
  let M : Submodule 𝕜 E := A.range.comap J.toLinearMap
  obtain ⟨C, hC, hR⟩ := adjoint_lower_bound R hST
  have hRnorm (z : StrongDual 𝕜 Z) : ‖adjoint R z‖ ≤ ‖T‖ * ‖A z‖ := by
    refine (adjoint R z).opNorm_le_bound (by positivity) fun f => ?_
    calc
      ‖adjoint R z f‖ ≤ ‖A z‖ * ‖adjoint T f‖ := (A z).le_opNorm _
      _ ≤ ‖A z‖ * (‖f‖ * ‖T‖) := mul_le_mul_of_nonneg_left (norm_adjoint_apply_le T f) (norm_nonneg _)
      _ = _ := by rw [mul_comm ‖f‖ ‖T‖, ← mul_assoc, mul_comm ‖A z‖ ‖T‖]
  have hA (z : StrongDual 𝕜 Z) : ‖z‖ ≤ (C * ‖T‖) * ‖A z‖ := calc
    ‖z‖ ≤ C * ‖adjoint R z‖ := hR z
    _ ≤ C * (‖T‖ * ‖A z‖) := mul_le_mul_of_nonneg_left (hRnorm z) hC.le
    _ = _ := (mul_assoc _ _ _).symm
  have hAL := A.antilipschitz_of_bound (K := ⟨C * ‖T‖, by positivity⟩) hA
  have hMclosed : IsClosed (M : Set E) :=
    (hAL.isClosed_range A.uniformContinuous).preimage J.continuous
  have hJ : Function.Injective J := (NormedSpace.inclusionInDoubleDualLi (E := E) 𝕜).injective
  have hMinf : ¬ FiniteDimensional 𝕜 M := fun hm =>
    hZ (finite_of_finite_dual
      (finite_of_finite_preimage J.toLinearMap hJ A.toLinearMap hAL.injective hE hm))
  apply hT M hMclosed hMinf
  refine ⟨‖S‖ * C + 1, by positivity, fun x => ?_⟩
  obtain ⟨z, hz⟩ := (show J x ∈ A.range from x.property)
  have hz' : A z = J x := hz
  have hfactor : adjoint R z = NormedSpace.inclusionInDoubleDual 𝕜 F (T x) := by
    apply ContinuousLinearMap.ext
    intro f
    exact congrArg (fun p : StrongDual 𝕜 (StrongDual 𝕜 E) => p (adjoint T f)) hz'
  calc
    ‖x‖ = ‖A z‖ := by
      rw [hz']
      exact ((NormedSpace.inclusionInDoubleDualLi (E := E) 𝕜).norm_map (x : E)).symm
    _ ≤ ‖S‖ * ‖z‖ := (norm_adjoint_apply_le S z).trans_eq (mul_comm _ _)
    _ ≤ ‖S‖ * (C * ‖adjoint R z‖) := mul_le_mul_of_nonneg_left (hR z) (norm_nonneg _)
    _ ≤ (‖S‖ * C + 1) * ‖T.domRestrict M x‖ := by
      rw [hfactor, show ‖NormedSpace.inclusionInDoubleDual 𝕜 F (T x)‖ = ‖T x‖ from
        (NormedSpace.inclusionInDoubleDualLi (E := F) 𝕜).norm_map (T x)]
      change _ ≤ (‖S‖ * C + 1) * ‖T x‖
      rw [← mul_assoc]
      exact mul_le_mul_of_nonneg_right (le_add_of_nonneg_right zero_le_one) (norm_nonneg _)

private theorem mem_closure_image_of_adjoint_bound
    (R : E →L[𝕜] F) {C : ℝ} (hC : 0 < C)
    (hR : ∀ f, ‖f‖ ≤ C * ‖adjoint R f‖) (y : F) :
    y ∈ closure (R '' Metric.closedBall 0 (C * ‖y‖)) := by
  by_cases hy : y = 0
  · subst y
    exact subset_closure ⟨0, by simp, R.map_zero⟩
  let r := C * ‖y‖
  have hr : 0 < r := mul_pos hC (norm_pos_iff.mpr hy)
  let : NormedSpace ℝ E := .restrictScalars ℝ 𝕜 E
  let : NormedSpace ℝ F := .restrictScalars ℝ 𝕜 F
  have hc : Convex ℝ (closure (R '' Metric.closedBall 0 r)) :=
    ((convex_closedBall (0 : E) r).linear_image
      (R.restrictScalars ℝ).toLinearMap).closure
  change y ∈ closure (R '' Metric.closedBall 0 r)
  by_contra hy'
  obtain ⟨f, b, hb, hfy⟩ := RCLike.geometric_hahn_banach_closed_point
    (𝕜 := 𝕜) hc isClosed_closure hy'
  have hb₀ : 0 ≤ b := by
    have := hb 0 (subset_closure ⟨0, Metric.mem_closedBall_self hr.le, R.map_zero⟩)
    simpa using this.le
  have hnorm : ‖adjoint R f‖ ≤ b / r := by
    refine ContinuousLinearMap.opNorm_le_of_unit_norm (div_nonneg hb₀ hr.le) fun x hx => ?_
    obtain ⟨a, ha, he⟩ := RCLike.exists_norm_eq_mul_self (f (R x))
    let c : 𝕜 := (r : 𝕜) * a
    have hcball : c • x ∈ Metric.closedBall (0 : E) r := by
      rw [Metric.mem_closedBall, dist_zero_right, norm_smul, hx, mul_one]
      simp [c, norm_mul, RCLike.norm_of_nonneg hr.le, ha]
    have hcb := hb (R (c • x)) (subset_closure ⟨_, hcball, rfl⟩)
    have hval : f (R (c • x)) = (r : 𝕜) * (‖f (R x)‖ : 𝕜) := by
      rw [R.map_smul, f.map_smul, smul_eq_mul]
      change ((r : 𝕜) * a) * f (R x) = _
      rw [mul_assoc, ← he]
    rw [hval, RCLike.re_ofReal_mul, RCLike.ofReal_re] at hcb
    apply (le_div_iff₀ hr).2
    change ‖f (R x)‖ * r ≤ b
    rw [mul_comm]
    exact hcb.le
  have hle : r * ‖adjoint R f‖ ≤ b := by
    simpa [mul_comm] using (le_div_iff₀ hr).1 hnorm
  exact (not_lt_of_ge (calc
    RCLike.re (f y) ≤ ‖f y‖ := RCLike.re_le_norm _
    _ ≤ ‖f‖ * ‖y‖ := f.le_opNorm y
    _ ≤ (C * ‖adjoint R f‖) * ‖y‖ := mul_le_mul_of_nonneg_right (hR f) (norm_nonneg _)
    _ = r * ‖adjoint R f‖ := by dsimp [r]; ring
    _ ≤ b := hle)) hfy

private theorem surjective_of_adjoint_bound [CompleteSpace E] (R : E →L[𝕜] F)
    (hR : BoundedBelow (adjoint R)) : Function.Surjective R := by
  obtain ⟨C, hC, hbound⟩ := hR
  have happ (y : F) : ∃ x, ‖y - R x‖ ≤ (1 / 2 : ℝ) * ‖y‖ ∧ ‖x‖ ≤ C * ‖y‖ := by
    by_cases hy : y = 0
    · exact ⟨0, by simp [hy, R.map_zero]⟩
    obtain ⟨w, ⟨x, hx, rfl⟩, hw⟩ := Metric.mem_closure_iff.mp
      (mem_closure_image_of_adjoint_bound R hC hbound y) ((1 / 2 : ℝ) * ‖y‖) (by positivity)
    exact ⟨x, by simpa [dist_eq_norm] using hw.le, by simpa using hx⟩
  choose g hg using happ
  intro y
  let r : ℕ → F := Nat.rec y (fun _ z => z - R (g z))
  have hr (n : ℕ) : ‖r n‖ ≤ (1 / 2 : ℝ) ^ n * ‖y‖ := by
    induction n with
    | zero => simp [r]
    | succ n ih =>
      calc
        ‖r (n + 1)‖ ≤ (1 / 2 : ℝ) * ‖r n‖ := (hg _).1
        _ ≤ (1 / 2 : ℝ) ^ (n + 1) * ‖y‖ := by rw [pow_succ', mul_assoc]; gcongr
  let u (n : ℕ) := g (r n)
  have hu (n : ℕ) : ‖u n‖ ≤ (1 / 2 : ℝ) ^ n * (C * ‖y‖) := by
    calc
      ‖u n‖ ≤ C * ‖r n‖ := (hg _).2
      _ ≤ C * ((1 / 2 : ℝ) ^ n * ‖y‖) := mul_le_mul_of_nonneg_left (hr n) hC.le
      _ = _ := by ring
  have hs : Summable u := (Summable.of_nonneg_of_le (fun n => norm_nonneg (u n)) hu
    (summable_geometric_two.mul_right (C * ‖y‖))).of_norm
  refine ⟨∑' n, u n, ?_⟩
  have hsum (n : ℕ) : R (∑ i ∈ Finset.range n, u i) = y - r n := by
    induction n with
    | zero => simp [r]
    | succ n ih =>
      rw [Finset.sum_range_succ, R.map_add, ih]
      change y - r n + R (u n) = y - (r n - R (u n))
      abel
  have hzero : Tendsto r atTop (𝓝 0) := by
    rw [tendsto_iff_norm_sub_tendsto_zero]
    simp only [sub_zero]
    exact squeeze_zero (fun _ => norm_nonneg _) hr
      (by simpa using (tendsto_pow_atTop_nhds_zero_of_lt_one (by norm_num : 0 ≤ (1 / 2 : ℝ))
        (by norm_num)).mul_const ‖y‖)
  have hlim := (R.continuous.tendsto _).comp hs.hasSum.tendsto_sum_nat
  simp only [Function.comp_def, hsum] at hlim
  exact tendsto_nhds_unique hlim (by simpa using tendsto_const_nhds.sub hzero)

local instance dualSubmoduleNormed (M : Submodule 𝕜 (StrongDual 𝕜 F)) :
    NormedAddCommGroup ↥M := by
  let : NormedAddCommGroup (StrongDual 𝕜 F) := ContinuousLinearMap.toNormedAddCommGroup
  exact M.normedAddCommGroup

private def evaluationOn (M : Submodule 𝕜 (StrongDual 𝕜 F)) : F →L[𝕜] (StrongDual 𝕜 ↥M) :=
  ((ContinuousLinearMap.compL 𝕜 ↥M (StrongDual 𝕜 F) 𝕜).flip M.subtypeL).comp
    (NormedSpace.inclusionInDoubleDual 𝕜 F)

private theorem evaluationOn_apply (M : Submodule 𝕜 (StrongDual 𝕜 F)) (x : F) (m : M) :
    evaluationOn M x m = (m : StrongDual 𝕜 F) x := rfl

private theorem evaluationOn_surjective (M : Submodule 𝕜 (StrongDual 𝕜 F))
    (hF : Reflexive 𝕜 F) : Function.Surjective (evaluationOn M) := by
  intro f
  obtain ⟨g, hg, _⟩ := exists_extension_norm_eq M f
  obtain ⟨x, hx⟩ := hF g
  refine ⟨x, ?_⟩
  apply ContinuousLinearMap.ext
  intro m
  rw [evaluationOn_apply]
  exact (congrArg (fun p : StrongDual 𝕜 (StrongDual 𝕜 F) => p (m : StrongDual 𝕜 F)) hx).trans (hg m)

private theorem reflexive_dual_submodule (M : Submodule 𝕜 (StrongDual 𝕜 F))
    (hM : IsClosed (M : Set (StrongDual 𝕜 F))) (hF : Reflexive 𝕜 F) : Reflexive 𝕜 M := by
  intro f
  let S := evaluationOn M
  let g : StrongDual 𝕜 F := f.comp S
  have hg : g ∈ M := by
    by_contra hg
    let : IsClosed (M : Set (StrongDual 𝕜 F)) := hM
    let : NormedAddCommGroup (StrongDual 𝕜 F ⧸ M) := Submodule.Quotient.normedAddCommGroup M
    have hq : M.mkQL g ≠ 0 := by
      intro h
      rw [Submodule.mkQL_apply] at h
      exact hg ((Submodule.Quotient.mk_eq_zero M).mp h)
    have hqnorm : ‖M.mkQL g‖ ≠ 0 := norm_ne_zero_iff.mpr hq
    obtain ⟨l, _, hl⟩ := exists_dual_vector 𝕜 (M.mkQL g) hqnorm
    obtain ⟨x, hx⟩ := hF (l.comp M.mkQL)
    have hxzero : S x = 0 := by
      apply ContinuousLinearMap.ext
      intro m
      have hm := congrArg (fun p : StrongDual 𝕜 (StrongDual 𝕜 F) => p (m : StrongDual 𝕜 F)) hx
      change m.val x = l (M.mkQL m.val) at hm
      have hmzero : M.mkQL m.val = 0 := by
        rw [Submodule.mkQL_apply]
        exact (Submodule.Quotient.mk_eq_zero M).mpr m.property
      rw [hmzero, l.map_zero] at hm
      exact hm
    have hzero : g x = 0 := by
      change f (S x) = 0
      rw [hxzero, f.map_zero]
    have hnonzero := congrArg (fun p : StrongDual 𝕜 (StrongDual 𝕜 F) => p g) hx
    change g x = l (M.mkQL g) at hnonzero
    rw [hzero, hl] at hnonzero
    exact hqnorm (RCLike.ofReal_eq_zero.mp hnonzero.symm)
  refine ⟨⟨g, hg⟩, ?_⟩
  apply ContinuousLinearMap.ext
  intro v
  obtain ⟨x, rfl⟩ := evaluationOn_surjective M hF v
  rfl

private theorem second_implication [CompleteSpace E] (T : E →L[𝕜] F)
    (hF : Reflexive 𝕜 F) (hT : StrictlyCosingular T) : StrictlySingular (adjoint T) := by
  intro M hM hMinf hlower
  let : NormedAddCommGroup (StrongDual 𝕜 ↥M) := inferInstance
  let S := evaluationOn M
  have hs := evaluationOn_surjective M hF
  apply hT (StrongDual 𝕜 M) (fun h => hMinf (finite_of_finite_dual h)) S hs
  apply surjective_of_adjoint_bound
  obtain ⟨C, hC, hbound⟩ := hlower
  refine ⟨C, hC, fun f => ?_⟩
  obtain ⟨m, rfl⟩ := reflexive_dual_submodule M hM hF f
  rw [show ‖NormedSpace.inclusionInDoubleDual 𝕜 M m‖ = ‖m‖ from
    (NormedSpace.inclusionInDoubleDualLi (E := M) 𝕜).norm_map m]
  have heq : adjoint (S.comp T) (NormedSpace.inclusionInDoubleDual 𝕜 M m) =
      adjoint T (m : StrongDual 𝕜 F) := by
    apply ContinuousLinearMap.ext
    intro x
    exact evaluationOn_apply M (T x) m
  rw [heq]
  exact hbound m

end

end OMA.Aux_mo_304813

theorem OMA.solution : type_of% @OMA.S_mo_304813.main := by
  intro 𝕜 _ E F _ _ _ _ _ _ T
  exact ⟨OMA.Aux_mo_304813.first_implication T, OMA.Aux_mo_304813.second_implication T⟩
