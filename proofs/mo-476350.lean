import OMAStatements.S_mo_476350

/-!
Lozio. Pass to the Hilbert space of independent slots. On the common
kernel of the rows, the derivative moment factors through the data map
with its original bound. Extend it without loss, then the remaining
moment lies in the closed span of the constraint rows.
-/

open OMA.S_mo_476350 InnerProductSpace Set
open scoped RealInnerProductSpace InnerProductSpace

namespace Lozio

variable {W Y : Type} [NormedAddCommGroup W] [InnerProductSpace ℝ W] [CompleteSpace W]
  [NormedAddCommGroup Y] [InnerProductSpace ℝ Y] [CompleteSpace Y]

omit [CompleteSpace W] in
lemma ortho (R : Set W) (x : W) :
    x ∈ (Submodule.span ℝ R)ᗮ ↔ ∀ r ∈ R, ⟪r,x⟫ = 0 := by
  rw [Submodule.mem_orthogonal]
  refine ⟨fun h r hr => h r (Submodule.subset_span hr),?_⟩
  intro h r hr
  induction hr using Submodule.span_induction with
  | mem r hr => exact h r hr
  | zero => simp
  | add u v _ _ hu hv => rw [inner_add_left,hu,hv,add_zero]
  | smul a v _ hv => rw [real_inner_smul_left,hv,mul_zero]

lemma factor (P : Submodule ℝ W) (A : W →L[ℝ] Y) (q : W) (K : ℝ) (hk : 0 ≤ K)
    (h : ∀ x ∈ P, |⟪q,x⟫| ≤ K * ‖A x‖) :
    ∃ y : Y, ‖y‖ ≤ K ∧ ∀ x ∈ P, ⟪q,x⟫ = ⟪y,A x⟫ := by
  let L : P →ₗ[ℝ] Y := A.toLinearMap.comp P.subtype
  let D := LinearMap.range L
  let F : P →ₗ[ℝ] D := L.rangeRestrict
  have hsur : Function.Surjective F := by
    rintro ⟨_,x,rfl⟩
    exact ⟨x,rfl⟩
  obtain ⟨s,hs⟩ := LinearMap.exists_rightInverse_of_surjective F
    (LinearMap.range_eq_top.mpr hsur)
  have he (z : D) : A (s z) = (z:Y) := by
    exact congrArg (fun u : D => (u:Y)) (DFunLike.congr_fun hs z)
  let f : D →ₗ[ℝ] ℝ := ((toDual ℝ W q).toLinearMap.comp P.subtype).comp s
  have fval (z : D) : f z = ⟪q,(s z : W)⟫ := rfl
  have hb (z : D) : ‖f z‖ ≤ K * ‖z‖ := by
    rw [fval,Real.norm_eq_abs]
    simpa only [he,Submodule.coe_norm] using h (s z) (s z).property
  let G := f.mkContinuous K hb
  obtain ⟨g,hg,hgn⟩ := exists_extension_norm_eq D G
  refine ⟨(toDual ℝ Y).symm g,?_,?_⟩
  · rw [LinearIsometryEquiv.norm_map,hgn]
    exact G.opNorm_le_bound hk hb
  intro x hx
  let z := F ⟨x,hx⟩
  have hxz : (z:Y) = A x := rfl
  rw [toDual_symm_apply,← hxz,hg]
  change ⟪q,x⟫ = f z
  rw [fval]
  have h0 := h (x - (s z:W)) (P.sub_mem hx (s z).property)
  rw [map_sub,he,hxz,sub_self,norm_zero,mul_zero] at h0
  exact sub_eq_zero.mp (by rw [← inner_sub_right]; exact abs_nonpos_iff.mp h0)

lemma criterion (R : Set W) (A : W →L[ℝ] Y) (q : W) (K : ℝ) (hk : 0 ≤ K) :
    (∀ x, (∀ r ∈ R, ⟪r,x⟫ = 0) → |⟪q,x⟫| ≤ K * ‖A x‖) ↔
    ∃ y : Y, ‖y‖ ≤ K ∧ ∀ ε : ℝ, 0 < ε → ∃ r ∈ Submodule.span ℝ R,
      ‖q - ContinuousLinearMap.adjoint A y - r‖ < ε := by
  let P := Submodule.span ℝ R
  have test (u : W) : (∀ ε : ℝ, 0 < ε → ∃ r ∈ P, ‖u-r‖ < ε) ↔ u ∈ Pᗮᗮ := by
    rw [Submodule.orthogonal_orthogonal_eq_closure,← SetLike.mem_coe,
      Submodule.topologicalClosure_coe,Metric.mem_closure_iff]
    simp only [SetLike.mem_coe,dist_eq_norm]
  constructor
  · intro h
    obtain ⟨y,hy,he⟩ := factor Pᗮ A q K hk (fun x hx => h x ((ortho R x).mp hx))
    refine ⟨y,hy,(test _).mpr ?_⟩
    apply (Submodule.mem_orthogonal' _ _).mpr
    intro x hx
    rw [inner_sub_left,ContinuousLinearMap.adjoint_inner_left,he x hx,sub_self]
  · rintro ⟨y,hy,he⟩ x hx
    have hu := (Submodule.mem_orthogonal' _ _).mp ((test _).mp he) x ((ortho R x).mpr hx)
    rw [inner_sub_left,ContinuousLinearMap.adjoint_inner_left] at hu
    rw [sub_eq_zero.mp hu]
    exact (abs_real_inner_le_norm _ _).trans (mul_le_mul_of_nonneg_right hy (norm_nonneg _))

open MeasureTheory
open scoped ContDiff
noncomputable section

variable {d m : ℕ} {U : Set (E d)}

def zeroTest (U : Set (E d)) : Probe U where
  φ := 0
  smooth := contDiff_const
  compact := HasCompactSupport.zero
  jet := fun _ _ => 0
  agree := by
    intro k w
    filter_upwards [Lp.coeFn_zero ℝ 2 (volume.restrict U)] with x hx
    rw [hx]
    simp [Pi.zero_def]

def sumTest (p q : Probe U) : Probe U where
  φ := p.φ + q.φ
  smooth := p.smooth.add q.smooth
  compact := p.compact.add q.compact
  jet := fun k w => p.jet k w + q.jet k w
  agree := by
    intro k w
    filter_upwards [Lp.coeFn_add (p.jet k w) (q.jet k w),p.agree k w,q.agree k w]
      with x he hp hq
    rw [he,Pi.add_apply,hp,hq,iteratedFDeriv_add
      (contDiff_infty.mp p.smooth k)
      (contDiff_infty.mp q.smooth k)]
    rfl

def mulTest (c : ℝ) (p : Probe U) : Probe U where
  φ := c • p.φ
  smooth := contDiff_const.smul p.smooth
  compact := p.compact.smul_left (f := fun _ => c)
  jet := fun k w => c • p.jet k w
  agree := by
    intro k w
    filter_upwards [Lp.coeFn_smul c (p.jet k w),p.agree k w] with x he hp
    rw [he,Pi.smul_apply,hp,iteratedFDeriv_const_smul_apply
      (contDiff_infty.mp p.smooth k).contDiffAt]
    rfl

def pairs (U : Set (E d)) (w : Word d m) : Submodule ℝ (WithLp 2 (V U × V U)) where
  carrier := {z | ∃ p : Probe U, tsupport p.φ ⊆ U ∧ z.fst = p.base ∧ z.snd = p.deriv w}
  zero_mem' := by
    refine ⟨zeroTest U,by simp [zeroTest],rfl,?_⟩
    change (0 : V U) = _ • (0 : V U)
    rw [smul_zero]
  add_mem' := by
    rintro z y ⟨p,hp,h1,h2⟩ ⟨q,hq,h3,h4⟩
    refine ⟨sumTest p q,(tsupport_add p.φ q.φ).trans (union_subset hp hq),?_,?_⟩
    · change z.fst + y.fst = p.base + q.base
      rw [h1,h3]
    · change z.snd + y.snd = _
      rw [h2,h4]
      simp only [Probe.deriv,sumTest,smul_add]
  smul_mem' := by
    rintro c z ⟨p,hp,h1,h2⟩
    refine ⟨mulTest c p,(tsupport_smul_subset_right (fun _ => c) p.φ).trans hp,?_,?_⟩
    · change c • z.fst = c • p.base
      rw [h1]
    · change c • z.snd = _
      rw [h2]
      simp only [Probe.deriv,mulTest]
      rw [smul_comm]

lemma represent (w : Word d m) (v : V U) (K : ℝ) (hK : 0 ≤ K)
    (h : ∀ p : Probe U, tsupport p.φ ⊆ U → |⟪p.deriv w,v⟫| ≤ K * ‖p.base‖) :
    ∃ g : V U, ‖g‖ ≤ K ∧ ∀ p : Probe U, tsupport p.φ ⊆ U → ⟪p.base,g⟫ = ⟪p.deriv w,v⟫ := by
  let A := WithLp.fstL 2 ℝ (V U) (V U)
  let B := WithLp.sndL 2 ℝ (V U) (V U)
  have he (z : WithLp 2 (V U × V U)) :
      ⟪ContinuousLinearMap.adjoint B v,z⟫ = ⟪z.snd,v⟫ := by
    rw [ContinuousLinearMap.adjoint_inner_left,real_inner_comm]
    rfl
  have aux (z) (hz : z ∈ pairs U w) : |⟪ContinuousLinearMap.adjoint B v,z⟫| ≤ K * ‖A z‖ := by
    obtain ⟨p,hp,h1,h2⟩ := hz
    rw [he,h2]
    change _ ≤ K * ‖z.fst‖
    rw [h1]
    exact h p hp
  obtain ⟨g,hg,hgg⟩ := factor (pairs U w) A _ K hK aux
  refine ⟨g,hg,fun p hp => ?_⟩
  have hh := hgg (WithLp.toLp 2 (p.base,p.deriv w)) ⟨p,hp,rfl,rfl⟩
  rw [he] at hh
  rw [real_inner_comm]
  exact hh.symm

lemma row_test (L : Coeff U) (z : State U m) :
    Weak L z ↔ ∀ r ∈ rows m L, ⟪r,z⟫ = 0 := by
  constructor
  · rintro ⟨hu,hf,he⟩ r (⟨p,i,rfl⟩|⟨p,w,hp,rfl⟩|⟨p,hp,rfl⟩)
    · simpa only [row,inner_add_left,ContinuousLinearMap.adjoint_inner_left] using hu p i
    · simpa only [row,inner_sub_left,ContinuousLinearMap.adjoint_inner_left,sub_eq_zero]
        using hf p w hp
    · simpa only [row,inner_sub_left,inner_add_left,ContinuousLinearMap.adjoint_inner_left,
        ContinuousLinearMap.comp_apply,sum_inner,sub_eq_zero] using he p hp
  · intro h
    refine ⟨fun p i => ?_,fun p w hp => ?_,fun p hp => ?_⟩
    · simpa only [row,inner_add_left,ContinuousLinearMap.adjoint_inner_left]
        using h _ (Or.inl ⟨p,i,rfl⟩)
    · simpa only [row,inner_sub_left,ContinuousLinearMap.adjoint_inner_left,sub_eq_zero]
        using h _ (Or.inr (Or.inl ⟨p,w,hp,rfl⟩))
    · simpa only [row,inner_sub_left,inner_add_left,ContinuousLinearMap.adjoint_inner_left,
        ContinuousLinearMap.comp_apply,sum_inner,sub_eq_zero]
        using h _ (Or.inr (Or.inr ⟨p,hp,rfl⟩))

end
end Lozio

open Lozio in
theorem OMA.solution : type_of% @OMA.S_mo_476350.main := by
  intro d m U L C hC
  have eq (p : Probe U) (w : Word d (m+2)) (z : State U m) :
      ⟪row (p.deriv w) value,z⟫ = ⟪p.deriv w,value z⟫ :=
    ContinuousLinearMap.adjoint_inner_left _ _ _
  constructor
  · intro h p hp w
    apply (criterion (rows m L) datum (row (p.deriv w) value)
      (C * ‖p.base‖) (by positivity)).mp
    intro z hz
    obtain ⟨g,hg,he⟩ := h z ((row_test L z).mpr hz) w
    rw [eq,← he p hp]
    exact (abs_real_inner_le_norm _ _).trans
      ((mul_le_mul_of_nonneg_left hg (norm_nonneg _)).trans_eq (by ring))
  · intro h z hz w
    apply represent w (value z) _ (by positivity)
    intro p hp
    rw [← eq,show C * ‖datum z‖ * ‖p.base‖ = C * ‖p.base‖ * ‖datum z‖ by ring]
    exact (criterion (rows m L) datum (row (p.deriv w) value)
      (C * ‖p.base‖) (by positivity)).mpr (h p hp w) z ((row_test L z).mp hz)
