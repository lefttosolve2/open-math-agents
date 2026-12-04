import OMAStatements.S_mo_226484
import Mathlib

namespace OMA.MO226484
open MeasureTheory Filter Topology

def Kset : Set ℝ := insert 0 (Set.range (fun n : ℕ => 1 / ((n:ℝ) + 1)))

instance : CompactSpace Kset :=
  isCompact_iff_compactSpace.1 (tendsto_one_div_add_atTop_nhds_zero_nat).isCompact_insert_range

instance : Countable Kset := (Set.countable_insert.2 (Set.countable_range _)).to_subtype

noncomputable def xn (n : ℕ) : Kset := ⟨1 / ((n:ℝ) + 1), Set.mem_insert_of_mem _ ⟨n, rfl⟩⟩
def z0 : Kset := ⟨0, Set.mem_insert _ _⟩

instance : Nonempty Kset := ⟨z0⟩

lemma K_cases (x : Kset) : x = z0 ∨ ∃ n, x = xn n := by
  obtain ⟨v, hv⟩ := x
  rcases hv with h | ⟨n, rfl⟩
  · left; subst h; rfl
  · right; exact ⟨n, rfl⟩

lemma K_nonneg (x : Kset) : 0 ≤ x.1 := by
  rcases K_cases x with rfl | ⟨n, rfl⟩
  · simp [z0]
  · simp only [xn]; positivity

lemma sig_mem (x : Kset) : x.1 / (1 + x.1) ∈ Kset := by
  rcases K_cases x with rfl | ⟨n, rfl⟩
  · simp [z0, Kset]
  · refine Set.mem_insert_of_mem _ ⟨n + 1, ?_⟩
    simp only [xn]; push_cast; field_simp

noncomputable def sig : C(Kset, Kset) where
  toFun x := ⟨x.1 / (1 + x.1), sig_mem x⟩
  continuous_toFun := by
    refine Continuous.subtype_mk ?_ _
    exact continuous_subtype_val.div (continuous_const.add continuous_subtype_val)
      (fun x => (by have := K_nonneg x; linarith : (0:ℝ) < 1 + x.1).ne')

lemma sig_xn (n : ℕ) : sig (xn n) = xn (n + 1) := by
  apply Subtype.ext
  simp only [sig, xn, ContinuousMap.coe_mk]; push_cast; field_simp

lemma sig_z0 : sig z0 = z0 := by
  apply Subtype.ext; simp [sig, z0]

noncomputable def S : C(Kset, ℝ) →L[ℝ] C(Kset, ℝ) :=
  LinearMap.mkContinuous
    { toFun := fun f => f.comp sig
      map_add' := fun f g => by ext; simp
      map_smul' := fun c f => by ext; simp } 1
    (fun f => by
      rw [one_mul]
      exact (ContinuousMap.norm_le _ (norm_nonneg _)).2 (fun x => f.norm_coe_le_norm _))

lemma S_apply (f : C(Kset, ℝ)) (x : Kset) : S f x = f (sig x) := rfl

lemma S_norm : ‖S‖ ≤ 1 := LinearMap.mkContinuous_norm_le _ zero_le_one _

noncomputable def ev : C(Kset, ℝ) →L[ℝ] ℝ :=
  LinearMap.mkContinuous
    { toFun := fun f => f (xn 0)
      map_add' := fun f g => rfl
      map_smul' := fun c f => rfl } 1
    (fun f => by rw [one_mul]; exact f.norm_coe_le_norm _)

lemma ev_apply (f : C(Kset, ℝ)) : ev f = f (xn 0) := rfl

noncomputable def P0 : C(Kset, ℝ) →L[ℝ] C(Kset, ℝ) := ev.smulRight (1 : C(Kset, ℝ))

lemma P0_apply (f : C(Kset, ℝ)) (x : Kset) : P0 f x = f (xn 0) := by
  simp [P0, ev_apply]

noncomputable def T : C(Kset, ℝ) →L[ℝ] C(Kset, ℝ) := (1/4 : ℝ) • S + (3/4 : ℝ) • P0

lemma T_apply (f : C(Kset, ℝ)) (x : Kset) : T f x = 1/4 * f (sig x) + 3/4 * f (xn 0) := by
  simp [T, S_apply, P0_apply]

lemma T_pos (f : C(Kset, ℝ)) (hf : 0 ≤ f) : 0 ≤ T f := by
  rw [ContinuousMap.le_def] at hf ⊢
  intro x
  have h1 := hf (sig x); have h2 := hf (xn 0)
  simp only [ContinuousMap.zero_apply] at h1 h2 ⊢
  rw [T_apply]; linarith

lemma T_one : T 1 = 1 := by
  ext x; rw [T_apply]; simp; norm_num

lemma eig_iff (f : C(Kset, ℝ)) :
    f ∈ Module.End.eigenspace (T : C(Kset, ℝ) →ₗ[ℝ] C(Kset, ℝ)) 1 ↔ T f = f := by
  rw [Module.End.mem_eigenspace_iff, one_smul]; rfl

lemma eig_const (f : C(Kset, ℝ)) (h : T f = f) : f = f (xn 0) • (1 : C(Kset, ℝ)) := by
  have hx : ∀ x, 1/4 * f (sig x) + 3/4 * f (xn 0) = f x := fun x => by
    rw [← T_apply, h]
  have hn : ∀ n, f (xn n) = f (xn 0) := by
    intro n; induction n with
    | zero => rfl
    | succ n ih => have := hx (xn n); rw [sig_xn, ih] at this; linarith
  ext x
  simp only [ContinuousMap.smul_apply, ContinuousMap.one_apply, smul_eq_mul, mul_one]
  rcases K_cases x with rfl | ⟨n, rfl⟩
  · have := hx z0; rw [sig_z0] at this; linarith
  · exact hn n

lemma eig_eq : Module.End.eigenspace (T : C(Kset, ℝ) →ₗ[ℝ] C(Kset, ℝ)) 1 =
    Submodule.span ℝ {(1 : C(Kset, ℝ))} := by
  ext f
  rw [eig_iff, Submodule.mem_span_singleton]
  constructor
  · intro h; exact ⟨f (xn 0), (eig_const f h).symm⟩
  · rintro ⟨c, rfl⟩; rw [map_smul, T_one]

lemma eig_finrank :
    Module.finrank ℝ (Module.End.eigenspace (T : C(Kset, ℝ) →ₗ[ℝ] C(Kset, ℝ)) 1) = 1 := by
  rw [eig_eq]; exact finrank_span_singleton one_ne_zero

lemma eig_has : Module.End.HasEigenvalue (T : C(Kset, ℝ) →ₗ[ℝ] C(Kset, ℝ)) 1 :=
  Module.End.hasEigenvalue_of_hasEigenvector ⟨(eig_iff 1).2 T_one, one_ne_zero⟩

abbrev Alg := C(Kset, ℝ) →L[ℝ] C(Kset, ℝ)

lemma isUnit_A (β : ℝ) (hβ : 1/4 < |β|) : IsUnit (algebraMap ℝ Alg β - (1/4 : ℝ) • S) := by
  have hβ0 : β ≠ 0 := by intro h; rw [h, abs_zero] at hβ; linarith
  have ht : ‖(4 * β)⁻¹ • S‖ < 1 := by
    calc ‖(4 * β)⁻¹ • S‖ ≤ ‖(4 * β)⁻¹‖ * ‖S‖ := ContinuousLinearMap.opNorm_smul_le _ _
      _ ≤ ‖(4 * β)⁻¹‖ * 1 := by gcongr; exact S_norm
      _ < 1 := by
        rw [mul_one, norm_inv, Real.norm_eq_abs, abs_mul, abs_of_pos (by norm_num : (0:ℝ) < 4)]
        exact inv_lt_one_of_one_lt₀ (by linarith)
  have h1 : IsUnit (1 - (4 * β)⁻¹ • S) := by
    have := (Units.oneSub (R := Alg) ((4 * β)⁻¹ • S) ht).isUnit; rwa [Units.val_oneSub] at this
  have h2 : IsUnit (algebraMap ℝ Alg β) := (isUnit_iff_ne_zero.2 hβ0).map (algebraMap ℝ Alg)
  have : algebraMap ℝ Alg β - (1/4 : ℝ) • S = algebraMap ℝ Alg β * (1 - (4 * β)⁻¹ • S) := by
    rw [mul_sub, mul_one, Algebra.algebraMap_eq_smul_one, smul_mul_assoc, one_mul, smul_smul]
    congr 2; field_simp
  rw [this]; exact h2.mul h1

lemma isUnit_gap (β : ℝ) (hβ : 1/4 < |β|) (h1 : β ≠ 1) : IsUnit (algebraMap ℝ Alg β - T) := by
  set A := algebraMap ℝ Alg β - (1/4 : ℝ) • S with hA
  have hAu := isUnit_A β hβ
  set B : Alg := ↑(hAu.unit⁻¹) with hB
  have hAB : A * B = 1 := hAu.mul_val_inv
  have hBA : B * A = 1 := hAu.val_inv_mul
  have hβ4 : β - 1/4 ≠ 0 := by
    intro h; have : β = 1/4 := by linarith
    rw [this, abs_of_pos (by norm_num : (0:ℝ) < 1/4)] at hβ; linarith
  have hA1 : A (1 : C(Kset, ℝ)) = (β - 1/4) • (1 : C(Kset, ℝ)) := by
    ext x; simp [hA, Algebra.algebraMap_eq_smul_one, S_apply]
  have hB1 : B 1 = (β - 1/4)⁻¹ • (1 : C(Kset, ℝ)) := by
    have : B (A ((β - 1/4)⁻¹ • 1)) = (β - 1/4)⁻¹ • 1 := by
      rw [← ContinuousLinearMap.mul_apply, hBA]; rfl
    rw [map_smul, hA1, smul_smul, inv_mul_cancel₀ hβ4, one_smul] at this; exact this
  set d : ℝ := 3/4 * (β - 1/4)⁻¹ with hd
  have hd1 : 1 - d ≠ 0 := by
    intro h
    have h3 : 3/4 * (β - 1/4)⁻¹ = 1 := by linarith
    have h5 : 3/4 * (β - 1/4)⁻¹ * (β - 1/4) = β - 1/4 := by rw [h3, one_mul]
    rw [mul_assoc, inv_mul_cancel₀ hβ4, mul_one] at h5
    exact h1 (by linarith)
  have hBP : B * ((3/4 : ℝ) • P0) = d • P0 := by
    ext f x
    simp only [ContinuousLinearMap.mul_apply, ContinuousLinearMap.smul_apply, P0,
      ContinuousLinearMap.smulRight_apply, map_smul, hB1, ContinuousMap.smul_apply,
      ContinuousMap.one_apply, smul_eq_mul, hd]
    ring
  have hdecomp : algebraMap ℝ Alg β - T = A * (1 - d • P0) := by
    rw [mul_sub, mul_one, ← hBP, ← mul_assoc, hAB, one_mul, hA, T]; abel
  have hP : IsUnit (1 - d • P0) := by
    refine ⟨⟨1 - d • P0, 1 + (d / (1 - d)) • P0, ?_, ?_⟩, rfl⟩
    · ext f x
      simp only [ContinuousLinearMap.mul_apply, ContinuousLinearMap.sub_apply,
        ContinuousLinearMap.add_apply, ContinuousLinearMap.one_apply,
        ContinuousLinearMap.smul_apply, ContinuousMap.sub_apply, ContinuousMap.add_apply,
        ContinuousMap.smul_apply, P0_apply, smul_eq_mul]
      field_simp; ring
    · ext f x
      simp only [ContinuousLinearMap.mul_apply, ContinuousLinearMap.sub_apply,
        ContinuousLinearMap.add_apply, ContinuousLinearMap.one_apply,
        ContinuousLinearMap.smul_apply, ContinuousMap.sub_apply, ContinuousMap.add_apply,
        ContinuousMap.smul_apply, P0_apply, smul_eq_mul]
      field_simp; ring
  rw [hdecomp]; exact hAu.mul hP

lemma gap_T : sSup ((fun β : ℝ => |β|) '' (spectrum ℝ T \ {1})) < 1 := by
  have : sSup ((fun β : ℝ => |β|) '' (spectrum ℝ T \ {1})) ≤ 1/4 := by
    apply Real.sSup_le _ (by norm_num)
    rintro _ ⟨β, ⟨hβ, hne⟩, rfl⟩
    by_contra hlt
    exact (spectrum.mem_iff.1 hβ) (isUnit_gap β (not_le.1 hlt) (fun h => hne (Set.mem_singleton_iff.2 h)))
  linarith


noncomputable def w (n : ℕ) : ℝ := 3/4 * (1/4) ^ n

lemma w_pos (n : ℕ) : 0 < w n := by unfold w; positivity

lemma w_succ (n : ℕ) : w (n+1) = w n * (1/4) := by unfold w; ring

lemma w_summable : Summable w :=
  (summable_geometric_of_lt_one (by norm_num) (by norm_num)).mul_left _

lemma w_tsum : ∑' n, w n = 1 := by
  unfold w; rw [tsum_mul_left, tsum_geometric_of_lt_one (by norm_num) (by norm_num)]; norm_num

lemma tsum_ofReal_w : ∑' n, ENNReal.ofReal (w n) = 1 := by
  rw [← ENNReal.ofReal_tsum_of_nonneg (fun n => (w_pos n).le) w_summable, w_tsum,
    ENNReal.ofReal_one]

noncomputable def nu : Measure Kset :=
  Measure.sum (fun n => ENNReal.ofReal (w n) • Measure.dirac (xn n))

instance nu_prob : IsProbabilityMeasure nu := ⟨by
  rw [nu, Measure.sum_apply _ MeasurableSet.univ]
  simp only [Measure.smul_apply, Measure.dirac_apply_of_mem (Set.mem_univ _), smul_eq_mul,
    mul_one]
  exact tsum_ofReal_w⟩

lemma ae_nu {p : Kset → Prop} : (∀ᵐ x ∂nu, p x) ↔ ∀ n, p (xn n) := by
  rw [nu, Measure.ae_sum_iff]
  apply forall_congr'; intro n
  rw [Measure.ae_ennreal_smul_measure_iff (ENNReal.ofReal_pos.2 (w_pos n)).ne', ae_dirac_eq]
  rfl

lemma lint_nu (F : Kset → ENNReal) :
    ∫⁻ x, F x ∂nu = ∑' n, ENNReal.ofReal (w n) * F (xn n) := by
  rw [nu, lintegral_sum_measure]
  congr 1; ext n
  rw [lintegral_smul_measure, lintegral_dirac, smul_eq_mul]

noncomputable def Tf (g : Kset → ℝ) (x : Kset) : ℝ := 1/4 * g (sig x) + 3/4 * g (xn 0)

lemma contr (g : Kset → ℝ) : ∫⁻ x, ‖Tf g x‖ₑ ∂nu ≤ ∫⁻ x, ‖g x‖ₑ ∂nu := by
  rw [lint_nu, lint_nu]
  simp only [Tf, sig_xn]
  set a : ℕ → ENNReal := fun n => ‖g (xn n)‖ₑ with ha
  have hw0 : w 0 = 3/4 := by simp [w]
  have e1 : ‖(1/4 : ℝ)‖ₑ = ENNReal.ofReal (1/4) := Real.enorm_eq_ofReal (by norm_num)
  have e2 : ‖(3/4 : ℝ)‖ₑ = ENNReal.ofReal (3/4) := Real.enorm_eq_ofReal (by norm_num)
  calc ∑' n, ENNReal.ofReal (w n) * ‖1/4 * g (xn (n+1)) + 3/4 * g (xn 0)‖ₑ
      ≤ ∑' n, (ENNReal.ofReal (w (n+1)) * a (n+1) +
          ENNReal.ofReal (w n) * (ENNReal.ofReal (3/4) * a 0)) := by
        apply ENNReal.tsum_le_tsum; intro n
        calc ENNReal.ofReal (w n) * ‖1/4 * g (xn (n+1)) + 3/4 * g (xn 0)‖ₑ
            ≤ ENNReal.ofReal (w n) * (‖1/4 * g (xn (n+1))‖ₑ + ‖3/4 * g (xn 0)‖ₑ) := by
              gcongr; exact enorm_add_le _ _
          _ = _ := by
            rw [enorm_mul, enorm_mul, e1, e2, mul_add, w_succ, ENNReal.ofReal_mul (w_pos n).le]
            ring
    _ = ∑' n, ENNReal.ofReal (w (n+1)) * a (n+1) + ENNReal.ofReal (w 0) * a 0 := by
        rw [ENNReal.tsum_add, ENNReal.tsum_mul_right, tsum_ofReal_w, one_mul, hw0]
    _ = ∑' n, ENNReal.ofReal (w n) * a n := by
        conv_rhs => rw [tsum_eq_zero_add' ENNReal.summable]
        rw [add_comm]

lemma memLp_iff_lint (g : Kset → ℝ) : MemLp g 1 nu ↔ ∫⁻ x, ‖g x‖ₑ ∂nu < ⊤ := by
  rw [memLp_one_iff_integrable]
  exact ⟨fun h => h.2, fun h => ⟨(measurable_of_countable g).aestronglyMeasurable, h⟩⟩

lemma Tf_memLp {g : Kset → ℝ} (hg : MemLp g 1 nu) : MemLp (Tf g) 1 nu :=
  (memLp_iff_lint _).2 (lt_of_le_of_lt (contr g) ((memLp_iff_lint g).1 hg))

noncomputable def TbarL : Lp ℝ 1 nu →ₗ[ℝ] Lp ℝ 1 nu where
  toFun f := (Tf_memLp (Lp.memLp f)).toLp (Tf f)
  map_add' f g := by
    rw [← MemLp.toLp_add]
    apply MemLp.toLp_congr
    have e := ae_nu.1 (Lp.coeFn_add f g)
    refine ae_nu.2 (fun n => ?_)
    simp only [Tf, sig_xn, Pi.add_apply, e (n+1), e 0]; ring
  map_smul' c f := by
    rw [RingHom.id_apply, ← MemLp.toLp_const_smul]
    apply MemLp.toLp_congr
    have e := ae_nu.1 (Lp.coeFn_smul c f)
    refine ae_nu.2 (fun n => ?_)
    simp only [Tf, sig_xn, Pi.smul_apply, smul_eq_mul, e (n+1), e 0]; ring

noncomputable def Tbar : Lp ℝ 1 nu →L[ℝ] Lp ℝ 1 nu :=
  TbarL.mkContinuous 1 (fun f => by
    rw [one_mul]
    show ‖(Tf_memLp (Lp.memLp f)).toLp (Tf f)‖ ≤ ‖f‖
    rw [Lp.norm_toLp, Lp.norm_def, eLpNorm_one_eq_lintegral_enorm,
      eLpNorm_one_eq_lintegral_enorm]
    have hf := Lp.eLpNorm_ne_top f
    rw [eLpNorm_one_eq_lintegral_enorm] at hf
    exact ENNReal.toReal_mono hf (contr f))

lemma Tbar_ae (f : Lp ℝ 1 nu) : ∀ n, Tbar f (xn n) = Tf f (xn n) :=
  ae_nu.1 (MemLp.coeFn_toLp (Tf_memLp (Lp.memLp f)))

lemma toLp_atoms (u : C(Kset, ℝ)) :
    ∀ n, (ContinuousMap.toLp (E := ℝ) 1 nu ℝ u) (xn n) = u (xn n) :=
  ae_nu.1 (ContinuousMap.coeFn_toLp (p := 1) (𝕜 := ℝ) nu u)

lemma Tbar_ext (u : C(Kset, ℝ)) : Tbar (ContinuousMap.toLp (E := ℝ) 1 nu ℝ u) =
    ContinuousMap.toLp (E := ℝ) 1 nu ℝ (T u) := by
  apply Lp.ext
  refine ae_nu.2 (fun n => ?_)
  rw [Tbar_ae, toLp_atoms]
  simp only [Tf, sig_xn, toLp_atoms, T_apply]

lemma hcontr (u : C(Kset, ℝ)) : ∫ x, |T u x| ∂nu ≤ 1 * ∫ x, |u x| ∂nu := by
  rw [one_mul]
  have hfin : ∫⁻ x, ‖u x‖ₑ ∂nu ≠ ⊤ := by
    refine ne_of_lt (lt_of_le_of_lt (lintegral_mono (fun x => ?_ : ∀ x, ‖u x‖ₑ ≤ ‖u‖ₑ)) ?_)
    · exact enorm_le_iff_norm_le.2 (u.norm_coe_le_norm x)
    · rw [lintegral_const, measure_univ, mul_one]; exact enorm_lt_top
  have h1 : ∫ x, |T u x| ∂nu = (∫⁻ x, ‖T u x‖ₑ ∂nu).toReal := by
    rw [← integral_norm_eq_lintegral_enorm ((measurable_of_countable _).aestronglyMeasurable)]
    simp only [Real.norm_eq_abs]
  have h2 : ∫ x, |u x| ∂nu = (∫⁻ x, ‖u x‖ₑ ∂nu).toReal := by
    rw [← integral_norm_eq_lintegral_enorm ((measurable_of_countable _).aestronglyMeasurable)]
    simp only [Real.norm_eq_abs]
  rw [h1, h2]
  apply ENNReal.toReal_mono hfin
  have hT : ∀ x, T u x = Tf u x := fun x => by rw [T_apply]; rfl
  simp only [hT]; exact contr u

noncomputable def cb (b : ℝ) : ℝ := 3 / (4 * (1 - b))

noncomputable def fb (b : ℝ) (x : Kset) : ℝ := (4 * b) ^ (1 / x.1 - 1) - cb b

lemma fb_xn (b : ℝ) (n : ℕ) : fb b (xn n) = (4 * b) ^ n - cb b := by
  simp only [fb, xn]
  rw [one_div_one_div, add_sub_cancel_right, Real.rpow_natCast]

lemma fb_memLp (b : ℝ) (hb0 : 0 < b) (hb1 : b < 1) : MemLp (fb b) 1 nu := by
  rw [memLp_iff_lint, lint_nu]
  have hs : Summable (fun n => w n * |fb b (xn n)|) := by
    refine Summable.of_nonneg_of_le (fun n => mul_nonneg (w_pos n).le (abs_nonneg _))
      (fun n => ?_)
      (((summable_geometric_of_lt_one hb0.le hb1).mul_left (3/4)).add
        ((summable_geometric_of_lt_one (by norm_num : (0:ℝ) ≤ 1/4) (by norm_num)).mul_left
          (3/4 * |cb b|)))
    rw [fb_xn]
    have hp : (0:ℝ) < (4 * b) ^ n := pow_pos (by linarith) n
    calc w n * |(4 * b) ^ n - cb b| ≤ w n * ((4 * b) ^ n + |cb b|) := by
          gcongr
          · exact (w_pos n).le
          · exact (abs_sub _ _).trans (le_of_eq (by rw [abs_of_pos hp]))
      _ = 3/4 * b ^ n + 3/4 * |cb b| * (1/4) ^ n := by
          unfold w
          have h4 : (1/4:ℝ) ^ n * (4 * b) ^ n = b ^ n := by rw [← mul_pow]; congr 1; ring
          linear_combination (3/4) * h4
  calc ∑' n, ENNReal.ofReal (w n) * ‖fb b (xn n)‖ₑ
      = ∑' n, ENNReal.ofReal (w n * |fb b (xn n)|) := by
        congr 1; ext n; rw [ENNReal.ofReal_mul (w_pos n).le, Real.enorm_eq_ofReal_abs]
    _ = ENNReal.ofReal (∑' n, w n * |fb b (xn n)|) :=
        (ENNReal.ofReal_tsum_of_nonneg (fun n => mul_nonneg (w_pos n).le (abs_nonneg _)) hs).symm
    _ < ⊤ := ENNReal.ofReal_lt_top

lemma Tf_fb (b : ℝ) (hb1 : b < 1) (n : ℕ) : Tf (fb b) (xn n) = b * fb b (xn n) := by
  simp only [Tf, sig_xn, fb_xn, cb, pow_succ, pow_zero]
  have : (1 - b) ≠ 0 := by intro h; linarith
  field_simp; ring

lemma mem_spec (b : ℝ) (hb0 : 1/4 < b) (hb1 : b < 1) : b ∈ spectrum ℝ Tbar := by
  have hm := fb_memLp b (by linarith) hb1
  set F := hm.toLp (fb b) with hF
  have hFa : ∀ n, F (xn n) = fb b (xn n) := ae_nu.1 (MemLp.coeFn_toLp hm)
  have hF0 : F ≠ 0 := by
    intro h
    have h0 := Lp.coeFn_zero (E := ℝ) (p := 1) (μ := nu)
    rw [← h] at h0
    have h00 := ae_nu.1 h0 0
    have h01 := ae_nu.1 h0 1
    rw [hFa, fb_xn] at h00 h01
    simp only [Pi.zero_apply, pow_zero, pow_one] at h00 h01
    linarith
  have hT : Tbar F = b • F := by
    apply Lp.ext
    have hs := ae_nu.1 (Lp.coeFn_smul b F)
    refine ae_nu.2 (fun n => ?_)
    rw [Tbar_ae, hs n]
    simp only [Pi.smul_apply, smul_eq_mul]
    rw [hFa n, ← Tf_fb b hb1 n]
    simp only [Tf, sig_xn, hFa]
  rw [spectrum.mem_iff]
  rintro ⟨u, hu⟩
  have h1 : ((↑u⁻¹ * ↑u : (Lp ℝ 1 nu →L[ℝ] Lp ℝ 1 nu))) F = F := by rw [Units.inv_mul]; rfl
  have h2 : (algebraMap ℝ (Lp ℝ 1 nu →L[ℝ] Lp ℝ 1 nu) b - Tbar) F = 0 := by
    rw [ContinuousLinearMap.sub_apply, hT, Algebra.algebraMap_eq_smul_one,
      ContinuousLinearMap.smul_apply, ContinuousLinearMap.one_apply, sub_self]
  rw [ContinuousLinearMap.mul_apply, hu, h2, map_zero] at h1
  exact hF0 h1.symm

lemma lp_nontriv : Nontrivial (Lp ℝ 1 nu) := by
  refine ⟨⟨ContinuousMap.toLp (E := ℝ) 1 nu ℝ 1, 0, fun h => ?_⟩⟩
  have h1 := toLp_atoms 1 0
  have h0 := ae_nu.1 (Lp.coeFn_zero (E := ℝ) (p := 1) (μ := nu)) 0
  rw [h] at h1
  rw [h1] at h0
  simp at h0

lemma not_gap : ¬ sSup ((fun β : ℝ => |β|) '' (spectrum ℝ Tbar \ {1})) < 1 := by
  intro hlt
  have := lp_nontriv
  have hbdd : BddAbove ((fun β : ℝ => |β|) '' (spectrum ℝ Tbar \ {1})) := by
    refine ⟨‖Tbar‖, ?_⟩
    rintro _ ⟨β, ⟨hβ, _⟩, rfl⟩
    exact spectrum.norm_le_norm_of_mem hβ
  set s := sSup ((fun β : ℝ => |β|) '' (spectrum ℝ Tbar \ {1})) with hs
  have hm1 : max s (1/2) < 1 := max_lt hlt (by norm_num)
  have hm2 := le_max_left s (1/2)
  have hm3 := le_max_right s (1/2)
  set b := (max s (1/2) + 1) / 2 with hb
  have hb1 : b < 1 := by rw [hb]; linarith
  have hb0 : 1/4 < b := by rw [hb]; linarith
  have hbs : s < b := by rw [hb]; linarith
  have hmem : |b| ∈ (fun β : ℝ => |β|) '' (spectrum ℝ Tbar \ {1}) :=
    ⟨b, ⟨mem_spec b hb0 hb1, fun h => by rw [Set.mem_singleton_iff] at h; linarith⟩, rfl⟩
  have := le_csSup hbdd hmem
  rw [abs_of_pos (by linarith)] at this
  linarith

theorem refute_main : ¬ (type_of% @OMA.S_mo_226484.main) := by
  intro h
  exact not_gap (h Kset T 1 nu Tbar T_pos one_pos eig_has gap_T eig_finrank hcontr Tbar_ext)

end OMA.MO226484

theorem OMA.disproof : ¬ (type_of% @OMA.S_mo_226484.main) := OMA.MO226484.refute_main
