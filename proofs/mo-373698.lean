import OMAStatements.S_mo_373698
import Mathlib.Analysis.Calculus.ContDiff.Operations
import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.Comp
import Mathlib.Analysis.Calculus.Deriv.Inv
import Mathlib.Analysis.Calculus.Deriv.Inverse
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.FDeriv.Add
import Mathlib.Analysis.Calculus.FDeriv.Comp
import Mathlib.Analysis.Calculus.FDeriv.Mul
import Mathlib.Analysis.Calculus.FDeriv.Symmetric
import Mathlib.Analysis.Calculus.LocalExtr.Basic
import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Analysis.Calculus.ParametricIntegral
import Mathlib.Analysis.Calculus.ParametricIntervalIntegral
import Mathlib.Analysis.InnerProductSpace.Calculus
import Mathlib.Analysis.InnerProductSpace.Dual
import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.Analysis.SpecialFunctions.Log.Deriv
import Mathlib.Analysis.SpecialFunctions.Sqrt
import Mathlib.LinearAlgebra.Matrix.Determinant.Basic
import Mathlib.LinearAlgebra.Matrix.Hermitian
import Mathlib.LinearAlgebra.Matrix.NonsingularInverse
import Mathlib.MeasureTheory.Function.ContinuousMapDense
import Mathlib.MeasureTheory.Function.L2Space
import Mathlib.MeasureTheory.Integral.Bochner.ContinuousLinearMap
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import Mathlib.MeasureTheory.Integral.Prod
import Mathlib.Topology.ContinuousMap.Bounded.ArzelaAscoli
import Mathlib.Topology.ContinuousMap.SecondCountableSpace
import Mathlib.Topology.MetricSpace.Bounded
import Mathlib.Topology.OpenPartialHomeomorph.Basic
import Mathlib.Topology.Order.IntermediateValue

namespace MO373698Proof

universe u

open OMA.S_mo_373698

/-! ### Section 1: 2D Wirtinger & Laplacian identities -/

noncomputable def laplacian (u : ℂ → ℝ) (z : ℂ) : ℝ :=
  fderiv ℝ (fun w : ℂ => fderiv ℝ u w 1) z 1 +
    fderiv ℝ (fun w : ℂ => fderiv ℝ u w Complex.I) z Complex.I

lemma hasDerivAt_line_of_fderiv {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (g : ℂ → E) (z v : ℂ) (hg : DifferentiableAt ℝ g z) :
    HasDerivAt (fun t : ℝ => g (z + (t : ℂ) • v)) (fderiv ℝ g z v) 0 := by
  have hlin : HasDerivAt (fun t : ℝ => z + (t : ℂ) • v) v 0 := by
    have h1 : HasDerivAt (fun t : ℝ => z + t • v) v 0 := by
      simpa using (hasDerivAt_id (0 : ℝ)).smul_const v |>.const_add z
    simpa [Complex.real_smul] using h1
  have hg0 : HasFDerivAt g (fderiv ℝ g z) (z + ((0 : ℝ) : ℂ) • v) := by simpa using hg.hasFDerivAt
  exact hg0.comp_hasDerivAt (0 : ℝ) hlin

lemma realDirDeriv_one_ofReal (u : ℂ → ℝ) (z : Cn 1) (v : ℂ)
    (hu : DifferentiableAt ℝ u (z 0)) :
    realDirDeriv (fun w : Cn 1 => (u (w 0) : ℂ)) z (fun _ => v) =
      (fderiv ℝ u (z 0) v : ℂ) := by
  have h1 : (fun t : ℝ => (u ((z + (t : ℂ) • (fun _ : Fin 1 => v)) 0) : ℂ)) =
      (fun t : ℝ => (u (z 0 + (t : ℂ) • v) : ℂ)) := by
    ext t; rfl
  unfold realDirDeriv
  rw [h1]
  have hd : HasDerivAt (fun t : ℝ => u (z 0 + (t : ℂ) • v)) (fderiv ℝ u (z 0) v) 0 :=
    hasDerivAt_line_of_fderiv u (z 0) v hu
  exact (Complex.ofRealCLM.hasFDerivAt.comp_hasDerivAt 0 hd).deriv

lemma ddbar_one_ofReal (u : ℂ → ℝ) (z : Cn 1) (hu : ContDiffAt ℝ 2 u (z 0)) :
    ddbar (fun w : Cn 1 => (u (w 0) : ℂ)) z 0 0 =
      (((4 : ℝ)⁻¹ * laplacian u (z 0) : ℝ) : ℂ) := by
  have hpi1 : (Pi.single (0 : Fin 1) (1 : ℂ) : Cn 1) = fun _ => 1 := by
    ext j; fin_cases j; simp
  have hpiI : (Pi.single (0 : Fin 1) Complex.I : Cn 1) = fun _ => Complex.I := by
    ext j; fin_cases j; simp
  have hdiff : ∀ᶠ w in nhds (z 0), DifferentiableAt ℝ u w :=
    (hu.eventually (by simp)).mono fun w hw => hw.differentiableAt (by norm_num)
  have hdbar_ev : (fun w : Cn 1 => dbarDeriv (fun q : Cn 1 => (u (q 0) : ℂ)) w 0) =ᶠ[nhds z]
      (fun w : Cn 1 => (2 : ℂ)⁻¹ *
        ((fderiv ℝ u (w 0) 1 : ℂ) + Complex.I * (fderiv ℝ u (w 0) Complex.I : ℂ))) := by
    have hcont : ContinuousAt (fun w : Cn 1 => w 0) z := continuousAt_apply 0 z
    filter_upwards [hcont.eventually hdiff] with w hw
    unfold dbarDeriv
    rw [hpi1, hpiI, realDirDeriv_one_ofReal u w 1 hw, realDirDeriv_one_ofReal u w Complex.I hw]
  have hdu : DifferentiableAt ℝ (fderiv ℝ u) (z 0) :=
    (hu.fderiv_right (m := 1) le_rfl).differentiableAt one_ne_zero
  have hd1 : DifferentiableAt ℝ (fun x : ℂ => fderiv ℝ u x 1) (z 0) :=
    hdu.clm_apply (differentiableAt_const _)
  have hdI : DifferentiableAt ℝ (fun x : ℂ => fderiv ℝ u x Complex.I) (z 0) :=
    hdu.clm_apply (differentiableAt_const _)
  let g : ℂ → ℂ := fun x =>
    (2 : ℂ)⁻¹ * ((fderiv ℝ u x 1 : ℂ) + Complex.I * (fderiv ℝ u x Complex.I : ℂ))
  have hrdd : ∀ v : ℂ,
      realDirDeriv (fun w : Cn 1 => dbarDeriv (fun q : Cn 1 => (u (q 0) : ℂ)) w 0) z
        (fun _ => v) =
      (2 : ℂ)⁻¹ * ((fderiv ℝ (fun x => fderiv ℝ u x 1) (z 0) v : ℂ) +
        Complex.I * (fderiv ℝ (fun x => fderiv ℝ u x Complex.I) (z 0) v : ℂ)) := by
    intro v
    have hline : ContinuousAt (fun t : ℝ => z + (t : ℂ) • (fun _ : Fin 1 => v)) 0 := by
      fun_prop
    have hev : (fun t : ℝ =>
        dbarDeriv (fun q : Cn 1 => (u (q 0) : ℂ)) (z + (t : ℂ) • (fun _ : Fin 1 => v)) 0)
        =ᶠ[nhds (0 : ℝ)] (fun t : ℝ => g (z 0 + (t : ℂ) • v)) := by
      have h0 : z + ((0 : ℝ) : ℂ) • (fun _ : Fin 1 => v) = z := by simp
      filter_upwards [hline.eventually (h0.symm ▸ hdbar_ev)] with t ht
      exact ht
    unfold realDirDeriv
    rw [Filter.EventuallyEq.deriv_eq hev]
    have h1 := Complex.ofRealCLM.hasFDerivAt.comp_hasDerivAt 0
      (hasDerivAt_line_of_fderiv _ (z 0) v hd1)
    have hI := Complex.ofRealCLM.hasFDerivAt.comp_hasDerivAt 0
      (hasDerivAt_line_of_fderiv _ (z 0) v hdI)
    exact (((h1.add (hI.const_mul Complex.I)).const_mul (2 : ℂ)⁻¹)).deriv
  have hsym : fderiv ℝ (fun x => fderiv ℝ u x Complex.I) (z 0) 1 =
      fderiv ℝ (fun x => fderiv ℝ u x 1) (z 0) Complex.I := by
    have h2 := ContDiffAt.isSymmSndFDerivAt (n := 2) hu (by simp)
    have ha : fderiv ℝ (fun x => fderiv ℝ u x Complex.I) (z 0) 1 =
        fderiv ℝ (fderiv ℝ u) (z 0) 1 Complex.I := by
      rw [fderiv_clm_apply hdu (differentiableAt_const _)]; simp
    have hb : fderiv ℝ (fun x => fderiv ℝ u x 1) (z 0) Complex.I =
        fderiv ℝ (fderiv ℝ u) (z 0) Complex.I 1 := by
      rw [fderiv_clm_apply hdu (differentiableAt_const _)]; simp
    rw [ha, hb]; exact h2.eq 1 Complex.I
  unfold ddbar delDeriv laplacian
  rw [hpi1, hpiI, hrdd 1, hrdd Complex.I, hsym]
  push_cast
  ring_nf
  rw [Complex.I_sq]
  ring

lemma fderiv_normSq_complex (z v : ℂ) :
    fderiv ℝ (fun w : ℂ => ‖w‖ ^ 2) z v = 2 * (z * star v).re := by
  have heq : (fun w : ℂ => ‖w‖ ^ 2) = fun w : ℂ => w.re * w.re + w.im * w.im := by
    ext w; rw [Complex.sq_norm, Complex.normSq_apply]
  rw [heq]
  have hre : HasFDerivAt Complex.re Complex.reCLM z := Complex.reCLM.hasFDerivAt
  have him : HasFDerivAt Complex.im Complex.imCLM z := Complex.imCLM.hasFDerivAt
  have h : HasFDerivAt (fun w : ℂ => w.re * w.re + w.im * w.im) _ z :=
    (hre.mul hre).add (him.mul him)
  rw [h.fderiv]
  simp only [add_apply, smul_apply,
    Complex.reCLM_apply, Complex.imCLM_apply, smul_eq_mul, Complex.mul_re, Complex.star_def,
    Complex.conj_re, Complex.conj_im]
  ring

lemma fderiv_div_at (a b : ℂ → ℝ) {da db : ℂ →L[ℝ] ℝ} {z : ℂ}
    (ha : HasFDerivAt a da z) (hb : HasFDerivAt b db z) (hbz : b z ≠ 0) (v : ℂ) :
    fderiv ℝ (fun w => a w / b w) z v = (da v * b z - a z * db v) / (b z) ^ 2 := by
  have hinv : HasFDerivAt (fun w => (b w)⁻¹) ((-(b z ^ 2)⁻¹) • db) z := by
    have h1 := (hasDerivAt_inv hbz).hasFDerivAt.comp z hb
    refine h1.congr_fderiv ?_; ext w; simp [mul_comm]
  have hmul : HasFDerivAt (fun w => a w * (b w)⁻¹) _ z := ha.mul hinv
  simp only [div_eq_mul_inv]
  rw [hmul.fderiv]
  simp only [add_apply, smul_apply, smul_eq_mul]
  field_simp [hbz]; ring

lemma laplacian_log_one_add_normSq (z : ℂ) :
    laplacian (fun w : ℂ => Real.log (1 + ‖w‖ ^ 2)) z = 4 / (1 + ‖z‖ ^ 2) ^ 2 := by
  have hpos : ∀ w : ℂ, 0 < 1 + ‖w‖ ^ 2 := fun w => by positivity
  have hf1 : ∀ w : ℂ, fderiv ℝ (fun q : ℂ => Real.log (1 + ‖q‖ ^ 2)) w 1 =
      2 * w.re / (1 + ‖w‖ ^ 2) := by
    intro w
    have hq : HasFDerivAt (fun q : ℂ => 1 + ‖q‖ ^ 2) (fderiv ℝ (fun q : ℂ => ‖q‖ ^ 2) w) w := by
      have hd : DifferentiableAt ℝ (fun q : ℂ => ‖q‖ ^ 2) w := by
        have : (fun q : ℂ => ‖q‖ ^ 2) = fun q : ℂ => q.re * q.re + q.im * q.im := by
          ext q; rw [Complex.sq_norm, Complex.normSq_apply]
        rw [this]; fun_prop
      simpa using hd.hasFDerivAt.const_add 1
    rw [(hq.log (hpos w).ne').fderiv, smul_apply, smul_eq_mul, fderiv_normSq_complex]
    simp [div_eq_mul_inv, mul_comm]
  have hfI : ∀ w : ℂ, fderiv ℝ (fun q : ℂ => Real.log (1 + ‖q‖ ^ 2)) w Complex.I =
      2 * w.im / (1 + ‖w‖ ^ 2) := by
    intro w
    have hq : HasFDerivAt (fun q : ℂ => 1 + ‖q‖ ^ 2) (fderiv ℝ (fun q : ℂ => ‖q‖ ^ 2) w) w := by
      have hd : DifferentiableAt ℝ (fun q : ℂ => ‖q‖ ^ 2) w := by
        have : (fun q : ℂ => ‖q‖ ^ 2) = fun q : ℂ => q.re * q.re + q.im * q.im := by
          ext q; rw [Complex.sq_norm, Complex.normSq_apply]
        rw [this]; fun_prop
      simpa using hd.hasFDerivAt.const_add 1
    rw [(hq.log (hpos w).ne').fderiv, smul_apply, smul_eq_mul, fderiv_normSq_complex]
    simp [Complex.mul_re, div_eq_mul_inv, mul_comm]
  unfold laplacian
  rw [show (fun w => fderiv ℝ (fun q : ℂ => Real.log (1 + ‖q‖ ^ 2)) w 1) =
        fun w => 2 * w.re / (1 + (w.re * w.re + w.im * w.im)) from by
        ext w; rw [hf1 w, Complex.sq_norm, Complex.normSq_apply],
      show (fun w => fderiv ℝ (fun q : ℂ => Real.log (1 + ‖q‖ ^ 2)) w Complex.I) =
        fun w => 2 * w.im / (1 + (w.re * w.re + w.im * w.im)) from by
        ext w; rw [hfI w, Complex.sq_norm, Complex.normSq_apply]]
  have hre : HasFDerivAt Complex.re Complex.reCLM z := Complex.reCLM.hasFDerivAt
  have him : HasFDerivAt Complex.im Complex.imCLM z := Complex.imCLM.hasFDerivAt
  have hden : HasFDerivAt (fun w : ℂ => 1 + (w.re * w.re + w.im * w.im)) _ z :=
    ((hre.mul hre).add (him.mul him)).const_add (1 : ℝ)
  have hden_ne : 1 + (z.re * z.re + z.im * z.im) ≠ 0 := by
    rw [← Complex.normSq_apply, ← Complex.sq_norm]; exact (hpos z).ne'
  rw [fderiv_div_at _ _ (hre.const_mul (2 : ℝ)) hden hden_ne 1,
      fderiv_div_at _ _ (him.const_mul (2 : ℝ)) hden hden_ne Complex.I]
  simp only [add_apply, smul_apply, Complex.reCLM_apply, Complex.imCLM_apply,
    Complex.one_re, Complex.one_im, Complex.I_re, Complex.I_im, smul_eq_mul,
    Complex.sq_norm, Complex.normSq_apply]
  field_simp [hden_ne]; ring

lemma laplacian_log_one_sub_normSq (z : ℂ) (hz : ‖z‖ < 1) :
    laplacian (fun w : ℂ => Real.log (1 - ‖w‖ ^ 2)) z = -4 / (1 - ‖z‖ ^ 2) ^ 2 := by
  have hsq : ‖z‖ ^ 2 < 1 := by nlinarith [norm_nonneg z]
  have hpos_z : 0 < 1 - ‖z‖ ^ 2 := by linarith
  have hev_pos : ∀ᶠ w in nhds z, 0 < 1 - ‖w‖ ^ 2 :=
    (continuous_const.sub (continuous_norm.pow 2)).continuousAt.eventually (Ioi_mem_nhds hpos_z)
  have hnorm_diff : ∀ w : ℂ, DifferentiableAt ℝ (fun q : ℂ => ‖q‖ ^ 2) w := fun w => by
    have : (fun q : ℂ => ‖q‖ ^ 2) = fun q : ℂ => q.re * q.re + q.im * q.im := by
      ext q; rw [Complex.sq_norm, Complex.normSq_apply]
    rw [this]; fun_prop
  have hf1 : (fun w => fderiv ℝ (fun q : ℂ => Real.log (1 - ‖q‖ ^ 2)) w 1) =ᶠ[nhds z]
      fun w => -2 * w.re / (1 - (w.re * w.re + w.im * w.im)) := by
    filter_upwards [hev_pos] with w hw
    have hq : HasFDerivAt (fun q : ℂ => 1 - ‖q‖ ^ 2) _ w :=
      (hasFDerivAt_const (1 : ℝ) w).sub (hnorm_diff w).hasFDerivAt
    rw [(hq.log hw.ne').fderiv]
    rw [smul_apply, sub_apply, zero_apply, zero_sub, fderiv_normSq_complex]
    simp only [Complex.sq_norm, Complex.normSq_apply, smul_eq_mul, star_one, mul_one]
    ring
  have hfI : (fun w => fderiv ℝ (fun q : ℂ => Real.log (1 - ‖q‖ ^ 2)) w Complex.I) =ᶠ[nhds z]
      fun w => -2 * w.im / (1 - (w.re * w.re + w.im * w.im)) := by
    filter_upwards [hev_pos] with w hw
    have hq : HasFDerivAt (fun q : ℂ => 1 - ‖q‖ ^ 2) _ w :=
      (hasFDerivAt_const (1 : ℝ) w).sub (hnorm_diff w).hasFDerivAt
    rw [(hq.log hw.ne').fderiv]
    rw [smul_apply, sub_apply, zero_apply, zero_sub, fderiv_normSq_complex]
    simp only [Complex.sq_norm, Complex.normSq_apply, smul_eq_mul, Complex.mul_re,
      Complex.star_def, Complex.conj_I, Complex.neg_re, Complex.neg_im, Complex.I_re, Complex.I_im]
    ring
  unfold laplacian
  rw [hf1.fderiv_eq, hfI.fderiv_eq]
  have hre : HasFDerivAt Complex.re Complex.reCLM z := Complex.reCLM.hasFDerivAt
  have him : HasFDerivAt Complex.im Complex.imCLM z := Complex.imCLM.hasFDerivAt
  have hden : HasFDerivAt (fun w : ℂ => 1 - (w.re * w.re + w.im * w.im)) _ z :=
    (hasFDerivAt_const (1 : ℝ) z).sub ((hre.mul hre).add (him.mul him))
  have hden_ne : 1 - (z.re * z.re + z.im * z.im) ≠ 0 := by
    rw [← Complex.normSq_apply, ← Complex.sq_norm]; exact hpos_z.ne'
  rw [fderiv_div_at _ _ (hre.const_mul (-2 : ℝ)) hden hden_ne 1,
      fderiv_div_at _ _ (him.const_mul (-2 : ℝ)) hden hden_ne Complex.I]
  simp only [sub_apply, add_apply, zero_apply,
    smul_apply, Complex.reCLM_apply, Complex.imCLM_apply,
    Complex.one_re, Complex.one_im, Complex.I_re, Complex.I_im, smul_eq_mul,
    Complex.sq_norm, Complex.normSq_apply]
  field_simp [hden_ne]; ring

/-! ### Section 2: Counterexample `(X, L, h, s, c) = (ℂℙ¹, 𝒪(1), h_FS, z₀, 1/√2)` -/

abbrev RawCP1 : Type := Projectivization ℂ (Fin 2 → ℂ)

abbrev NZ2 : Type := {v : Fin 2 → ℂ // v ≠ 0}

noncomputable def projNZ : NZ2 → RawCP1 := fun v => Projectivization.mk ℂ v.1 v.2

structure CP1 : Type u where
  val : RawCP1

private noncomputable instance instTopCP1 : TopologicalSpace CP1.{u} :=
  TopologicalSpace.coinduced (fun v : NZ2 => CP1.mk (projNZ v)) inferInstance

lemma continuous_mkCP1 : Continuous (fun v : NZ2 => CP1.mk.{u} (projNZ v)) :=
  continuous_coinduced_rng

lemma isOpen_cp1_iff (S : Set CP1.{u}) :
    IsOpen S ↔ IsOpen {v : NZ2 | CP1.mk.{u} (projNZ v) ∈ S} := Iff.rfl

lemma mk_eq_mk_iff_smul (v w : NZ2) :
    projNZ v = projNZ w ↔ ∃ a : ℂ, a ≠ 0 ∧ v.1 = a • w.1 := by
  rw [projNZ, projNZ, Projectivization.mk_eq_mk_iff]
  exact ⟨fun ⟨a, ha⟩ => ⟨a.1, a.ne_zero, ha.symm⟩,
    fun ⟨a, ha, h⟩ => ⟨Units.mk0 a ha, h.symm⟩⟩

lemma rep_eq_smul (v : NZ2) :
    ∃ a : ℂ, a ≠ 0 ∧ (projNZ v).rep = a • v.1 := by
  have h : projNZ ⟨(projNZ v).rep, (projNZ v).rep_nonzero⟩ = projNZ v :=
    Projectivization.mk_rep (projNZ v)
  exact (mk_eq_mk_iff_smul _ _).mp h

def cp1U0 : Set CP1.{u} := {p | p.val.rep 0 ≠ 0}
def cp1U1 : Set CP1.{u} := {p | p.val.rep 1 ≠ 0}

lemma mk_mem_cp1U0_iff (v : NZ2) : CP1.mk.{u} (projNZ v) ∈ cp1U0.{u} ↔ v.1 0 ≠ 0 := by
  obtain ⟨a, ha, hrep⟩ := rep_eq_smul v
  change (projNZ v).rep 0 ≠ 0 ↔ v.1 0 ≠ 0
  rw [hrep, Pi.smul_apply, smul_eq_mul, mul_ne_zero_iff]
  exact ⟨fun h => h.2, fun h => ⟨ha, h⟩⟩

lemma mk_mem_cp1U1_iff (v : NZ2) : CP1.mk.{u} (projNZ v) ∈ cp1U1.{u} ↔ v.1 1 ≠ 0 := by
  obtain ⟨a, ha, hrep⟩ := rep_eq_smul v
  change (projNZ v).rep 1 ≠ 0 ↔ v.1 1 ≠ 0
  rw [hrep, Pi.smul_apply, smul_eq_mul, mul_ne_zero_iff]
  exact ⟨fun h => h.2, fun h => ⟨ha, h⟩⟩

lemma isOpen_cp1U0 : IsOpen cp1U0.{u} := by
  rw [isOpen_cp1_iff.{u}]
  have : {v : NZ2 | CP1.mk.{u} (projNZ v) ∈ cp1U0.{u}} = {v : NZ2 | v.1 0 ≠ 0} := by
    ext v; exact mk_mem_cp1U0_iff.{u} v
  rw [this]
  exact isOpen_ne.preimage ((continuous_apply 0).comp continuous_subtype_val)

lemma isOpen_cp1U1 : IsOpen cp1U1.{u} := by
  rw [isOpen_cp1_iff.{u}]
  have : {v : NZ2 | CP1.mk.{u} (projNZ v) ∈ cp1U1.{u}} = {v : NZ2 | v.1 1 ≠ 0} := by
    ext v; exact mk_mem_cp1U1_iff.{u} v
  rw [this]
  exact isOpen_ne.preimage ((continuous_apply 1).comp continuous_subtype_val)

noncomputable def mk0 (z : ℂ) : CP1.{u} :=
  CP1.mk (projNZ ⟨![1, z], fun h => one_ne_zero (congr_fun h 0)⟩)

noncomputable def mk1 (w : ℂ) : CP1.{u} :=
  CP1.mk (projNZ ⟨![w, 1], fun h => one_ne_zero (congr_fun h 1)⟩)

lemma continuous_mk0 : Continuous mk0.{u} := by
  refine continuous_mkCP1.comp (Continuous.subtype_mk ?_ _)
  rw [continuous_pi_iff]; intro i; fin_cases i
  · exact continuous_const
  · exact continuous_id

lemma continuous_mk1 : Continuous mk1.{u} := by
  refine continuous_mkCP1.comp (Continuous.subtype_mk ?_ _)
  rw [continuous_pi_iff]; intro i; fin_cases i
  · exact continuous_id
  · exact continuous_const

noncomputable def coord0 (p : CP1.{u}) : ℂ := p.val.rep 1 / p.val.rep 0
noncomputable def coord1 (p : CP1.{u}) : ℂ := p.val.rep 0 / p.val.rep 1

lemma coord0_mk (v : NZ2) : coord0 (CP1.mk.{u} (projNZ v)) = v.1 1 / v.1 0 := by
  obtain ⟨a, ha, hrep⟩ := rep_eq_smul v
  change (projNZ v).rep 1 / (projNZ v).rep 0 = _
  rw [hrep]; simp [mul_div_mul_left _ _ ha]

lemma coord1_mk (v : NZ2) : coord1 (CP1.mk.{u} (projNZ v)) = v.1 0 / v.1 1 := by
  obtain ⟨a, ha, hrep⟩ := rep_eq_smul v
  change (projNZ v).rep 0 / (projNZ v).rep 1 = _
  rw [hrep]; simp [mul_div_mul_left _ _ ha]

lemma mk0_coord0 {p : CP1.{u}} (hp : p ∈ cp1U0.{u}) : mk0.{u} (coord0 p) = p := by
  have hrep : CP1.mk.{u} (projNZ ⟨p.val.rep, p.val.rep_nonzero⟩) = p :=
    congr_arg CP1.mk (Projectivization.mk_rep p.val)
  have h0 : p.val.rep 0 ≠ 0 := hp
  refine (congr_arg CP1.mk ((mk_eq_mk_iff_smul _ _).mpr ⟨(p.val.rep 0)⁻¹, inv_ne_zero h0, ?_⟩)).trans hrep
  ext i; fin_cases i
  · simp [inv_mul_cancel₀ h0]
  · simp [coord0, div_eq_inv_mul]

lemma mk1_coord1 {p : CP1.{u}} (hp : p ∈ cp1U1.{u}) : mk1.{u} (coord1 p) = p := by
  have hrep : CP1.mk.{u} (projNZ ⟨p.val.rep, p.val.rep_nonzero⟩) = p :=
    congr_arg CP1.mk (Projectivization.mk_rep p.val)
  have h1 : p.val.rep 1 ≠ 0 := hp
  refine (congr_arg CP1.mk ((mk_eq_mk_iff_smul _ _).mpr ⟨(p.val.rep 1)⁻¹, inv_ne_zero h1, ?_⟩)).trans hrep
  ext i; fin_cases i
  · simp [coord1, div_eq_inv_mul]
  · simp [inv_mul_cancel₀ h1]

lemma continuousOn_of_comp_proj {Y : Type*} [TopologicalSpace Y] {U : Set CP1.{u}}
    (hU : IsOpen U) (f : CP1.{u} → Y)
    (hf : ContinuousOn (fun v : NZ2 => f (CP1.mk.{u} (projNZ v)))
      {v : NZ2 | CP1.mk.{u} (projNZ v) ∈ U}) :
    ContinuousOn f U := by
  have hpre : IsOpen {v : NZ2 | CP1.mk.{u} (projNZ v) ∈ U} := hU
  rw [continuousOn_open_iff hU]
  intro W hW
  exact (continuousOn_open_iff hpre).mp hf W hW

lemma continuousOn_coord0 : ContinuousOn coord0.{u} cp1U0.{u} := by
  refine continuousOn_of_comp_proj.{u} isOpen_cp1U0.{u} coord0.{u} ?_
  have heq : Set.EqOn (fun v : NZ2 => coord0 (CP1.mk.{u} (projNZ v)))
      (fun v : NZ2 => v.1 1 / v.1 0) {v : NZ2 | CP1.mk.{u} (projNZ v) ∈ cp1U0.{u}} :=
    fun v _ => coord0_mk v
  refine ContinuousOn.congr ?_ heq
  exact ((continuous_apply 1).comp continuous_subtype_val).continuousOn.div
    ((continuous_apply 0).comp continuous_subtype_val).continuousOn
    fun v hv => (mk_mem_cp1U0_iff.{u} v).mp hv

lemma continuousOn_coord1 : ContinuousOn coord1.{u} cp1U1.{u} := by
  refine continuousOn_of_comp_proj.{u} isOpen_cp1U1.{u} coord1.{u} ?_
  have heq : Set.EqOn (fun v : NZ2 => coord1 (CP1.mk.{u} (projNZ v)))
      (fun v : NZ2 => v.1 0 / v.1 1) {v : NZ2 | CP1.mk.{u} (projNZ v) ∈ cp1U1.{u}} :=
    fun v _ => coord1_mk v
  refine ContinuousOn.congr ?_ heq
  exact ((continuous_apply 0).comp continuous_subtype_val).continuousOn.div
    ((continuous_apply 1).comp continuous_subtype_val).continuousOn
    fun v hv => (mk_mem_cp1U1_iff.{u} v).mp hv

noncomputable def cp1Chart0 : OpenPartialHomeomorph CP1.{u} (Cn 1) where
  toFun p := fun _ => coord0 p
  invFun z := mk0 (z 0)
  source := cp1U0
  target := Set.univ
  map_source' _ _ := Set.mem_univ _
  map_target' z _ := (mk_mem_cp1U0_iff _).mpr one_ne_zero
  left_inv' _ hp := mk0_coord0 hp
  right_inv' z _ := by ext j; fin_cases j; simp [mk0, coord0_mk]
  open_source := isOpen_cp1U0
  open_target := isOpen_univ
  continuousOn_toFun := continuousOn_pi.mpr fun _ => continuousOn_coord0
  continuousOn_invFun := (continuous_mk0.comp (continuous_apply 0)).continuousOn

noncomputable def cp1Chart1 : OpenPartialHomeomorph CP1.{u} (Cn 1) where
  toFun p := fun _ => coord1 p
  invFun z := mk1 (z 0)
  source := cp1U1
  target := Set.univ
  map_source' _ _ := Set.mem_univ _
  map_target' z _ := (mk_mem_cp1U1_iff _).mpr one_ne_zero
  left_inv' _ hp := mk1_coord1 hp
  right_inv' z _ := by ext j; fin_cases j; simp [mk1, coord1_mk]
  open_source := isOpen_cp1U1
  open_target := isOpen_univ
  continuousOn_toFun := continuousOn_pi.mpr fun _ => continuousOn_coord1
  continuousOn_invFun := (continuous_mk1.comp (continuous_apply 0)).continuousOn

lemma cp1_covers (p : CP1.{u}) : p ∈ cp1U0.{u} ∨ p ∈ cp1U1.{u} := by
  by_cases h0 : p.val.rep 0 = 0
  · refine Or.inr fun h1 => p.val.rep_nonzero ?_
    ext i; fin_cases i
    · exact h0
    · exact h1
  · exact Or.inl h0

noncomputable def cp1Atlas : ComplexAtlas 1 CP1.{u} where
  ι := ULift.{u} Bool
  chart b := if b.down then cp1Chart1 else cp1Chart0
  covers p := by
    rcases cp1_covers p with h0 | h1
    · exact ⟨⟨false⟩, h0⟩
    · exact ⟨⟨true⟩, h1⟩
  holomorphic_transition i j := by
    cases hi : i.down <;> cases hj : j.down
    ·
      refine DifferentiableOn.congr differentiableOn_id fun z _ => ?_
      ext k; fin_cases k; simp [cp1Chart0, mk0, coord0_mk]
    ·
      have hdiff : DifferentiableOn ℂ (fun z : Cn 1 => fun _ : Fin 1 => (z 0)⁻¹)
          (Set.univ ∩ cp1Chart0.symm ⁻¹' cp1U1) :=
        differentiableOn_pi.mpr fun _ => (differentiableOn_apply 0 _).inv fun z hz => by
          simpa [cp1Chart0, mk0, mk_mem_cp1U1_iff] using hz.2
      refine hdiff.congr fun z _ => ?_
      ext k; fin_cases k; simp [cp1Chart0, cp1Chart1, mk0, coord1_mk]
    ·
      have hdiff : DifferentiableOn ℂ (fun z : Cn 1 => fun _ : Fin 1 => (z 0)⁻¹)
          (Set.univ ∩ cp1Chart1.symm ⁻¹' cp1U0) :=
        differentiableOn_pi.mpr fun _ => (differentiableOn_apply 0 _).inv fun z hz => by
          simpa [cp1Chart1, mk1, mk_mem_cp1U0_iff] using hz.2
      refine hdiff.congr fun z _ => ?_
      ext k; fin_cases k; simp [cp1Chart0, cp1Chart1, mk1, coord0_mk]
    ·
      refine DifferentiableOn.congr differentiableOn_id fun z _ => ?_
      ext k; fin_cases k; simp [cp1Chart1, mk1, coord1_mk]

noncomputable def fsWeight0 (p : CP1.{u}) : ℝ :=
  ‖p.val.rep 0‖ ^ 2 / (‖p.val.rep 0‖ ^ 2 + ‖p.val.rep 1‖ ^ 2)

noncomputable def fsWeight1 (p : CP1.{u}) : ℝ :=
  ‖p.val.rep 1‖ ^ 2 / (‖p.val.rep 0‖ ^ 2 + ‖p.val.rep 1‖ ^ 2)

lemma norm_sq_sum_pos (v : Fin 2 → ℂ) (hv : v ≠ 0) : 0 < ‖v 0‖ ^ 2 + ‖v 1‖ ^ 2 := by
  by_contra h
  have h0 : ‖v 0‖ = 0 := by nlinarith [sq_nonneg ‖v 0‖, sq_nonneg ‖v 1‖]
  have h1 : ‖v 1‖ = 0 := by nlinarith [sq_nonneg ‖v 0‖, sq_nonneg ‖v 1‖]
  apply hv; ext i; fin_cases i
  · exact norm_eq_zero.mp h0
  · exact norm_eq_zero.mp h1

lemma fsWeight0_mk (v : NZ2) :
    fsWeight0 (CP1.mk.{u} (projNZ v)) = ‖v.1 0‖ ^ 2 / (‖v.1 0‖ ^ 2 + ‖v.1 1‖ ^ 2) := by
  obtain ⟨a, ha, hrep⟩ := rep_eq_smul v
  have ha2 : ‖a‖ ^ 2 ≠ 0 := pow_ne_zero 2 (norm_ne_zero_iff.mpr ha)
  unfold fsWeight0
  change ‖(projNZ v).rep 0‖ ^ 2 / (‖(projNZ v).rep 0‖ ^ 2 + ‖(projNZ v).rep 1‖ ^ 2) = _
  rw [hrep]
  simp only [Pi.smul_apply, smul_eq_mul, norm_mul, mul_pow, ← mul_add,
    mul_div_mul_left _ _ ha2]

lemma fsWeight1_mk (v : NZ2) :
    fsWeight1 (CP1.mk.{u} (projNZ v)) = ‖v.1 1‖ ^ 2 / (‖v.1 0‖ ^ 2 + ‖v.1 1‖ ^ 2) := by
  obtain ⟨a, ha, hrep⟩ := rep_eq_smul v
  have ha2 : ‖a‖ ^ 2 ≠ 0 := pow_ne_zero 2 (norm_ne_zero_iff.mpr ha)
  unfold fsWeight1
  change ‖(projNZ v).rep 1‖ ^ 2 / (‖(projNZ v).rep 0‖ ^ 2 + ‖(projNZ v).rep 1‖ ^ 2) = _
  rw [hrep]
  simp only [Pi.smul_apply, smul_eq_mul, norm_mul, mul_pow, ← mul_add,
    mul_div_mul_left _ _ ha2]

lemma continuous_fsWeight0 : Continuous fsWeight0.{u} := by
  rw [← continuousOn_univ]
  refine continuousOn_of_comp_proj.{u} isOpen_univ fsWeight0.{u} ?_
  refine ContinuousOn.congr ?_ (fun v _ => fsWeight0_mk v)
  exact (((continuous_apply 0).comp continuous_subtype_val).norm.pow 2).continuousOn.div
    ((((continuous_apply 0).comp continuous_subtype_val).norm.pow 2).add
      (((continuous_apply 1).comp continuous_subtype_val).norm.pow 2)).continuousOn
    fun v _ => (norm_sq_sum_pos v.1 v.2).ne'

lemma isProjectiveManifold_cp1 : IsProjectiveManifold cp1Atlas.{u} := by
  have ht2 : T2Space CP1.{u} := ⟨by
    intro p q hpq
    by_cases hp0 : p ∈ cp1U0
    · by_cases hq0 : q ∈ cp1U0
      · have hne : cp1Chart0 p ≠ cp1Chart0 q := fun h =>
          hpq (by rw [← cp1Chart0.left_inv hp0, ← cp1Chart0.left_inv hq0, h])
        obtain ⟨W1, W2, hW1, hW2, hpW, hqW, hdisj⟩ := t2_separation hne
        exact ⟨cp1U0 ∩ cp1Chart0 ⁻¹' W1, cp1U0 ∩ cp1Chart0 ⁻¹' W2,
          cp1Chart0.continuousOn.isOpen_inter_preimage isOpen_cp1U0 hW1,
          cp1Chart0.continuousOn.isOpen_inter_preimage isOpen_cp1U0 hW2,
          ⟨hp0, hpW⟩, ⟨hq0, hqW⟩,
          Set.disjoint_left.mpr fun r hr1 hr2 => Set.disjoint_left.mp hdisj hr1.2 hr2.2⟩
      · have hq1 : q ∈ cp1U1 := (cp1_covers q).resolve_left hq0
        have hp_pos : 0 < fsWeight0 p :=
          div_pos (sq_pos_of_pos (norm_pos_iff.mpr hp0))
            (norm_sq_sum_pos p.val.rep p.val.rep_nonzero)
        have hq_zero : fsWeight0 q = 0 := by
          have : q.val.rep 0 = 0 := not_not.mp hq0
          simp [fsWeight0, this]
        let mid := fsWeight0 p / 2
        exact ⟨fsWeight0 ⁻¹' Set.Ioi mid, fsWeight0 ⁻¹' Set.Iio mid,
          isOpen_Ioi.preimage continuous_fsWeight0,
          isOpen_Iio.preimage continuous_fsWeight0,
          show fsWeight0 p / 2 < fsWeight0 p by linarith,
          show fsWeight0 q < fsWeight0 p / 2 by linarith,
          Set.disjoint_left.mpr fun r (hr1 : mid < fsWeight0 r) (hr2 : fsWeight0 r < mid) =>
            lt_irrefl mid (hr1.trans hr2)⟩
    · by_cases hq0 : q ∈ cp1U0
      · have hq_pos : 0 < fsWeight0 q :=
          div_pos (sq_pos_of_pos (norm_pos_iff.mpr hq0))
            (norm_sq_sum_pos q.val.rep q.val.rep_nonzero)
        have hp_zero : fsWeight0 p = 0 := by
          have : p.val.rep 0 = 0 := not_not.mp hp0
          simp [fsWeight0, this]
        let mid := fsWeight0 q / 2
        exact ⟨fsWeight0 ⁻¹' Set.Iio mid, fsWeight0 ⁻¹' Set.Ioi mid,
          isOpen_Iio.preimage continuous_fsWeight0,
          isOpen_Ioi.preimage continuous_fsWeight0,
          show fsWeight0 p < fsWeight0 q / 2 by linarith,
          show fsWeight0 q / 2 < fsWeight0 q by linarith,
          Set.disjoint_left.mpr fun r (hr1 : fsWeight0 r < mid) (hr2 : mid < fsWeight0 r) =>
            lt_irrefl mid (hr2.trans hr1)⟩
      · have hp1 : p ∈ cp1U1 := (cp1_covers p).resolve_left hp0
        have hq1 : q ∈ cp1U1 := (cp1_covers q).resolve_left hq0
        exfalso; apply hpq
        rw [← mk1_coord1 hp1, ← mk1_coord1 hq1]
        simp [coord1, not_not.mp hp0, not_not.mp hq0]⟩
  have hsc : SecondCountableTopology CP1.{u} := by
    have h0 : SecondCountableTopology cp1U0.{u} :=
      (cp1Chart0.toHomeomorphSourceTarget).secondCountableTopology
    have h1 : SecondCountableTopology cp1U1.{u} :=
      (cp1Chart1.toHomeomorphSourceTarget).secondCountableTopology
    let B0 := TopologicalSpace.countableBasis cp1U0.{u}
    let B1 := TopologicalSpace.countableBasis cp1U1.{u}
    let B : Set (Set CP1.{u}) :=
      ((Subtype.val : cp1U0.{u} → CP1.{u}) '' ·) '' B0 ∪
        ((Subtype.val : cp1U1.{u} → CP1.{u}) '' ·) '' B1
    have hB_cnt : B.Countable :=
      ((TopologicalSpace.countable_countableBasis cp1U0.{u}).image _).union
        ((TopologicalSpace.countable_countableBasis cp1U1.{u}).image _)
    have hB_basis : TopologicalSpace.IsTopologicalBasis B :=
      TopologicalSpace.isTopologicalBasis_of_isOpen_of_nhds
        (fun T hTB => by
          rcases hTB with ⟨V, hVB, rfl⟩ | ⟨V, hVB, rfl⟩
          · exact isOpen_cp1U0.isOpenMap_subtype_val V
              (TopologicalSpace.isOpen_of_mem_countableBasis hVB)
          · exact isOpen_cp1U1.isOpenMap_subtype_val V
              (TopologicalSpace.isOpen_of_mem_countableBasis hVB))
        (fun p W hp hW => by
          rcases cp1_covers p with hp0 | hp1
          · obtain ⟨V, hVB, hpV, hVW⟩ := (TopologicalSpace.isBasis_countableBasis cp1U0.{u})
              |>.isOpen_iff.mp (hW.preimage continuous_subtype_val) ⟨p, hp0⟩ hp
            exact ⟨Subtype.val '' V, Or.inl ⟨V, hVB, rfl⟩, ⟨⟨p, hp0⟩, hpV, rfl⟩, by
              rintro _ ⟨q, hq, rfl⟩; exact hVW hq⟩
          · obtain ⟨V, hVB, hpV, hVW⟩ := (TopologicalSpace.isBasis_countableBasis cp1U1.{u})
              |>.isOpen_iff.mp (hW.preimage continuous_subtype_val) ⟨p, hp1⟩ hp
            exact ⟨Subtype.val '' V, Or.inr ⟨V, hVB, rfl⟩, ⟨⟨p, hp1⟩, hpV, rfl⟩, by
              rintro _ ⟨q, hq, rfl⟩; exact hVW hq⟩)
    exact ⟨⟨B, hB_cnt, hB_basis.eq_generateFrom⟩⟩
  have hcomp : CompactSpace CP1.{u} := ⟨by
    let K0 : Set CP1.{u} := mk0 '' Metric.closedBall (0 : ℂ) 1
    let K1 : Set CP1.{u} := mk1 '' Metric.closedBall (0 : ℂ) 1
    have huniv : (Set.univ : Set CP1.{u}) = K0 ∪ K1 := by
      ext p; refine ⟨fun _ => ?_, fun _ => Set.mem_univ _⟩
      by_cases hp0 : p ∈ cp1U0
      · by_cases hle : ‖coord0 p‖ ≤ 1
        · exact Or.inl ⟨coord0 p, by simpa using hle, mk0_coord0 hp0⟩
        · have hle' : 1 < ‖coord0 p‖ := lt_of_not_ge hle
          have hp1 : p ∈ cp1U1 := fun h1 => by simp [coord0, h1] at hle'; linarith
          refine Or.inr ⟨coord1 p, ?_, mk1_coord1 hp1⟩
          have hinv : coord1 p = (coord0 p)⁻¹ := by simp [coord0, coord1]
          simpa [hinv] using inv_le_one_of_one_le₀ hle'.le
      · have hp1 : p ∈ cp1U1 := (cp1_covers p).resolve_left hp0
        refine Or.inr ⟨coord1 p, ?_, mk1_coord1 hp1⟩
        simp [coord1, not_not.mp hp0]
    rw [huniv]
    exact ((isCompact_closedBall (0 : ℂ) 1).image continuous_mk0).union
      ((isCompact_closedBall (0 : ℂ) 1).image continuous_mk1)⟩
  have hconn : ConnectedSpace CP1.{u} := by
    refine @ConnectedSpace.mk CP1.{u} _ ⟨?_⟩ ⟨mk0 0⟩
    have h0 : IsPreconnected (Set.range mk0.{u}) := by
      rw [← Set.image_univ]; exact isPreconnected_univ.image mk0 continuous_mk0.continuousOn
    have h1 : IsPreconnected (Set.range mk1.{u}) := by
      rw [← Set.image_univ]; exact isPreconnected_univ.image mk1 continuous_mk1.continuousOn
    have hinter : (Set.range mk0.{u} ∩ Set.range mk1.{u}).Nonempty :=
      ⟨mk0 1, ⟨1, rfl⟩, ⟨1, by
        apply congr_arg CP1.mk; rw [mk_eq_mk_iff_smul]
        exact ⟨1, one_ne_zero, by simp⟩⟩⟩
    have huniv : (Set.univ : Set CP1.{u}) = Set.range mk0.{u} ∪ Set.range mk1.{u} := by
      ext p; refine ⟨fun _ => ?_, fun _ => Set.mem_univ _⟩
      rcases cp1_covers p with hp0 | hp1
      · exact Or.inl ⟨coord0 p, mk0_coord0 hp0⟩
      · exact Or.inr ⟨coord1 p, mk1_coord1 hp1⟩
    rw [huniv]; exact h0.union' hinter h1
  refine ⟨ht2, hsc, hcomp, hconn, 1, CP1.val, fun a b h => by cases a; cases b; cases h; rfl,
    fun k => ?_, fun k i => ?_⟩
  · fin_cases k
    · exact isOpen_cp1U0
    · exact isOpen_cp1U1
  · have hid_inj : ∀ z : Cn 1, Function.Injective (fderiv ℂ (id : Cn 1 → Cn 1) z) := by
      intro z; have : fderiv ℂ (id : Cn 1 → Cn 1) z = ContinuousLinearMap.id ℂ (Cn 1) := (hasFDerivAt_id z).fderiv
      rw [this]; exact Function.injective_id
    have hinv_diff : ∀ S : Set (Cn 1), (∀ z ∈ S, z 0 ≠ 0) →
        DifferentiableOn ℂ (fun z : Cn 1 => fun _ : Fin 1 => (z 0)⁻¹) S :=
      fun S hS => differentiableOn_pi.mpr fun _ => (differentiableOn_apply 0 S).inv hS
    have hinv_inj : ∀ z : Cn 1, z 0 ≠ 0 →
        Function.Injective (fderiv ℂ (fun w : Cn 1 => fun _ : Fin 1 => (w 0)⁻¹) z) := by
      intro z hz v1 v2 hv
      ext m; fin_cases m
      have hfd : HasFDerivAt (fun w : Cn 1 => fun _ : Fin 1 => (w 0)⁻¹)
          ((ContinuousLinearMap.pi fun _ : Fin 1 =>
            (-(z 0 ^ 2)⁻¹) • ContinuousLinearMap.proj (R := ℂ) (φ := fun _ : Fin 1 => ℂ) 0)) z :=
        hasFDerivAt_pi.mpr fun _ => by
          have hp : HasFDerivAt (fun w : Cn 1 => w 0)
              (ContinuousLinearMap.proj (R := ℂ) (φ := fun _ : Fin 1 => ℂ) 0) z :=
            ContinuousLinearMap.hasFDerivAt (ContinuousLinearMap.proj (R := ℂ) (φ := fun _ : Fin 1 => ℂ) 0)
          have hi := (hasDerivAt_inv hz).hasFDerivAt.comp z hp
          refine hi.congr_fderiv ?_; ext w; simp; ring
      rw [hfd.fderiv] at hv
      have h0 := congr_fun hv 0
      simp only [ContinuousLinearMap.pi_apply, smul_apply,
        ContinuousLinearMap.proj_apply, smul_eq_mul] at h0
      exact mul_left_cancel₀ (neg_ne_zero.mpr (inv_ne_zero (pow_ne_zero 2 hz))) h0
    have hstd0 : ∀ p : CP1.{u}, cpStdChart 1 0 p.val 0 = coord0 p := fun _ => rfl
    have hstd1 : ∀ p : CP1.{u}, cpStdChart 1 1 p.val 0 = coord1 p := fun _ => rfl
    have hopen0 : CP1.val ⁻¹' cpStdOpen 1 0 = cp1U0.{u} := rfl
    have hopen1 : CP1.val ⁻¹' cpStdOpen 1 1 = cp1U1.{u} := rfl
    fin_cases k <;> cases hi : i.down <;>
      simp only [cp1Atlas, hi, Bool.false_eq_true, ↓reduceIte, Fin.zero_eta, Fin.mk_one]
    · have hS : cpStdChart 1 0 ∘ CP1.val ∘ cp1Chart0.{u}.symm = id := by
        ext z m; fin_cases m
        simp [Function.comp_apply, cp1Chart0, hstd0, mk0, coord0_mk]
      rw [hS]; exact ⟨differentiableOn_id, fun z _ => hid_inj z⟩
    · rw [hopen0]; let S := cp1Chart1.{u}.target ∩ cp1Chart1.{u}.symm ⁻¹' cp1U0.{u}
      have hS0 : ∀ z ∈ S, z 0 ≠ 0 := fun z hz => by
        have hm : mk1.{u} (z 0) ∈ cp1U0.{u} := hz.2
        simpa [mk1, mk_mem_cp1U0_iff] using hm
      have hfn : cpStdChart 1 0 ∘ CP1.val ∘ cp1Chart1.{u}.symm =
          fun z : Cn 1 => fun _ : Fin 1 => (z 0)⁻¹ := by
        ext z m; fin_cases m
        simp [Function.comp_apply, cp1Chart1, hstd0, mk1, coord0_mk]
      rw [hfn]; exact ⟨hinv_diff S hS0, fun z hz => hinv_inj z (hS0 z hz)⟩
    · rw [hopen1]; let S := cp1Chart0.{u}.target ∩ cp1Chart0.{u}.symm ⁻¹' cp1U1.{u}
      have hS0 : ∀ z ∈ S, z 0 ≠ 0 := fun z hz => by
        have hm : mk0.{u} (z 0) ∈ cp1U1.{u} := hz.2
        simpa [mk0, mk_mem_cp1U1_iff] using hm
      have hfn : cpStdChart 1 1 ∘ CP1.val ∘ cp1Chart0.{u}.symm =
          fun z : Cn 1 => fun _ : Fin 1 => (z 0)⁻¹ := by
        ext z m; fin_cases m
        simp [Function.comp_apply, cp1Chart0, hstd1, mk0, coord1_mk]
      rw [hfn]; exact ⟨hinv_diff S hS0, fun z hz => hinv_inj z (hS0 z hz)⟩
    · have hS : cpStdChart 1 1 ∘ CP1.val ∘ cp1Chart1.{u}.symm = id := by
        ext z m; fin_cases m
        simp [Function.comp_apply, cp1Chart1, hstd1, mk1, coord1_mk]
      rw [hS]; exact ⟨differentiableOn_id, fun z _ => hid_inj z⟩

noncomputable def lineBundleO1 : HolomorphicLineBundle cp1Atlas.{u} where
  κ := ULift.{u} Bool
  trivOpen a := if a.down then cp1U1 else cp1U0
  isOpen_triv a := by cases a.down <;> simp [isOpen_cp1U0, isOpen_cp1U1]
  covers p := by
    rcases cp1_covers p with h0 | h1
    · exact ⟨⟨false⟩, h0⟩
    · exact ⟨⟨true⟩, h1⟩
  trans a b p :=
    match a.down, b.down with
    | false, true => coord0 p
    | true, false => coord1 p
    | _, _ => 1
  trans_ne_zero a b p hp := by
    cases ha : a.down <;> cases hb : b.down <;> simp only [ha, hb, Bool.false_eq_true, ↓reduceIte] at hp ⊢
    · exact one_ne_zero
    · exact div_ne_zero hp.2 hp.1
    · exact div_ne_zero hp.2 hp.1
    · exact one_ne_zero
  trans_self a _ _ := by cases a.down <;> rfl
  trans_cocycle a b c p hp := by
    have h01 : p ∈ cp1U0 → p ∈ cp1U1 → coord0 p * coord1 p = 1 := fun h0 h1 => by
      have ha : p.val.rep 0 ≠ 0 := h0
      have hb : p.val.rep 1 ≠ 0 := h1
      unfold coord0 coord1; field_simp
    rcases a with ⟨_ | _⟩ <;> rcases b with ⟨_ | _⟩ <;> rcases c with ⟨_ | _⟩ <;>
      dsimp only at hp ⊢
    all_goals try ring1
    · exact (h01 hp.1.1 hp.1.2).symm
    · rw [mul_comm]; exact (h01 hp.1.2 hp.1.1).symm
  trans_holomorphic a b i := by
    rcases a with ⟨_ | _⟩ <;> rcases b with ⟨_ | _⟩ <;> rcases i with ⟨_ | _⟩ <;>
      dsimp only [cp1Atlas]
    all_goals try exact differentiableOn_const 1
    · refine (differentiableOn_apply 0 _).congr fun z _ => ?_
      simp [cp1Chart0, mk0, coord0_mk]
    · refine ((differentiableOn_apply 0 _).inv fun z hz => ?_).congr fun z _ => ?_
      · simpa [cp1Chart1, mk1, mk_mem_cp1U0_iff] using hz.2.1
      · simp [cp1Chart1, mk1, coord0_mk]
    · refine ((differentiableOn_apply 0 _).inv fun z hz => ?_).congr fun z _ => ?_
      · simpa [cp1Chart0, mk0, mk_mem_cp1U1_iff] using hz.2.1
      · simp [cp1Chart0, mk0, coord1_mk]
    · refine (differentiableOn_apply 0 _).congr fun z _ => ?_
      simp [cp1Chart1, mk1, coord1_mk]

lemma contDiff_normSq_cn1 : ContDiff ℝ smoothOrder (fun z : Cn 1 => ‖z 0‖ ^ 2) := by
  have heq : (fun z : Cn 1 => ‖z 0‖ ^ 2) =
      fun z : Cn 1 => (z 0).re * (z 0).re + (z 0).im * (z 0).im := by
    ext z; rw [Complex.sq_norm, Complex.normSq_apply]
  rw [heq]
  have hre : ContDiff ℝ smoothOrder (fun z : Cn 1 => (z 0).re) :=
    Complex.reCLM.contDiff.comp (contDiff_apply ℝ ℂ 0)
  have him : ContDiff ℝ smoothOrder (fun z : Cn 1 => (z 0).im) :=
    Complex.imCLM.contDiff.comp (contDiff_apply ℝ ℂ 0)
  exact (hre.mul hre).add (him.mul him)

noncomputable def metricFS : SmoothHermitianMetric cp1Atlas.{u} lineBundleO1.{u} where
  weight a p := if a.down then fsWeight1 p else fsWeight0 p
  weight_pos a p hp := by
    have hden := norm_sq_sum_pos p.val.rep p.val.rep_nonzero
    cases ha : a.down <;> simp only [lineBundleO1, ha, Bool.false_eq_true, ↓reduceIte] at hp ⊢
    · exact div_pos (sq_pos_of_pos (norm_pos_iff.mpr hp)) hden
    · exact div_pos (sq_pos_of_pos (norm_pos_iff.mpr hp)) hden
  weight_compat a b p hp := by
    have hden := (norm_sq_sum_pos p.val.rep p.val.rep_nonzero).ne'
    cases ha : a.down <;> cases hb : b.down <;>
      simp only [lineBundleO1, ha, hb, Bool.false_eq_true, ↓reduceIte] at hp ⊢
    · simp
    · have h0 : ‖p.val.rep 0‖ ≠ 0 := norm_ne_zero_iff.mpr hp.1
      unfold fsWeight0 fsWeight1 coord0
      rw [norm_div, div_pow]; field_simp [h0, hden]
    · have h1 : ‖p.val.rep 1‖ ≠ 0 := norm_ne_zero_iff.mpr hp.1
      unfold fsWeight0 fsWeight1 coord1
      rw [norm_div, div_pow]; field_simp [h1, hden]
    · simp
  weight_smooth a i := by
    have hden : ContDiff ℝ smoothOrder (fun z : Cn 1 => 1 + ‖z 0‖ ^ 2) :=
      contDiff_const.add contDiff_normSq_cn1
    have hden_ne : ∀ z : Cn 1, 1 + ‖z 0‖ ^ 2 ≠ 0 := fun z => by positivity
    cases ha : a.down <;> cases hi : i.down <;>
      simp only [lineBundleO1, cp1Atlas, ha, hi, Bool.false_eq_true, ↓reduceIte]
    · refine (((contDiff_const (c := (1 : ℝ))).div hden hden_ne).contDiffOn).congr fun z _ => ?_
      simp [cp1Chart0, mk0, fsWeight0_mk]
    · refine ((contDiff_normSq_cn1.div hden hden_ne).contDiffOn).congr fun z _ => ?_
      simp [cp1Chart1, mk1, fsWeight0_mk, add_comm]
    · refine ((contDiff_normSq_cn1.div hden hden_ne).contDiffOn).congr fun z _ => ?_
      simp [cp1Chart0, mk0, fsWeight1_mk]
    · refine (((contDiff_const (c := (1 : ℝ))).div hden hden_ne).contDiffOn).congr fun z _ => ?_
      simp [cp1Chart1, mk1, fsWeight1_mk, add_comm]

lemma isHermitianPosDef_one_of_pos {r : ℝ} (hr : 0 < r) :
    IsHermitianPosDef (fun _ _ : Fin 1 => (r : ℂ)) := by
  refine ⟨?_, fun v hv => ?_⟩
  · ext j k; fin_cases j; fin_cases k; change star (r : ℂ) = (r : ℂ); simp
  · have hv0 : v 0 ≠ 0 := fun h => hv (by ext j; fin_cases j; exact h)
    simp only [Fin.sum_univ_one]
    have hre : (v 0 * (r : ℂ) * star (v 0)).re = r * ‖v 0‖ ^ 2 := by
      rw [Complex.sq_norm, Complex.normSq_apply, Complex.star_def]
      simp [Complex.mul_re, Complex.mul_im]; ring
    rw [hre]
    exact mul_pos hr (sq_pos_of_pos (norm_pos_iff.mpr hv0))

lemma laplacian_log_normSq_zero {z : ℂ} (hz : z ≠ 0) :
    laplacian (fun w : ℂ => Real.log (‖w‖ ^ 2)) z = 0 := by
  have hpos_z : 0 < ‖z‖ ^ 2 := sq_pos_of_pos (norm_pos_iff.mpr hz)
  have hev : ∀ᶠ w in nhds z, 0 < ‖w‖ ^ 2 :=
    (continuous_norm.pow 2).continuousAt.eventually (Ioi_mem_nhds hpos_z)
  have hnd : ∀ w : ℂ, DifferentiableAt ℝ (fun q : ℂ => ‖q‖ ^ 2) w := fun w => by
    have : (fun q : ℂ => ‖q‖ ^ 2) = fun q : ℂ => q.re * q.re + q.im * q.im := by
      ext q; rw [Complex.sq_norm, Complex.normSq_apply]
    rw [this]; fun_prop
  have hf1 : (fun w => fderiv ℝ (fun q : ℂ => Real.log (‖q‖ ^ 2)) w 1) =ᶠ[nhds z]
      fun w => 2 * w.re / (w.re * w.re + w.im * w.im) := by
    filter_upwards [hev] with w hw
    rw [((hnd w).hasFDerivAt.log hw.ne').fderiv, smul_apply, smul_eq_mul,
      fderiv_normSq_complex]
    simp [Complex.sq_norm, Complex.normSq_apply, div_eq_mul_inv, mul_comm]
  have hfI : (fun w => fderiv ℝ (fun q : ℂ => Real.log (‖q‖ ^ 2)) w Complex.I) =ᶠ[nhds z]
      fun w => 2 * w.im / (w.re * w.re + w.im * w.im) := by
    filter_upwards [hev] with w hw
    rw [((hnd w).hasFDerivAt.log hw.ne').fderiv, smul_apply, smul_eq_mul,
      fderiv_normSq_complex]
    simp [Complex.sq_norm, Complex.normSq_apply, Complex.mul_re, div_eq_mul_inv, mul_comm]
  unfold laplacian
  rw [hf1.fderiv_eq, hfI.fderiv_eq]
  have hre : HasFDerivAt Complex.re Complex.reCLM z := Complex.reCLM.hasFDerivAt
  have him : HasFDerivAt Complex.im Complex.imCLM z := Complex.imCLM.hasFDerivAt
  have hden : HasFDerivAt (fun w : ℂ => w.re * w.re + w.im * w.im) _ z :=
    (hre.mul hre).add (him.mul him)
  have hden_ne : z.re * z.re + z.im * z.im ≠ 0 := by
    rw [← Complex.normSq_apply, ← Complex.sq_norm]; exact hpos_z.ne'
  rw [fderiv_div_at _ _ (hre.const_mul (2 : ℝ)) hden hden_ne 1,
      fderiv_div_at _ _ (him.const_mul (2 : ℝ)) hden hden_ne Complex.I]
  simp only [add_apply, smul_apply,
    Complex.reCLM_apply, Complex.imCLM_apply, Complex.one_re, Complex.one_im,
    Complex.I_re, Complex.I_im, smul_eq_mul]
  field_simp [hden_ne]; ring

lemma laplacian_sub {f g : ℂ → ℝ} {z : ℂ} (hf : ContDiffAt ℝ 2 f z) (hg : ContDiffAt ℝ 2 g z) :
    laplacian (fun w => f w - g w) z = laplacian f z - laplacian g z := by
  have hd : ∀ᶠ w in nhds z, DifferentiableAt ℝ f w ∧ DifferentiableAt ℝ g w :=
    ((hf.eventually (by simp)).and (hg.eventually (by simp))).mono fun w ⟨h1, h2⟩ =>
      ⟨h1.differentiableAt (by norm_num), h2.differentiableAt (by norm_num)⟩
  have hsub : ∀ v : ℂ, (fun w => fderiv ℝ (fun q => f q - g q) w v) =ᶠ[nhds z]
      fun w => fderiv ℝ f w v - fderiv ℝ g w v := fun v => by
    filter_upwards [hd] with w ⟨h1, h2⟩
    change fderiv ℝ (f - g) w v = _
    rw [fderiv_sub h1 h2, sub_apply]
  have hdf : DifferentiableAt ℝ (fderiv ℝ f) z :=
    (hf.fderiv_right (m := 1) le_rfl).differentiableAt one_ne_zero
  have hdg : DifferentiableAt ℝ (fderiv ℝ g) z :=
    (hg.fderiv_right (m := 1) le_rfl).differentiableAt one_ne_zero
  unfold laplacian
  rw [(hsub 1).fderiv_eq, (hsub Complex.I).fderiv_eq]
  change fderiv ℝ ((fun w => fderiv ℝ f w 1) - (fun w => fderiv ℝ g w 1)) z 1 +
    fderiv ℝ ((fun w => fderiv ℝ f w Complex.I) - (fun w => fderiv ℝ g w Complex.I)) z Complex.I = _
  rw [fderiv_sub (hdf.clm_apply (differentiableAt_const _)) (hdg.clm_apply (differentiableAt_const _)),
      fderiv_sub (hdf.clm_apply (differentiableAt_const _)) (hdg.clm_apply (differentiableAt_const _))]
  simp; ring

lemma hasPositiveCurvature_metricFS : HasPositiveCurvature cp1Atlas.{u} lineBundleO1.{u} metricFS.{u} := by
  intro a i x hx
  have hc_norm : ∀ w : ℂ, ContDiffAt ℝ 2 (fun q : ℂ => ‖q‖ ^ 2) w := fun w => by
    have : (fun q : ℂ => ‖q‖ ^ 2) = fun q : ℂ => q.re * q.re + q.im * q.im := by
      ext q; rw [Complex.sq_norm, Complex.normSq_apply]
    rw [this]
    exact ((Complex.reCLM.contDiff.mul Complex.reCLM.contDiff).add
      (Complex.imCLM.contDiff.mul Complex.imCLM.contDiff)).contDiffAt
  have hc_log1 : ∀ w : ℂ, ContDiffAt ℝ 2 (fun q : ℂ => Real.log (1 + ‖q‖ ^ 2)) w :=
    fun w => (contDiffAt_const.add (hc_norm w)).log (by positivity)
  have hc_log0 : ∀ {w : ℂ}, w ≠ 0 → ContDiffAt ℝ 2 (fun q : ℂ => Real.log (‖q‖ ^ 2)) w :=
    fun hw => (hc_norm _).log (pow_ne_zero 2 (norm_ne_zero_iff.mpr hw))
  have hneg : ∀ w : ℂ,
      -ddbar (fun z : Cn 1 => (Real.log ((1 + ‖z 0‖ ^ 2)⁻¹) : ℂ)) (fun _ => w) 0 0 =
        (((1 + ‖w‖ ^ 2) ^ 2)⁻¹ : ℝ) := by
    intro w
    have hfn : (fun z : Cn 1 => (Real.log ((1 + ‖z 0‖ ^ 2)⁻¹) : ℂ)) =
        fun z : Cn 1 => ((-Real.log (1 + ‖z 0‖ ^ 2) : ℝ) : ℂ) := by
      ext z; rw [Real.log_inv]
    rw [hfn, ddbar_one_ofReal (fun q => -Real.log (1 + ‖q‖ ^ 2)) (fun _ => w) (hc_log1 w).neg]
    have hlap : laplacian (fun q => -Real.log (1 + ‖q‖ ^ 2)) w =
        -laplacian (fun q => Real.log (1 + ‖q‖ ^ 2)) w := by
      have := laplacian_sub (contDiffAt_const (c := (0 : ℝ))) (hc_log1 w)
      simp only [zero_sub] at this
      rw [this]; simp [laplacian]
    rw [hlap, laplacian_log_one_add_normSq w]
    push_cast; ring
  have hquo : ∀ (z : Cn 1), z 0 ≠ 0 →
      -ddbar (fun q : Cn 1 => (Real.log (‖q 0‖ ^ 2 / (1 + ‖q 0‖ ^ 2)) : ℂ)) z 0 0 =
        (((1 + ‖z 0‖ ^ 2) ^ 2)⁻¹ : ℝ) := by
    intro z hz
    let u : ℂ → ℝ := fun q => Real.log (‖q‖ ^ 2 / (1 + ‖q‖ ^ 2))
    let u2 : ℂ → ℝ := fun q => Real.log (‖q‖ ^ 2) - Real.log (1 + ‖q‖ ^ 2)
    have hev : u =ᶠ[nhds (z 0)] u2 := by
      filter_upwards [isOpen_ne.mem_nhds hz] with q hq
      exact Real.log_div (pow_ne_zero 2 (norm_ne_zero_iff.mpr hq)) (by positivity)
    have hu2 : ContDiffAt ℝ 2 u2 (z 0) := (hc_log0 hz).sub (hc_log1 (z 0))
    have hu : ContDiffAt ℝ 2 u (z 0) := hu2.congr_of_eventuallyEq hev
    rw [ddbar_one_ofReal u z hu]
    have hlap : laplacian u (z 0) = laplacian u2 (z 0) := by
      unfold laplacian
      have h1 : (fun q => fderiv ℝ u q 1) =ᶠ[nhds (z 0)] fun q => fderiv ℝ u2 q 1 :=
        hev.eventuallyEq_nhds.mono fun q hq => congr_arg (fun L : ℂ →L[ℝ] ℝ => L 1) hq.fderiv_eq
      have hI : (fun q => fderiv ℝ u q Complex.I) =ᶠ[nhds (z 0)] fun q => fderiv ℝ u2 q Complex.I :=
        hev.eventuallyEq_nhds.mono fun q hq => congr_arg (fun L : ℂ →L[ℝ] ℝ => L Complex.I) hq.fderiv_eq
      rw [h1.fderiv_eq, hI.fderiv_eq]
    rw [hlap, laplacian_sub (hc_log0 hz) (hc_log1 (z 0)),
      laplacian_log_normSq_zero hz, laplacian_log_one_add_normSq (z 0)]
    push_cast; ring
  have hpos_r : ∀ r : ℝ, 0 < ((1 + r ^ 2) ^ 2)⁻¹ := fun r => by positivity
  cases ha : a.down <;> cases hi : i.down <;>
    simp only [metricFS, lineBundleO1, cp1Atlas, ha, hi, Bool.false_eq_true, ↓reduceIte] at hx ⊢
  · refine (show (fun j k : Fin 1 => _) = _ from ?_) ▸ isHermitianPosDef_one_of_pos (hpos_r ‖coord0 x‖)
    ext j k; fin_cases j; fin_cases k
    have hfn : (fun z : Cn 1 => (Real.log (fsWeight0 (cp1Chart0.symm z)) : ℂ)) =
        fun z : Cn 1 => (Real.log ((1 + ‖z 0‖ ^ 2)⁻¹) : ℂ) := by
      ext z; simp [cp1Chart0, mk0, fsWeight0_mk]
    rw [hfn]; exact hneg (coord0 x)
  · refine (show (fun j k : Fin 1 => _) = _ from ?_) ▸ isHermitianPosDef_one_of_pos (hpos_r ‖(cp1Chart1 x) 0‖)
    ext j k; fin_cases j; fin_cases k
    have hfn : (fun z : Cn 1 => (Real.log (fsWeight0 (cp1Chart1.symm z)) : ℂ)) =
        fun z : Cn 1 => (Real.log (‖z 0‖ ^ 2 / (1 + ‖z 0‖ ^ 2)) : ℂ) := by
      ext z; simp [cp1Chart1, mk1, fsWeight0_mk, add_comm]
    have hz : (cp1Chart1 x) 0 ≠ 0 := div_ne_zero hx.2 hx.1
    rw [hfn]; exact hquo (cp1Chart1 x) hz
  · refine (show (fun j k : Fin 1 => _) = _ from ?_) ▸ isHermitianPosDef_one_of_pos (hpos_r ‖(cp1Chart0 x) 0‖)
    ext j k; fin_cases j; fin_cases k
    have hfn : (fun z : Cn 1 => (Real.log (fsWeight1 (cp1Chart0.symm z)) : ℂ)) =
        fun z : Cn 1 => (Real.log (‖z 0‖ ^ 2 / (1 + ‖z 0‖ ^ 2)) : ℂ) := by
      ext z; simp [cp1Chart0, mk0, fsWeight1_mk]
    have hz : (cp1Chart0 x) 0 ≠ 0 := div_ne_zero hx.2 hx.1
    rw [hfn]; exact hquo (cp1Chart0 x) hz
  · refine (show (fun j k : Fin 1 => _) = _ from ?_) ▸ isHermitianPosDef_one_of_pos (hpos_r ‖coord1 x‖)
    ext j k; fin_cases j; fin_cases k
    have hfn : (fun z : Cn 1 => (Real.log (fsWeight1 (cp1Chart1.symm z)) : ℂ)) =
        fun z : Cn 1 => (Real.log ((1 + ‖z 0‖ ^ 2)⁻¹) : ℂ) := by
      ext z; simp [cp1Chart1, mk1, fsWeight1_mk, add_comm]
    rw [hfn]; exact hneg (coord1 x)

noncomputable def secZ0 : HolomorphicSection cp1Atlas.{u} lineBundleO1.{u} where
  coeff a p := if a.down then coord1 p else 1
  coeff_compat a b p hp := by
    cases ha : a.down <;> cases hb : b.down <;>
      simp only [lineBundleO1, ha, hb, Bool.false_eq_true, ↓reduceIte] at hp ⊢
    · ring
    · have h0 : p.val.rep 0 ≠ 0 := hp.1
      have h1 : p.val.rep 1 ≠ 0 := hp.2
      unfold coord0 coord1; field_simp
    · ring
    · ring
  coeff_holomorphic a i := by
    cases ha : a.down <;> cases hi : i.down <;>
      simp only [lineBundleO1, cp1Atlas, ha, hi, Bool.false_eq_true, ↓reduceIte]
    · exact differentiableOn_const 1
    · exact differentiableOn_const 1
    · refine ((differentiableOn_apply 0 _).inv fun z hz => ?_).congr fun z _ => ?_
      · simpa [cp1Chart0, mk0, mk_mem_cp1U1_iff] using hz.2
      · simp [cp1Chart0, mk0, coord1_mk]
    · refine (differentiableOn_apply 0 _).congr fun z _ => ?_
      simp [cp1Chart1, mk1, coord1_mk]

lemma hasSmoothDivisor_secZ0 : HasSmoothDivisor cp1Atlas.{u} lineBundleO1.{u} secZ0.{u} := by
  intro a i x hx hzero
  cases ha : a.down <;>
    simp only [secZ0, lineBundleO1, ha, Bool.false_eq_true, ↓reduceIte] at hx hzero ⊢
  · exact absurd hzero one_ne_zero
  · have hx0 : x.val.rep 0 = 0 := by
      rcases div_eq_zero_iff.mp hzero with h0 | h1
      · exact h0
      · exact absurd h1 hx.2
    cases hi : i.down <;>
      simp only [cp1Atlas, hi, Bool.false_eq_true, ↓reduceIte] at hx ⊢
    · exact absurd hx0 hx.1
    · have hfn : coord1 ∘ cp1Chart1.{u}.symm = fun z : Cn 1 => z 0 := by
        ext z; simp [cp1Chart1, mk1, coord1_mk]
      rw [hfn]
      have hfd : fderiv ℂ (fun z : Cn 1 => z 0) (cp1Chart1 x) =
          ContinuousLinearMap.proj (R := ℂ) (φ := fun _ : Fin 1 => ℂ) 0 :=
        (ContinuousLinearMap.hasFDerivAt
          (ContinuousLinearMap.proj (R := ℂ) (φ := fun _ : Fin 1 => ℂ) 0)).fderiv
      rw [hfd]
      intro h
      have := ContinuousLinearMap.ext_iff.mp h (fun _ => 1)
      simp at this

lemma sectionNorm_secZ0 (p : CP1.{u}) :
    sectionNorm cp1Atlas.{u} lineBundleO1.{u} metricFS.{u} secZ0.{u} p =
      Real.sqrt (fsWeight0 p) := by
  unfold sectionNorm
  set a := Classical.choose (lineBundleO1.{u}.covers p)
  have ha_mem : p ∈ lineBundleO1.{u}.trivOpen a := Classical.choose_spec (lineBundleO1.{u}.covers p)
  cases ha : a.down <;>
    simp only [secZ0, metricFS, lineBundleO1, ha, Bool.false_eq_true, ↓reduceIte] at ha_mem ⊢
  · simp
  · congr 1
    have h1 : ‖p.val.rep 1‖ ≠ 0 := norm_ne_zero_iff.mpr ha_mem
    have hden := (norm_sq_sum_pos p.val.rep p.val.rep_nonzero).ne'
    unfold coord1 fsWeight1 fsWeight0
    rw [norm_div, div_pow]; field_simp [h1, hden]

noncomputable def cThreshold : ℝ := (Real.sqrt 2)⁻¹

abbrev domainXc : Set CP1.{u} :=
  superlevelSet cp1Atlas.{u} lineBundleO1.{u} metricFS.{u} secZ0.{u} cThreshold

lemma mem_domainXc_iff (p : CP1.{u}) :
    p ∈ domainXc.{u} ↔ p ∈ cp1U0.{u} ∧ ‖coord0 p‖ < 1 := by
  unfold domainXc superlevelSet cThreshold
  change cThreshold < sectionNorm cp1Atlas.{u} lineBundleO1.{u} metricFS.{u} secZ0.{u} p ↔ _
  unfold cThreshold
  rw [sectionNorm_secZ0]
  have hinv : (Real.sqrt 2)⁻¹ = Real.sqrt (2⁻¹) := by rw [Real.sqrt_inv]
  rw [hinv, Real.sqrt_lt_sqrt_iff (by positivity)]
  constructor
  · intro hlt
    have hp0 : p ∈ cp1U0.{u} := fun h0 => by simp [fsWeight0, h0] at hlt; linarith
    refine ⟨hp0, ?_⟩
    rw [← mk0_coord0 hp0, mk0, fsWeight0_mk] at hlt
    simp only [Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_fin_one,
      norm_one, one_pow] at hlt
    have hden : 0 < 1 + ‖coord0 p‖ ^ 2 := by positivity
    rw [lt_div_iff₀ hden] at hlt
    nlinarith [norm_nonneg (coord0 p)]
  · rintro ⟨hp0, hlt⟩
    rw [← mk0_coord0 hp0, mk0, fsWeight0_mk]
    simp only [Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_fin_one,
      norm_one, one_pow]
    have hden : 0 < 1 + ‖coord0 p‖ ^ 2 := by positivity
    rw [lt_div_iff₀ hden]
    nlinarith [norm_nonneg (coord0 p)]

lemma domainXc_nonempty : domainXc.{u}.Nonempty :=
  ⟨mk0 0, (mem_domainXc_iff _).mpr ⟨(mk_mem_cp1U0_iff _).mpr one_ne_zero, by
    simp [mk0, coord0_mk]⟩⟩

/-! ### Section 3: Pullback of a complete nonnegative-scalar-curvature metric to the unit disc -/

lemma fderiv_complex_decomp {F : ℂ → ℝ} {w : ℂ} (v : ℂ) :
    fderiv ℝ F w v = v.re * fderiv ℝ F w 1 + v.im * fderiv ℝ F w Complex.I := by
  have hv : v = v.re • (1 : ℂ) + v.im • Complex.I := by apply Complex.ext <;> simp
  conv_lhs => rw [hv]
  rw [map_add, map_smul, map_smul, smul_eq_mul, smul_eq_mul]

lemma laplacian_const_add (c : ℝ) (f : ℂ → ℝ) (z : ℂ) :
    laplacian (fun w => c + f w) z = laplacian f z := by
  have h1 : ∀ v : ℂ, (fun w => fderiv ℝ (fun q => c + f q) w v) = fun w => fderiv ℝ f w v := by
    intro v; ext w; rw [fderiv_const_add]
  unfold laplacian; rw [h1 1, h1 Complex.I]

lemma laplacian_const_mul (c : ℝ) {f : ℂ → ℝ} {z : ℂ} (hf : ContDiffAt ℝ 2 f z) :
    laplacian (fun w => c * f w) z = c * laplacian f z := by
  have hev : ∀ᶠ w in nhds z, DifferentiableAt ℝ f w :=
    (hf.eventually (by simp)).mono fun w hw => hw.differentiableAt (by norm_num)
  have h1 : ∀ v : ℂ, (fun w => fderiv ℝ (fun q => c * f q) w v) =ᶠ[nhds z]
      fun w => c * fderiv ℝ f w v := fun v => by
    filter_upwards [hev] with w hw; rw [fderiv_const_mul hw, smul_apply, smul_eq_mul]
  have hdf : DifferentiableAt ℝ (fderiv ℝ f) z :=
    (hf.fderiv_right (m := 1) le_rfl).differentiableAt one_ne_zero
  have hd1 : DifferentiableAt ℝ (fun w => fderiv ℝ f w 1) z :=
    hdf.clm_apply (differentiableAt_const _)
  have hdI : DifferentiableAt ℝ (fun w => fderiv ℝ f w Complex.I) z :=
    hdf.clm_apply (differentiableAt_const _)
  unfold laplacian
  rw [(h1 1).fderiv_eq, (h1 Complex.I).fderiv_eq, fderiv_const_mul hd1, fderiv_const_mul hdI]
  simp [smul_eq_mul]; ring

lemma laplacian_congr {f g : ℂ → ℝ} {z : ℂ} (h : f =ᶠ[nhds z] g) :
    laplacian f z = laplacian g z := by
  have hv : ∀ v : ℂ, (fun w => fderiv ℝ f w v) =ᶠ[nhds z] fun w => fderiv ℝ g w v := fun v => by
    filter_upwards [h.eventually_nhds] with w hw
    exact congr_arg (fun L : ℂ →L[ℝ] ℝ => L v) (Filter.EventuallyEq.fderiv_eq hw)
  unfold laplacian; rw [(hv 1).fderiv_eq, (hv Complex.I).fderiv_eq]

lemma fderiv_comp_inv_apply {G : ℂ → ℝ} {w : ℂ} (hw : w ≠ 0)
    (hG : DifferentiableAt ℝ G w⁻¹) (v : ℂ) :
    fderiv ℝ (fun q : ℂ => G q⁻¹) w v = fderiv ℝ G w⁻¹ (-(w ^ 2)⁻¹ * v) := by
  have hinv : HasFDerivAt (fun q : ℂ => q⁻¹)
      ((-(w ^ 2)⁻¹) • ContinuousLinearMap.id ℂ ℂ) w := by
    refine (hasDerivAt_inv hw).hasFDerivAt.congr_fderiv ?_
    ext; simp
  have hcomp : HasFDerivAt (fun q : ℂ => G q⁻¹) _ w :=
    hG.hasFDerivAt.comp w (hinv.restrictScalars ℝ)
  rw [hcomp.fderiv]
  simp

lemma laplacian_comp_inv {F : ℂ → ℝ} {z : ℂ} (hz : z ≠ 0) (hF : ContDiffAt ℝ 2 F z) :
    laplacian (fun w : ℂ => F w⁻¹) z⁻¹ = ‖z‖ ^ 4 * laplacian F z := by
  have hzi : z⁻¹ ≠ 0 := inv_ne_zero hz
  let ψ : ℂ → ℂ := fun w => -(w ^ 2)⁻¹
  let α : ℂ → ℝ := fun w => (ψ w).re
  let β : ℂ → ℝ := fun w => (ψ w).im
  let φ₁ : ℂ → ℝ := fun x => fderiv ℝ F x 1
  let φ₂ : ℂ → ℝ := fun x => fderiv ℝ F x Complex.I
  have hF_ev : ∀ᶠ x in nhds z, DifferentiableAt ℝ F x :=
    (hF.eventually (by simp)).mono fun x hx => hx.differentiableAt (by norm_num)
  have hinv_cont : ContinuousAt (fun w : ℂ => w⁻¹) z⁻¹ := continuousAt_inv₀ hzi
  have hne_ev : ∀ᶠ w in nhds z⁻¹, w ≠ 0 := isOpen_ne.mem_nhds hzi
  have hF_inv_ev : ∀ᶠ w in nhds z⁻¹, DifferentiableAt ℝ F w⁻¹ := by
    refine hinv_cont.eventually ?_; simpa [inv_inv] using hF_ev
  have hd1 : (fun w => fderiv ℝ (fun q : ℂ => F q⁻¹) w 1) =ᶠ[nhds z⁻¹]
      fun w => α w * φ₁ w⁻¹ + β w * φ₂ w⁻¹ := by
    filter_upwards [hne_ev, hF_inv_ev] with w hw hFw
    rw [fderiv_comp_inv_apply hw hFw 1, fderiv_complex_decomp]; simp [α, β, ψ, φ₁, φ₂]
  have hdI : (fun w => fderiv ℝ (fun q : ℂ => F q⁻¹) w Complex.I) =ᶠ[nhds z⁻¹]
      fun w => -β w * φ₁ w⁻¹ + α w * φ₂ w⁻¹ := by
    filter_upwards [hne_ev, hF_inv_ev] with w hw hFw
    rw [fderiv_comp_inv_apply hw hFw Complex.I, fderiv_complex_decomp]
    have hre : (ψ w * Complex.I).re = -β w := by simp [β, Complex.mul_re]
    have him : (ψ w * Complex.I).im = α w := by simp [α, Complex.mul_im]
    rw [hre, him]
  have hψ_holo : DifferentiableAt ℂ ψ z⁻¹ :=
    (((differentiableAt_id (x := z⁻¹)).pow 2).inv (pow_ne_zero 2 hzi)).neg
  let dψ : ℂ := deriv ψ z⁻¹
  have hψ_fd : HasFDerivAt ψ ((dψ • ContinuousLinearMap.id ℂ ℂ).restrictScalars ℝ) z⁻¹ := by
    refine (hψ_holo.hasDerivAt.hasFDerivAt.congr_fderiv ?_).restrictScalars ℝ
    ext; simp [dψ]
  have hα_fd : HasFDerivAt α (Complex.reCLM.comp
      ((dψ • ContinuousLinearMap.id ℂ ℂ).restrictScalars ℝ)) z⁻¹ :=
    Complex.reCLM.hasFDerivAt.comp z⁻¹ hψ_fd
  have hβ_fd : HasFDerivAt β (Complex.imCLM.comp
      ((dψ • ContinuousLinearMap.id ℂ ℂ).restrictScalars ℝ)) z⁻¹ :=
    Complex.imCLM.hasFDerivAt.comp z⁻¹ hψ_fd
  have hdF : DifferentiableAt ℝ (fderiv ℝ F) z :=
    (hF.fderiv_right (m := 1) le_rfl).differentiableAt one_ne_zero
  have hφ₁_d : DifferentiableAt ℝ φ₁ z := hdF.clm_apply (differentiableAt_const _)
  have hφ₂_d : DifferentiableAt ℝ φ₂ z := hdF.clm_apply (differentiableAt_const _)
  have hφ₁_di : DifferentiableAt ℝ φ₁ (z⁻¹)⁻¹ := by simpa [inv_inv] using hφ₁_d
  have hφ₂_di : DifferentiableAt ℝ φ₂ (z⁻¹)⁻¹ := by simpa [inv_inv] using hφ₂_d
  have hφ₁_ci : DifferentiableAt ℝ (fun w : ℂ => φ₁ w⁻¹) z⁻¹ :=
    hφ₁_di.comp z⁻¹ (((hasDerivAt_inv hzi).hasFDerivAt).restrictScalars ℝ).differentiableAt
  have hφ₂_ci : DifferentiableAt ℝ (fun w : ℂ => φ₂ w⁻¹) z⁻¹ :=
    hφ₂_di.comp z⁻¹ (((hasDerivAt_inv hzi).hasFDerivAt).restrictScalars ℝ).differentiableAt
  have hα_d : DifferentiableAt ℝ α z⁻¹ := hα_fd.differentiableAt
  have hβ_d : DifferentiableAt ℝ β z⁻¹ := hβ_fd.differentiableAt
  unfold laplacian
  rw [hd1.fderiv_eq, hdI.fderiv_eq]
  have hp1 := ((hα_d.hasFDerivAt.mul hφ₁_ci.hasFDerivAt).add
    (hβ_d.hasFDerivAt.mul hφ₂_ci.hasFDerivAt)).fderiv
  have hp2 := ((hβ_d.neg.hasFDerivAt.mul hφ₁_ci.hasFDerivAt).add
    (hα_d.hasFDerivAt.mul hφ₂_ci.hasFDerivAt)).fderiv
  change fderiv ℝ ((α * fun w => φ₁ w⁻¹) + (β * fun w => φ₂ w⁻¹)) z⁻¹ 1 +
    fderiv ℝ ((-β * fun w => φ₁ w⁻¹) + (α * fun w => φ₂ w⁻¹)) z⁻¹ Complex.I =
    ‖z‖ ^ 4 * (fderiv ℝ φ₁ z 1 + fderiv ℝ φ₂ z Complex.I)
  rw [hp1, hp2]
  have hrs : ∀ q : ℂ, ((dψ • ContinuousLinearMap.id ℂ ℂ).restrictScalars ℝ) q = dψ * q :=
    fun _ => by simp
  simp only [add_apply, smul_apply, neg_apply, fderiv_neg, smul_eq_mul,
    hα_fd.fderiv, hβ_fd.fderiv, ContinuousLinearMap.comp_apply, hrs,
    Complex.reCLM_apply, Complex.imCLM_apply, mul_one,
    fderiv_comp_inv_apply hzi hφ₁_di, fderiv_comp_inv_apply hzi hφ₂_di, inv_inv]
  rw [fderiv_complex_decomp (-(z⁻¹ ^ 2)⁻¹),
      fderiv_complex_decomp (-(z⁻¹ ^ 2)⁻¹ * Complex.I),
      fderiv_complex_decomp (-(z⁻¹ ^ 2)⁻¹),
      fderiv_complex_decomp (-(z⁻¹ ^ 2)⁻¹ * Complex.I)]
  have hψz : -(z⁻¹ ^ 2)⁻¹ = ψ z⁻¹ := rfl
  rw [hψz]
  have hnorm : (α z⁻¹) ^ 2 + (β z⁻¹) ^ 2 = ‖z‖ ^ 4 := by
    have h1 : (α z⁻¹) ^ 2 + (β z⁻¹) ^ 2 = ‖ψ z⁻¹‖ ^ 2 := by
      rw [Complex.sq_norm, Complex.normSq_apply]; dsimp [α, β]; ring
    have h2 : ψ z⁻¹ = -(z ^ 2) := by dsimp [ψ]; rw [inv_pow, inv_inv]
    rw [h1, h2, norm_neg, norm_pow]; ring
  have hcr1 : (dψ * Complex.I).re = -dψ.im := by simp [Complex.mul_re]
  have hcr2 : (dψ * Complex.I).im = dψ.re := by simp [Complex.mul_im]
  have hmr : (ψ z⁻¹ * Complex.I).re = -β z⁻¹ := by simp [β, Complex.mul_re]
  have hmi : (ψ z⁻¹ * Complex.I).im = α z⁻¹ := by simp [α, Complex.mul_im]
  have hpa : (ψ z⁻¹).re = α z⁻¹ := rfl
  have hpb : (ψ z⁻¹).im = β z⁻¹ := rfl
  have hnb : (-β) z⁻¹ = -β z⁻¹ := rfl
  simp only [hcr1, hcr2, hmr, hmi, hpa, hpb, hnb]
  rw [← hnorm]; ring

def unitDisc : Set ℂ := {z : ℂ | ‖z‖ < 1}

lemma isOpen_unitDisc : IsOpen unitDisc := by
  have : unitDisc = Metric.ball (0 : ℂ) 1 := by ext z; simp [unitDisc]
  rw [this]; exact Metric.isOpen_ball

lemma zero_mem_unitDisc : (0 : ℂ) ∈ unitDisc := by
  change ‖(0 : ℂ)‖ < 1; simp

def IsDiscPWCurve (γ : ℝ → ℂ) (z₁ z₂ : ℂ) : Prop :=
  ContinuousOn γ (Set.Icc 0 1) ∧
    (∀ t ∈ Set.Icc (0 : ℝ) 1, γ t ∈ unitDisc) ∧
    γ 0 = z₁ ∧ γ 1 = z₂ ∧
    ∃ (m : ℕ) (pts : Fin (m + 1) → ℝ),
      pts 0 = 0 ∧ pts (Fin.last m) = 1 ∧ StrictMono pts ∧
      ∀ (s : Fin m) (t : ℝ), t ∈ Set.Icc (pts s.castSucc) (pts s.succ) →
        ContDiffWithinAt ℝ 1 γ (Set.Icc (pts s.castSucc) (pts s.succ)) t

noncomputable def discLength (u : ℂ → ℝ) (γ : ℝ → ℂ) : ℝ :=
  ∫ t in (0 : ℝ)..1, Real.exp (u (γ t)) * ‖deriv γ t‖

noncomputable def discDist (u : ℂ → ℝ) (z₁ z₂ : ℂ) : ℝ :=
  sInf {d : ℝ | ∃ γ : ℝ → ℂ, IsDiscPWCurve γ z₁ z₂ ∧ d = discLength u γ}

lemma isDiscPWCurve_of_contDiffOn {γ : ℝ → ℂ} {z₁ z₂ : ℂ}
    (hγ : ContDiffOn ℝ 1 γ (Set.Icc 0 1)) (hin : ∀ t ∈ Set.Icc (0 : ℝ) 1, γ t ∈ unitDisc)
    (h0 : γ 0 = z₁) (h1 : γ 1 = z₂) : IsDiscPWCurve γ z₁ z₂ := by
  refine ⟨hγ.continuousOn, hin, h0, h1, 1, ![0, 1], rfl, rfl, ?_, ?_⟩
  · intro a b hab; fin_cases a <;> fin_cases b <;> simp at hab ⊢
  · intro s t ht; fin_cases s; exact hγ t ht

lemma isDiscPWCurve_segment {z₁ z₂ : ℂ} (h1 : z₁ ∈ unitDisc) (h2 : z₂ ∈ unitDisc) :
    IsDiscPWCurve (fun t : ℝ => (1 - t) • z₁ + t • z₂) z₁ z₂ := by
  refine isDiscPWCurve_of_contDiffOn ?_ ?_ (by simp) (by simp)
  · exact (((contDiff_const.sub contDiff_id).smul contDiff_const).add
      (contDiff_id.smul contDiff_const)).contDiffOn
  · intro t ht
    have h1' : ‖z₁‖ < 1 := h1
    have h2' : ‖z₂‖ < 1 := h2
    change ‖(1 - t) • z₁ + t • z₂‖ < 1
    rcases eq_or_lt_of_le ht.1 with rfl | ht0
    · simpa using h1'
    · calc ‖(1 - t) • z₁ + t • z₂‖
          ≤ ‖(1 - t) • z₁‖ + ‖t • z₂‖ := norm_add_le _ _
        _ = (1 - t) * ‖z₁‖ + t * ‖z₂‖ := by
            rw [norm_smul, norm_smul, Real.norm_of_nonneg (by linarith [ht.2]),
                Real.norm_of_nonneg ht.1]
        _ < (1 - t) * 1 + t * 1 := by have := ht.2; nlinarith
        _ = 1 := by ring

lemma mk0_mem_domainXc_iff (z : ℂ) : mk0.{u} z ∈ domainXc.{u} ↔ z ∈ unitDisc := by
  rw [mem_domainXc_iff]
  have h0 : mk0.{u} z ∈ cp1U0.{u} := (mk_mem_cp1U0_iff.{u} _).mpr one_ne_zero
  have hc : coord0 (mk0.{u} z) = z := by simp [mk0, coord0_mk]
  rw [hc]; exact ⟨fun h => h.2, fun h => ⟨h0, h⟩⟩

lemma isPiecewiseC1Curve_of_disc {γ : ℝ → ℂ} {z₁ z₂ : ℂ} (hγ : IsDiscPWCurve γ z₁ z₂) :
    IsPiecewiseC1Curve cp1Atlas.{u} domainXc.{u} (mk0.{u} ∘ γ) (mk0.{u} z₁) (mk0.{u} z₂) := by
  rcases hγ with ⟨hcont, hin, h0, h1, m, pts, hp0, hp1, hmono, hsm⟩
  refine ⟨continuous_mk0.comp_continuousOn hcont,
    fun t ht => (mk0_mem_domainXc_iff (γ t)).mpr (hin t ht),
    by simp [h0], by simp [h1], m, pts, hp0, hp1, hmono, fun s t ht i hi => ?_⟩
  have hsub := hsm s t ht
  cases hci : i.down <;> simp only [cp1Atlas, hci, Bool.false_eq_true, ↓reduceIte] at hi ⊢
  · have hfn : cp1Chart0.{u} ∘ mk0.{u} ∘ γ = fun τ : ℝ => (fun _ : Fin 1 => γ τ) := by
      ext τ k; fin_cases k; simp [cp1Chart0, mk0, coord0_mk]
    rw [hfn]; exact contDiffWithinAt_pi.mpr fun _ => hsub
  · have hne : γ t ≠ 0 := by change mk0.{u} (γ t) ∈ cp1U1.{u} at hi; simpa [mk0, mk_mem_cp1U1_iff.{u}] using hi
    have hfn : cp1Chart1.{u} ∘ mk0.{u} ∘ γ = fun τ : ℝ => (fun _ : Fin 1 => (γ τ)⁻¹) := by
      ext τ k; fin_cases k; simp [cp1Chart1, mk0, coord1_mk]
    rw [hfn]; exact contDiffWithinAt_pi.mpr fun _ => hsub.inv hne

lemma isDiscPWCurve_of_piecewiseC1 {Γ : ℝ → CP1.{u}} {z₁ z₂ : ℂ}
    (hΓ : IsPiecewiseC1Curve cp1Atlas.{u} domainXc.{u} Γ (mk0.{u} z₁) (mk0.{u} z₂)) :
    IsDiscPWCurve (coord0.{u} ∘ Γ) z₁ z₂ := by
  rcases hΓ with ⟨hcont, hin, h0, h1, m, pts, hp0, hp1, hmono, hsm⟩
  have hU0 : ∀ t ∈ Set.Icc (0 : ℝ) 1, Γ t ∈ cp1U0.{u} :=
    fun t ht => ((mem_domainXc_iff (Γ t)).mp (hin t ht)).1
  refine ⟨continuousOn_coord0.comp hcont hU0,
    fun t ht => ((mem_domainXc_iff (Γ t)).mp (hin t ht)).2,
    by simp [h0, mk0, coord0_mk], by simp [h1, mk0, coord0_mk],
    m, pts, hp0, hp1, hmono, fun s t ht => ?_⟩
  have hst : t ∈ Set.Icc (0 : ℝ) 1 :=
    ⟨hp0 ▸ hmono.monotone (Fin.zero_le s.castSucc) |>.trans ht.1,
     ht.2.trans (hp1 ▸ hmono.monotone (Fin.le_last s.succ))⟩
  have hc := hsm s t ht ⟨false⟩ (hU0 t hst)
  exact (contDiffWithinAt_pi.mp hc) 0

lemma sameComponent_domainXc {x y : CP1.{u}} (hx : x ∈ domainXc.{u}) (hy : y ∈ domainXc.{u}) :
    SameComponent cp1Atlas.{u} domainXc.{u} x y := by
  rcases (mem_domainXc_iff x).mp hx with ⟨hx0, hxn⟩
  rcases (mem_domainXc_iff y).mp hy with ⟨hy0, hyn⟩
  refine ⟨mk0.{u} ∘ (fun t : ℝ => (1 - t) • coord0 x + t • coord0 y), ?_⟩
  have h := isPiecewiseC1Curve_of_disc.{u} (isDiscPWCurve_segment hxn hyn)
  rwa [mk0_coord0 hx0, mk0_coord0 hy0] at h

lemma hermitianPosDef_one_entry {M : Matrix (Fin 1) (Fin 1) ℂ} (hM : IsHermitianPosDef M) :
    0 < (M 0 0).re ∧ M 0 0 = ((M 0 0).re : ℂ) := by
  have hpos : 0 < (M 0 0).re := by
    have hv := hM.2 (fun _ => 1) (fun h => one_ne_zero (congr_fun h 0))
    simpa using hv
  have hconj : star (M 0 0) = M 0 0 := by
    have := congr_fun (congr_fun hM.1 0) 0
    simpa [Matrix.conjTranspose_apply] using this
  have him : (M 0 0).im = 0 := by
    have := congr_arg Complex.im hconj
    simp at this; linarith
  exact ⟨hpos, Complex.ext rfl (by simp [him])⟩

lemma delDeriv_inv_cn1 {w : ℂ} (hw : w ≠ 0) :
    delDeriv (fun q : Cn 1 => (q 0)⁻¹) (fun _ => w) 0 = -(w ^ 2)⁻¹ := by
  have hholo : DifferentiableAt ℂ (fun q : ℂ => q⁻¹) w := differentiableAt_inv hw
  have hd : deriv (fun q : ℂ => q⁻¹) w = -(w ^ 2)⁻¹ := (hasDerivAt_inv hw).deriv
  have hr : ∀ v : ℂ, realDirDeriv (fun q : Cn 1 => (q 0)⁻¹) (fun _ => w) (fun _ => v) =
      -(w ^ 2)⁻¹ * v := fun v => by
    have hlin : HasDerivAt (fun t : ℝ => w + (t : ℂ) • v) v 0 := by
      have h1 : HasDerivAt (fun t : ℝ => w + t • v) v 0 := by
        simpa using ((hasDerivAt_id (0 : ℝ)).smul_const v).const_add w
      simpa [Complex.real_smul] using h1
    have hfd : HasFDerivAt (fun q : ℂ => q⁻¹)
        (((-(w ^ 2)⁻¹) • ContinuousLinearMap.id ℂ ℂ).restrictScalars ℝ) (w + ((0 : ℝ) : ℂ) • v) := by
      have h0 : HasFDerivAt (fun q : ℂ => q⁻¹) ((-(w ^ 2)⁻¹) • ContinuousLinearMap.id ℂ ℂ) w :=
        (hasDerivAt_inv hw).hasFDerivAt.congr_fderiv (by ext; simp)
      have hw0 : w + ((0 : ℝ) : ℂ) • v = w := by simp
      rw [hw0]; exact h0.restrictScalars ℝ
    have hc : HasDerivAt ((fun q : ℂ => q⁻¹) ∘ fun t : ℝ => w + (t : ℂ) • v)
        (-(w ^ 2)⁻¹ * v) 0 :=
      (hfd.comp_hasDerivAt (0 : ℝ) hlin).congr_deriv (by simp)
    exact hc.deriv
  have hp1 : (Pi.single 0 (1 : ℂ) : Cn 1) = fun _ => 1 := by ext k; fin_cases k; simp
  have hpI : (Pi.single 0 Complex.I : Cn 1) = fun _ => Complex.I := by ext k; fin_cases k; simp
  unfold delDeriv
  rw [hp1, hpI, hr 1, hr Complex.I]
  ring_nf; rw [Complex.I_sq]; ring

lemma extract_disc_metric (g : KaehlerMetric cp1Atlas.{u} domainXc.{u})
    (hcomp : IsCompleteKaehler cp1Atlas.{u} domainXc.{u} g)
    (hscal : ∀ x ∈ domainXc.{u}, 0 ≤ scalarCurvature cp1Atlas.{u} domainXc.{u} g x) :
    ∃ u : ℂ → ℝ,
      ContDiffOn ℝ smoothOrder u unitDisc ∧
      (∀ z ∈ unitDisc, laplacian u z ≤ 0) ∧
      (∀ seq : ℕ → ℂ, (∀ m : ℕ, seq m ∈ unitDisc) →
        (∀ ε : ℝ, 0 < ε → ∃ N : ℕ, ∀ m ≥ N, ∀ k ≥ N, discDist u (seq m) (seq k) < ε) →
        ∃ y ∈ unitDisc, Filter.Tendsto (fun m => discDist u (seq m) y) Filter.atTop (nhds 0)) := by
  let a : ℂ → ℝ := fun z => (g.mat ⟨false⟩ (fun _ => z) 0 0).re
  let b : ℂ → ℝ := fun w => (g.mat ⟨true⟩ (fun _ => w) 0 0).re
  let u : ℂ → ℝ := fun z => 2⁻¹ * Real.log (2 * a z)
  have ha_entry : ∀ z ∈ unitDisc, 0 < a z ∧ g.mat ⟨false⟩ (fun _ => z) 0 0 = (a z : ℂ) := by
    intro z hz
    have hmem : mk0.{u} z ∈ (cp1Atlas.{u}.chart ⟨false⟩).source ∩ domainXc.{u} :=
      ⟨(mk_mem_cp1U0_iff.{u} _).mpr one_ne_zero, (mk0_mem_domainXc_iff z).mpr hz⟩
    have hpd := g.posDef ⟨false⟩ (mk0.{u} z) hmem
    have hch : cp1Atlas.{u}.chart ⟨false⟩ (mk0.{u} z) = fun _ => z := by
      ext k; fin_cases k; change coord0 (mk0.{u} z) = z; simp [mk0, coord0_mk]
    rw [hch] at hpd
    exact hermitianPosDef_one_entry hpd
  have hb_entry : ∀ w : ℂ, w ≠ 0 → w⁻¹ ∈ unitDisc →
      0 < b w ∧ g.mat ⟨true⟩ (fun _ => w) 0 0 = (b w : ℂ) := by
    intro w hw hwi
    have hmem : mk1.{u} w ∈ (cp1Atlas.{u}.chart ⟨true⟩).source ∩ domainXc.{u} := by
      refine ⟨(mk_mem_cp1U1_iff.{u} _).mpr one_ne_zero, (mem_domainXc_iff _).mpr ?_⟩
      exact ⟨(mk_mem_cp1U0_iff.{u} _).mpr hw, by have hwi0 : ‖w⁻¹‖ < 1 := hwi; change ‖coord0 (mk1.{u} w)‖ < 1; simpa [mk1, coord0_mk] using hwi0⟩
    have hpd := g.posDef ⟨true⟩ (mk1.{u} w) hmem
    have hch : cp1Atlas.{u}.chart ⟨true⟩ (mk1.{u} w) = fun _ => w := by
      ext k; fin_cases k; change coord1 (mk1.{u} w) = w; simp [mk1, coord1_mk]
    rw [hch] at hpd
    exact hermitianPosDef_one_entry hpd
  have hba : ∀ w : ℂ, w ≠ 0 → w⁻¹ ∈ unitDisc → b w = a w⁻¹ / (‖w‖ ^ 2) ^ 2 := by
    intro w hw hwi
    have hmem : mk1.{u} w ∈ (cp1Atlas.{u}.chart ⟨true⟩).source ∩
        (cp1Atlas.{u}.chart ⟨false⟩).source ∩ domainXc.{u} := by
      refine ⟨⟨(mk_mem_cp1U1_iff.{u} _).mpr one_ne_zero, (mk_mem_cp1U0_iff.{u} _).mpr hw⟩,
        (mem_domainXc_iff _).mpr ⟨(mk_mem_cp1U0_iff.{u} _).mpr hw, by
          have hwi0 : ‖w⁻¹‖ < 1 := hwi; change ‖coord0 (mk1.{u} w)‖ < 1; simpa [mk1, coord0_mk] using hwi0⟩⟩
    have hc := g.compat ⟨true⟩ ⟨false⟩ (mk1.{u} w) hmem 0 0
    have hch1 : cp1Atlas.{u}.chart ⟨true⟩ (mk1.{u} w) = fun _ => w := by
      ext k; fin_cases k; change coord1 (mk1.{u} w) = w; simp [mk1, coord1_mk]
    have hch0 : cp1Atlas.{u}.chart ⟨false⟩ (mk1.{u} w) = fun _ => w⁻¹ := by
      ext k; fin_cases k; change coord0 (mk1.{u} w) = w⁻¹; simp [mk1, coord0_mk]
    have htr : (fun q : Cn 1 => cp1Atlas.{u}.chart ⟨false⟩
        ((cp1Atlas.{u}.chart ⟨true⟩).symm q) 0) = fun q : Cn 1 => (q 0)⁻¹ := by
      ext q; change coord0 (mk1.{u} (q 0)) = (q 0)⁻¹; simp [mk1, coord0_mk]
    simp only [Fin.sum_univ_one, hch1, hch0, htr, delDeriv_inv_cn1 hw,
      (ha_entry w⁻¹ hwi).2] at hc
    have hre := congr_arg Complex.re hc
    have hmul : (-(w ^ 2)⁻¹ * (a w⁻¹ : ℂ) * star (-(w ^ 2)⁻¹)).re =
        a w⁻¹ * ‖-(w ^ 2)⁻¹‖ ^ 2 := by
      set d : ℂ := -(w ^ 2)⁻¹
      rw [Complex.sq_norm, Complex.normSq_apply, Complex.star_def]
      simp [Complex.mul_re, Complex.mul_im]; ring
    change b w = _ at hre
    rw [hmul, norm_neg, norm_inv, norm_pow, inv_pow] at hre
    rw [hre, div_eq_mul_inv]
  have ha_smooth : ContDiffOn ℝ smoothOrder a unitDisc := by
    have hgs := g.smooth ⟨false⟩ 0 0
    have hemb : ContDiff ℝ smoothOrder (fun z : ℂ => (fun _ : Fin 1 => z)) :=
      contDiff_pi.mpr fun _ => contDiff_id
    have hmaps : Set.MapsTo (fun z : ℂ => (fun _ : Fin 1 => z)) unitDisc
        ((cp1Atlas.{u}.chart ⟨false⟩).target ∩
          (cp1Atlas.{u}.chart ⟨false⟩).symm ⁻¹' domainXc.{u}) := by
      intro z hz
      refine ⟨Set.mem_univ _, ?_⟩
      change mk0.{u} z ∈ domainXc.{u}
      exact (mk0_mem_domainXc_iff z).mpr hz
    exact Complex.reCLM.contDiff.comp_contDiffOn (hgs.comp hemb.contDiffOn hmaps)
  have hb_smooth : ContDiffOn ℝ smoothOrder b {w : ℂ | w ≠ 0 ∧ w⁻¹ ∈ unitDisc} := by
    have hgs := g.smooth ⟨true⟩ 0 0
    have hemb : ContDiff ℝ smoothOrder (fun w : ℂ => (fun _ : Fin 1 => w)) :=
      contDiff_pi.mpr fun _ => contDiff_id
    have hmaps : Set.MapsTo (fun w : ℂ => (fun _ : Fin 1 => w))
        {w : ℂ | w ≠ 0 ∧ w⁻¹ ∈ unitDisc}
        ((cp1Atlas.{u}.chart ⟨true⟩).target ∩
          (cp1Atlas.{u}.chart ⟨true⟩).symm ⁻¹' domainXc.{u}) := by
      rintro w ⟨hw, hwi⟩
      refine ⟨Set.mem_univ _, (mem_domainXc_iff (mk1.{u} w)).mpr ?_⟩
      exact ⟨(mk_mem_cp1U0_iff.{u} _).mpr hw, by have hwi0 : ‖w⁻¹‖ < 1 := hwi; change ‖coord0 (mk1.{u} w)‖ < 1; simpa [mk1, coord0_mk] using hwi0⟩
    exact Complex.reCLM.contDiff.comp_contDiffOn (hgs.comp hemb.contDiffOn hmaps)
  have hu_smooth : ContDiffOn ℝ smoothOrder u unitDisc :=
    contDiff_const.contDiffOn.mul
      ((contDiff_const.contDiffOn.mul ha_smooth).log fun z hz => by
        linarith [(ha_entry z hz).1])
  have hmat_inv_one : ∀ (M : Matrix (Fin 1) (Fin 1) ℂ) (r : ℝ),
      0 < r → M 0 0 = (r : ℂ) → M⁻¹ 0 0 = ((r⁻¹ : ℝ) : ℂ) := by
    intro M r hr hM
    have hr0 : (r : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hr.ne'
    rw [Matrix.inv_def, Matrix.det_fin_one, hM, Matrix.adjugate_fin_one]
    simp [Ring.inverse_eq_inv']
  have hlap : ∀ z ∈ unitDisc, laplacian u z ≤ 0 := by
    intro z hz
    have hnhds : unitDisc ∈ nhds z := isOpen_unitDisc.mem_nhds hz
    have hueq : u =ᶠ[nhds z] fun w => 2⁻¹ * Real.log 2 + 2⁻¹ * Real.log (a w) := by
      filter_upwards [hnhds] with w hw
      dsimp [u]
      rw [Real.log_mul (by norm_num : (2 : ℝ) ≠ 0) (ha_entry w hw).1.ne']; ring
    have ha_c2 : ContDiffAt ℝ 2 (fun w => Real.log (a w)) z :=
      ((ha_smooth.contDiffAt hnhds).log (ha_entry z hz).1.ne').of_le (WithTop.coe_le_coe.mpr le_top)
    rw [laplacian_congr hueq, laplacian_const_add, laplacian_const_mul _ ha_c2]
    suffices h : laplacian (fun w => Real.log (a w)) z ≤ 0 by linarith
    have hsc := hscal (mk0.{u} z) ((mk0_mem_domainXc_iff z).mpr hz)
    unfold scalarCurvature at hsc
    set i := Classical.choose (cp1Atlas.{u}.covers (mk0.{u} z))
    have hi_mem : mk0.{u} z ∈ (cp1Atlas.{u}.chart i).source :=
      Classical.choose_spec (cp1Atlas.{u}.covers (mk0.{u} z))
    cases hci : i.down
    · have hi_eq : i = ⟨false⟩ := ULift.ext _ _ hci
      rw [hi_eq] at hsc
      have hch : cp1Atlas.{u}.chart ⟨false⟩ (mk0.{u} z) = fun _ => z := by
        ext k; fin_cases k; change coord0 (mk0.{u} z) = z; simp [mk0, coord0_mk]
      simp only [Fin.sum_univ_one, hch, ricciTensor] at hsc
      have hinv0 := hmat_inv_one _ (a z) (ha_entry z hz).1 (ha_entry z hz).2
      have hdet_eq : (fun w : Cn 1 => (Real.log ((g.mat ⟨false⟩ w).det.re) : ℂ)) =
          fun w : Cn 1 => (Real.log (a (w 0)) : ℂ) := by
        ext w; have hw : w = fun _ => w 0 := by ext k; fin_cases k; rfl
        conv_lhs => rw [hw, Matrix.det_fin_one]
      rw [hinv0, hdet_eq, ddbar_one_ofReal (fun w => Real.log (a w)) (fun _ => z) ha_c2] at hsc
      have hre : (((a z)⁻¹ : ℝ) : ℂ) * -((4⁻¹ * laplacian (fun w => Real.log (a w)) z : ℝ) : ℂ) =
          ((-((a z)⁻¹ * 4⁻¹ * laplacian (fun w => Real.log (a w)) z) : ℝ) : ℂ) := by
        push_cast; ring
      rw [hre, Complex.ofReal_re] at hsc
      have hpos : 0 < (a z)⁻¹ * 4⁻¹ := by have := (ha_entry z hz).1; positivity
      nlinarith
    · have hi_eq : i = ⟨true⟩ := ULift.ext _ _ hci
      rw [hi_eq] at hsc hi_mem
      have hz0 : z ≠ 0 := by change mk0.{u} z ∈ cp1U1.{u} at hi_mem; simpa [mk0, mk_mem_cp1U1_iff.{u}] using hi_mem
      have hzi0 : z⁻¹ ≠ 0 := inv_ne_zero hz0
      have hzi_in : (z⁻¹)⁻¹ ∈ unitDisc := by simpa [inv_inv] using hz
      have hch : cp1Atlas.{u}.chart ⟨true⟩ (mk0.{u} z) = fun _ => z⁻¹ := by
        ext k; fin_cases k; change coord1 (mk0.{u} z) = z⁻¹; simp [mk0, coord1_mk]
      simp only [Fin.sum_univ_one, hch, ricciTensor] at hsc
      have hb_nhds : {w : ℂ | w ≠ 0 ∧ w⁻¹ ∈ unitDisc} ∈ nhds z⁻¹ :=
        Filter.inter_mem (isOpen_ne.mem_nhds hzi0) ((continuousAt_inv₀ hzi0).eventually
          (show ∀ᶠ q in nhds (z⁻¹)⁻¹, q ∈ unitDisc from by rw [inv_inv]; exact hnhds))
      have hb_c2 : ContDiffAt ℝ 2 (fun w => Real.log (b w)) z⁻¹ :=
        ((hb_smooth.contDiffAt hb_nhds).log
          (hb_entry z⁻¹ hzi0 hzi_in).1.ne').of_le (WithTop.coe_le_coe.mpr le_top)
      have hinv1 := hmat_inv_one _ (b z⁻¹) (hb_entry z⁻¹ hzi0 hzi_in).1
        (hb_entry z⁻¹ hzi0 hzi_in).2
      have hdet_eq : (fun w : Cn 1 => (Real.log ((g.mat ⟨true⟩ w).det.re) : ℂ)) =
          fun w : Cn 1 => (Real.log (b (w 0)) : ℂ) := by
        ext w; have hw : w = fun _ => w 0 := by ext k; fin_cases k; rfl
        conv_lhs => rw [hw, Matrix.det_fin_one]
      rw [hinv1, hdet_eq, ddbar_one_ofReal (fun w => Real.log (b w)) (fun _ => z⁻¹) hb_c2] at hsc
      have hre : (((b z⁻¹)⁻¹ : ℝ) : ℂ) *
          -((4⁻¹ * laplacian (fun w => Real.log (b w)) z⁻¹ : ℝ) : ℂ) =
          ((-((b z⁻¹)⁻¹ * 4⁻¹ * laplacian (fun w => Real.log (b w)) z⁻¹) : ℝ) : ℂ) := by
        push_cast; ring
      rw [hre, Complex.ofReal_re] at hsc
      have hpos_b : 0 < (b z⁻¹)⁻¹ * 4⁻¹ := by have := (hb_entry z⁻¹ hzi0 hzi_in).1; positivity
      have hlap_b : laplacian (fun w => Real.log (b w)) z⁻¹ ≤ 0 := by nlinarith
      have hbeq : (fun w => Real.log (b w)) =ᶠ[nhds z⁻¹]
          fun w => Real.log (a w⁻¹) - 2 * Real.log (‖w‖ ^ 2) := by
        filter_upwards [hb_nhds] with w ⟨hw, hwi⟩
        rw [hba w hw hwi, Real.log_div (ha_entry w⁻¹ hwi).1.ne' (by positivity),
            Real.log_pow]; push_cast; ring
      have hai_c2 : ContDiffAt ℝ 2 (fun w : ℂ => Real.log (a w⁻¹)) z⁻¹ :=
        (by rw [inv_inv]; exact ha_c2 : ContDiffAt ℝ 2 (fun w => Real.log (a w)) (z⁻¹)⁻¹).comp
          z⁻¹ ((contDiffAt_inv ℝ hzi0).of_le (WithTop.coe_le_coe.mpr le_top))
      have hns_c2 : ContDiffAt ℝ 2 (fun w : ℂ => 2 * Real.log (‖w‖ ^ 2)) z⁻¹ := by
        have hq : (fun w : ℂ => ‖w‖ ^ 2) = fun w : ℂ => w.re * w.re + w.im * w.im := by
          ext w; rw [Complex.sq_norm, Complex.normSq_apply]
        have hns0 : ContDiffAt ℝ 2 (fun w : ℂ => ‖w‖ ^ 2) z⁻¹ := by
          rw [hq]
          exact (Complex.reCLM.contDiff.contDiffAt.mul Complex.reCLM.contDiff.contDiffAt).add
            (Complex.imCLM.contDiff.contDiffAt.mul Complex.imCLM.contDiff.contDiffAt)
        exact contDiffAt_const.mul (hns0.log (by positivity))
      have hlog_ns_c2 : ContDiffAt ℝ 2 (fun w : ℂ => Real.log (‖w‖ ^ 2)) z⁻¹ := by
        have hq : (fun w : ℂ => ‖w‖ ^ 2) = fun w : ℂ => w.re * w.re + w.im * w.im := by
          ext w; rw [Complex.sq_norm, Complex.normSq_apply]
        refine (?_ : ContDiffAt ℝ 2 (fun w : ℂ => ‖w‖ ^ 2) z⁻¹).log (by positivity)
        rw [hq]
        exact (Complex.reCLM.contDiff.contDiffAt.mul Complex.reCLM.contDiff.contDiffAt).add
          (Complex.imCLM.contDiff.contDiffAt.mul Complex.imCLM.contDiff.contDiffAt)
      rw [laplacian_congr hbeq, laplacian_sub hai_c2 hns_c2,
          laplacian_comp_inv hz0 ha_c2, laplacian_const_mul _ hlog_ns_c2,
          laplacian_log_normSq_zero hzi0, mul_zero, sub_zero] at hlap_b
      have hz4 : 0 < ‖z‖ ^ 4 := by positivity
      exact nonpos_of_mul_nonpos_right hlap_b hz4
  have hlen_eq : ∀ {γ : ℝ → ℂ} {z₁ z₂ : ℂ}, IsDiscPWCurve γ z₁ z₂ →
      curveLength cp1Atlas.{u} domainXc.{u} g (mk0.{u} ∘ γ) = discLength u γ := by
    intro γ z₁ z₂ hγ
    rcases hγ with ⟨_, hin, _, _, m, pts, hp0, hp1, hmono, hsm⟩
    let S : Set ℝ := Set.range pts
    have hS_fin : S.Finite := Set.finite_range pts
    have hS_null : MeasureTheory.volume S = 0 := hS_fin.measure_zero MeasureTheory.volume
    have hae : ∀ᵐ t ∂MeasureTheory.volume, t ∈ Set.uIoc (0 : ℝ) 1 →
        curveSpeed cp1Atlas.{u} domainXc.{u} g (mk0.{u} ∘ γ) t =
          Real.exp (u (γ t)) * ‖deriv γ t‖ := by
      have hcompl : ∀ᵐ t ∂MeasureTheory.volume, t ∉ S := by
        rw [MeasureTheory.ae_iff]; simpa using hS_fin.measure_zero MeasureTheory.volume
      filter_upwards [hcompl] with t htS htI
      rw [Set.uIoc_of_le zero_le_one] at htI
      have ht1 : t ≠ 1 := fun h => htS ⟨Fin.last m, hp1.trans h.symm⟩
      have ht_oo : t ∈ Set.Ioo (0 : ℝ) 1 := ⟨htI.1, lt_of_le_of_ne htI.2 ht1⟩
      have hdiff_t : DifferentiableAt ℝ γ t := by
        let kset : Finset (Fin (m + 1)) := Finset.univ.filter fun k => pts k ≤ t
        have hk_ne : kset.Nonempty := ⟨0, Finset.mem_filter.mpr ⟨Finset.mem_univ _, by
          rw [hp0]; exact ht_oo.1.le⟩⟩
        let kmax := kset.max' hk_ne
        have hkle : pts kmax ≤ t := (Finset.mem_filter.mp (kset.max'_mem hk_ne)).2
        have hklt : pts kmax < t := lt_of_le_of_ne hkle fun h => htS ⟨kmax, h⟩
        have hkne : kmax ≠ Fin.last m := fun h => by rw [h, hp1] at hklt; linarith [ht_oo.2]
        let s : Fin m := ⟨kmax.1, lt_of_le_of_ne (Nat.le_of_lt_succ kmax.2)
          (fun h => hkne (Fin.ext h))⟩
        have hcast : s.castSucc = kmax := Fin.ext rfl
        have hsucc_gt : t < pts s.succ := by
          by_contra hle
          have hmem : s.succ ∈ kset :=
            Finset.mem_filter.mpr ⟨Finset.mem_univ _, le_of_not_gt hle⟩
          have hle_m := Fin.le_def.mp (kset.le_max' s.succ hmem)
          exact not_lt_of_ge hle_m (Nat.lt_succ_self kmax.1)
        have hmem_oo : t ∈ Set.Ioo (pts s.castSucc) (pts s.succ) := ⟨hcast ▸ hklt, hsucc_gt⟩
        have hnh : Set.Icc (pts s.castSucc) (pts s.succ) ∈ nhds t :=
          Filter.mem_of_superset (isOpen_Ioo.mem_nhds hmem_oo) Set.Ioo_subset_Icc_self
        exact ((hsm s t (Set.Ioo_subset_Icc_self hmem_oo)).contDiffAt hnh).differentiableAt
          one_ne_zero
      have hγ_in : γ t ∈ unitDisc := hin t (Set.Ioo_subset_Icc_self ht_oo)
      have hexp_u : Real.exp (u (γ t)) = Real.sqrt (2 * a (γ t)) := by
        have hpos : 0 < 2 * a (γ t) := by linarith [(ha_entry (γ t) hγ_in).1]
        dsimp [u]
        rw [Real.sqrt_eq_rpow, Real.rpow_def_of_pos hpos]; congr 1; ring
      unfold curveSpeed
      set i := Classical.choose (cp1Atlas.{u}.covers ((mk0.{u} ∘ γ) t))
      have hi_mem : (mk0.{u} ∘ γ) t ∈ (cp1Atlas.{u}.chart i).source :=
        Classical.choose_spec (cp1Atlas.{u}.covers ((mk0.{u} ∘ γ) t))
      have hquad : ∀ (v : ℂ) (r : ℝ), 0 < r →
          Real.sqrt (2 * (v * (r : ℂ) * star v).re) = Real.sqrt (2 * r) * ‖v‖ := by
        intro v r hr
        have h1 : 2 * (v * (r : ℂ) * star v).re = (2 * r) * ‖v‖ ^ 2 := by
          rw [Complex.sq_norm, Complex.normSq_apply, Complex.star_def]
          simp [Complex.mul_re, Complex.mul_im]; ring
        rw [h1, Real.sqrt_mul (by positivity), Real.sqrt_sq (norm_nonneg v)]
      cases hci : i.down
      · have hi_eq : i = ⟨false⟩ := ULift.ext _ _ hci
        rw [hi_eq]
        have hfn : cp1Atlas.{u}.chart ⟨false⟩ ∘ mk0.{u} ∘ γ =
            fun τ : ℝ => (fun _ : Fin 1 => γ τ) := by
          ext τ k; fin_cases k; change coord0 (mk0.{u} (γ τ)) = γ τ; simp [mk0, coord0_mk]
        have hch : cp1Atlas.{u}.chart ⟨false⟩ ((mk0.{u} ∘ γ) t) = fun _ => γ t :=
          congr_fun hfn t
        have hdv : deriv (fun τ : ℝ => (fun _ : Fin 1 => γ τ)) t 0 = deriv γ t :=
          (by have h := ((hasFDerivAt_pi.2 fun _ : Fin 1 => hdiff_t.hasDerivAt.hasFDerivAt).comp_hasDerivAt t (hasDerivAt_id t)).deriv; simpa using congr_fun h 0)
        simp only [Fin.sum_univ_one, hfn, hdv, hch, (ha_entry (γ t) hγ_in).2]
        rw [hquad (deriv γ t) (a (γ t)) (ha_entry (γ t) hγ_in).1, hexp_u]
      · have hi_eq : i = ⟨true⟩ := ULift.ext _ _ hci
        rw [hi_eq] at hi_mem ⊢
        have hne : γ t ≠ 0 := by change mk0.{u} (γ t) ∈ cp1U1.{u} at hi_mem; simpa [mk0, mk_mem_cp1U1_iff.{u}] using hi_mem
        have hfn : cp1Atlas.{u}.chart ⟨true⟩ ∘ mk0.{u} ∘ γ =
            fun τ : ℝ => (fun _ : Fin 1 => (γ τ)⁻¹) := by
          ext τ k; fin_cases k; change coord1 (mk0.{u} (γ τ)) = (γ τ)⁻¹; simp [mk0, coord1_mk]
        have hch : cp1Atlas.{u}.chart ⟨true⟩ ((mk0.{u} ∘ γ) t) = fun _ => (γ t)⁻¹ :=
          congr_fun hfn t
        have hdinv : HasDerivAt (fun τ : ℝ => (γ τ)⁻¹) (-(γ t ^ 2)⁻¹ * deriv γ t) t := by
          have h0 : HasFDerivAt (fun q : ℂ => q⁻¹)
              ((-(γ t ^ 2)⁻¹) • ContinuousLinearMap.id ℂ ℂ) (γ t) :=
            (hasDerivAt_inv hne).hasFDerivAt.congr_fderiv (by ext; simp)
          exact ((h0.restrictScalars ℝ).comp_hasDerivAt t hdiff_t.hasDerivAt).congr_deriv (by simp)
        have hdv : deriv (fun τ : ℝ => (fun _ : Fin 1 => (γ τ)⁻¹)) t 0 =
            -(γ t ^ 2)⁻¹ * deriv γ t :=
          (by have h := ((hasFDerivAt_pi.2 fun _ : Fin 1 => hdinv.hasFDerivAt).comp_hasDerivAt t (hasDerivAt_id t)).deriv; simpa using congr_fun h 0)
        have hwi : (γ t)⁻¹⁻¹ ∈ unitDisc := by simpa [inv_inv] using hγ_in
        have hne_i : (γ t)⁻¹ ≠ 0 := inv_ne_zero hne
        simp only [Fin.sum_univ_one, hfn, hdv, hch, (hb_entry (γ t)⁻¹ hne_i hwi).2]
        rw [hquad _ (b (γ t)⁻¹) (hb_entry (γ t)⁻¹ hne_i hwi).1,
            hba (γ t)⁻¹ hne_i hwi, inv_inv, norm_mul, norm_neg, norm_inv (γ t),
            norm_inv (γ t ^ 2), norm_pow, inv_pow, hexp_u]
        have hn2 : 0 < ‖γ t‖ ^ 2 := by positivity
        have hsq : 2 * (a (γ t) / ((‖γ t‖ ^ 2)⁻¹) ^ 2) = (2 * a (γ t)) * (‖γ t‖ ^ 2) ^ 2 := by
          field_simp
        rw [hsq, Real.sqrt_mul (by linarith [(ha_entry (γ t) hγ_in).1]),
            Real.sqrt_sq hn2.le]
        field_simp
    exact intervalIntegral.integral_congr_ae hae
  have hdist_eq : ∀ z₁ ∈ unitDisc, ∀ z₂ ∈ unitDisc,
      discDist u z₁ z₂ = riemannDist cp1Atlas.{u} domainXc.{u} g (mk0.{u} z₁) (mk0.{u} z₂) := by
    intro z₁ _ z₂ _
    unfold discDist riemannDist
    congr 1; ext d
    constructor
    · rintro ⟨γ, hγ, rfl⟩
      exact ⟨mk0.{u} ∘ γ, isPiecewiseC1Curve_of_disc hγ, (hlen_eq hγ).symm⟩
    · rintro ⟨Γ, hΓ, rfl⟩
      have hγ : IsDiscPWCurve (coord0.{u} ∘ Γ) z₁ z₂ := isDiscPWCurve_of_piecewiseC1 hΓ
      refine ⟨coord0.{u} ∘ Γ, hγ, ?_⟩
      rw [← hlen_eq hγ]
      have heq_on : ∀ t ∈ Set.Icc (0 : ℝ) 1, Γ t = (mk0.{u} ∘ coord0.{u} ∘ Γ) t := fun t ht =>
        (mk0_coord0 ((mem_domainXc_iff (Γ t)).mp (hΓ.2.1 t ht)).1).symm
      have hae : ∀ᵐ t ∂MeasureTheory.volume, t ∈ Set.uIoc (0 : ℝ) 1 →
          curveSpeed cp1Atlas.{u} domainXc.{u} g Γ t =
            curveSpeed cp1Atlas.{u} domainXc.{u} g (mk0.{u} ∘ coord0.{u} ∘ Γ) t := by
        have h1 : ∀ᵐ t ∂MeasureTheory.volume, t ≠ (1 : ℝ) := by
          rw [MeasureTheory.ae_iff]; simp
        filter_upwards [h1] with t ht1 htI
        rw [Set.uIoc_of_le zero_le_one] at htI
        have htoo : t ∈ Set.Ioo (0 : ℝ) 1 := ⟨htI.1, lt_of_le_of_ne htI.2 ht1⟩
        have hpt : Γ t = (mk0.{u} ∘ coord0.{u} ∘ Γ) t := heq_on t (Set.Ioo_subset_Icc_self htoo)
        have hev : Γ =ᶠ[nhds t] (mk0.{u} ∘ coord0.{u} ∘ Γ) := by
          filter_upwards [isOpen_Ioo.mem_nhds htoo] with τ hτ
          exact heq_on τ (Set.Ioo_subset_Icc_self hτ)
        have hsp : ∀ (p : CP1.{u}) (c₁ c₂ : ℝ → CP1.{u}), c₁ t = p → c₂ t = p →
            (∀ j : cp1Atlas.{u}.ι, deriv (cp1Atlas.{u}.chart j ∘ c₁) t =
              deriv (cp1Atlas.{u}.chart j ∘ c₂) t) →
            curveSpeed cp1Atlas.{u} domainXc.{u} g c₁ t =
              curveSpeed cp1Atlas.{u} domainXc.{u} g c₂ t := by
          intro p c₁ c₂ h1 h2 hd
          have haux : ∀ (c : ℝ → CP1.{u}), c t = p →
              curveSpeed cp1Atlas.{u} domainXc.{u} g c t =
                let j := Classical.choose (cp1Atlas.{u}.covers p)
                let v := deriv (cp1Atlas.{u}.chart j ∘ c) t
                Real.sqrt (2 * (∑ a : Fin 1, ∑ b : Fin 1,
                  v a * g.mat j (cp1Atlas.{u}.chart j p) a b * star (v b)).re) := by
            intro c hc; unfold curveSpeed; dsimp only
            exact @Eq.rec CP1.{u} (c t)
              (fun q _ =>
                Real.sqrt (2 * (∑ a : Fin 1, ∑ b : Fin 1,
                  deriv (cp1Atlas.{u}.chart (Classical.choose (cp1Atlas.{u}.covers (c t))) ∘ c) t a *
                  g.mat (Classical.choose (cp1Atlas.{u}.covers (c t)))
                    (cp1Atlas.{u}.chart (Classical.choose (cp1Atlas.{u}.covers (c t))) (c t)) a b *
                  star (deriv (cp1Atlas.{u}.chart (Classical.choose (cp1Atlas.{u}.covers (c t))) ∘ c) t b)).re) =
                Real.sqrt (2 * (∑ a : Fin 1, ∑ b : Fin 1,
                  deriv (cp1Atlas.{u}.chart (Classical.choose (cp1Atlas.{u}.covers q)) ∘ c) t a *
                  g.mat (Classical.choose (cp1Atlas.{u}.covers q))
                    (cp1Atlas.{u}.chart (Classical.choose (cp1Atlas.{u}.covers q)) q) a b *
                  star (deriv (cp1Atlas.{u}.chart (Classical.choose (cp1Atlas.{u}.covers q)) ∘ c) t b)).re))
              rfl p hc
          rw [haux c₁ h1, haux c₂ h2]; dsimp only; rw [hd]
        exact hsp (Γ t) Γ (mk0.{u} ∘ coord0.{u} ∘ Γ) rfl hpt.symm
          fun j => Filter.EventuallyEq.deriv_eq (hev.fun_comp (cp1Atlas.{u}.chart j))
      exact intervalIntegral.integral_congr_ae hae
  refine ⟨u, hu_smooth, hlap, fun seq hseq hcauchy => ?_⟩
  have hX_in : ∀ m : ℕ, mk0.{u} (seq m) ∈ domainXc.{u} :=
    fun m => (mk0_mem_domainXc_iff (seq m)).mpr (hseq m)
  have hX_sc : ∀ m k : ℕ, SameComponent cp1Atlas.{u} domainXc.{u}
      (mk0.{u} (seq m)) (mk0.{u} (seq k)) :=
    fun m k => sameComponent_domainXc (hX_in m) (hX_in k)
  have hX_cauchy : ∀ ε : ℝ, 0 < ε → ∃ N : ℕ, ∀ m ≥ N, ∀ k ≥ N,
      riemannDist cp1Atlas.{u} domainXc.{u} g (mk0.{u} (seq m)) (mk0.{u} (seq k)) < ε := by
    intro ε hε
    rcases hcauchy ε hε with ⟨N, hN⟩
    exact ⟨N, fun m hm k hk => by rw [← hdist_eq _ (hseq m) _ (hseq k)]; exact hN m hm k hk⟩
  rcases hcomp (fun m => mk0.{u} (seq m)) hX_in hX_sc hX_cauchy with ⟨y, hy_in, _, htend⟩
  rcases (mem_domainXc_iff y).mp hy_in with ⟨hy0, hyn⟩
  refine ⟨coord0 y, hyn, ?_⟩
  have heq : (fun m => discDist u (seq m) (coord0 y)) =
      fun m => riemannDist cp1Atlas.{u} domainXc.{u} g (mk0.{u} (seq m)) y := by
    ext m; rw [hdist_eq _ (hseq m) _ hyn, mk0_coord0 hy0]
  rw [heq]; exact htend

/-! ### Section 4: Distance properties & Cohn-Vossen compactness of closed metric balls -/

lemma discPWCurve_piece_deriv {γ : ℝ → ℂ} {z₁ z₂ : ℂ} (hγ : IsDiscPWCurve γ z₁ z₂) :
    ∃ (S : Set ℝ) (M : ℝ), S.Finite ∧ 0 ≤ M ∧ (0 : ℝ) ∈ S ∧ (1 : ℝ) ∈ S ∧
      (∀ t ∈ Set.Icc (0 : ℝ) 1, ‖deriv γ t‖ ≤ M) ∧
      (∀ t ∈ Set.Icc (0 : ℝ) 1, t ∉ S →
        HasDerivAt γ (deriv γ t) t ∧ ContinuousAt (deriv γ) t) := by
  rcases hγ with ⟨_, _, _, _, m, pts, hp0, hp1, hmono, hsm⟩
  let S : Set ℝ := Set.range pts
  have hS_fin : S.Finite := Set.finite_range pts
  have h0S : (0 : ℝ) ∈ S := ⟨0, hp0⟩
  have h1S : (1 : ℝ) ∈ S := ⟨Fin.last m, hp1⟩
  have hpiece : ∀ s : Fin m, ∃ Ms : ℝ, 0 ≤ Ms ∧
      ∀ t ∈ Set.Ioo (pts s.castSucc) (pts s.succ),
        ‖deriv γ t‖ ≤ Ms ∧ HasDerivAt γ (deriv γ t) t ∧ ContinuousAt (deriv γ) t := by
    intro s
    let I := Set.Icc (pts s.castSucc) (pts s.succ)
    have hlt : pts s.castSucc < pts s.succ := hmono Fin.castSucc_lt_succ
    have hcd : ContDiffOn ℝ 1 γ I := fun t ht => hsm s t ht
    have huniq : UniqueDiffOn ℝ I := uniqueDiffOn_Icc hlt
    have hcont_dw : ContinuousOn (fun t => ‖derivWithin γ I t‖) I :=
      (hcd.continuousOn_derivWithin huniq le_rfl).norm
    rcases isCompact_Icc.exists_bound_of_continuousOn hcont_dw with ⟨Ms, hMs⟩
    refine ⟨max Ms 0, le_max_right _ _, fun t ht => ?_⟩
    have hnh : I ∈ nhds t := Filter.mem_of_superset (isOpen_Ioo.mem_nhds ht) Set.Ioo_subset_Icc_self
    have heq_dw : derivWithin γ I =ᶠ[nhds t] deriv γ := by
      filter_upwards [isOpen_Ioo.mem_nhds ht] with τ hτ
      exact derivWithin_of_mem_nhds
        (Filter.mem_of_superset (isOpen_Ioo.mem_nhds hτ) Set.Ioo_subset_Icc_self)
    have hd : DifferentiableAt ℝ γ t :=
      ((hsm s t (Set.Ioo_subset_Icc_self ht)).contDiffAt hnh).differentiableAt one_ne_zero
    have hca : ContinuousAt (deriv γ) t :=
      (((hcd.continuousOn_derivWithin huniq le_rfl).continuousAt hnh).congr heq_dw)
    have hbd : ‖deriv γ t‖ ≤ max Ms 0 := by
      have h1 := hMs t (Set.Ioo_subset_Icc_self ht)
      rw [Real.norm_of_nonneg (norm_nonneg _), heq_dw.self_of_nhds] at h1
      exact h1.trans (le_max_left _ _)
    exact ⟨hbd, hd.hasDerivAt, hca⟩
  choose Ms hMs0 hMs using hpiece
  let M1 : ℝ := ∑ s : Fin m, Ms s
  let M2 : ℝ := ∑ k : Fin (m + 1), ‖deriv γ (pts k)‖
  have hfind : ∀ t ∈ Set.Icc (0 : ℝ) 1, t ∉ S →
      ∃ s : Fin m, t ∈ Set.Ioo (pts s.castSucc) (pts s.succ) := by
    intro t ht htS
    have ht0 : 0 < t := lt_of_le_of_ne ht.1 fun h => htS (h ▸ h0S)
    have ht1 : t < 1 := lt_of_le_of_ne ht.2 fun h => htS (h.symm ▸ h1S)
    let kset : Finset (Fin (m + 1)) := Finset.univ.filter fun k => pts k ≤ t
    have hne : kset.Nonempty := ⟨0, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hp0.symm ▸ ht0.le⟩⟩
    let kmax := kset.max' hne
    have hkle : pts kmax ≤ t := (Finset.mem_filter.mp (kset.max'_mem hne)).2
    have hklt : pts kmax < t := lt_of_le_of_ne hkle fun h => htS ⟨kmax, h⟩
    have hklast : kmax ≠ Fin.last m := fun h => by rw [h, hp1] at hklt; linarith
    let s : Fin m := ⟨kmax.1, lt_of_le_of_ne (Nat.le_of_lt_succ kmax.2)
      fun h => hklast (Fin.ext h)⟩
    have hcast : s.castSucc = kmax := Fin.ext rfl
    have hsucc : t < pts s.succ := by
      by_contra hle
      have hle_m := Fin.le_def.mp
        (kset.le_max' s.succ (Finset.mem_filter.mpr ⟨Finset.mem_univ _, le_of_not_gt hle⟩))
      exact not_lt_of_ge hle_m (Nat.lt_succ_self kmax.1)
    exact ⟨s, by rw [hcast]; exact hklt, hsucc⟩
  refine ⟨S, M1 + M2, hS_fin, add_nonneg (Finset.sum_nonneg fun s _ => hMs0 s)
    (Finset.sum_nonneg fun _ _ => norm_nonneg _), h0S, h1S, ?_, ?_⟩
  · intro t ht
    by_cases htS : t ∈ S
    · rcases htS with ⟨k, rfl⟩
      have hle : ‖deriv γ (pts k)‖ ≤ M2 :=
        Finset.single_le_sum (fun j _ => norm_nonneg (deriv γ (pts j))) (Finset.mem_univ k)
      linarith [Finset.sum_nonneg fun s (_ : s ∈ Finset.univ) => hMs0 s]
    · rcases hfind t ht htS with ⟨s, hs⟩
      have hle : Ms s ≤ M1 :=
        Finset.single_le_sum (fun j _ => hMs0 j) (Finset.mem_univ s)
      linarith [(hMs s t hs).1,
        Finset.sum_nonneg fun j (_ : j ∈ Finset.univ) => norm_nonneg (deriv γ (pts j))]
  · intro t ht htS
    rcases hfind t ht htS with ⟨s, hs⟩
    exact ⟨(hMs s t hs).2.1, (hMs s t hs).2.2⟩

lemma aestronglyMeasurable_of_finite_bad {E : Type*} [NormedAddCommGroup E]
    [MeasurableSpace E] [BorelSpace E] [SecondCountableTopology E]
    {f : ℝ → E} {S u : Set ℝ} (hS : S.Finite) (hu : MeasurableSet u)
    (hcont : ∀ t ∈ u, t ∉ S → ContinuousAt f t) :
    MeasureTheory.AEStronglyMeasurable f (MeasureTheory.volume.restrict u) := by
  let g : ℝ → E := Set.indicator (u \ S) f
  have hmeas_g : Measurable g := by
    refine measurable_of_isOpen fun V hV => ?_
    have hsplit : g ⁻¹' V = (g ⁻¹' V ∩ (u \ S)) ∪ (g ⁻¹' V \ (u \ S)) := by
      ext t; by_cases h : t ∈ u \ S
      · exact ⟨fun hv => Or.inl ⟨hv, h⟩, fun h1 => h1.elim (fun x => x.1) (fun x => x.1)⟩
      · exact ⟨fun hv => Or.inr ⟨hv, h⟩, fun h1 => h1.elim (fun x => x.1) (fun x => x.1)⟩
    rw [hsplit]
    have hdiff_m : MeasurableSet (u \ S) := hu.diff hS.measurableSet
    have h1 : MeasurableSet (g ⁻¹' V ∩ (u \ S)) := by
      let W : Set ℝ := interior (f ⁻¹' V)
      have heq : g ⁻¹' V ∩ (u \ S) = W ∩ (u \ S) := by
        ext t; constructor
        · rintro ⟨htV, htu, htS⟩
          have hmem : t ∈ u \ S := ⟨htu, htS⟩
          have hft : f t ∈ V := by have hg : g t = f t := Set.indicator_of_mem hmem f; exact hg ▸ htV
          exact ⟨mem_interior_iff_mem_nhds.mpr ((hcont t htu htS).preimage_mem_nhds
            (hV.mem_nhds hft)), htu, htS⟩
        · rintro ⟨htW, htu, htS⟩
          have hmem : t ∈ u \ S := ⟨htu, htS⟩
          have hft : f t ∈ V := @interior_subset ℝ _ (f ⁻¹' V) t htW
          refine ⟨?_, htu, htS⟩
          change g t ∈ V; have hg : g t = f t := Set.indicator_of_mem hmem f; rwa [hg]
      rw [heq]; exact isOpen_interior.measurableSet.inter hdiff_m
    have h2 : MeasurableSet (g ⁻¹' V \ (u \ S)) := by
      by_cases h0 : (0 : E) ∈ V
      · have : g ⁻¹' V \ (u \ S) = (u \ S)ᶜ := by
          ext t; refine ⟨fun h => h.2, fun h => ⟨?_, h⟩⟩
          change g t ∈ V; have hg : g t = 0 := Set.indicator_of_notMem h f; rwa [hg]
        rw [this]; exact hdiff_m.compl
      · have : g ⁻¹' V \ (u \ S) = ∅ := by
          ext t; refine ⟨fun ⟨htV, hnot⟩ => h0 ?_, False.elim⟩
          have hg : g t = 0 := Set.indicator_of_notMem hnot f; exact hg ▸ htV
        rw [this]; exact MeasurableSet.empty
    exact h1.union h2
  refine hmeas_g.aestronglyMeasurable.congr ?_
  rw [Filter.EventuallyEq, MeasureTheory.ae_restrict_iff' hu]
  have hc : ∀ᵐ t ∂MeasureTheory.volume, t ∉ S := by
    rw [MeasureTheory.ae_iff]; simpa using hS.measure_zero MeasureTheory.volume
  filter_upwards [hc] with t htS htu
  have hmem : t ∈ u \ S := ⟨htu, htS⟩; exact Set.indicator_of_mem hmem f

lemma intervalIntegrable_of_bdd_ae_cont {E : Type*} [NormedAddCommGroup E]
    [MeasurableSpace E] [BorelSpace E] [SecondCountableTopology E]
    {f : ℝ → E} {S : Set ℝ} {a b B : ℝ} (hS : S.Finite)
    (hbdd : ∀ t ∈ Set.uIcc a b, ‖f t‖ ≤ B)
    (hcont : ∀ t ∈ Set.uIcc a b, t ∉ S → ContinuousAt f t) :
    IntervalIntegrable f MeasureTheory.volume a b := by
  have hint : ∀ p q : ℝ, Set.Ioc p q ⊆ Set.uIcc a b →
      MeasureTheory.IntegrableOn f (Set.Ioc p q) MeasureTheory.volume := by
    intro p q hpq
    have haesm := aestronglyMeasurable_of_finite_bad hS measurableSet_Ioc
      fun t ht htS => hcont t (hpq ht) htS
    refine MeasureTheory.Integrable.mono'
      (MeasureTheory.integrableOn_const (C := B) (hs := Real.volume_Ioc ▸ ENNReal.ofReal_ne_top))
      haesm ?_
    rw [MeasureTheory.ae_restrict_iff' measurableSet_Ioc]
    exact Filter.Eventually.of_forall fun t ht => hbdd t (hpq ht)
  exact ⟨hint a b (Set.Ioc_subset_Icc_self.trans (Set.Icc_subset_uIcc)),
    hint b a (Set.Ioc_subset_Icc_self.trans (Set.Icc_subset_uIcc'))⟩

lemma ftc_of_finite_bad {γ : ℝ → ℂ} {S : Set ℝ} {a b M : ℝ} (hab : a ≤ b)
    (hS : S.Finite) (_ : 0 ≤ M) (hcont : ContinuousOn γ (Set.Icc a b))
    (hbdd : ∀ t ∈ Set.Icc a b, ‖deriv γ t‖ ≤ M)
    (hdiff : ∀ t ∈ Set.Ioo a b, t ∉ S →
      HasDerivAt γ (deriv γ t) t ∧ ContinuousAt (deriv γ) t) :
    ∫ t in a..b, deriv γ t = γ b - γ a := by
  have hint_sub : ∀ p q : ℝ, a ≤ p → p ≤ q → q ≤ b →
      IntervalIntegrable (deriv γ) MeasureTheory.volume p q := by
    intro p q hap hpq hqb
    refine intervalIntegrable_of_bdd_ae_cont (S := S ∪ {a, b})
      (hS.union (by simp)) (B := M) ?_ ?_
    · intro t ht; rw [Set.uIcc_of_le hpq] at ht
      exact hbdd t ⟨hap.trans ht.1, ht.2.trans hqb⟩
    · intro t ht htS; rw [Set.uIcc_of_le hpq] at ht
      have hta : a < t := lt_of_le_of_ne (hap.trans ht.1) fun h => htS (Or.inr (by simp [h]))
      have htb : t < b := lt_of_le_of_ne (ht.2.trans hqb) fun h => htS (Or.inr (by simp [h]))
      exact (hdiff t ⟨hta, htb⟩ fun h => htS (Or.inl h)).2
  have hmain : ∀ n : ℕ, ∀ (p q : ℝ) (T : Set ℝ), T.Finite → T.ncard = n →
      a ≤ p → p ≤ q → q ≤ b → (∀ t ∈ Set.Ioo p q, t ∉ S → t ∈ T ∨ False) ∨ True →
      (Set.Ioo p q ∩ S ⊆ T) → ∫ t in p..q, deriv γ t = γ q - γ p := by
    intro n
    induction n with
    | zero =>
      intro p q T hT hcard hap hpq hqb _ hsub
      have hTe : T = ∅ := (Set.ncard_eq_zero hT).mp hcard
      rw [hTe, Set.subset_empty_iff] at hsub
      rcases eq_or_lt_of_le hpq with rfl | hlt
      · simp
      · have hcpq : ContinuousOn γ (Set.Icc p q) :=
          hcont.mono fun t ht => ⟨hap.trans ht.1, ht.2.trans hqb⟩
        have hdpq : ∀ t ∈ Set.Ioo p q, HasDerivAt γ (deriv γ t) t := fun t ht =>
          (hdiff t ⟨lt_of_le_of_lt hap ht.1, lt_of_lt_of_le ht.2 hqb⟩
            fun htS => Set.eq_empty_iff_forall_notMem.mp hsub t ⟨ht, htS⟩).1
        exact intervalIntegral.integral_eq_sub_of_hasDerivAt_of_le hpq hcpq hdpq
          (hint_sub p q hap hpq hqb)
    | succ n ih =>
      intro p q T hT hcard hap hpq hqb _ hsub
      by_cases hne : (Set.Ioo p q ∩ T).Nonempty
      · rcases hne with ⟨c, hcI, hcT⟩
        have hcard' : (T \ {c}).ncard = n := by
          have : insert c (T \ {c}) = T := Set.insert_sdiff_singleton.trans (Set.insert_eq_of_mem hcT)
          have hni : c ∉ T \ {c} := fun h => h.2 rfl
          have hins := Set.ncard_insert_of_notMem hni (hT.subset Set.sdiff_subset)
          rw [this] at hins; omega
        have hT' : (T \ {c}).Finite := hT.subset Set.sdiff_subset
        have h1 := ih p c (T \ {c}) hT' hcard' hap hcI.1.le (hcI.2.le.trans hqb) (Or.inr trivial)
          fun t ⟨ht, htS⟩ => ⟨hsub ⟨⟨ht.1, ht.2.trans hcI.2⟩, htS⟩, ne_of_lt ht.2⟩
        have h2 := ih c q (T \ {c}) hT' hcard' (hap.trans hcI.1.le) hcI.2.le hqb (Or.inr trivial)
          fun t ⟨ht, htS⟩ => ⟨hsub ⟨⟨hcI.1.trans ht.1, ht.2⟩, htS⟩, ne_of_gt ht.1⟩
        rw [← intervalIntegral.integral_add_adjacent_intervals
          (hint_sub p c hap hcI.1.le (hcI.2.le.trans hqb))
          (hint_sub c q (hap.trans hcI.1.le) hcI.2.le hqb), h1, h2]
        abel
      · have hdisj : Set.Ioo p q ∩ S = ∅ := by
          ext t; simp only [Set.mem_inter_iff, Set.mem_empty_iff_false, iff_false]
          rintro ⟨ht, htS⟩; exact hne ⟨t, ht, hsub ⟨ht, htS⟩⟩
        rcases eq_or_lt_of_le hpq with rfl | hlt
        · simp
        · exact intervalIntegral.integral_eq_sub_of_hasDerivAt_of_le hpq
            (hcont.mono fun t ht => ⟨hap.trans ht.1, ht.2.trans hqb⟩)
            (fun t ht => (hdiff t ⟨lt_of_le_of_lt hap ht.1, lt_of_lt_of_le ht.2 hqb⟩
              fun htS => Set.eq_empty_iff_forall_notMem.mp hdisj t ⟨ht, htS⟩).1)
            (hint_sub p q hap hpq hqb)
  exact hmain S.ncard a b S hS rfl le_rfl hab le_rfl (Or.inr trivial) fun _ h => h.2

lemma discPWCurve_speed_integrable {u : ℂ → ℝ} (hu : ContinuousOn u unitDisc)
    {γ : ℝ → ℂ} {z₁ z₂ : ℂ} (hγ : IsDiscPWCurve γ z₁ z₂) {a b : ℝ}
    (ha : a ∈ Set.Icc (0 : ℝ) 1) (hb : b ∈ Set.Icc (0 : ℝ) 1) :
    IntervalIntegrable (fun t => Real.exp (u (γ t)) * ‖deriv γ t‖) MeasureTheory.volume a b := by
  rcases discPWCurve_piece_deriv hγ with ⟨S, M, hS, _, h0S, h1S, hbdd, hdiff⟩
  have hcu : ContinuousOn (fun t => Real.exp (u (γ t))) (Set.Icc 0 1) :=
    Real.continuous_exp.comp_continuousOn (hu.comp hγ.1 hγ.2.1)
  rcases isCompact_Icc.exists_bound_of_continuousOn hcu with ⟨C, hC⟩
  have hC0 : 0 ≤ max C 0 := le_max_right _ _
  have hsub : Set.uIcc a b ⊆ Set.Icc 0 1 := Set.uIcc_subset_Icc ha hb
  refine intervalIntegrable_of_bdd_ae_cont (S := S) hS (B := max C 0 * M) ?_ ?_
  · intro t ht
    have ht1 := hsub ht
    rw [Real.norm_of_nonneg (mul_nonneg (Real.exp_nonneg _) (norm_nonneg _))]
    have h1 := hC t ht1
    rw [Real.norm_of_nonneg (Real.exp_nonneg _)] at h1
    exact mul_le_mul (h1.trans (le_max_left _ _)) (hbdd t ht1) (norm_nonneg _) hC0
  · intro t ht htS
    have ht1 := hsub ht
    have ht_oo : t ∈ Set.Ioo (0 : ℝ) 1 :=
      ⟨lt_of_le_of_ne ht1.1 fun h => htS (h ▸ h0S),
       lt_of_le_of_ne ht1.2 fun h => htS (h.symm ▸ h1S)⟩
    exact (hcu.continuousAt (Icc_mem_nhds ht_oo.1 ht_oo.2)).mul (hdiff t ht1 htS).2.norm

lemma discLength_nonneg {u : ℂ → ℝ} {γ : ℝ → ℂ} : 0 ≤ discLength u γ :=
  intervalIntegral.integral_nonneg zero_le_one fun _ _ =>
    mul_nonneg (Real.exp_nonneg _) (norm_nonneg _)

lemma discDist_le_discLength {u : ℂ → ℝ} {γ : ℝ → ℂ} {z₁ z₂ : ℂ} (hγ : IsDiscPWCurve γ z₁ z₂) :
    discDist u z₁ z₂ ≤ discLength u γ :=
  csInf_le ⟨0, fun _ ⟨_, _, hd⟩ => hd ▸ discLength_nonneg⟩ ⟨γ, hγ, rfl⟩

lemma exists_discPWCurve_lt {u : ℂ → ℝ} {z₁ z₂ : ℂ} (h1 : z₁ ∈ unitDisc) (h2 : z₂ ∈ unitDisc)
    {ε : ℝ} (hε : 0 < ε) :
    ∃ γ : ℝ → ℂ, IsDiscPWCurve γ z₁ z₂ ∧ discLength u γ < discDist u z₁ z₂ + ε := by
  have hne : {d : ℝ | ∃ γ : ℝ → ℂ, IsDiscPWCurve γ z₁ z₂ ∧ d = discLength u γ}.Nonempty :=
    ⟨discLength u (fun t => (1 - t) • z₁ + t • z₂), _, isDiscPWCurve_segment h1 h2, rfl⟩
  have hbdd : BddBelow {d : ℝ | ∃ γ : ℝ → ℂ, IsDiscPWCurve γ z₁ z₂ ∧ d = discLength u γ} :=
    ⟨0, fun _ ⟨_, _, hd⟩ => hd ▸ discLength_nonneg⟩
  rcases (csInf_lt_iff hbdd hne).mp
    (lt_add_of_pos_right (discDist u z₁ z₂) hε) with ⟨d, ⟨γ, hγ, rfl⟩, hlt⟩
  exact ⟨γ, hγ, hlt⟩

lemma discDist_nonneg {u : ℂ → ℝ} {z₁ z₂ : ℂ} (h1 : z₁ ∈ unitDisc) (h2 : z₂ ∈ unitDisc) :
    0 ≤ discDist u z₁ z₂ :=
  le_csInf ⟨discLength u (fun t => (1 - t) • z₁ + t • z₂), _, isDiscPWCurve_segment h1 h2, rfl⟩ fun _ ⟨_, _, hd⟩ => hd ▸ discLength_nonneg

lemma discDist_self {u : ℂ → ℝ} {z : ℂ} (hz : z ∈ unitDisc) : discDist u z z = 0 := by
  refine le_antisymm ?_ (discDist_nonneg hz hz)
  have hγ : IsDiscPWCurve (fun _ : ℝ => z) z z :=
    isDiscPWCurve_of_contDiffOn contDiff_const.contDiffOn (fun _ _ => hz) rfl rfl
  refine (discDist_le_discLength hγ).trans ?_
  simp [discLength]

lemma isDiscPWCurve_subsegment {γ : ℝ → ℂ} {z₁ z₂ : ℂ} (hγ : IsDiscPWCurve γ z₁ z₂)
    {a : ℝ} (ha : a ∈ Set.Icc (0 : ℝ) 1) :
    IsDiscPWCurve (fun t => γ (a * t)) z₁ (γ a) := by
  have hmul_in : ∀ t ∈ Set.Icc (0 : ℝ) 1, a * t ∈ Set.Icc (0 : ℝ) 1 := fun t ht =>
    ⟨mul_nonneg ha.1 ht.1, (mul_le_of_le_one_right ha.1 ht.2).trans ha.2⟩
  rcases eq_or_lt_of_le ha.1 with rfl | ha0
  · refine isDiscPWCurve_of_contDiffOn ?_ (fun _ _ => by simpa [hγ.2.2.1] using hγ.2.1 0 (by simp))
      (by simp [hγ.2.2.1]) (by simp)
    simpa using (contDiff_const (c := γ 0)).contDiffOn
  · rcases hγ with ⟨hcont, hin, h0, _, m, pts, hp0, hp1, hmono, hsm⟩
    have hlin : ContDiff ℝ 1 (fun t : ℝ => a * t) := contDiff_const.mul contDiff_id
    let kset : Finset (Fin (m + 1)) := Finset.univ.filter fun k => pts k < a
    have hne : kset.Nonempty := ⟨0, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hp0.symm ▸ ha0⟩⟩
    let kmax := kset.max' hne
    have hklt : pts kmax < a := (Finset.mem_filter.mp (kset.max'_mem hne)).2
    have hklast : kmax ≠ Fin.last m := fun h => by rw [h, hp1] at hklt; linarith [ha.2]
    let r : ℕ := kmax.1
    have hrm : r < m := lt_of_le_of_ne (Nat.le_of_lt_succ kmax.2) fun h => hklast (Fin.ext h)
    have hnext : a ≤ pts ⟨r + 1, Nat.succ_lt_succ hrm⟩ := by
      by_contra hgt
      have := kset.le_max' ⟨r + 1, Nat.succ_lt_succ hrm⟩
        (Finset.mem_filter.mpr ⟨Finset.mem_univ _, lt_of_not_ge hgt⟩)
      exact not_lt_of_ge (Fin.le_def.mp this) (Nat.lt_succ_self r)
    let q : Fin (r + 1 + 1) → ℝ := fun j =>
      if hj : j.1 ≤ r then pts ⟨j.1, by omega⟩ / a else 1
    have hq_lt : ∀ j : Fin (r + 1 + 1), j.1 ≤ r → q j < 1 := by
      intro j hj
      simp only [q, hj, ↓reduceDIte]
      rw [div_lt_one ha0]
      exact (hmono.monotone (show (⟨j.1, by omega⟩ : Fin (m + 1)) ≤ kmax from hj)).trans_lt hklt
    refine ⟨hcont.comp hlin.continuous.continuousOn hmul_in,
      fun t ht => hin _ (hmul_in t ht), by simp [h0], by simp,
      r + 1, q, by simp [q, hp0], by simp [q, Fin.last], ?_, ?_⟩
    · intro i j hij
      by_cases hj : j.1 ≤ r
      · have hi : i.1 ≤ r := le_trans (le_of_lt (Fin.lt_def.mp hij)) hj
        simp only [q, hi, hj, ↓reduceDIte]
        exact div_lt_div_of_pos_right (hmono (show (⟨i.1, by omega⟩ : Fin (m + 1)) < ⟨j.1, by omega⟩
          from hij)) ha0
      · have hi : i.1 ≤ r := by have := Fin.lt_def.mp hij; have := j.2; omega
        have hjl : ¬ j.1 ≤ r := hj
        calc q i < 1 := hq_lt i hi
          _ = q j := by simp [q, hjl]
    · intro s t ht
      let sm : Fin m := ⟨s.1, lt_of_lt_of_le s.2 (Nat.succ_le_of_lt hrm)⟩
      have hmaps : Set.MapsTo (fun τ : ℝ => a * τ) (Set.Icc (q s.castSucc) (q s.succ))
          (Set.Icc (pts sm.castSucc) (pts sm.succ)) := by
        intro τ hτ
        have hs1 : s.1 ≤ r := Nat.le_of_lt_succ s.2
        have hql : a * q s.castSucc = pts sm.castSucc := by
          change a * (if h : s.1 ≤ r then pts ⟨s.1, _⟩ / a else 1) = _
          simp only [hs1, ↓reduceDIte, mul_div_cancel₀ _ ha0.ne']; rfl
        have hqr : a * q s.succ ≤ pts sm.succ := by
          by_cases hs2 : s.1 + 1 ≤ r
          · change a * (if h : s.1 + 1 ≤ r then pts ⟨s.1 + 1, _⟩ / a else 1) ≤ _
            simp only [hs2, ↓reduceDIte, mul_div_cancel₀ _ ha0.ne']; exact le_rfl
          · have hsr : s.1 = r := by omega
            change a * (if h : s.1 + 1 ≤ r then pts ⟨s.1 + 1, _⟩ / a else 1) ≤ _
            simp only [hs2, ↓reduceDIte, mul_one]
            convert hnext using 2; exact Fin.ext (by simp [sm, hsr])
        exact ⟨hql ▸ mul_le_mul_of_nonneg_left hτ.1 ha0.le,
          (mul_le_mul_of_nonneg_left hτ.2 ha0.le).trans hqr⟩
      exact (hsm sm (a * t) (hmaps ht)).comp t hlin.contDiffAt.contDiffWithinAt hmaps

lemma discLength_subsegment {u : ℂ → ℝ} {γ : ℝ → ℂ} {z₁ z₂ : ℂ} (hγ : IsDiscPWCurve γ z₁ z₂)
    {a : ℝ} (ha : a ∈ Set.Icc (0 : ℝ) 1) :
    discLength u (fun t => γ (a * t)) = ∫ τ in (0 : ℝ)..a, Real.exp (u (γ τ)) * ‖deriv γ τ‖ := by
  rcases eq_or_lt_of_le ha.1 with rfl | ha0
  · simp [discLength]
  · rcases discPWCurve_piece_deriv hγ with ⟨S, _, hS, _, _, _, _, hdiff⟩
    let S' : Set ℝ := (fun t => a * t) ⁻¹' S
    have hS'_fin : S'.Finite := hS.preimage fun x _ y _ h => mul_left_cancel₀ ha0.ne' h
    have hae : ∀ᵐ t ∂MeasureTheory.volume, t ∈ Set.uIoc (0 : ℝ) 1 →
        Real.exp (u (γ (a * t))) * ‖deriv (fun τ => γ (a * τ)) t‖ =
          a * (Real.exp (u (γ (a * t))) * ‖deriv γ (a * t)‖) := by
      have hc : ∀ᵐ t ∂MeasureTheory.volume, t ∉ S' := by
        rw [MeasureTheory.ae_iff]; simpa using hS'_fin.measure_zero _
      filter_upwards [hc] with t htS htI
      rw [Set.uIoc_of_le zero_le_one] at htI
      have hat : a * t ∈ Set.Icc (0 : ℝ) 1 :=
        ⟨mul_nonneg ha0.le htI.1.le, (mul_le_of_le_one_right ha0.le htI.2).trans ha.2⟩
      have hd : HasDerivAt (fun τ => γ (a * τ)) (a • deriv γ (a * t)) t := by
        have hlin : HasDerivAt (fun τ : ℝ => a * τ) a t := by
          simpa using (hasDerivAt_id t).const_mul a
        have h0 := (hdiff (a * t) hat htS).1.scomp t hlin; exact h0
      rw [hd.deriv, norm_smul, Real.norm_of_nonneg ha0.le]; ring
    unfold discLength
    rw [intervalIntegral.integral_congr_ae hae, intervalIntegral.integral_const_mul,
        intervalIntegral.integral_comp_mul_left (fun τ => Real.exp (u (γ τ)) * ‖deriv γ τ‖) ha0.ne']
    simp [mul_inv_cancel_left₀ ha0.ne']

lemma discDist_comm {u : ℂ → ℝ} (z₁ z₂ : ℂ) : discDist u z₁ z₂ = discDist u z₂ z₁ := by
  have hrev : ∀ {γ : ℝ → ℂ} {x y : ℂ}, IsDiscPWCurve γ x y →
      IsDiscPWCurve (fun t => γ (1 - t)) y x ∧
        discLength u (fun t => γ (1 - t)) = discLength u γ := by
    intro γ x y hγ
    have hsub : ∀ t ∈ Set.Icc (0 : ℝ) 1, 1 - t ∈ Set.Icc (0 : ℝ) 1 :=
      fun t ht => ⟨by linarith [ht.2], by linarith [ht.1]⟩
    have hlin : ContDiff ℝ 1 (fun t : ℝ => 1 - t) := contDiff_const.sub contDiff_id
    have hpw : IsDiscPWCurve (fun t => γ (1 - t)) y x := by
      rcases hγ with ⟨hc, hin, h0, h1, m, pts, hp0, hp1, hmono, hsm⟩
      let q : Fin (m + 1) → ℝ := fun k => 1 - pts k.rev
      refine ⟨hc.comp hlin.continuous.continuousOn hsub, fun t ht => hin _ (hsub t ht),
        by simp [h1], by simp [h0], m, q, by simp [q, hp1], by simp [q, hp0],
        fun i j hij => sub_lt_sub_left (hmono (Fin.rev_lt_rev.mpr hij)) 1, fun s t ht => ?_⟩
      let sr : Fin m := s.rev
      have hcs : s.castSucc.rev = sr.succ := Fin.rev_castSucc s
      have hss : s.succ.rev = sr.castSucc := Fin.rev_succ s
      have hmaps : Set.MapsTo (fun τ : ℝ => 1 - τ) (Set.Icc (q s.castSucc) (q s.succ))
          (Set.Icc (pts sr.castSucc) (pts sr.succ)) := fun τ hτ => by
        dsimp [q] at hτ; rw [hcs, hss] at hτ; constructor <;> linarith [hτ.1, hτ.2]
      exact (hsm sr (1 - t) (hmaps ht)).comp t hlin.contDiffAt.contDiffWithinAt hmaps
    refine ⟨hpw, ?_⟩
    rcases discPWCurve_piece_deriv hγ with ⟨S, _, hS, _, _, _, _, hdiff⟩
    let S' : Set ℝ := (fun t : ℝ => 1 - t) ⁻¹' S
    have hS' : S'.Finite := hS.preimage fun a _ b _ h => by linarith
    have hae : ∀ᵐ t ∂MeasureTheory.volume, t ∈ Set.uIoc (0 : ℝ) 1 →
        Real.exp (u (γ (1 - t))) * ‖deriv (fun τ => γ (1 - τ)) t‖ =
          Real.exp (u (γ (1 - t))) * ‖deriv γ (1 - t)‖ := by
      have hc : ∀ᵐ t ∂MeasureTheory.volume, t ∉ S' := by
        rw [MeasureTheory.ae_iff]; simpa using hS'.measure_zero _
      filter_upwards [hc] with t htS htI
      rw [Set.uIoc_of_le zero_le_one] at htI
      have h1t : 1 - t ∈ Set.Icc (0 : ℝ) 1 := ⟨by linarith [htI.2], by linarith [htI.1]⟩
      have h1d : HasDerivAt (fun τ : ℝ => 1 - τ) (-1 : ℝ) t := by
        exact ((hasDerivAt_const t (1 : ℝ)).sub (hasDerivAt_id t)).congr_deriv (by ring)
      have hd : HasDerivAt (fun τ => γ (1 - τ)) ((-1 : ℝ) • deriv γ (1 - t)) t :=
        (hdiff (1 - t) h1t htS).1.scomp t h1d
      rw [hd.deriv, neg_one_smul, norm_neg]
    unfold discLength
    rw [intervalIntegral.integral_congr_ae hae,
        intervalIntegral.integral_comp_sub_left (fun τ => Real.exp (u (γ τ)) * ‖deriv γ τ‖) 1]
    simp
  unfold discDist
  congr 1; ext d
  exact ⟨fun ⟨γ, hγ, hd⟩ => ⟨_, (hrev hγ).1, hd.trans (hrev hγ).2.symm⟩,
    fun ⟨γ, hγ, hd⟩ => ⟨_, (hrev hγ).1, hd.trans (hrev hγ).2.symm⟩⟩

lemma discDist_triangle {u : ℂ → ℝ} (hu : ContinuousOn u unitDisc)
    {z₁ z₂ z₃ : ℂ} (h1 : z₁ ∈ unitDisc) (h2 : z₂ ∈ unitDisc) (h3 : z₃ ∈ unitDisc) :
    discDist u z₁ z₃ ≤ discDist u z₁ z₂ + discDist u z₂ z₃ := by
  refine le_of_forall_pos_lt_add fun ε hε => ?_
  have hε2 : 0 < ε / 2 := half_pos hε
  rcases exists_discPWCurve_lt (u := u) h1 h2 hε2 with ⟨γ₁, hγ₁, hl₁⟩
  rcases exists_discPWCurve_lt (u := u) h2 h3 hε2 with ⟨γ₂, hγ₂, hl₂⟩
  let γ : ℝ → ℂ := fun t => if t ≤ 2⁻¹ then γ₁ (2 * t) else γ₂ (2 * t - 1)
  have hjoin : γ₁ (2 * (2⁻¹ : ℝ)) = γ₂ (2 * (2⁻¹ : ℝ) - 1) := by
    norm_num; rw [hγ₁.2.2.2.1, hγ₂.2.2.1]
  have hcont : ContinuousOn γ (Set.Icc 0 1) := by
    have hc1 : ContinuousOn (fun t : ℝ => γ₁ (2 * t)) (Set.Icc 0 2⁻¹) :=
      hγ₁.1.comp (by fun_prop) fun t ht => ⟨by linarith [ht.1], by linarith [ht.2]⟩
    have hc2 : ContinuousOn (fun t : ℝ => γ₂ (2 * t - 1)) (Set.Icc 2⁻¹ 1) :=
      hγ₂.1.comp (by fun_prop) fun t ht => ⟨by linarith [ht.1], by linarith [ht.2]⟩
    intro t ht
    by_cases hlt : t < 2⁻¹
    · have hnh : Set.Icc (0 : ℝ) 2⁻¹ ∈ nhdsWithin t (Set.Icc 0 1) :=
        mem_nhdsWithin.mpr ⟨Set.Iio 2⁻¹, isOpen_Iio, hlt, fun τ ⟨h1, h2⟩ => ⟨h2.1, h1.le⟩⟩
      exact ContinuousWithinAt.mono_of_mem_nhdsWithin
        ((hc1 t ⟨ht.1, hlt.le⟩).congr (fun τ hτ => by simp [γ, hτ.2]) (by simp [γ, hlt.le])) hnh
    · by_cases hgt : 2⁻¹ < t
      · have hnh : Set.Icc (2⁻¹ : ℝ) 1 ∈ nhdsWithin t (Set.Icc 0 1) :=
          mem_nhdsWithin.mpr ⟨Set.Ioi 2⁻¹, isOpen_Ioi, hgt,
            fun τ ⟨h1, h2⟩ => ⟨le_of_lt h1, h2.2⟩⟩
        have hc2' : ContinuousWithinAt γ (Set.Icc 2⁻¹ 1) t :=
          (hc2 t ⟨hgt.le, ht.2⟩).congr_of_eventuallyEq
            (mem_nhdsWithin.mpr ⟨Set.Ioi 2⁻¹, isOpen_Ioi, hgt,
              fun τ hτ => by have hgtτ : (2⁻¹ : ℝ) < τ := hτ.1; exact if_neg (not_le_of_gt hgtτ)⟩)
            (by simp only [γ, not_le_of_gt hgt, ↓reduceIte])
        exact ContinuousWithinAt.mono_of_mem_nhdsWithin hc2' hnh
      · have hteq : t = 2⁻¹ := by linarith
        subst hteq
        rw [Metric.continuousWithinAt_iff]
        intro δ hδ
        rcases Metric.continuousWithinAt_iff.mp (hc1 2⁻¹ (by norm_num)) δ hδ with ⟨r₁, hr₁, h₁⟩
        rcases Metric.continuousWithinAt_iff.mp (hc2 2⁻¹ (by norm_num)) δ hδ with ⟨r₂, hr₂, h₂⟩
        refine ⟨min r₁ r₂, lt_min hr₁ hr₂, fun τ hτ hd => ?_⟩
        by_cases hle : τ ≤ 2⁻¹
        · simpa [γ, hle] using h₁ ⟨hτ.1, hle⟩ (lt_of_lt_of_le hd (min_le_left _ _))
        · have hge : (2⁻¹ : ℝ) ≤ τ := le_of_not_ge hle
          have h2' := h₂ ⟨hge, hτ.2⟩ (lt_of_lt_of_le hd (min_le_right _ _))
          have hγ2 : γ 2⁻¹ = γ₂ (2 * 2⁻¹ - 1) := by simp only [γ, le_rfl, ↓reduceIte, hjoin]
          have hγτ : γ τ = γ₂ (2 * τ - 1) := by simp only [γ, hle, ↓reduceIte]
          rwa [hγτ, hγ2]
  have hpw : IsDiscPWCurve γ z₁ z₃ := by
    rcases hγ₁ with ⟨_, hin₁, h0₁, h1₁, m₁, p₁, hp0₁, hp1₁, hm₁, hs₁⟩
    rcases hγ₂ with ⟨_, hin₂, h0₂, h1₂, m₂, p₂, hp0₂, hp1₂, hm₂, hs₂⟩
    let q : Fin (m₁ + m₂ + 1) → ℝ := fun k =>
      if hk : k.1 ≤ m₁ then p₁ ⟨k.1, Nat.lt_succ_of_le hk⟩ / 2
      else (1 + p₂ ⟨k.1 - m₁, by omega⟩) / 2
    have hqm1 : q ⟨m₁, by omega⟩ = 2⁻¹ := by
      simp only [q, le_rfl, ↓reduceDIte]
      have : (⟨m₁, Nat.lt_succ_self m₁⟩ : Fin (m₁ + 1)) = Fin.last m₁ := Fin.ext rfl
      rw [this, hp1₁]; norm_num
    have hγ1 : γ 1 = z₃ := by
      have hnl : ¬ ((1 : ℝ) ≤ 2⁻¹) := by norm_num
      change (if (1 : ℝ) ≤ 2⁻¹ then γ₁ (2 * 1) else γ₂ (2 * 1 - 1)) = z₃
      rw [if_neg hnl, show (2 : ℝ) * 1 - 1 = 1 by ring, h1₂]
    refine ⟨hcont, fun t ht => ?_, by simp [γ, h0₁], hγ1,
      m₁ + m₂, q, by simp [q, hp0₁], ?_, ?_, ?_⟩
    · by_cases hle : t ≤ 2⁻¹
      · simp only [γ, hle, ↓reduceIte]; exact hin₁ _ ⟨by linarith [ht.1], by linarith⟩
      · simp only [γ, hle, ↓reduceIte]; exact hin₂ _ ⟨by linarith, by linarith [ht.2]⟩
    · have : ¬ (m₁ + m₂ ≤ m₁) ∨ m₂ = 0 := by omega
      rcases this with hnl | hm20
      · simp only [q, Fin.last, hnl, ↓reduceDIte]
        have : (⟨m₁ + m₂ - m₁, by omega⟩ : Fin (m₂ + 1)) = Fin.last m₂ := Fin.ext (by simp)
        rw [this, hp1₂]; norm_num
      · exfalso; subst hm20
        have h01 : (0 : Fin 1) = Fin.last 0 := rfl
        have : (0 : ℝ) = 1 := hp0₂.symm.trans (h01 ▸ hp1₂)
        norm_num at this
    · intro i j hij
      by_cases hj : j.1 ≤ m₁
      · have hi : i.1 ≤ m₁ := le_trans (le_of_lt (Fin.lt_def.mp hij)) hj
        simp only [q, hi, hj, ↓reduceDIte]
        linarith [hm₁ (show (⟨i.1, by omega⟩ : Fin (m₁ + 1)) < ⟨j.1, by omega⟩ from hij)]
      · by_cases hi : i.1 ≤ m₁
        · simp only [q, hi, hj, ↓reduceDIte]
          have h1 : p₁ ⟨i.1, by omega⟩ ≤ 1 :=
            hp1₁ ▸ hm₁.monotone (Fin.le_last _)
          have h2 : 0 < p₂ ⟨j.1 - m₁, by have := j.2; omega⟩ := by
            rw [← hp0₂]
            exact hm₂ (show (0 : Fin (m₂ + 1)) < ⟨j.1 - m₁, by have := j.2; omega⟩ from
              Fin.lt_def.mpr (Nat.sub_pos_of_lt (lt_of_not_ge hj)))
          linarith
        · simp only [q, hi, hj, ↓reduceDIte]
          have hij_n : i.1 - m₁ < j.1 - m₁ := by
            have hlt_ij : i.1 < j.1 := Fin.lt_def.mp hij; omega
          linarith [hm₂ (Fin.lt_def.mpr hij_n :
            (⟨i.1 - m₁, by have := i.2; omega⟩ : Fin (m₂ + 1)) <
              ⟨j.1 - m₁, by have := j.2; omega⟩)]
    · intro s t ht
      by_cases hs : s.1 < m₁
      · let s1 : Fin m₁ := ⟨s.1, hs⟩
        have hql : q s.castSucc = p₁ s1.castSucc / 2 := by
          change (if h : s.1 ≤ m₁ then _ else _) = _; simp only [le_of_lt hs, ↓reduceDIte]; rfl
        have hqr : q s.succ = p₁ s1.succ / 2 := by
          change (if h : s.1 + 1 ≤ m₁ then _ else _) = _; simp only [Nat.succ_le_of_lt hs, ↓reduceDIte]; rfl
        have hmaps : Set.MapsTo (fun τ : ℝ => 2 * τ) (Set.Icc (q s.castSucc) (q s.succ))
            (Set.Icc (p₁ s1.castSucc) (p₁ s1.succ)) := fun τ hτ => by
          rw [hql, hqr] at hτ; constructor <;> linarith [hτ.1, hτ.2]
        have hcd : ContDiffWithinAt ℝ 1 (fun τ : ℝ => γ₁ (2 * τ))
            (Set.Icc (q s.castSucc) (q s.succ)) t :=
          (hs₁ s1 (2 * t) (hmaps ht)).comp t
            (contDiff_const.mul contDiff_id).contDiffAt.contDiffWithinAt hmaps
        have hle1 : p₁ s1.succ ≤ 1 := hp1₁ ▸ hm₁.monotone (Fin.le_last _)
        refine hcd.congr (fun τ hτ => ?_) ?_
        · have hτle : τ ≤ 2⁻¹ := by rw [hqr] at hτ; linarith [hτ.2]
          simp only [γ, hτle, ↓reduceIte]
        · have htle : t ≤ 2⁻¹ := by rw [hqr] at ht; linarith [ht.2]
          simp only [γ, htle, ↓reduceIte]
      · let s2 : Fin m₂ := ⟨s.1 - m₁, by omega⟩
        have hql : q s.castSucc = (1 + p₂ s2.castSucc) / 2 := by
          by_cases heq : s.1 = m₁
          · change (if h : s.1 ≤ m₁ then _ else _) = _
            have h1 : s2.castSucc = 0 := Fin.ext (by simp [s2, heq])
            have h2 : (⟨s.1, by omega⟩ : Fin (m₁ + 1)) = Fin.last m₁ := Fin.ext (by simp [heq])
            have hlast : (⟨m₁, Nat.lt_succ_self m₁⟩ : Fin (m₁ + 1)) = Fin.last m₁ := Fin.ext rfl
            have hle_s : s.1 ≤ m₁ := le_of_eq heq
            simp only [hle_s, ↓reduceDIte, h1, hp0₂]
            have hlast : (⟨s.castSucc.1, Nat.lt_succ_of_le hle_s⟩ : Fin (m₁ + 1)) =
              Fin.last m₁ := Fin.ext heq
            rw [hlast, hp1₁]; ring
          · have hnl : ¬ s.1 ≤ m₁ := by omega
            change (if h : s.1 ≤ m₁ then _ else _) = _; simp only [hnl, ↓reduceDIte]; rfl
        have hqr : q s.succ = (1 + p₂ s2.succ) / 2 := by
          have hnl : ¬ s.1 + 1 ≤ m₁ := by omega
          change (if h : s.1 + 1 ≤ m₁ then _ else _) = _
          simp only [hnl, ↓reduceDIte]
          have hfe : (⟨s.succ.1 - m₁, by have := s.2; omega⟩ : Fin (m₂ + 1)) = s2.succ :=
            Fin.ext (by change s.1 + 1 - m₁ = s.1 - m₁ + 1; omega)
          rw [hfe]
        have hmaps : Set.MapsTo (fun τ : ℝ => 2 * τ - 1) (Set.Icc (q s.castSucc) (q s.succ))
            (Set.Icc (p₂ s2.castSucc) (p₂ s2.succ)) := fun τ hτ => by
          rw [hql, hqr] at hτ; constructor <;> linarith [hτ.1, hτ.2]
        have hcd : ContDiffWithinAt ℝ 1 (fun τ : ℝ => γ₂ (2 * τ - 1))
            (Set.Icc (q s.castSucc) (q s.succ)) t :=
          (hs₂ s2 (2 * t - 1) (hmaps ht)).comp t
            ((contDiff_const.mul contDiff_id).sub contDiff_const).contDiffAt.contDiffWithinAt hmaps
        have hge0 : 0 ≤ p₂ s2.castSucc := hp0₂ ▸ hm₂.monotone (Fin.zero_le _)
        have heq_fn : ∀ τ ∈ Set.Icc (q s.castSucc) (q s.succ), γ τ = γ₂ (2 * τ - 1) := by
          intro τ hτ
          have hge : (2⁻¹ : ℝ) ≤ τ := by rw [hql] at hτ; linarith [hτ.1]
          by_cases hle : τ ≤ 2⁻¹
          · have hτeq : τ = 2⁻¹ := le_antisymm hle hge
            rw [hτeq]; simp only [γ, le_rfl, ↓reduceIte, hjoin]
          · simp only [γ, hle, ↓reduceIte]
        exact hcd.congr heq_fn (heq_fn t ht)
  have hlen : discLength u γ = discLength u γ₁ + discLength u γ₂ := by
    have hi1 := discPWCurve_speed_integrable hu hpw (by norm_num : (0 : ℝ) ∈ _) (by norm_num : (2⁻¹ : ℝ) ∈ _)
    have hi2 := discPWCurve_speed_integrable hu hpw (by norm_num : (2⁻¹ : ℝ) ∈ _) (by norm_num : (1 : ℝ) ∈ _)
    unfold discLength
    rw [← intervalIntegral.integral_add_adjacent_intervals hi1 hi2]
    rcases discPWCurve_piece_deriv hγ₁ with ⟨S₁, _, hS₁, _, _, _, _, hd₁⟩
    rcases discPWCurve_piece_deriv hγ₂ with ⟨S₂, _, hS₂, _, _, _, _, hd₂⟩
    have hpart1 : ∫ t in (0 : ℝ)..2⁻¹, Real.exp (u (γ t)) * ‖deriv γ t‖ =
        ∫ τ in (0 : ℝ)..1, Real.exp (u (γ₁ τ)) * ‖deriv γ₁ τ‖ := by
      let T₁ : Set ℝ := ((fun t : ℝ => 2 * t) ⁻¹' S₁) ∪ {2⁻¹}
      have hT₁ : T₁.Finite := (hS₁.preimage fun a _ b _ h => by linarith).union (by simp)
      have hae : ∀ᵐ t ∂MeasureTheory.volume, t ∈ Set.uIoc (0 : ℝ) 2⁻¹ →
          Real.exp (u (γ t)) * ‖deriv γ t‖ =
            (2 : ℝ) * (Real.exp (u (γ₁ (2 * t))) * ‖deriv γ₁ (2 * t)‖) := by
        have hc : ∀ᵐ t ∂MeasureTheory.volume, t ∉ T₁ := by
          rw [MeasureTheory.ae_iff]; simpa using hT₁.measure_zero _
        filter_upwards [hc] with t htT htI
        rw [Set.uIoc_of_le (by norm_num)] at htI
        have hlt : t < 2⁻¹ := lt_of_le_of_ne htI.2 fun h => htT (Or.inr h)
        have hev : γ =ᶠ[nhds t] fun τ => γ₁ (2 * τ) := by
          filter_upwards [isOpen_Iio.mem_nhds hlt] with τ hτ
          have hltτ : τ < 2⁻¹ := hτ; exact if_pos hltτ.le
        have hd : HasDerivAt (fun τ => γ₁ (2 * τ)) ((2 : ℝ) • deriv γ₁ (2 * t)) t := by
          have hlin : HasDerivAt (fun τ : ℝ => 2 * τ) 2 t := by
            simpa using (hasDerivAt_id t).const_mul (2 : ℝ)
          exact (hd₁ (2 * t) ⟨by linarith [htI.1], by linarith⟩
            (fun h => htT (Or.inl h))).1.scomp t hlin
        rw [hev.self_of_nhds, hev.deriv_eq, hd.deriv, norm_smul]
        norm_num; ring
      rw [intervalIntegral.integral_congr_ae hae, intervalIntegral.integral_const_mul,
          intervalIntegral.integral_comp_mul_left
            (fun τ => Real.exp (u (γ₁ τ)) * ‖deriv γ₁ τ‖) (by norm_num : (2 : ℝ) ≠ 0)]
      simp only [smul_eq_mul, mul_zero, mul_inv_cancel₀ (by norm_num : (2 : ℝ) ≠ 0), mul_inv_cancel_left₀ (by norm_num : (2 : ℝ) ≠ 0)]
    have hpart2 : ∫ t in (2⁻¹ : ℝ)..1, Real.exp (u (γ t)) * ‖deriv γ t‖ =
        ∫ τ in (0 : ℝ)..1, Real.exp (u (γ₂ τ)) * ‖deriv γ₂ τ‖ := by
      let T₂ : Set ℝ := (fun t : ℝ => 2 * t - 1) ⁻¹' S₂
      have hT₂ : T₂.Finite := hS₂.preimage fun a _ b _ h => by linarith
      have hae : ∀ᵐ t ∂MeasureTheory.volume, t ∈ Set.uIoc (2⁻¹ : ℝ) 1 →
          Real.exp (u (γ t)) * ‖deriv γ t‖ =
            (2 : ℝ) * (Real.exp (u (γ₂ (2 * t - 1))) * ‖deriv γ₂ (2 * t - 1)‖) := by
        have hc : ∀ᵐ t ∂MeasureTheory.volume, t ∉ T₂ := by
          rw [MeasureTheory.ae_iff]; simpa using hT₂.measure_zero _
        filter_upwards [hc] with t htT htI
        rw [Set.uIoc_of_le (by norm_num)] at htI
        have hev : γ =ᶠ[nhds t] fun τ => γ₂ (2 * τ - 1) := by
          filter_upwards [isOpen_Ioi.mem_nhds htI.1] with τ hτ
          have hgtτ : (2⁻¹ : ℝ) < τ := hτ; exact if_neg (not_le_of_gt hgtτ)
        have hd : HasDerivAt (fun τ => γ₂ (2 * τ - 1)) ((2 : ℝ) • deriv γ₂ (2 * t - 1)) t := by
          have hlin : HasDerivAt (fun τ : ℝ => 2 * τ - 1) 2 t := by
            simpa using ((hasDerivAt_id t).const_mul (2 : ℝ)).sub_const (1 : ℝ)
          exact (hd₂ (2 * t - 1) ⟨by linarith [htI.1], by linarith [htI.2]⟩ htT).1.scomp t hlin
        rw [hev.self_of_nhds, hev.deriv_eq, hd.deriv, norm_smul]
        norm_num; ring
      rw [intervalIntegral.integral_congr_ae hae, intervalIntegral.integral_const_mul]
      have hcomp := intervalIntegral.integral_comp_mul_sub
        (fun τ => Real.exp (u (γ₂ τ)) * ‖deriv γ₂ τ‖) (a := 2⁻¹) (b := 1) (d := 1)
        (by norm_num : (2 : ℝ) ≠ 0)
      rw [hcomp]; norm_num; ring
    rw [hpart1, hpart2]
  linarith [discDist_le_discLength (u := u) hpw]

lemma discDist_local_bounds {u : ℂ → ℝ} (hu : ContinuousOn u unitDisc)
    {x : ℂ} {r : ℝ} (hr : 0 < r) (hsub : Metric.closedBall x r ⊆ unitDisc) :
    ∃ c₁ c₂ : ℝ, 0 < c₁ ∧ c₁ ≤ c₂ ∧
      (∀ y ∈ Metric.closedBall x r, ∀ z ∈ Metric.closedBall x r,
        discDist u y z ≤ c₂ * ‖y - z‖) ∧
      (∀ y ∈ Metric.closedBall x (r / 2), ∀ z ∈ unitDisc,
        discDist u y z < c₁ * (r / 2) →
          z ∈ Metric.closedBall x r ∧ c₁ * ‖y - z‖ ≤ discDist u y z) := by
  have hcomp : IsCompact (Metric.closedBall x r) := isCompact_closedBall x r
  have hne : (Metric.closedBall x r).Nonempty := ⟨x, Metric.mem_closedBall_self hr.le⟩
  have hce : ContinuousOn (fun w => Real.exp (u w)) (Metric.closedBall x r) :=
    Real.continuous_exp.comp_continuousOn (hu.mono hsub)
  rcases hcomp.exists_isMinOn hne hce with ⟨w₁, hw₁, hmin⟩
  rcases hcomp.exists_isMaxOn hne hce with ⟨w₂, hw₂, hmax⟩
  refine ⟨Real.exp (u w₁), Real.exp (u w₂), Real.exp_pos _, hmin hw₂, ?_, ?_⟩
  · intro y hy z hz
    let γ : ℝ → ℂ := fun t => (1 - t) • y + t • z
    have hγ_ball : ∀ t ∈ Set.Icc (0 : ℝ) 1, γ t ∈ Metric.closedBall x r := fun t ht =>
      (convex_closedBall x r) hy hz (by linarith [ht.2]) ht.1 (by linarith)
    have hγ : IsDiscPWCurve γ y z := isDiscPWCurve_segment (hsub hy) (hsub hz)
    have hder : ∀ t : ℝ, deriv γ t = z - y := fun t => by
      have hsub_d : HasDerivAt (fun τ : ℝ => 1 - τ) (-1 : ℝ) t :=
        ((hasDerivAt_const t (1 : ℝ)).sub (hasDerivAt_id t)).congr_deriv (by ring)
      have h1 : HasDerivAt γ ((-1 : ℝ) • y + (1 : ℝ) • z) t :=
        (hsub_d.smul_const y).add ((hasDerivAt_id t).smul_const z)
      rw [h1.deriv]; simp [sub_eq_add_neg, add_comm]
    refine (discDist_le_discLength hγ).trans ?_
    unfold discLength
    calc ∫ t in (0 : ℝ)..1, Real.exp (u (γ t)) * ‖deriv γ t‖
        ≤ ∫ _ in (0 : ℝ)..1, Real.exp (u w₂) * ‖y - z‖ := by
          refine intervalIntegral.integral_mono_on zero_le_one
            (discPWCurve_speed_integrable hu hγ (by simp) (by simp))
            intervalIntegrable_const fun t ht => ?_
          rw [hder t, norm_sub_rev]
          exact mul_le_mul_of_nonneg_right (hmax (hγ_ball t ht)) (norm_nonneg _)
      _ = Real.exp (u w₂) * ‖y - z‖ := by simp
  · intro y hy z hz hlt
    have hcurve_lb : ∀ {γ : ℝ → ℂ}, IsDiscPWCurve γ y z →
        (∀ t ∈ Set.Icc (0 : ℝ) 1, γ t ∈ Metric.closedBall x r) ∧
          Real.exp (u w₁) * ‖y - z‖ ≤ discLength u γ ∨
        Real.exp (u w₁) * (r / 2) ≤ discLength u γ := by
      intro γ hγ
      rcases discPWCurve_piece_deriv hγ with ⟨S, M, hS, _, h0S, h1S, hbdd, hdiff⟩
      have hint_norm : ∀ a ∈ Set.Icc (0 : ℝ) 1,
          IntervalIntegrable (fun t => ‖deriv γ t‖) MeasureTheory.volume 0 a := by
        intro a ha
        refine intervalIntegrable_of_bdd_ae_cont hS (B := M)
          (fun t ht => by
            rw [Real.norm_of_nonneg (norm_nonneg _)]
            exact hbdd t (Set.uIcc_subset_Icc (by simp : (0 : ℝ) ∈ _) ha ht))
          (fun t ht htS => (hdiff t (Set.uIcc_subset_Icc (by simp : (0 : ℝ) ∈ _) ha ht) htS).2.norm)
      have hseg_lb : ∀ a ∈ Set.Icc (0 : ℝ) 1,
          (∀ t ∈ Set.Icc (0 : ℝ) a, γ t ∈ Metric.closedBall x r) →
          Real.exp (u w₁) * ‖γ a - y‖ ≤ discLength u γ := by
        intro a ha hball
        have hftc : ∫ t in (0 : ℝ)..a, deriv γ t = γ a - y := by
          rw [← hγ.2.2.1]
          exact ftc_of_finite_bad ha.1 hS (by linarith [hbdd 0 (by simp), norm_nonneg (deriv γ 0)]) (hγ.1.mono fun t ht => ⟨ht.1, ht.2.trans ha.2⟩)
            (fun t ht => hbdd t ⟨ht.1, ht.2.trans ha.2⟩)
            (fun t ht htS => hdiff t ⟨ht.1.le, ht.2.le.trans ha.2⟩ htS)
        have h1 : ‖γ a - y‖ ≤ ∫ t in (0 : ℝ)..a, ‖deriv γ t‖ := by
          rw [← hftc]; exact intervalIntegral.norm_integral_le_integral_norm ha.1
        have h2 : Real.exp (u w₁) * ∫ t in (0 : ℝ)..a, ‖deriv γ t‖ ≤
            ∫ t in (0 : ℝ)..a, Real.exp (u (γ t)) * ‖deriv γ t‖ := by
          rw [← intervalIntegral.integral_const_mul]
          exact intervalIntegral.integral_mono_on ha.1
            ((hint_norm a ha).const_mul _)
            (discPWCurve_speed_integrable hu hγ (by simp) ha)
            fun t ht => mul_le_mul_of_nonneg_right (hmin (hball t ht)) (norm_nonneg _)
        have h3 : ∫ t in (0 : ℝ)..a, Real.exp (u (γ t)) * ‖deriv γ t‖ ≤ discLength u γ := by
          unfold discLength
          rw [← intervalIntegral.integral_add_adjacent_intervals
            (discPWCurve_speed_integrable hu hγ (by simp : (0 : ℝ) ∈ _) ha)
            (discPWCurve_speed_integrable hu hγ ha (by simp : (1 : ℝ) ∈ _))]
          have : 0 ≤ ∫ t in a..1, Real.exp (u (γ t)) * ‖deriv γ t‖ :=
            intervalIntegral.integral_nonneg ha.2 fun _ _ =>
              mul_nonneg (Real.exp_nonneg _) (norm_nonneg _)
          linarith
        exact (mul_le_mul_of_nonneg_left h1 (Real.exp_nonneg _)).trans (h2.trans h3)
      by_cases hall : ∀ t ∈ Set.Icc (0 : ℝ) 1, γ t ∈ Metric.closedBall x r
      · refine Or.inl ⟨hall, ?_⟩
        have := hseg_lb 1 (by simp) hall
        rwa [hγ.2.2.2.1, norm_sub_rev] at this
      · refine Or.inr ?_
        let out : Set ℝ := {t ∈ Set.Icc (0 : ℝ) 1 | r ≤ ‖γ t - x‖}
        have hout_ne : out.Nonempty := by
          have : ∃ t ∈ Set.Icc (0 : ℝ) 1, r < ‖γ t - x‖ := by
            by_contra h
            apply hall; intro t ht
            rw [Metric.mem_closedBall, dist_eq_norm]
            exact le_of_not_gt fun hgt => h ⟨t, ht, hgt⟩
          rcases this with ⟨t, ht, hgt⟩
          exact ⟨t, ht, hgt.le⟩
        have hout_cl : IsClosed out := by
          have hc : ContinuousOn (fun t => ‖γ t - x‖) (Set.Icc 0 1) :=
            (hγ.1.sub continuousOn_const).norm
          exact hc.preimage_isClosed_of_isClosed isClosed_Icc isClosed_Ici
        let a := sInf out
        have ha_mem : a ∈ out := hout_cl.csInf_mem hout_ne ⟨0, fun _ h => h.1.1⟩
        have ha_ball : ∀ t ∈ Set.Icc (0 : ℝ) a, γ t ∈ Metric.closedBall x r := by
          intro t ht
          rw [Metric.mem_closedBall, dist_eq_norm]
          rcases eq_or_lt_of_le ht.2 with rfl | hlt
          · have h0 : ‖γ 0 - x‖ ≤ r / 2 := by
              rw [hγ.2.2.1]; simpa [Metric.mem_closedBall, dist_eq_norm] using hy
            by_contra hgt
            have ha0 : 0 < a := lt_of_le_of_ne ha_mem.1.1 fun h => by
              rw [← h] at hgt; linarith
            have hc : ContinuousOn (fun τ => ‖γ τ - x‖) (Set.Icc 0 a) :=
              ((hγ.1.mono fun τ hτ => ⟨hτ.1, hτ.2.trans ha_mem.1.2⟩).sub continuousOn_const).norm
            rcases intermediate_value_Icc ha0.le hc ⟨by linarith, le_of_lt (lt_of_not_ge hgt)⟩
              with ⟨τ, hτ, hτeq⟩
            have hτa : τ < a := lt_of_le_of_ne hτ.2 fun h => by rw [h] at hτeq; linarith
            have hτ_out : τ ∈ out := ⟨⟨hτ.1, hτ.2.trans ha_mem.1.2⟩, hτeq.ge⟩
            exact not_lt_of_ge (csInf_le ⟨0, fun _ h => h.1.1⟩ hτ_out) hτa
          · refine le_of_not_gt fun hgt => ?_
            have ht_out : t ∈ out := ⟨⟨ht.1, hlt.le.trans ha_mem.1.2⟩, hgt.le⟩
            exact not_lt_of_ge (csInf_le ⟨0, fun _ h => h.1.1⟩ ht_out) hlt
        have hdist_ay : r / 2 ≤ ‖γ a - y‖ := by
          have hy' : ‖y - x‖ ≤ r / 2 := by simpa [Metric.mem_closedBall, dist_eq_norm] using hy
          have htri : ‖γ a - x‖ ≤ ‖γ a - y‖ + ‖y - x‖ := by
            simpa using norm_add_le (γ a - y) (y - x)
          linarith [ha_mem.2]
        exact (mul_le_mul_of_nonneg_left hdist_ay (Real.exp_pos _).le).trans
          (hseg_lb a ha_mem.1 ha_ball)
    have hz_ball : z ∈ Metric.closedBall x r := by
      rcases exists_discPWCurve_lt (u := u)
        (hsub (Metric.closedBall_subset_closedBall (by linarith) hy))
        hz (sub_pos.mpr hlt) with ⟨γ, hγ, hγl⟩
      rcases hcurve_lb hγ with ⟨hall, _⟩ | hge
      · rw [← hγ.2.2.2.1]; exact hall 1 (by simp)
      · linarith
    refine ⟨hz_ball, ?_⟩
    by_contra hnot
    have hgt : discDist u y z < Real.exp (u w₁) * ‖y - z‖ := lt_of_not_ge hnot
    rcases exists_discPWCurve_lt (u := u)
      (hsub (Metric.closedBall_subset_closedBall (by linarith) hy)) hz
      (sub_pos.mpr (lt_min hlt hgt)) with ⟨γ, hγ, hγl⟩
    have h1 : discLength u γ < Real.exp (u w₁) * (r / 2) := by
      have := min_le_left (Real.exp (u w₁) * (r / 2)) (Real.exp (u w₁) * ‖y - z‖); linarith
    have h2 : discLength u γ < Real.exp (u w₁) * ‖y - z‖ := by
      have := min_le_right (Real.exp (u w₁) * (r / 2)) (Real.exp (u w₁) * ‖y - z‖); linarith
    rcases hcurve_lb hγ with ⟨_, hge⟩ | hge <;> linarith

lemma exists_closedBall_subset_unitDisc {x : ℂ} (hx : x ∈ unitDisc) :
    ∃ r : ℝ, 0 < r ∧ Metric.closedBall x r ⊆ unitDisc := by
  have hx' : ‖x‖ < 1 := hx
  refine ⟨(1 - ‖x‖) / 2, by linarith, fun z hz => ?_⟩
  rw [Metric.mem_closedBall, dist_eq_norm] at hz
  change ‖z‖ < 1
  have := norm_add_le x (z - x)
  simp only [add_sub_cancel] at this
  linarith

lemma discDist_eq_zero_iff {u : ℂ → ℝ} (hu : ContinuousOn u unitDisc)
    {y z : ℂ} (hy : y ∈ unitDisc) (hz : z ∈ unitDisc) :
    discDist u y z = 0 ↔ y = z := by
  refine ⟨fun h0 => ?_, fun h => h ▸ discDist_self hy⟩
  rcases exists_closedBall_subset_unitDisc hy with ⟨r, hr, hsub⟩
  rcases discDist_local_bounds hu hr hsub with ⟨c₁, _, hc₁, _, _, hlb⟩
  have hy2 : y ∈ Metric.closedBall y (r / 2) := Metric.mem_closedBall_self (by linarith)
  have h1 := (hlb y hy2 z hz (by rw [h0]; positivity)).2
  rw [h0] at h1
  have hnorm : ‖y - z‖ = 0 := le_antisymm (nonpos_of_mul_nonpos_right h1 hc₁) (norm_nonneg _)
  exact sub_eq_zero.mp (norm_eq_zero.mp hnorm)

lemma continuousOn_discDist {u : ℂ → ℝ} (hu : ContinuousOn u unitDisc)
    {x : ℂ} (hx : x ∈ unitDisc) : ContinuousOn (discDist u x) unitDisc := by
  intro y hy
  rcases exists_closedBall_subset_unitDisc hy with ⟨r, hr, hsub⟩
  rcases discDist_local_bounds hu hr hsub with ⟨_, c₂, hc₁, hc₁₂, hub, _⟩
  have hc₂ : 0 < c₂ := lt_of_lt_of_le hc₁ hc₁₂
  rw [Metric.continuousWithinAt_iff]
  intro ε hε
  refine ⟨min r (ε / (2 * c₂)), lt_min hr (by positivity), fun z hz hd => ?_⟩
  have hzb : z ∈ Metric.closedBall y r :=
    Metric.mem_closedBall.mpr (le_of_lt (lt_of_lt_of_le hd (min_le_left _ _)))
  have hyb : y ∈ Metric.closedBall y r := Metric.mem_closedBall_self hr.le
  have hyz : discDist u y z ≤ c₂ * ‖y - z‖ := hub y hyb z hzb
  have h1 : discDist u x z ≤ discDist u x y + discDist u y z := discDist_triangle hu hx hy hz
  have h2 : discDist u x y ≤ discDist u x z + discDist u y z := by
    rw [discDist_comm y z]; exact discDist_triangle hu hx hz hy
  have h3 : ‖y - z‖ < ε / (2 * c₂) := by
    rw [norm_sub_rev, ← dist_eq_norm]; exact lt_of_lt_of_le hd (min_le_right _ _)
  have h4 : c₂ * ‖y - z‖ < ε / 2 := by
    have := mul_lt_mul_of_pos_left h3 hc₂
    field_simp at this ⊢; linarith
  rw [Real.dist_eq, abs_lt]; constructor <;> linarith

lemma tendsto_discDist_zero_iff {u : ℂ → ℝ} (hu : ContinuousOn u unitDisc)
    {seq : ℕ → ℂ} (hseq : ∀ m : ℕ, seq m ∈ unitDisc) {y : ℂ} (hy : y ∈ unitDisc) :
    Filter.Tendsto (fun m => discDist u (seq m) y) Filter.atTop (nhds 0) ↔
      Filter.Tendsto seq Filter.atTop (nhds y) := by
  rcases exists_closedBall_subset_unitDisc hy with ⟨r, hr, hsub⟩
  rcases discDist_local_bounds hu hr hsub with ⟨c₁, c₂, hc₁, hc₁₂, hub, hlb⟩
  have hc₂ : 0 < c₂ := lt_of_lt_of_le hc₁ hc₁₂
  have hy2 : y ∈ Metric.closedBall y (r / 2) := Metric.mem_closedBall_self (by linarith)
  have hyr : y ∈ Metric.closedBall y r := Metric.mem_closedBall_self hr.le
  constructor
  · intro ht
    rw [Metric.tendsto_atTop] at ht ⊢
    intro ε hε
    let δ := min (c₁ * (r / 2)) (c₁ * ε)
    rcases ht δ (lt_min (by positivity) (by positivity)) with ⟨N, hN⟩
    refine ⟨N, fun m hm => ?_⟩
    have hdm : discDist u y (seq m) < δ := by
      have := hN m hm
      rw [Real.dist_eq, sub_zero,
          abs_of_nonneg (discDist_nonneg (hseq m) hy), discDist_comm] at this
      exact this
    have hle := (hlb y hy2 (seq m) (hseq m) (lt_of_lt_of_le hdm (min_le_left _ _))).2
    have hlt : c₁ * ‖y - seq m‖ < c₁ * ε :=
      lt_of_le_of_lt hle (lt_of_lt_of_le hdm (min_le_right _ _))
    rw [dist_eq_norm, norm_sub_rev]
    exact lt_of_mul_lt_mul_left hlt hc₁.le
  · intro ht
    rw [Metric.tendsto_atTop] at ht ⊢
    intro ε hε
    rcases ht (min r (ε / (2 * c₂))) (lt_min hr (by positivity)) with ⟨N, hN⟩
    refine ⟨N, fun m hm => ?_⟩
    have hd := hN m hm
    have hmb : seq m ∈ Metric.closedBall y r :=
      Metric.mem_closedBall.mpr (le_of_lt (lt_of_lt_of_le hd (min_le_left _ _)))
    have hub_m : discDist u (seq m) y ≤ c₂ * ‖seq m - y‖ := hub (seq m) hmb y hyr
    rw [Real.dist_eq, sub_zero, abs_of_nonneg (discDist_nonneg (hseq m) hy)]
    have h1 : ‖seq m - y‖ < ε / (2 * c₂) := by
      rw [← dist_eq_norm]; exact lt_of_lt_of_le hd (min_le_right _ _)
    have h2 : c₂ * ‖seq m - y‖ < ε / 2 := by
      have := mul_lt_mul_of_pos_left h1 hc₂; field_simp at this ⊢; linarith
    linarith

lemma exists_compact_small_discBall {u : ℂ → ℝ} (hu : ContinuousOn u unitDisc)
    {x : ℂ} (hx : x ∈ unitDisc) :
    ∃ ε : ℝ, 0 < ε ∧ IsCompact {z ∈ unitDisc | discDist u x z ≤ ε} := by
  rcases exists_closedBall_subset_unitDisc hx with ⟨r, hr, hsub⟩
  rcases discDist_local_bounds hu hr hsub with ⟨c₁, _, hc₁, _, _, hlb⟩
  let ε := c₁ * (r / 4)
  have hε : 0 < ε := by positivity
  have hsub_ball : {z ∈ unitDisc | discDist u x z ≤ ε} ⊆ Metric.closedBall x r := by
    rintro z ⟨hz, hle⟩
    exact (hlb x (Metric.mem_closedBall_self (by linarith)) z hz (by dsimp [ε] at hle; nlinarith)).1
  refine ⟨ε, hε, (isCompact_closedBall x r).of_isClosed_subset ?_ hsub_ball⟩
  have heq : {z ∈ unitDisc | discDist u x z ≤ ε} =
      {z ∈ Metric.closedBall x r | discDist u x z ≤ ε} := by
    ext z; exact ⟨fun h => ⟨hsub_ball h, h.2⟩, fun h => ⟨hsub h.1, h.2⟩⟩
  rw [heq]
  exact ((continuousOn_discDist hu hx).mono hsub).preimage_isClosed_of_isClosed
    Metric.isClosed_closedBall isClosed_Iic

def discClosedBall (u : ℂ → ℝ) (R : ℝ) : Set ℂ :=
  {z ∈ unitDisc | discDist u 0 z ≤ R}

lemma isCompact_discClosedBall_of_nets {u : ℂ → ℝ} (hu : ContinuousOn u unitDisc)
    (hcomp : ∀ seq : ℕ → ℂ, (∀ m : ℕ, seq m ∈ unitDisc) →
      (∀ ε : ℝ, 0 < ε → ∃ N : ℕ, ∀ m ≥ N, ∀ k ≥ N, discDist u (seq m) (seq k) < ε) →
      ∃ y ∈ unitDisc, Filter.Tendsto (fun m => discDist u (seq m) y) Filter.atTop (nhds 0))
    {R : ℝ}
    (hnets : ∀ δ : ℝ, 0 < δ → ∃ F : Finset ℂ, (∀ w ∈ F, w ∈ unitDisc) ∧
      ∀ z ∈ discClosedBall u R, ∃ w ∈ F, discDist u w z < δ) :
    IsCompact (discClosedBall u R) := by
  rw [isCompact_iff_isSeqCompact]
  intro seq hseq
  have hstep : ∀ (k : ℕ) (A : Set ℕ), A.Infinite →
      ∃ B : Set ℕ, B ⊆ A ∧ B.Infinite ∧
        ∀ m ∈ B, ∀ j ∈ B, discDist u (seq m) (seq j) < (1 : ℝ) / ((k : ℝ) + 1) := by
    intro k A hA
    have hδ : 0 < (1 : ℝ) / (2 * ((k : ℝ) + 1)) := by positivity
    rcases hnets _ hδ with ⟨F, hFin, hcov⟩
    have hmap : ∀ m ∈ A, ∃ w ∈ F, discDist u w (seq m) < (1 : ℝ) / (2 * ((k : ℝ) + 1)) :=
      fun m hm => hcov (seq m) (hseq m)
    have hex : ∃ w ∈ F, {m ∈ A | discDist u w (seq m) < (1 : ℝ) / (2 * ((k : ℝ) + 1))}.Infinite := by
      by_contra hall
      have hfin : A.Finite := by
        have hsub : A ⊆ ⋃ w ∈ (F : Set ℂ),
            {m ∈ A | discDist u w (seq m) < (1 : ℝ) / (2 * ((k : ℝ) + 1))} := by
          intro m hm
          rcases hmap m hm with ⟨w, hw, hlt⟩
          exact Set.mem_biUnion hw ⟨hm, hlt⟩
        refine (F.finite_toSet.biUnion fun w hw => ?_).subset hsub
        exact Set.not_infinite.mp fun hinf => hall ⟨w, hw, hinf⟩
      exact hA hfin
    rcases hex with ⟨w, hw, hBinf⟩
    refine ⟨_, fun _ h => h.1, hBinf, fun m hm j hj => ?_⟩
    have htri : discDist u (seq m) (seq j) ≤ discDist u w (seq m) + discDist u w (seq j) := by
      rw [discDist_comm w (seq m)]
      exact discDist_triangle hu (hseq m).1 (hFin w hw) (hseq j).1
    have hsum : (1 : ℝ) / (2 * ((k : ℝ) + 1)) + (1 : ℝ) / (2 * ((k : ℝ) + 1)) =
        (1 : ℝ) / ((k : ℝ) + 1) := by field_simp; ring
    linarith [hm.2, hj.2]
  choose nextSet hnext_sub hnext_inf hnext_diam using hstep
  let setsI : ℕ → {A : Set ℕ // A.Infinite} := fun k =>
    Nat.rec ⟨Set.univ, Set.infinite_univ⟩
      (fun j p => ⟨nextSet j p.1 p.2, hnext_inf j p.1 p.2⟩) k
  let sets : ℕ → Set ℕ := fun k => (setsI k).1
  have hsets_inf : ∀ k : ℕ, (sets k).Infinite := fun k => (setsI k).2
  have hsets_sub : ∀ {j k : ℕ}, j ≤ k → sets k ⊆ sets j := by
    intro j k hjk; induction hjk with
    | refl => exact Set.Subset.rfl
    | @step m _ ih => exact (hnext_sub m (sets m) (hsets_inf m)).trans ih
  have hex_gt : ∀ (k n : ℕ), ∃ m ∈ sets k, n < m := fun k n =>
    (hsets_inf k).exists_gt n
  let φ : ℕ → ℕ := fun k =>
    Nat.rec (Classical.choose (hex_gt 0 0))
      (fun j prev => Classical.choose (hex_gt (j + 1) prev)) k
  have hφ_mem : ∀ k : ℕ, φ k ∈ sets k := by
    intro k; cases k with
    | zero => exact (Classical.choose_spec (hex_gt 0 0)).1
    | succ j => exact (Classical.choose_spec (hex_gt (j + 1) (φ j))).1
  have hφ_mono : StrictMono φ := strictMono_nat_of_lt_succ fun j =>
    (Classical.choose_spec (hex_gt (j + 1) (φ j))).2
  have hcauchy : ∀ ε : ℝ, 0 < ε → ∃ N : ℕ, ∀ m ≥ N, ∀ j ≥ N,
      discDist u (seq (φ m)) (seq (φ j)) < ε := by
    intro ε hε
    rcases exists_nat_one_div_lt hε with ⟨N, hN⟩
    refine ⟨N + 1, fun m hm j hj => ?_⟩
    have hm' : φ m ∈ sets (N + 1) := hsets_sub hm (hφ_mem m)
    have hj' : φ j ∈ sets (N + 1) := hsets_sub hj (hφ_mem j)
    exact (hnext_diam N (sets N) (hsets_inf N) _ hm' _ hj').trans hN
  rcases hcomp (seq ∘ φ) (fun m => (hseq (φ m)).1) hcauchy with ⟨y, hy, htend⟩
  have heucl : Filter.Tendsto (seq ∘ φ) Filter.atTop (nhds y) :=
    (tendsto_discDist_zero_iff hu (fun m => (hseq (φ m)).1) hy).mp htend
  have hd_tend : Filter.Tendsto (fun m => discDist u 0 (seq (φ m))) Filter.atTop
      (nhds (discDist u 0 y)) :=
    ((continuousOn_discDist hu zero_mem_unitDisc).continuousAt
      (isOpen_unitDisc.mem_nhds hy)).tendsto.comp heucl
  have hy_le : discDist u 0 y ≤ R :=
    le_of_tendsto hd_tend (Filter.Eventually.of_forall fun m => (hseq (φ m)).2)
  exact ⟨y, ⟨hy, hy_le⟩, φ, hφ_mono, heucl⟩

lemma isCompact_discClosedBall {u : ℂ → ℝ} (hu : ContinuousOn u unitDisc)
    (hcomp : ∀ seq : ℕ → ℂ, (∀ m : ℕ, seq m ∈ unitDisc) →
      (∀ ε : ℝ, 0 < ε → ∃ N : ℕ, ∀ m ≥ N, ∀ k ≥ N, discDist u (seq m) (seq k) < ε) →
      ∃ y ∈ unitDisc, Filter.Tendsto (fun m => discDist u (seq m) y) Filter.atTop (nhds 0))
    (R : ℝ) (hR : 0 ≤ R) : IsCompact (discClosedBall u R) := by
  have hB0 : IsCompact (discClosedBall u 0) := by
    have : discClosedBall u 0 = {(0 : ℂ)} := by
      ext z; refine ⟨fun ⟨hz, hle⟩ => ?_, fun h => ?_⟩
      · exact ((discDist_eq_zero_iff hu zero_mem_unitDisc hz).mp
          (le_antisymm hle (discDist_nonneg zero_mem_unitDisc hz))).symm
      · rw [Set.mem_singleton_iff.mp h]
        exact ⟨zero_mem_unitDisc, (discDist_self zero_mem_unitDisc).le⟩
    rw [this]; exact isCompact_singleton
  let good : Set ℝ := {r ∈ Set.Icc 0 R | ∀ s ∈ Set.Icc 0 r, IsCompact (discClosedBall u s)}
  have h0_good : (0 : ℝ) ∈ good := ⟨⟨le_rfl, hR⟩, fun s hs => by
    have : s = 0 := le_antisymm hs.2 hs.1; rwa [this]⟩
  have hbdd : BddAbove good := ⟨R, fun _ h => h.1.2⟩
  let rStar : ℝ := sSup good
  have hrStar_nonneg : 0 ≤ rStar := le_csSup hbdd h0_good
  have hrStar_le : rStar ≤ R := csSup_le ⟨0, h0_good⟩ fun _ h => h.1.2
  have hlt_compact : ∀ s : ℝ, 0 ≤ s → s < rStar → IsCompact (discClosedBall u s) := by
    intro s hs0 hslt
    rcases (lt_csSup_iff hbdd ⟨0, h0_good⟩).mp hslt with ⟨r, hr, hsr⟩
    exact hr.2 s ⟨hs0, hsr.le⟩
  have hrStar_compact : IsCompact (discClosedBall u rStar) := by
    rcases eq_or_lt_of_le hrStar_nonneg with h0 | hrpos
    · rwa [← h0]
    · refine isCompact_discClosedBall_of_nets hu hcomp fun δ hδ => ?_
      let s := max 0 (rStar - δ / 3)
      have hs0 : 0 ≤ s := le_max_left _ _
      have hslt : s < rStar := max_lt hrpos (by linarith)
      have hKs : IsCompact (discClosedBall u s) := hlt_compact s hs0 hslt
      have hopen_ball : ∀ w ∈ unitDisc, IsOpen {z ∈ unitDisc | discDist u w z < δ / 3} :=
        fun w hw => (continuousOn_discDist hu hw).isOpen_inter_preimage isOpen_unitDisc isOpen_Iio
      have hcov : discClosedBall u s ⊆
          ⋃ w ∈ discClosedBall u s, {z ∈ unitDisc | discDist u w z < δ / 3} := fun w hw =>
        Set.mem_biUnion hw ⟨hw.1, by rw [discDist_self hw.1]; linarith⟩
      rcases hKs.elim_finite_subcover_image (fun w hw => hopen_ball w hw.1) hcov
        with ⟨G, hGsub, hGfin, hGcov⟩
      refine ⟨hGfin.toFinset, fun w hw => (hGsub (hGfin.mem_toFinset.mp hw)).1, fun z hz => ?_⟩
      by_cases hzs : discDist u 0 z ≤ s
      · rcases Set.mem_iUnion₂.mp (hGcov ⟨hz.1, hzs⟩) with ⟨w, hwG, hwz⟩
        exact ⟨w, hGfin.mem_toFinset.mpr hwG, lt_trans hwz.2 (by linarith)⟩
      · have hgt : s < discDist u 0 z := lt_of_not_ge hzs
        rcases exists_discPWCurve_lt (u := u) zero_mem_unitDisc hz.1
          (show 0 < rStar + δ / 3 - discDist u 0 z by linarith [hz.2]) with ⟨γ, hγ, hγl⟩
        let Lfn : ℝ → ℝ := fun a => ∫ t in (0 : ℝ)..a, Real.exp (u (γ t)) * ‖deriv γ t‖
        have hL_cont : ContinuousOn Lfn (Set.Icc 0 1) := by
          have hint := discPWCurve_speed_integrable hu hγ (by simp : (0 : ℝ) ∈ _) (by simp : (1 : ℝ) ∈ _)
          exact (intervalIntegral.continuousOn_primitive_interval' hint Set.left_mem_uIcc).mono
            (by rw [Set.uIcc_of_le zero_le_one])
        have hL0 : Lfn 0 = 0 := by simp [Lfn]
        have hL1 : s ≤ Lfn 1 :=
          hgt.le.trans (discDist_le_discLength hγ)
        rcases intermediate_value_Icc zero_le_one hL_cont ⟨by rw [hL0]; exact hs0, hL1⟩ with ⟨a, ha, hLa⟩
        have hγa_s : γ a ∈ discClosedBall u s := by
          refine ⟨hγ.2.1 a ha, ?_⟩
          have hsub_pw := isDiscPWCurve_subsegment hγ ha
          exact (discDist_le_discLength hsub_pw).trans (by rw [discLength_subsegment hγ ha]; exact hLa.le)
        have hrem : discDist u (γ a) z ≤ Lfn 1 - s := by
          rcases eq_or_lt_of_le ha.2 with rfl | ha1
          · rw [hγ.2.2.2.1, discDist_self hz.1]; linarith
          · have hrev_pw : IsDiscPWCurve (fun t => γ (1 - t)) z 0 := by
              have h1t : ∀ t ∈ Set.Icc (0 : ℝ) 1, 1 - t ∈ Set.Icc (0 : ℝ) 1 :=
                fun t ht => ⟨by linarith [ht.2], by linarith [ht.1]⟩
              rcases hγ with ⟨hc, hin, h0, h1, m, pts, hp0, hp1, hm, hsm⟩
              let q : Fin (m + 1) → ℝ := fun k => 1 - pts k.rev
              refine ⟨hc.comp (by fun_prop) h1t, fun t ht => hin _ (h1t t ht),
                by simp [h1], by simp [h0], m, q, by simp [q, hp1], by simp [q, hp0],
                fun i j hij => sub_lt_sub_left (hm (Fin.rev_lt_rev.mpr hij)) 1, fun j t ht => ?_⟩
              have hmaps : Set.MapsTo (fun τ : ℝ => 1 - τ) (Set.Icc (q j.castSucc) (q j.succ))
                  (Set.Icc (pts j.rev.castSucc) (pts j.rev.succ)) := fun τ hτ => by
                dsimp [q] at hτ
                rw [Fin.rev_castSucc, Fin.rev_succ] at hτ
                constructor <;> linarith [hτ.1, hτ.2]
              exact (hsm j.rev (1 - t) (hmaps ht)).comp t
                (contDiff_const.sub contDiff_id).contDiffAt.contDiffWithinAt hmaps
            have h1a : 1 - a ∈ Set.Icc (0 : ℝ) 1 := ⟨by linarith, by linarith [ha.1]⟩
            have htail := isDiscPWCurve_subsegment hrev_pw h1a
            have hend : γ (1 - (1 - a)) = γ a := by ring_nf
            rw [discDist_comm]
            refine (show discDist u z (γ a) ≤ discLength u (fun t => γ (1 - (1 - a) * t)) from by have h0 := discDist_le_discLength (u := u) htail; simpa [hend] using h0).trans ?_
            rw [discLength_subsegment hrev_pw h1a]
            rcases discPWCurve_piece_deriv hγ with ⟨S, _, hS, _, _, _, _, hdiff⟩
            let S' : Set ℝ := (fun t : ℝ => 1 - t) ⁻¹' S
            have hS' : S'.Finite := hS.preimage fun p _ q _ h => by linarith
            have hae : ∀ᵐ t ∂MeasureTheory.volume, t ∈ Set.uIoc (0 : ℝ) (1 - a) →
                Real.exp (u (γ (1 - t))) * ‖deriv (fun τ => γ (1 - τ)) t‖ =
                  Real.exp (u (γ (1 - t))) * ‖deriv γ (1 - t)‖ := by
              have hc : ∀ᵐ t ∂MeasureTheory.volume, t ∉ S' := by
                rw [MeasureTheory.ae_iff]; simpa using hS'.measure_zero _
              filter_upwards [hc] with t htS htI
              rw [Set.uIoc_of_le h1a.1] at htI
              have h1d : HasDerivAt (fun τ : ℝ => 1 - τ) (-1 : ℝ) t := by
                exact ((hasDerivAt_const t (1 : ℝ)).sub (hasDerivAt_id t)).congr_deriv (by ring)
              have hd : HasDerivAt (fun τ => γ (1 - τ)) ((-1 : ℝ) • deriv γ (1 - t)) t :=
                (hdiff (1 - t) ⟨by linarith [htI.2, ha.1], by linarith [htI.1]⟩ htS).1.scomp t h1d
              rw [hd.deriv, neg_one_smul, norm_neg]
            rw [intervalIntegral.integral_congr_ae hae,
                intervalIntegral.integral_comp_sub_left
                  (fun τ => Real.exp (u (γ τ)) * ‖deriv γ τ‖) 1]
            have hsplit := intervalIntegral.integral_add_adjacent_intervals
              (discPWCurve_speed_integrable hu hγ (by simp : (0 : ℝ) ∈ _) ha)
              (discPWCurve_speed_integrable hu hγ ha (by simp : (1 : ℝ) ∈ _))
            have h1a' : 1 - (1 - a) = a := by ring
            have h10' : 1 - (0 : ℝ) = 1 := by ring
            rw [h1a', h10']
            dsimp [Lfn] at hLa ⊢
            linarith
        rcases Set.mem_iUnion₂.mp (hGcov hγa_s) with ⟨w, hwG, hwγa⟩
        refine ⟨w, hGfin.mem_toFinset.mpr hwG, ?_⟩
        have htri := discDist_triangle hu (hGsub hwG).1 hγa_s.1 hz.1
        have hsr : rStar - δ / 3 ≤ s := le_max_right _ _
        have hL1lt : Lfn 1 < rStar + δ / 3 := by
          simpa [Lfn, discLength] using hγl
        linarith [hwγa.2]
  have hrStar_good : rStar ∈ good := by
    refine ⟨⟨hrStar_nonneg, hrStar_le⟩, fun s hs => ?_⟩
    rcases eq_or_lt_of_le hs.2 with rfl | hslt
    · exact hrStar_compact
    · exact hlt_compact s hs.1 hslt
  rcases eq_or_lt_of_le hrStar_le with hEq | hltR
  · rwa [← hEq]
  · exfalso
    have hloc : ∀ x : ℂ, ∃ ε : ℝ, x ∈ discClosedBall u rStar →
        0 < ε ∧ IsCompact {z ∈ unitDisc | discDist u x z ≤ ε} := fun x => by
      by_cases hx : x ∈ discClosedBall u rStar
      · rcases exists_compact_small_discBall hu hx.1 with ⟨ε, h1, h2⟩
        exact ⟨ε, fun _ => ⟨h1, h2⟩⟩
      · exact ⟨1, fun h => False.elim (hx h)⟩
    choose εx hεx using hloc
    have hεx_pos : ∀ x (hx : x ∈ discClosedBall u rStar), 0 < εx x := fun x hx => (hεx x hx).1
    have hεx_comp : ∀ x (hx : x ∈ discClosedBall u rStar),
        IsCompact {z ∈ unitDisc | discDist u x z ≤ εx x} := fun x hx => (hεx x hx).2
    have hopen : ∀ x ∈ discClosedBall u rStar,
        IsOpen {z ∈ unitDisc | discDist u x z < εx x / 2} := fun x hx =>
      (continuousOn_discDist hu hx.1).isOpen_inter_preimage isOpen_unitDisc isOpen_Iio
    have hcov : discClosedBall u rStar ⊆ ⋃ x ∈ discClosedBall u rStar,
        {z ∈ unitDisc | discDist u x z < εx x / 2} := fun x hx =>
      Set.mem_biUnion hx ⟨hx.1, by rw [discDist_self hx.1]; linarith [hεx_pos x hx]⟩
    rcases hrStar_compact.elim_finite_subcover_image hopen hcov
      with ⟨G, hGsub, hGfin, hGcov⟩
    have hGne : G.Nonempty := by
      have h0in : (0 : ℂ) ∈ discClosedBall u rStar :=
        ⟨zero_mem_unitDisc, by rw [discDist_self zero_mem_unitDisc]; exact hrStar_nonneg⟩
      rcases Set.mem_iUnion₂.mp (hGcov h0in) with ⟨x, hxG, _⟩
      exact ⟨x, hxG⟩
    let F : Finset {x // x ∈ discClosedBall u rStar} :=
      hGfin.toFinset.attach.map
        ⟨fun p => ⟨p.1, hGsub (hGfin.mem_toFinset.mp p.2)⟩, fun a b h =>
          Subtype.ext (by simpa using congr_arg Subtype.val h)⟩
    have hFne : F.Nonempty := by
      rcases hGne with ⟨x, hxG⟩
      exact ⟨⟨x, hGsub hxG⟩, Finset.mem_map.mpr
        ⟨⟨x, hGfin.mem_toFinset.mpr hxG⟩, Finset.mem_attach _ _, rfl⟩⟩
    let η₀ : ℝ := (F.image fun p => εx p.1 / 2).min' (hFne.image _)
    have hη₀_pos : 0 < η₀ := by
      rcases Finset.mem_image.mp ((F.image fun p => εx p.1 / 2).min'_mem (hFne.image _))
        with ⟨p, _, hp⟩
      have : η₀ = εx p.1 / 2 := hp.symm; linarith [hεx_pos p.1 p.2]
    let η : ℝ := min (R - rStar) (η₀ / 2)
    have hη_pos : 0 < η := lt_min (sub_pos.mpr hltR) (half_pos hη₀_pos)
    let Kbig : Set ℂ := ⋃ p ∈ F, {z ∈ unitDisc | discDist u p.1 z ≤ εx p.1}
    have hKbig_comp : IsCompact Kbig :=
      F.finite_toSet.isCompact_biUnion fun p _ => hεx_comp p.1 p.2
    have hsub_big : ∀ s : ℝ, rStar < s → s ≤ rStar + η → discClosedBall u s ⊆ Kbig := by
      intro s _ hs z hz
      by_cases hzr : discDist u 0 z ≤ rStar
      · rcases Set.mem_iUnion₂.mp (hGcov ⟨hz.1, hzr⟩) with ⟨x, hxG, hxz⟩
        let p : {x // x ∈ discClosedBall u rStar} := ⟨x, hGsub hxG⟩
        have hpF : p ∈ F := Finset.mem_map.mpr
          ⟨⟨x, hGfin.mem_toFinset.mpr hxG⟩, Finset.mem_attach _ _, rfl⟩
        exact Set.mem_biUnion hpF ⟨hz.1, le_of_lt (lt_trans hxz.2 (by linarith [hεx_pos p.1 p.2]))⟩
      · have hgt : rStar < discDist u 0 z := lt_of_not_ge hzr
        rcases exists_discPWCurve_lt (u := u) zero_mem_unitDisc hz.1
          (show 0 < rStar + η₀ - discDist u 0 z by
            have : η ≤ η₀ / 2 := min_le_right _ _; linarith [hz.2]) with ⟨γ, hγ, hγl⟩
        let Lfn : ℝ → ℝ := fun a => ∫ t in (0 : ℝ)..a, Real.exp (u (γ t)) * ‖deriv γ t‖
        have hL_cont : ContinuousOn Lfn (Set.Icc 0 1) :=
          (intervalIntegral.continuousOn_primitive_interval'
            (discPWCurve_speed_integrable hu hγ (by simp : (0 : ℝ) ∈ _) (by simp : (1 : ℝ) ∈ _))
            Set.left_mem_uIcc).mono
            (by rw [Set.uIcc_of_le zero_le_one])
        have hL1 : rStar ≤ Lfn 1 := hgt.le.trans (discDist_le_discLength hγ)
        rcases intermediate_value_Icc zero_le_one hL_cont
          ⟨by simp [Lfn, hrStar_nonneg], hL1⟩ with ⟨a, ha, hLa⟩
        have hγa : γ a ∈ discClosedBall u rStar := ⟨hγ.2.1 a ha,
          (discDist_le_discLength (isDiscPWCurve_subsegment hγ ha)).trans
            (by rw [discLength_subsegment hγ ha]; exact hLa.le)⟩
        have hrem : discDist u (γ a) z ≤ Lfn 1 - rStar := by
          have hrev_pw : IsDiscPWCurve (fun t => γ (1 - t)) z 0 := by
            have h1t : ∀ t ∈ Set.Icc (0 : ℝ) 1, 1 - t ∈ Set.Icc (0 : ℝ) 1 :=
              fun t ht => ⟨by linarith [ht.2], by linarith [ht.1]⟩
            rcases hγ with ⟨hc, hin, h0, h1, m, pts, hp0, hp1, hm, hsm⟩
            let q : Fin (m + 1) → ℝ := fun k => 1 - pts k.rev
            refine ⟨hc.comp (by fun_prop) h1t, fun t ht => hin _ (h1t t ht),
              by simp [h1], by simp [h0], m, q, by simp [q, hp1], by simp [q, hp0],
              fun i j hij => sub_lt_sub_left (hm (Fin.rev_lt_rev.mpr hij)) 1, fun j t ht => ?_⟩
            have hmaps : Set.MapsTo (fun τ : ℝ => 1 - τ) (Set.Icc (q j.castSucc) (q j.succ))
                (Set.Icc (pts j.rev.castSucc) (pts j.rev.succ)) := fun τ hτ => by
              dsimp [q] at hτ; rw [Fin.rev_castSucc, Fin.rev_succ] at hτ
              constructor <;> linarith [hτ.1, hτ.2]
            exact (hsm j.rev (1 - t) (hmaps ht)).comp t
              (contDiff_const.sub contDiff_id).contDiffAt.contDiffWithinAt hmaps
          have h1a : 1 - a ∈ Set.Icc (0 : ℝ) 1 := ⟨by linarith [ha.2], by linarith [ha.1]⟩
          have htail := isDiscPWCurve_subsegment hrev_pw h1a
          have hend : γ (1 - (1 - a)) = γ a := by ring_nf
          rw [discDist_comm]
          refine (show discDist u z (γ a) ≤ discLength u (fun t => γ (1 - (1 - a) * t)) from by have h0 := discDist_le_discLength (u := u) htail; simpa [hend] using h0).trans ?_
          rw [discLength_subsegment hrev_pw h1a]
          rcases discPWCurve_piece_deriv hγ with ⟨S, _, hS, _, _, _, _, hdiff⟩
          let S' : Set ℝ := (fun t : ℝ => 1 - t) ⁻¹' S
          have hS' : S'.Finite := hS.preimage fun p _ q _ h => by linarith
          have hae : ∀ᵐ t ∂MeasureTheory.volume, t ∈ Set.uIoc (0 : ℝ) (1 - a) →
              Real.exp (u (γ (1 - t))) * ‖deriv (fun τ => γ (1 - τ)) t‖ =
                Real.exp (u (γ (1 - t))) * ‖deriv γ (1 - t)‖ := by
            have hc : ∀ᵐ t ∂MeasureTheory.volume, t ∉ S' := by
              rw [MeasureTheory.ae_iff]; simpa using hS'.measure_zero _
            filter_upwards [hc] with t htS htI
            rw [Set.uIoc_of_le h1a.1] at htI
            have h1d : HasDerivAt (fun τ : ℝ => 1 - τ) (-1 : ℝ) t := by
              exact ((hasDerivAt_const t (1 : ℝ)).sub (hasDerivAt_id t)).congr_deriv (by ring)
            have hd : HasDerivAt (fun τ => γ (1 - τ)) ((-1 : ℝ) • deriv γ (1 - t)) t :=
              (hdiff (1 - t) ⟨by linarith [htI.2, ha.1], by linarith [htI.1]⟩ htS).1.scomp t h1d
            rw [hd.deriv, neg_one_smul, norm_neg]
          rw [intervalIntegral.integral_congr_ae hae,
              intervalIntegral.integral_comp_sub_left
                (fun τ => Real.exp (u (γ τ)) * ‖deriv γ τ‖) 1]
          have hsplit := intervalIntegral.integral_add_adjacent_intervals
            (discPWCurve_speed_integrable hu hγ (by simp : (0 : ℝ) ∈ _) ha)
            (discPWCurve_speed_integrable hu hγ ha (by simp : (1 : ℝ) ∈ _))
          have h1a' : 1 - (1 - a) = a := by ring
          have h10' : 1 - (0 : ℝ) = 1 := by ring
          rw [h1a', h10']; dsimp [Lfn] at hLa ⊢; linarith
        rcases Set.mem_iUnion₂.mp (hGcov hγa) with ⟨x, hxG, hxγa⟩
        let p : {x // x ∈ discClosedBall u rStar} := ⟨x, hGsub hxG⟩
        have hpF : p ∈ F := Finset.mem_map.mpr
          ⟨⟨x, hGfin.mem_toFinset.mpr hxG⟩, Finset.mem_attach _ _, rfl⟩
        have hη₀_le : η₀ ≤ εx p.1 / 2 :=
          Finset.min'_le _ _ (Finset.mem_image.mpr ⟨p, hpF, rfl⟩)
        refine Set.mem_biUnion hpF ⟨hz.1, ?_⟩
        have htri := discDist_triangle hu p.2.1 hγa.1 hz.1
        have hL1lt : Lfn 1 < rStar + η₀ := by simpa [Lfn, discLength] using hγl
        linarith [hxγa.2]
    have hgood_ext : rStar + η ∈ good := by
      refine ⟨⟨by linarith, by have : η ≤ R - rStar := min_le_left _ _; linarith⟩, fun s hs => ?_⟩
      by_cases hle : s ≤ rStar
      · exact hrStar_good.2 s ⟨hs.1, hle⟩
      · have hsubK := hsub_big s (lt_of_not_ge hle) hs.2
        have hKsub : Kbig ⊆ unitDisc := fun z hz => by
          rcases Set.mem_iUnion₂.mp hz with ⟨p, _, hpz⟩; exact hpz.1
        refine hKbig_comp.of_isClosed_subset ?_ hsubK
        have heq : discClosedBall u s = {z ∈ Kbig | discDist u 0 z ≤ s} := by
          ext z; exact ⟨fun h => ⟨hsubK h, h.2⟩, fun h => ⟨hKsub h.1, h.2⟩⟩
        rw [heq]
        exact ((continuousOn_discDist hu zero_mem_unitDisc).mono hKsub).preimage_isClosed_of_isClosed
          hKbig_comp.isClosed isClosed_Iic
    exact not_lt_of_ge (le_csSup hbdd hgood_ext) (by linarith)

/-! ### Section 5: Direct-method minimizing C^2 geodesic on the unit disc -/

noncomputable def gradU (u : ℂ → ℝ) (z : ℂ) : ℂ :=
  (fderiv ℝ u z 1 : ℂ) + (fderiv ℝ u z Complex.I : ℂ) * Complex.I

lemma inner_gradU (u : ℂ → ℝ) (z w : ℂ) :
    @inner ℝ ℂ _ (gradU u z) w = fderiv ℝ u z w := by
  rw [fderiv_complex_decomp w]
  simp only [Complex.inner, gradU, Complex.mul_re, Complex.mul_im, Complex.add_re, Complex.add_im,
    Complex.ofReal_re, Complex.ofReal_im, Complex.I_re, Complex.I_im, Complex.conj_re,
    Complex.conj_im]
  ring

lemma smoothOrder_add_one_le : smoothOrder + 1 ≤ smoothOrder := by
  unfold smoothOrder
  change ((⊤ : ℕ∞) : WithTop ℕ∞) + ((1 : ℕ∞) : WithTop ℕ∞) ≤ ((⊤ : ℕ∞) : WithTop ℕ∞)
  rw [← WithTop.coe_add]; exact WithTop.coe_le_coe.mpr le_top

lemma contDiffOn_gradU {u : ℂ → ℝ} (hu : ContDiffOn ℝ smoothOrder u unitDisc) :
    ContDiffOn ℝ smoothOrder (gradU u) unitDisc := by
  have hfd : ContDiffOn ℝ smoothOrder (fderiv ℝ u) unitDisc :=
    hu.fderiv_of_isOpen (m := smoothOrder) isOpen_unitDisc smoothOrder_add_one_le
  have h1 : ContDiffOn ℝ smoothOrder (fun z => fderiv ℝ u z 1) unitDisc :=
    hfd.clm_apply contDiffOn_const
  have hI : ContDiffOn ℝ smoothOrder (fun z => fderiv ℝ u z Complex.I) unitDisc :=
    hfd.clm_apply contDiffOn_const
  exact (Complex.ofRealCLM.contDiff.comp_contDiffOn h1).add
    ((Complex.ofRealCLM.contDiff.comp_contDiffOn hI).mul contDiffOn_const)

lemma hasDerivAt_u_comp {u : ℂ → ℝ} (hu : ContDiffOn ℝ smoothOrder u unitDisc)
    {γ : ℝ → ℂ} {v : ℂ} {t : ℝ} (hin : γ t ∈ unitDisc) (hγ : HasDerivAt γ v t) :
    HasDerivAt (fun τ => u (γ τ)) (@inner ℝ ℂ _ (gradU u (γ t)) v) t := by
  rw [inner_gradU]
  have hdu : DifferentiableAt ℝ u (γ t) :=
    (hu.contDiffAt (isOpen_unitDisc.mem_nhds hin)).differentiableAt (by simp [smoothOrder] : smoothOrder ≠ 0)
  exact hdu.hasFDerivAt.comp_hasDerivAt t hγ

lemma hasDerivWithinAt_u_comp {u : ℂ → ℝ} (hu : ContDiffOn ℝ smoothOrder u unitDisc)
    {γ : ℝ → ℂ} {v : ℂ} {s : Set ℝ} {t : ℝ} (hin : γ t ∈ unitDisc)
    (hγ : HasDerivWithinAt γ v s t) :
    HasDerivWithinAt (fun τ => u (γ τ)) (@inner ℝ ℂ _ (gradU u (γ t)) v) s t := by
  rw [inner_gradU]
  have hdu : DifferentiableAt ℝ u (γ t) :=
    (hu.contDiffAt (isOpen_unitDisc.mem_nhds hin)).differentiableAt (by simp [smoothOrder] : smoothOrder ≠ 0)
  exact hdu.hasFDerivAt.comp_hasDerivWithinAt t hγ

lemma exists_weak_subseq_hilbert {H : Type*} [NormedAddCommGroup H]
    [InnerProductSpace ℝ H] [CompleteSpace H]
    (hsep : ∃ D : Set H, D.Countable ∧ Dense D)
    {x : ℕ → H} {C : ℝ} (hC : 0 ≤ C) (hx : ∀ k : ℕ, ‖x k‖ ≤ C) :
    ∃ (ψ : ℕ → ℕ) (y : H), StrictMono ψ ∧
      (∀ z : H, Filter.Tendsto (fun k => @inner ℝ H _ (x (ψ k)) z)
        Filter.atTop (nhds (@inner ℝ H _ y z))) ∧ ‖y‖ ≤ C := by
  rcases hsep with ⟨D, hD_cnt, hD_dense⟩
  have hD_ne : D.Nonempty := hD_dense.nonempty
  rcases hD_cnt.exists_eq_range hD_ne with ⟨d, rfl⟩
  have hstep : ∀ (j : ℕ) (A : Set ℕ), A.Infinite →
      ∃ (B : Set ℕ) (ℓ : ℝ), B ⊆ A ∧ B.Infinite ∧
        ∀ ε : ℝ, 0 < ε → ∃ N : ℕ, ∀ m ∈ B, N ≤ m →
          |@inner ℝ H _ (x m) (d j) - ℓ| < ε := by
    intro j A hA
    let enum : ℕ → ℕ := fun n =>
      Nat.rec (Classical.choose (hA.exists_gt 0))
        (fun _ prev => Classical.choose (hA.exists_gt prev)) n
    have henum_mem : ∀ n : ℕ, enum n ∈ A := fun n => by
      cases n with
      | zero => exact (Classical.choose_spec (hA.exists_gt 0)).1
      | succ k => exact (Classical.choose_spec (hA.exists_gt (enum k))).1
    have henum_mono : StrictMono enum := strictMono_nat_of_lt_succ fun k =>
      (Classical.choose_spec (hA.exists_gt (enum k))).2
    let R : ℝ := C * ‖d j‖
    have hmem : ∀ n : ℕ, @inner ℝ H _ (x (enum n)) (d j) ∈ Set.Icc (-R) R := fun n => by
      exact abs_le.mp <| (abs_real_inner_le_norm _ _).trans
        (mul_le_mul_of_nonneg_right (hx (enum n)) (norm_nonneg _))
    rcases isCompact_Icc.tendsto_subseq hmem with ⟨ℓ, _, α, hα, htend⟩
    let B : Set ℕ := Set.range (enum ∘ α)
    have hB_sub : B ⊆ A := by rintro _ ⟨n, rfl⟩; exact henum_mem (α n)
    have hB_inf : B.Infinite :=
      Set.infinite_range_of_injective (henum_mono.comp hα).injective
    refine ⟨B, ℓ, hB_sub, hB_inf, fun ε hε => ?_⟩
    rcases Metric.tendsto_atTop.mp htend ε hε with ⟨K, hK⟩
    refine ⟨enum (α K), ?_⟩
    rintro _ ⟨n, rfl⟩ hle
    have hKn : K ≤ n := (henum_mono.comp hα).le_iff_le.mp hle
    simpa [Real.dist_eq] using hK n hKn
  choose nextB nextL hB_sub hB_inf hB_conv using hstep
  let seqB : ℕ → {A : Set ℕ // A.Infinite} := fun j =>
    Nat.rec ⟨Set.univ, Set.infinite_univ⟩
      (fun i p => ⟨nextB i p.1 p.2, hB_inf i p.1 p.2⟩) j
  have hseq_sub : ∀ {i j : ℕ}, i ≤ j → (seqB j).1 ⊆ (seqB i).1 := by
    intro i j hij; induction hij with
    | refl => exact Set.Subset.rfl
    | @step k _ ih => exact (hB_sub k (seqB k).1 (seqB k).2).trans ih
  let ψ : ℕ → ℕ := fun k =>
    Nat.rec (Classical.choose ((seqB 1).2.exists_gt 0))
      (fun j prev => Classical.choose ((seqB (j + 2)).2.exists_gt prev)) k
  have hψ_mem : ∀ k : ℕ, ψ k ∈ (seqB (k + 1)).1 := fun k => by
    cases k with
    | zero => exact (Classical.choose_spec ((seqB 1).2.exists_gt 0)).1
    | succ j => exact (Classical.choose_spec ((seqB (j + 2)).2.exists_gt (ψ j))).1
  have hψ_mono : StrictMono ψ := strictMono_nat_of_lt_succ fun j =>
    (Classical.choose_spec ((seqB (j + 2)).2.exists_gt (ψ j))).2
  have hd_tend : ∀ j : ℕ, Filter.Tendsto (fun k => @inner ℝ H _ (x (ψ k)) (d j))
      Filter.atTop (nhds (nextL j (seqB j).1 (seqB j).2)) := by
    intro j
    rw [Metric.tendsto_atTop]
    intro ε hε
    rcases hB_conv j (seqB j).1 (seqB j).2 ε hε with ⟨N, hN⟩
    refine ⟨max j N, fun k hk => ?_⟩
    have hmem : ψ k ∈ (seqB (j + 1)).1 :=
      hseq_sub (Nat.succ_le_succ ((le_max_left j N).trans hk)) (hψ_mem k)
    have hge : N ≤ ψ k := ((le_max_right j N).trans hk).trans (hψ_mono.id_le k)
    simpa [Real.dist_eq] using hN (ψ k) hmem hge
  have hall_conv : ∀ z : H, ∃ ℓ : ℝ,
      Filter.Tendsto (fun k => @inner ℝ H _ (x (ψ k)) z) Filter.atTop (nhds ℓ) := by
    intro z
    refine cauchySeq_tendsto_of_complete (Metric.cauchySeq_iff.mpr fun ε hε => ?_)
    have hδ : 0 < ε / (3 * (C + 1)) := by positivity
    rcases Metric.mem_closure_iff.mp (hD_dense z) (ε / (3 * (C + 1))) hδ
      with ⟨_, ⟨j, rfl⟩, hzd⟩
    rw [dist_eq_norm] at hzd
    rcases Metric.cauchySeq_iff.mp (hd_tend j).cauchySeq (ε / 3) (by positivity) with ⟨N, hN⟩
    refine ⟨N, fun m hm n hn => ?_⟩
    have hbd : ∀ k : ℕ, |@inner ℝ H _ (x (ψ k)) (z - d j)| < ε / 3 := fun k => by
      calc |@inner ℝ H _ (x (ψ k)) (z - d j)|
          ≤ ‖x (ψ k)‖ * ‖z - d j‖ := abs_real_inner_le_norm _ _
        _ ≤ C * ‖z - d j‖ := mul_le_mul_of_nonneg_right (hx (ψ k)) (norm_nonneg _)
        _ ≤ (C + 1) * ‖z - d j‖ := mul_le_mul_of_nonneg_right (by linarith) (norm_nonneg _)
        _ < (C + 1) * (ε / (3 * (C + 1))) := mul_lt_mul_of_pos_left hzd (by positivity)
        _ = ε / 3 := by field_simp
    have h1 := hbd m
    have h2 := hbd n
    have h3 : |@inner ℝ H _ (x (ψ m)) (d j) - @inner ℝ H _ (x (ψ n)) (d j)| < ε / 3 := by
      simpa [Real.dist_eq] using hN m hm n hn
    simp only [inner_sub_right] at h1 h2
    rw [abs_lt] at h1 h2 h3
    rw [Real.dist_eq, abs_lt]
    constructor <;> linarith
  choose ℓ hℓ using hall_conv
  let lin : H →ₗ[ℝ] ℝ :=
    { toFun := ℓ
      map_add' := fun z w => tendsto_nhds_unique (hℓ (z + w)) <| by
        simpa only [inner_add_right] using (hℓ z).add (hℓ w)
      map_smul' := fun r z => tendsto_nhds_unique (hℓ (r • z)) <| by
        have ht := (hℓ z).const_mul r
        simpa only [real_inner_smul_right, RingHom.id_apply, smul_eq_mul] using ht }
  have hℓ_bd : ∀ z : H, |lin z| ≤ C * ‖z‖ := fun z =>
    le_of_tendsto (hℓ z).abs (Filter.Eventually.of_forall fun k =>
      (abs_real_inner_le_norm _ _).trans
        (mul_le_mul_of_nonneg_right (hx (ψ k)) (norm_nonneg _)))
  let L : StrongDual ℝ H := lin.mkContinuous C hℓ_bd
  let y : H := (InnerProductSpace.toDual ℝ H).symm L
  have hyz : ∀ z : H, @inner ℝ H _ y z = ℓ z := fun z => by
    change InnerProductSpace.toDual ℝ H y z = ℓ z
    simp [y, L, lin]
  refine ⟨ψ, y, hψ_mono, fun z => by rw [hyz z]; exact hℓ z, ?_⟩
  have hyn : ‖y‖ = ‖L‖ := (InnerProductSpace.toDual ℝ H).symm.norm_map L
  rw [hyn]; exact lin.mkContinuous_norm_le hC hℓ_bd

lemma reparam_discPWCurve {u : ℂ → ℝ} (hu : ContinuousOn u unitDisc)
    {zStar : ℂ} {L ε : ℝ} (hL : 0 < L) (hε : 0 < ε)
    {γ : ℝ → ℂ} (hγ : IsDiscPWCurve γ 0 zStar) (hlen : discLength u γ < L + ε) :
    ∃ (η w : ℝ → ℂ),
      ContinuousOn η (Set.Icc 0 L) ∧ η 0 = 0 ∧ η L = zStar ∧
      (∀ r ∈ Set.Icc 0 L, η r ∈ discClosedBall u (L + ε)) ∧
      MeasureTheory.AEStronglyMeasurable w (MeasureTheory.volume.restrict (Set.Icc 0 L)) ∧
      (∀ r ∈ Set.Icc 0 L, Real.exp (u (η r)) * ‖w r‖ ≤ (L + 2 * ε) / L) ∧
      (∀ r ∈ Set.Icc 0 L, η r = ∫ τ in (0 : ℝ)..r, w τ) := by
  let spd : ℝ → ℝ := fun t => Real.exp (u (γ t)) * ‖deriv γ t‖
  let Lγ : ℝ := discLength u γ
  have hLγ0 : 0 ≤ Lγ := discLength_nonneg
  have hden : 0 < Lγ + ε := by linarith
  let c : ℝ := L / (Lγ + ε)
  have hc_pos : 0 < c := div_pos hL hden
  let α : ℝ → ℝ := fun t => c * ∫ τ in (0 : ℝ)..t, (spd τ + ε)
  rcases discPWCurve_piece_deriv hγ with ⟨S, M, hS, hM, h0S, h1S, hbdd, hdiff⟩
  have hint_spd : ∀ a ∈ Set.Icc (0 : ℝ) 1, ∀ b ∈ Set.Icc (0 : ℝ) 1,
      IntervalIntegrable (fun τ => spd τ + ε) MeasureTheory.volume a b := fun a ha b hb =>
    (discPWCurve_speed_integrable hu hγ ha hb).add intervalIntegrable_const
  have hα0 : α 0 = 0 := by simp [α]
  have hα1 : α 1 = L := by
    dsimp [α]
    rw [intervalIntegral.integral_add (discPWCurve_speed_integrable hu hγ (by simp) (by simp))
      intervalIntegrable_const]
    have : ∫ τ in (0 : ℝ)..1, spd τ = Lγ := rfl
    rw [this]; simp [c]; field_simp
  have hα_cont : ContinuousOn α (Set.Icc 0 1) := by
    refine continuousOn_const.mul ?_
    exact (intervalIntegral.continuousOn_primitive_interval'
      (hint_spd 0 (by simp) 1 (by simp)) Set.left_mem_uIcc).mono
      (by rw [Set.uIcc_of_le zero_le_one])
  have hα_diff_lb : ∀ t₁ ∈ Set.Icc (0 : ℝ) 1, ∀ t₂ ∈ Set.Icc (0 : ℝ) 1, t₁ ≤ t₂ →
      c * ε * (t₂ - t₁) ≤ α t₂ - α t₁ := by
    intro t₁ ht₁ t₂ ht₂ hle
    have hsplit : α t₂ - α t₁ = c * ∫ τ in t₁..t₂, (spd τ + ε) := by
      dsimp [α]
      rw [← mul_sub, ← intervalIntegral.integral_add_adjacent_intervals
        (hint_spd 0 (by simp) t₁ ht₁) (hint_spd t₁ ht₁ t₂ ht₂)]
      ring
    rw [hsplit]
    have hge : ε * (t₂ - t₁) ≤ ∫ τ in t₁..t₂, (spd τ + ε) := by
      calc ε * (t₂ - t₁) = ∫ _ in t₁..t₂, ε := by simp [mul_comm]
        _ ≤ ∫ τ in t₁..t₂, (spd τ + ε) :=
            intervalIntegral.integral_mono_on hle intervalIntegrable_const (hint_spd t₁ ht₁ t₂ ht₂)
              fun τ _ => by have : 0 ≤ spd τ := mul_nonneg (Real.exp_nonneg _) (norm_nonneg _); linarith
    calc c * ε * (t₂ - t₁) = c * (ε * (t₂ - t₁)) := by ring
      _ ≤ c * ∫ τ in t₁..t₂, (spd τ + ε) := mul_le_mul_of_nonneg_left hge hc_pos.le
  have hα_mono : StrictMonoOn α (Set.Icc 0 1) := fun t₁ ht₁ t₂ ht₂ hlt => by
    have := hα_diff_lb t₁ ht₁ t₂ ht₂ hlt.le
    have hpos : 0 < c * ε * (t₂ - t₁) := by positivity
    linarith
  have hα_surj : ∀ r ∈ Set.Icc 0 L, ∃ t ∈ Set.Icc (0 : ℝ) 1, α t = r := fun r hr =>
    intermediate_value_Icc zero_le_one hα_cont (by rwa [hα0, hα1])
  let β : ℝ → ℝ := fun r =>
    if hr : r ∈ Set.Icc 0 L then Classical.choose (hα_surj r hr) else 0
  have hβ_spec : ∀ r ∈ Set.Icc 0 L, β r ∈ Set.Icc (0 : ℝ) 1 ∧ α (β r) = r := fun r hr => by
    simp only [β, hr, ↓reduceDIte]; exact Classical.choose_spec (hα_surj r hr)
  have hβα : ∀ t ∈ Set.Icc (0 : ℝ) 1, β (α t) = t := fun t ht => by
    have hαt : α t ∈ Set.Icc 0 L :=
      ⟨hα0 ▸ hα_mono.monotoneOn (by simp) ht ht.1, hα1 ▸ hα_mono.monotoneOn ht (by simp) ht.2⟩
    exact hα_mono.injOn (hβ_spec (α t) hαt).1 ht (hβ_spec (α t) hαt).2
  have hβ0 : β 0 = 0 := by have h := hβα 0 (by simp); rwa [hα0] at h
  have hβL : β L = 1 := by have h := hβα 1 (by simp); rwa [hα1] at h
  have hβ_lip : ∀ r₁ ∈ Set.Icc 0 L, ∀ r₂ ∈ Set.Icc 0 L,
      |β r₂ - β r₁| ≤ (c * ε)⁻¹ * |r₂ - r₁| := by
    intro r₁ hr₁ r₂ hr₂
    have hce : 0 < c * ε := mul_pos hc_pos hε
    rcases le_total (β r₁) (β r₂) with hle | hle
    · have h := hα_diff_lb _ (hβ_spec r₁ hr₁).1 _ (hβ_spec r₂ hr₂).1 hle
      rw [(hβ_spec r₁ hr₁).2, (hβ_spec r₂ hr₂).2] at h
      rw [abs_of_nonneg (sub_nonneg.mpr hle), abs_of_nonneg (by nlinarith)]
      exact (le_inv_mul_iff₀ hce).mpr (by linarith)
    · have h := hα_diff_lb _ (hβ_spec r₂ hr₂).1 _ (hβ_spec r₁ hr₁).1 hle
      rw [(hβ_spec r₁ hr₁).2, (hβ_spec r₂ hr₂).2] at h
      rw [abs_sub_comm, abs_of_nonneg (sub_nonneg.mpr hle),
          abs_sub_comm r₂ r₁, abs_of_nonneg (by nlinarith)]
      exact (le_inv_mul_iff₀ hce).mpr (by linarith)
  have hβ_cont : ContinuousOn β (Set.Icc 0 L) := by
    intro r hr; rw [Metric.continuousWithinAt_iff]; intro δ hδ
    have hce : 0 < c * ε := mul_pos hc_pos hε
    refine ⟨c * ε * δ, by positivity, fun r' hr' hd => ?_⟩
    rw [Real.dist_eq] at hd ⊢
    calc |β r' - β r| ≤ (c * ε)⁻¹ * |r' - r| := hβ_lip r hr r' hr'
      _ < (c * ε)⁻¹ * (c * ε * δ) := mul_lt_mul_of_pos_left hd (inv_pos.mpr hce)
      _ = δ := inv_mul_cancel_left₀ hce.ne' δ
  let η : ℝ → ℂ := fun r => γ (β r)
  have hη_cont : ContinuousOn η (Set.Icc 0 L) :=
    hγ.1.comp hβ_cont fun r hr => (hβ_spec r hr).1
  have hη0 : η 0 = 0 := by simp [η, hβ0, hγ.2.2.1]
  have hηL : η L = zStar := by simp [η, hβL, hγ.2.2.2.1]
  have hη_ball : ∀ r ∈ Set.Icc 0 L, η r ∈ discClosedBall u (L + ε) := fun r hr => by
    have hbt := (hβ_spec r hr).1
    refine ⟨hγ.2.1 (β r) hbt, ?_⟩
    have hsub := isDiscPWCurve_subsegment hγ hbt
    calc discDist u 0 (γ (β r)) ≤ discLength u (fun t => γ (β r * t)) :=
          discDist_le_discLength hsub
      _ = ∫ τ in (0 : ℝ)..β r, spd τ := discLength_subsegment hγ hbt
      _ ≤ Lγ := by
          change _ ≤ ∫ τ in (0 : ℝ)..1, spd τ
          rw [← intervalIntegral.integral_add_adjacent_intervals
            (discPWCurve_speed_integrable hu hγ (by simp : (0 : ℝ) ∈ _) hbt)
            (discPWCurve_speed_integrable hu hγ hbt (by simp : (1 : ℝ) ∈ _))]
          have : 0 ≤ ∫ τ in β r..1, spd τ := intervalIntegral.integral_nonneg hbt.2
            fun _ _ => mul_nonneg (Real.exp_nonneg _) (norm_nonneg _)
          linarith
      _ ≤ L + ε := hlen.le
  let T : Set ℝ := α '' (S ∩ Set.Icc 0 1)
  have hT_fin : T.Finite := (hS.subset Set.inter_subset_left).image α
  have h0T : (0 : ℝ) ∈ T := ⟨0, ⟨h0S, by simp⟩, hα0⟩
  have hLT : L ∈ T := ⟨1, ⟨h1S, by simp⟩, hα1⟩
  have hcu : ContinuousOn (fun t => Real.exp (u (γ t))) (Set.Icc 0 1) :=
    Real.continuous_exp.comp_continuousOn (hu.comp hγ.1 hγ.2.1)
  have hη_reg : ∀ r ∈ Set.Icc 0 L, r ∉ T →
      HasDerivAt η ((c * (spd (β r) + ε))⁻¹ • deriv γ (β r)) r ∧
      ContinuousAt (deriv η) r ∧
      Real.exp (u (η r)) * ‖deriv η r‖ ≤ (L + 2 * ε) / L ∧
      ‖deriv η r‖ ≤ (c * ε)⁻¹ * M := by
    intro r hr hrT
    have hr_oo : r ∈ Set.Ioo 0 L :=
      ⟨lt_of_le_of_ne hr.1 fun h => hrT (h ▸ h0T),
       lt_of_le_of_ne hr.2 fun h => hrT (h.symm ▸ hLT)⟩
    have hbt := (hβ_spec r hr).1
    have hbtS : β r ∉ S := fun hs => hrT ⟨β r, ⟨hs, hbt⟩, (hβ_spec r hr).2⟩
    have hbt_oo : β r ∈ Set.Ioo (0 : ℝ) 1 :=
      ⟨lt_of_le_of_ne hbt.1 fun h => hbtS (h ▸ h0S),
       lt_of_le_of_ne hbt.2 fun h => hbtS (h.symm ▸ h1S)⟩
    have hα_deriv : ∀ t ∈ Set.Ioo (0 : ℝ) 1, t ∉ S → HasDerivAt α (c * (spd t + ε)) t := by
      intro t ht htS
      have hca : ContinuousAt (fun τ => spd τ + ε) t :=
        ((hcu.continuousAt (Icc_mem_nhds ht.1 ht.2)).mul
          (hdiff t (Set.Ioo_subset_Icc_self ht) htS).2.norm).add continuousAt_const
      have hmeas : StronglyMeasurableAtFilter (fun τ => spd τ + ε)
          (nhds t) MeasureTheory.volume :=
        ⟨Set.Ioo 0 1, isOpen_Ioo.mem_nhds ht,
          (hint_spd 0 (by simp) 1 (by simp)).1.aestronglyMeasurable.mono_set Set.Ioo_subset_Ioc_self⟩
      exact (intervalIntegral.integral_hasDerivAt_right
        (hint_spd 0 (by simp) t (Set.Ioo_subset_Icc_self ht)) hmeas hca).const_mul c
    have hβ_deriv_at : ∀ q ∈ Set.Ioo 0 L, q ∉ T →
        HasDerivAt β (c * (spd (β q) + ε))⁻¹ q := by
      intro q hq hqT
      have hbq := (hβ_spec q (Set.Ioo_subset_Icc_self hq)).1
      have hbqS : β q ∉ S := fun hs => hqT ⟨β q, ⟨hs, hbq⟩,
        (hβ_spec q (Set.Ioo_subset_Icc_self hq)).2⟩
      have hbq_oo : β q ∈ Set.Ioo (0 : ℝ) 1 :=
        ⟨lt_of_le_of_ne hbq.1 fun h => hbqS (h ▸ h0S),
         lt_of_le_of_ne hbq.2 fun h => hbqS (h.symm ▸ h1S)⟩
      have hspd0 : 0 ≤ spd (β q) := mul_nonneg (Real.exp_nonneg _) (norm_nonneg _)
      have hd_ne : c * (spd (β q) + ε) ≠ 0 := by positivity
      have hca_β : ContinuousAt β q := hβ_cont.continuousAt (Icc_mem_nhds hq.1 hq.2)
      have hev_left : ∀ᶠ y in nhds q, α (β y) = y := by
        filter_upwards [isOpen_Ioo.mem_nhds hq] with y hy
        exact (hβ_spec y (Set.Ioo_subset_Icc_self hy)).2
      exact HasDerivAt.of_local_left_inverse hca_β (hα_deriv (β q) hbq_oo hbqS) hd_ne hev_left
    have hη_hd : ∀ q ∈ Set.Ioo 0 L, q ∉ T →
        HasDerivAt η ((c * (spd (β q) + ε))⁻¹ • deriv γ (β q)) q := by
      intro q hq hqT
      have hbq := (hβ_spec q (Set.Ioo_subset_Icc_self hq)).1
      have hbqS : β q ∉ S := fun hs => hqT ⟨β q, ⟨hs, hbq⟩,
        (hβ_spec q (Set.Ioo_subset_Icc_self hq)).2⟩
      exact (hdiff (β q) hbq hbqS).1.scomp q (hβ_deriv_at q hq hqT)
    have hrd := hη_hd r hr_oo hrT
    have hopen_good : Set.Ioo 0 L \ T ∈ nhds r :=
      Filter.inter_mem (isOpen_Ioo.mem_nhds hr_oo) (hT_fin.isClosed.isOpen_compl.mem_nhds hrT)
    have hev_d : deriv η =ᶠ[nhds r]
        fun q => (c * (spd (β q) + ε))⁻¹ • deriv γ (β q) := by
      filter_upwards [hopen_good] with q ⟨hq, hqT⟩
      exact (hη_hd q hq hqT).deriv
    have hca_β : ContinuousAt β r := hβ_cont.continuousAt (Icc_mem_nhds hr_oo.1 hr_oo.2)
    have hca_dg : ContinuousAt (fun q => deriv γ (β q)) r :=
      ContinuousAt.comp (hdiff (β r) hbt hbtS).2 hca_β
    have hca_spd : ContinuousAt (fun q => spd (β q)) r :=
      (ContinuousAt.comp (hcu.continuousAt (Icc_mem_nhds hbt_oo.1 hbt_oo.2)) hca_β).mul
        hca_dg.norm
    have hspd0 : 0 ≤ spd (β r) := mul_nonneg (Real.exp_nonneg _) (norm_nonneg _)
    have hca_rhs : ContinuousAt (fun q => (c * (spd (β q) + ε))⁻¹ • deriv γ (β q)) r :=
      ((continuousAt_const.mul (hca_spd.add continuousAt_const)).inv₀ (ne_of_gt (mul_pos hc_pos (add_pos_of_nonneg_of_pos hspd0 hε)))).smul hca_dg
    have hbd1 : Real.exp (u (η r)) * ‖deriv η r‖ ≤ (L + 2 * ε) / L := by
      rw [hrd.deriv, norm_smul, Real.norm_of_nonneg (by positivity)]
      have h1 : Real.exp (u (η r)) * ((c * (spd (β r) + ε))⁻¹ * ‖deriv γ (β r)‖) =
          c⁻¹ * (spd (β r) / (spd (β r) + ε)) := by
        dsimp [η, spd]; rw [mul_inv]; ring
      have h2 : spd (β r) / (spd (β r) + ε) ≤ 1 :=
        div_le_one_of_le₀ (by linarith) (by positivity)
      have h3 : c⁻¹ = (Lγ + ε) / L := by dsimp [c]; rw [inv_div]
      have h4 : (Lγ + ε) / L ≤ (L + 2 * ε) / L :=
        div_le_div_of_nonneg_right (by linarith) hL.le
      rw [h1, h3]
      calc ((Lγ + ε) / L) * (spd (β r) / (spd (β r) + ε))
          ≤ ((Lγ + ε) / L) * 1 := mul_le_mul_of_nonneg_left h2 (by positivity)
        _ ≤ (L + 2 * ε) / L := by linarith
    have hbd2 : ‖deriv η r‖ ≤ (c * ε)⁻¹ * M := by
      rw [hrd.deriv, norm_smul, Real.norm_of_nonneg (by positivity)]
      have hinv_le : (c * (spd (β r) + ε))⁻¹ ≤ (c * ε)⁻¹ :=
        inv_anti₀ (mul_pos hc_pos hε) (mul_le_mul_of_nonneg_left (by linarith) hc_pos.le)
      exact mul_le_mul hinv_le (hbdd (β r) hbt) (norm_nonneg _) (by positivity)
    exact ⟨hrd, hca_rhs.congr hev_d.symm, hbd1, hbd2⟩
  let w : ℝ → ℂ := Set.indicator (Set.Icc 0 L \ T) (deriv η)
  have hw_aesm : MeasureTheory.AEStronglyMeasurable w
      (MeasureTheory.volume.restrict (Set.Icc 0 L)) := by
    refine aestronglyMeasurable_of_finite_bad hT_fin measurableSet_Icc fun r hr hrT => ?_
    have hr_oo : r ∈ Set.Ioo 0 L :=
      ⟨lt_of_le_of_ne hr.1 fun h => hrT (h ▸ h0T),
       lt_of_le_of_ne hr.2 fun h => hrT (h.symm ▸ hLT)⟩
    have hev : w =ᶠ[nhds r] deriv η := by
      filter_upwards [Filter.inter_mem (isOpen_Ioo.mem_nhds hr_oo)
        (hT_fin.isClosed.isOpen_compl.mem_nhds hrT)] with q ⟨hq, hqT⟩
      have hqm : q ∈ Set.Icc 0 L \ T := ⟨Set.Ioo_subset_Icc_self hq, hqT⟩
      exact Set.indicator_of_mem hqm (deriv η)
    exact (hη_reg r hr hrT).2.1.congr hev.symm
  have hw_spd : ∀ r ∈ Set.Icc 0 L, Real.exp (u (η r)) * ‖w r‖ ≤ (L + 2 * ε) / L := by
    intro r hr
    by_cases hrT : r ∈ T
    · have hnm : r ∉ Set.Icc 0 L \ T := fun h => h.2 hrT
      have hw0 : w r = 0 := Set.indicator_of_notMem hnm (deriv η)
      rw [hw0, norm_zero, mul_zero]; positivity
    · have hm : r ∈ Set.Icc 0 L \ T := ⟨hr, hrT⟩
      have hwr : w r = deriv η r := Set.indicator_of_mem hm (deriv η)
      rw [hwr]; exact (hη_reg r hr hrT).2.2.1
  have hw_ftc : ∀ r ∈ Set.Icc 0 L, η r = ∫ τ in (0 : ℝ)..r, w τ := by
    intro r hr
    let B : ℝ := (c * ε)⁻¹ * M + ∑ q ∈ hT_fin.toFinset, ‖deriv η q‖
    have hB0 : 0 ≤ B := add_nonneg (by positivity) (Finset.sum_nonneg fun _ _ => norm_nonneg _)
    have hdb : ∀ q ∈ Set.Icc 0 r, ‖deriv η q‖ ≤ B := fun q hq => by
      have hqL : q ∈ Set.Icc 0 L := ⟨hq.1, hq.2.trans hr.2⟩
      by_cases hqT : q ∈ T
      · have hle : ‖deriv η q‖ ≤ ∑ p ∈ hT_fin.toFinset, ‖deriv η p‖ :=
          Finset.single_le_sum (fun p _ => norm_nonneg (deriv η p)) (hT_fin.mem_toFinset.mpr hqT)
        have : 0 ≤ (c * ε)⁻¹ * M := by positivity
        linarith
      · have hle := (hη_reg q hqL hqT).2.2.2
        have : 0 ≤ ∑ p ∈ hT_fin.toFinset, ‖deriv η p‖ :=
          Finset.sum_nonneg fun _ _ => norm_nonneg _
        linarith
    have hftc := ftc_of_finite_bad hr.1 hT_fin hB0
      (hη_cont.mono fun q hq => ⟨hq.1, hq.2.trans hr.2⟩) hdb
      (fun q hq hqT => ⟨(hη_reg q ⟨hq.1.le, hq.2.le.trans hr.2⟩ hqT).1.deriv ▸
        (hη_reg q ⟨hq.1.le, hq.2.le.trans hr.2⟩ hqT).1,
        (hη_reg q ⟨hq.1.le, hq.2.le.trans hr.2⟩ hqT).2.1⟩)
    rw [hη0, sub_zero] at hftc
    rw [← hftc]
    refine intervalIntegral.integral_congr_ae ?_
    have hc : ∀ᵐ τ ∂MeasureTheory.volume, τ ∉ T := by
      rw [MeasureTheory.ae_iff]; simpa using hT_fin.measure_zero _
    filter_upwards [hc] with τ hτT hτI
    rw [Set.uIoc_of_le hr.1] at hτI
    have hτL : τ ∈ Set.Icc 0 L := ⟨hτI.1.le, hτI.2.trans hr.2⟩
    have hm : τ ∈ Set.Icc 0 L \ T := ⟨hτL, hτT⟩
    exact (Set.indicator_of_mem hm (deriv η)).symm
  exact ⟨η, w, hη_cont, hη0, hηL, hη_ball, hw_aesm, hw_spd, hw_ftc⟩

lemma norm_setIntegral_le_sqrt_mul_L2 {L : ℝ} (_ : 0 ≤ L) {w : ℝ → ℂ}
    (hw : MeasureTheory.MemLp w 2 (MeasureTheory.volume.restrict (Set.Icc 0 L)))
    {a b : ℝ} (ha : 0 ≤ a) (hab : a ≤ b) (hb : b ≤ L) :
    ‖∫ τ in a..b, w τ‖ ≤ Real.sqrt (b - a) * ‖hw.toLp w‖ := by
  let μ := MeasureTheory.volume.restrict (Set.Icc 0 L)
  have hsub : Set.Ioc a b ⊆ Set.Icc 0 L := fun τ hτ => ⟨ha.trans hτ.1.le, hτ.2.trans hb⟩
  have hnorm_mem : MeasureTheory.MemLp (fun τ => ‖w τ‖) 2 μ := hw.norm
  have hind_mem : MeasureTheory.MemLp (Set.indicator (Set.Ioc a b) (fun _ : ℝ => (1 : ℝ))) 2 μ :=
    MeasureTheory.memLp_indicator_const 2 measurableSet_Ioc (1 : ℝ) (Or.inr ((MeasureTheory.Measure.restrict_apply_le _ _).trans_lt (by rw [Real.volume_Ioc]; exact ENNReal.ofReal_lt_top)).ne)
  let f : MeasureTheory.Lp ℝ 2 μ := hind_mem.toLp _
  let g : MeasureTheory.Lp ℝ 2 μ := hnorm_mem.toLp _
  have hcs : |@inner ℝ (MeasureTheory.Lp ℝ 2 μ) _ f g| ≤ ‖f‖ * ‖g‖ :=
    abs_real_inner_le_norm f g
  have hinner : @inner ℝ (MeasureTheory.Lp ℝ 2 μ) _ f g = ∫ τ in a..b, ‖w τ‖ := by
    rw [MeasureTheory.L2.inner_def]
    have hae : (fun τ => @inner ℝ ℝ _ (f τ) (g τ)) =ᵐ[μ]
        Set.indicator (Set.Ioc a b) (fun τ => ‖w τ‖) := by
      filter_upwards [hind_mem.coeFn_toLp, hnorm_mem.coeFn_toLp] with τ hf hg
      rw [hf, hg]; by_cases h : τ ∈ Set.Ioc a b <;> simp [h]
    rw [MeasureTheory.integral_congr_ae hae,
        MeasureTheory.integral_indicator measurableSet_Ioc,
        MeasureTheory.Measure.restrict_restrict_of_subset hsub,
        intervalIntegral.integral_of_le hab]
  have hfnorm : ‖f‖ = Real.sqrt (b - a) := by
    have hsq : ‖f‖ ^ 2 = @inner ℝ (MeasureTheory.Lp ℝ 2 μ) _ f f := by
      rw [real_inner_self_eq_norm_sq]
    rw [MeasureTheory.L2.inner_def] at hsq
    have hae : (fun τ => @inner ℝ ℝ _ (f τ) (f τ)) =ᵐ[μ]
        Set.indicator (Set.Ioc a b) (fun _ => (1 : ℝ)) := by
      filter_upwards [hind_mem.coeFn_toLp] with τ hf
      rw [hf]; by_cases h : τ ∈ Set.Ioc a b <;> simp [h]
    rw [MeasureTheory.integral_congr_ae hae,
        MeasureTheory.integral_indicator measurableSet_Ioc,
        MeasureTheory.Measure.restrict_restrict_of_subset hsub] at hsq
    simp [Real.volume_real_Ioc_of_le hab] at hsq
    rw [← Real.sqrt_sq (norm_nonneg f), hsq]
  have hgnorm : ‖g‖ = ‖hw.toLp w‖ := by
    have h1 : ‖g‖ ^ 2 = ∫ τ, ‖w τ‖ ^ 2 ∂μ := by
      rw [← real_inner_self_eq_norm_sq, MeasureTheory.L2.inner_def]
      refine MeasureTheory.integral_congr_ae ?_
      filter_upwards [hnorm_mem.coeFn_toLp] with τ hg
      rw [hg]; simp [sq]
    have h2 : ‖hw.toLp w‖ ^ 2 = ∫ τ, ‖w τ‖ ^ 2 ∂μ := by
      rw [← @real_inner_self_eq_norm_sq (MeasureTheory.Lp ℂ 2 μ), MeasureTheory.L2.inner_def]
      refine MeasureTheory.integral_congr_ae ?_
      filter_upwards [hw.coeFn_toLp] with τ hτ
      rw [hτ, real_inner_self_eq_norm_sq]
    nlinarith [norm_nonneg g, norm_nonneg (hw.toLp w)]
  have hnonneg : 0 ≤ ∫ τ in a..b, ‖w τ‖ :=
    intervalIntegral.integral_nonneg hab fun _ _ => norm_nonneg _
  rw [hinner, abs_of_nonneg hnonneg, hfnorm, hgnorm] at hcs
  exact (intervalIntegral.norm_integral_le_integral_norm hab).trans hcs

lemma l2_norm_sq_eq_integral {L : ℝ} {f : ℝ → ℂ}
    (hf : MeasureTheory.MemLp f 2 (MeasureTheory.volume.restrict (Set.Icc 0 L))) :
    ‖hf.toLp f‖ ^ 2 = ∫ r in Set.Icc 0 L, ‖f r‖ ^ 2 := by
  rw [← @real_inner_self_eq_norm_sq (MeasureTheory.Lp ℂ 2 _), MeasureTheory.L2.inner_def]
  refine MeasureTheory.integral_congr_ae ?_
  filter_upwards [hf.coeFn_toLp] with r hr
  rw [hr, real_inner_self_eq_norm_sq]

lemma isFiniteMeasure_restrict_Icc (L : ℝ) :
    MeasureTheory.IsFiniteMeasure (MeasureTheory.volume.restrict (Set.Icc (0 : ℝ) L)) :=
  ⟨by rw [MeasureTheory.Measure.restrict_apply_univ, Real.volume_Icc]; exact ENNReal.ofReal_lt_top⟩

lemma weaklyRegular_restrict_Icc (L : ℝ) :
    (MeasureTheory.volume.restrict (Set.Icc (0 : ℝ) L)).WeaklyRegular :=
  MeasureTheory.Measure.WeaklyRegular.restrict_of_measure_ne_top
    (by rw [Real.volume_Icc]; exact ENNReal.ofReal_ne_top)

lemma memLp_const_aux {E : Type*} [NormedAddCommGroup E] {μ : MeasureTheory.Measure ℝ}
    [MeasureTheory.IsFiniteMeasure μ] (c : E) : MeasureTheory.MemLp (fun _ : ℝ => c) 2 μ :=
  MeasureTheory.memLp_const c

lemma memLp_const_Icc {E : Type*} [NormedAddCommGroup E] (L : ℝ) (c : E) :
    MeasureTheory.MemLp (fun _ : ℝ => c) 2 (MeasureTheory.volume.restrict (Set.Icc 0 L)) :=
  @memLp_const_aux E _ _ (isFiniteMeasure_restrict_Icc L) c

lemma memLp_of_bdd_aux {μ : MeasureTheory.Measure ℝ} [MeasureTheory.IsFiniteMeasure μ]
    {C : ℝ} {f : ℝ → ℂ} (hb : ∀ᵐ r ∂μ, ‖f r‖ ≤ C)
    (hm : MeasureTheory.AEStronglyMeasurable f μ) : MeasureTheory.MemLp f 2 μ :=
  (MeasureTheory.memLp_top_of_bound hm C hb).mono_exponent le_top

lemma memLp_of_bdd_Icc {L C : ℝ} {f : ℝ → ℂ}
    (hb : ∀ᵐ r ∂(MeasureTheory.volume.restrict (Set.Icc 0 L)), ‖f r‖ ≤ C)
    (hm : MeasureTheory.AEStronglyMeasurable f (MeasureTheory.volume.restrict (Set.Icc 0 L))) :
    MeasureTheory.MemLp f 2 (MeasureTheory.volume.restrict (Set.Icc 0 L)) :=
  @memLp_of_bdd_aux _ (isFiniteMeasure_restrict_Icc L) C f hb hm

lemma integrable_const_aux {μ : MeasureTheory.Measure ℝ} [MeasureTheory.IsFiniteMeasure μ]
    (c : ℝ) : MeasureTheory.Integrable (fun _ : ℝ => c) μ :=
  MeasureTheory.integrable_const c

lemma integrable_const_Icc (L c : ℝ) :
    MeasureTheory.Integrable (fun _ : ℝ => c) (MeasureTheory.volume.restrict (Set.Icc 0 L)) :=
  @integrable_const_aux _ (isFiniteMeasure_restrict_Icc L) c

noncomputable def bcfToLp_aux (μ : MeasureTheory.Measure ℝ) [MeasureTheory.IsFiniteMeasure μ]
    (g : BoundedContinuousFunction ℝ ℂ) : MeasureTheory.Lp ℂ 2 μ :=
  BoundedContinuousFunction.toLp 2 μ ℂ g

noncomputable def bcfToLpIcc (L : ℝ) (g : BoundedContinuousFunction ℝ ℂ) :
    MeasureTheory.Lp ℂ 2 (MeasureTheory.volume.restrict (Set.Icc 0 L)) :=
  @bcfToLp_aux _ (isFiniteMeasure_restrict_Icc L) g

lemma bcfToLp_dense_aux (μ : MeasureTheory.Measure ℝ) [MeasureTheory.IsFiniteMeasure μ]
    [μ.WeaklyRegular] : DenseRange (bcfToLp_aux μ) :=
  BoundedContinuousFunction.toLp_denseRange ℂ μ ℂ (by norm_num : (2 : ENNReal) ≠ ⊤)

lemma bcfToLpIcc_dense (L : ℝ) : DenseRange (bcfToLpIcc L) :=
  @bcfToLp_dense_aux _ (isFiniteMeasure_restrict_Icc L) (weaklyRegular_restrict_Icc L)

lemma bcf_memLp_aux (μ : MeasureTheory.Measure ℝ) [MeasureTheory.IsFiniteMeasure μ]
    (g : BoundedContinuousFunction ℝ ℂ) : MeasureTheory.MemLp (fun r => (g : ℝ → ℂ) r) 2 μ :=
  memLp_of_bdd_aux (Filter.Eventually.of_forall fun r => g.norm_coe_le_norm r)
    g.continuous.aestronglyMeasurable

lemma bcf_memLp_Icc (L : ℝ) (g : BoundedContinuousFunction ℝ ℂ) :
    MeasureTheory.MemLp (fun r => (g : ℝ → ℂ) r) 2
      (MeasureTheory.volume.restrict (Set.Icc 0 L)) :=
  @bcf_memLp_aux _ (isFiniteMeasure_restrict_Icc L) g

lemma bcfToLp_coeFn_aux (μ : MeasureTheory.Measure ℝ) [MeasureTheory.IsFiniteMeasure μ]
    (g : BoundedContinuousFunction ℝ ℂ) :
    (bcfToLp_aux μ g : ℝ → ℂ) =ᵐ[μ] fun r => (g : ℝ → ℂ) r :=
  g.coeFn_toLp 2 μ ℂ

lemma bcfToLpIcc_coeFn (L : ℝ) (g : BoundedContinuousFunction ℝ ℂ) :
    (bcfToLpIcc L g : ℝ → ℂ) =ᵐ[MeasureTheory.volume.restrict (Set.Icc 0 L)]
      fun r => (g : ℝ → ℂ) r :=
  @bcfToLp_coeFn_aux _ (isFiniteMeasure_restrict_Icc L) g

lemma integrable_of_memLp_aux {μ : MeasureTheory.Measure ℝ} [MeasureTheory.IsFiniteMeasure μ]
    {w : ℝ → ℂ} (hw : MeasureTheory.MemLp w 2 μ) : MeasureTheory.Integrable w μ :=
  hw.integrable one_le_two

lemma integrableOn_Icc_of_memLp_two {L : ℝ} {w : ℝ → ℂ}
    (hw : MeasureTheory.MemLp w 2 (MeasureTheory.volume.restrict (Set.Icc 0 L))) :
    MeasureTheory.IntegrableOn w (Set.Icc 0 L) MeasureTheory.volume :=
  @integrable_of_memLp_aux _ (isFiniteMeasure_restrict_Icc L) w hw

lemma exists_countable_dense_L2_Icc {L : ℝ} (hL : 0 < L) :
    ∃ D : Set (MeasureTheory.Lp ℂ 2 (MeasureTheory.volume.restrict (Set.Icc 0 L))),
      D.Countable ∧ Dense D := by
  let I := Set.Icc (0 : ℝ) L
  let μ := MeasureTheory.volume.restrict I
  have hclamp : ∀ r : ℝ, max 0 (min L r) ∈ I := fun r =>
    ⟨le_max_left _ _, max_le hL.le (min_le_left _ _)⟩
  let ext : ContinuousMap I ℂ → BoundedContinuousFunction ℝ ℂ := fun f =>
    let fb := BoundedContinuousFunction.mkOfCompact f
    ⟨⟨fun r => fb ⟨max 0 (min L r), hclamp r⟩,
      fb.continuous.comp ((continuous_const.max (continuous_const.min continuous_id)).subtype_mk
        hclamp)⟩,
      by rcases fb.map_bounded' with ⟨C, hC⟩
         exact ⟨C, fun a b => hC ⟨_, hclamp a⟩ ⟨_, hclamp b⟩⟩⟩
  let Φ : ContinuousMap I ℂ → MeasureTheory.Lp ℂ 2 μ := fun f => bcfToLpIcc L (ext f)
  have hΦ_lip : ∀ f₁ f₂ : ContinuousMap I ℂ,
      dist (Φ f₁) (Φ f₂) ≤ Real.sqrt L * dist f₁ f₂ := by
    intro f₁ f₂
    rw [dist_eq_norm]
    have hm1 := bcf_memLp_Icc L (ext f₁)
    have hm2 := bcf_memLp_Icc L (ext f₂)
    have hmd := hm1.sub hm2
    have heq : Φ f₁ - Φ f₂ = hmd.toLp _ := MeasureTheory.Lp.ext_iff.mpr (by
      filter_upwards [MeasureTheory.Lp.coeFn_sub (Φ f₁) (Φ f₂), bcfToLpIcc_coeFn L (ext f₁),
        bcfToLpIcc_coeFn L (ext f₂), hmd.coeFn_toLp] with r h1 h2 h3 h4
      rw [h1, Pi.sub_apply, h2, h3, h4]; rfl)
    rw [heq]
    have hsq : ‖hmd.toLp _‖ ^ 2 ≤ (Real.sqrt L * dist f₁ f₂) ^ 2 := by
      rw [l2_norm_sq_eq_integral hmd, mul_pow, Real.sq_sqrt hL.le]
      calc ∫ r in I, ‖ext f₁ r - ext f₂ r‖ ^ 2
          ≤ ∫ _ in I, dist f₁ f₂ ^ 2 :=
            MeasureTheory.setIntegral_mono_on
              ((integrable_const_Icc L (dist f₁ f₂ ^ 2)).mono' (hmd.1.norm.pow 2)
                ((MeasureTheory.ae_restrict_iff' measurableSet_Icc).mpr
                  (Filter.Eventually.of_forall fun r _ => by
                    rw [Real.norm_of_nonneg (sq_nonneg _)]
                    have hpt : ‖ext f₁ r - ext f₂ r‖ ≤ dist f₁ f₂ := by
                      rw [← dist_eq_norm]
                      exact ContinuousMap.dist_apply_le_dist (⟨max 0 (min L r), hclamp r⟩ : I)
                    exact pow_le_pow_left₀ (norm_nonneg _) hpt 2)))
              (integrable_const_Icc L (dist f₁ f₂ ^ 2)) measurableSet_Icc fun r _ => by
                have hpt : ‖ext f₁ r - ext f₂ r‖ ≤ dist f₁ f₂ := by
                  rw [← dist_eq_norm]
                  exact ContinuousMap.dist_apply_le_dist (⟨max 0 (min L r), hclamp r⟩ : I)
                exact pow_le_pow_left₀ (norm_nonneg _) hpt 2
        _ = L * dist f₁ f₂ ^ 2 := by simp [I, Real.volume_real_Icc_of_le hL.le]
    nlinarith [norm_nonneg (hmd.toLp _),
      mul_nonneg (Real.sqrt_nonneg L) (dist_nonneg (x := f₁) (y := f₂))]
  have hΦ_cont : Continuous Φ := by
    rw [Metric.continuous_iff]; intro f ε hε
    refine ⟨ε / (Real.sqrt L + 1), by positivity, fun g hgd => ?_⟩
    calc dist (Φ g) (Φ f) ≤ Real.sqrt L * dist g f := hΦ_lip g f
      _ ≤ (Real.sqrt L + 1) * dist g f := mul_le_mul_of_nonneg_right (by linarith) dist_nonneg
      _ < (Real.sqrt L + 1) * (ε / (Real.sqrt L + 1)) :=
          mul_lt_mul_of_pos_left hgd (by positivity)
      _ = ε := by field_simp
  have hΦ_dense : DenseRange Φ := by
    refine (bcfToLpIcc_dense L).mono ?_
    rintro _ ⟨g, rfl⟩
    let gI : ContinuousMap I ℂ := ⟨fun p : I => g p.1, g.continuous.comp continuous_subtype_val⟩
    refine ⟨gI, MeasureTheory.Lp.ext_iff.mpr ?_⟩
    have haeI : ∀ᵐ r ∂μ, r ∈ I :=
      (MeasureTheory.ae_restrict_iff' measurableSet_Icc).mpr (Filter.Eventually.of_forall fun _ h => h)
    filter_upwards [bcfToLpIcc_coeFn L (ext gI), bcfToLpIcc_coeFn L g, haeI] with r h1 h2 hr
    rw [h1, h2]
    change g (max 0 (min L r)) = g r
    rw [min_eq_right hr.2, max_eq_right hr.1]
  have _ : CompactSpace I := isCompact_iff_compactSpace.mp isCompact_Icc
  rcases TopologicalSpace.exists_countable_dense (ContinuousMap I ℂ) with ⟨D0, hD0_c, hD0_d⟩
  exact ⟨Φ '' D0, hD0_c.image Φ, hΦ_dense.dense_image hΦ_cont hD0_d⟩

lemma intervalIntegrable_of_memLp_two {L : ℝ} {w : ℝ → ℂ}
    (hw : MeasureTheory.MemLp w 2 (MeasureTheory.volume.restrict (Set.Icc 0 L)))
    {a b : ℝ} (ha : a ∈ Set.Icc 0 L) (hb : b ∈ Set.Icc 0 L) :
    IntervalIntegrable w MeasureTheory.volume a b :=
  ⟨(integrableOn_Icc_of_memLp_two hw).mono_set
    (Set.Ioc_subset_Icc_self.trans (Set.Icc_subset_uIcc.trans (Set.uIcc_subset_Icc ha hb))),
   (integrableOn_Icc_of_memLp_two hw).mono_set
    (Set.Ioc_subset_Icc_self.trans (Set.Icc_subset_uIcc'.trans (Set.uIcc_subset_Icc ha hb)))⟩

lemma continuousOn_primitive_of_memLp_two {L : ℝ} (hL : 0 ≤ L) {w : ℝ → ℂ}
    (hw : MeasureTheory.MemLp w 2 (MeasureTheory.volume.restrict (Set.Icc 0 L))) :
    ContinuousOn (fun r => ∫ τ in (0 : ℝ)..r, w τ) (Set.Icc 0 L) :=
  (intervalIntegral.continuousOn_primitive_interval'
    (intervalIntegrable_of_memLp_two hw ⟨le_rfl, hL⟩ ⟨hL, le_rfl⟩) Set.left_mem_uIcc).mono
    (by rw [Set.uIcc_of_le hL])

lemma energy_lower_bound_L2 {u : ℂ → ℝ} (hu : ContinuousOn u unitDisc)
    {zStar : ℂ} (_ : zStar ∈ unitDisc) {L : ℝ} (hL : 0 < L)
    (hdist : discDist u 0 zStar = L) {w : ℝ → ℂ}
    (hw : MeasureTheory.MemLp w 2 (MeasureTheory.volume.restrict (Set.Icc 0 L)))
    (hin : ∀ r ∈ Set.Icc 0 L, (∫ τ in (0 : ℝ)..r, w τ) ∈ unitDisc)
    (hend : ∫ τ in (0 : ℝ)..L, w τ = zStar) :
    L ≤ ∫ r in Set.Icc 0 L, Real.exp (2 * u (∫ τ in (0 : ℝ)..r, w τ)) * ‖w r‖ ^ 2 := by
  let μ := MeasureTheory.volume.restrict (Set.Icc 0 L)
  let σ : ℝ → ℂ := fun r => ∫ τ in (0 : ℝ)..r, w τ
  have hσ_cont : ContinuousOn σ (Set.Icc 0 L) := continuousOn_primitive_of_memLp_two hL.le hw
  rcases (isCompact_Icc.image_of_continuousOn (hσ_cont.norm)).exists_isMaxOn
    ⟨‖σ 0‖, Set.mem_image_of_mem _ ⟨le_rfl, hL.le⟩⟩ continuousOn_id with ⟨_, ⟨r₀, hr₀, rfl⟩, hrmax⟩
  have hr₀_lt : ‖σ r₀‖ < 1 := hin r₀ hr₀
  let ρ : ℝ := (1 + ‖σ r₀‖) / 2
  have hρ_lt : ρ < 1 := by dsimp [ρ]; linarith
  have hσ_ρ : ∀ r ∈ Set.Icc 0 L, ‖σ r‖ ≤ ‖σ r₀‖ := fun r hr =>
    hrmax (Set.mem_image_of_mem _ hr)
  have hgap : 0 < ρ - ‖σ r₀‖ := by dsimp [ρ]; linarith
  have hdense := bcfToLpIcc_dense L
  refine le_of_forall_pos_lt_add fun ε hε => ?_
  let K : Set ℂ := Metric.closedBall 0 ρ
  have hK_sub : K ⊆ unitDisc := fun z hzb => by
    rw [Metric.mem_closedBall, dist_zero_right] at hzb
    change ‖z‖ < 1; linarith
  have hK_uc : UniformContinuousOn (fun z => Real.exp (u z)) K :=
    (isCompact_closedBall (0 : ℂ) ρ).uniformContinuousOn_of_continuous
      (Real.continuous_exp.comp_continuousOn (hu.mono hK_sub))
  rcases isCompact_closedBall (0 : ℂ) ρ |>.exists_bound_of_continuousOn
    (Real.continuous_exp.comp_continuousOn (hu.mono hK_sub)) with ⟨Me, hMe⟩
  let M : ℝ := max Me 1
  have hM_pos : 0 < M := lt_of_lt_of_le zero_lt_one (le_max_right _ _)
  have hM_bd : ∀ z ∈ K, Real.exp (u z) ≤ M := fun z hzk => by
    have h0 : ‖Real.exp (u z)‖ ≤ Me := hMe z hzk
    rw [Real.norm_of_nonneg (Real.exp_nonneg _)] at h0
    exact h0.trans (le_max_left _ _)
  have hexp_w : MeasureTheory.MemLp (fun r => Real.exp (u (σ r)) • w r) 2 μ := by
    have hc : ContinuousOn (fun r => Real.exp (u (σ r))) (Set.Icc 0 L) :=
      Real.continuous_exp.comp_continuousOn (hu.comp hσ_cont hin)
    exact MeasureTheory.MemLp.smul (r := 2) (p := ⊤) (q := 2) hw
      (MeasureTheory.memLp_top_of_bound
        (hc.aestronglyMeasurable measurableSet_Icc) M
        ((MeasureTheory.ae_restrict_iff' measurableSet_Icc).mpr
          (Filter.Eventually.of_forall fun r hr => by
            rw [Real.norm_of_nonneg (Real.exp_nonneg _)]
            exact hM_bd (σ r) (by rw [Metric.mem_closedBall, dist_zero_right]
                                  linarith [hσ_ρ r hr]))))
  let E0 : MeasureTheory.Lp ℂ 2 μ := hexp_w.toLp _
  have hη_target : 0 < min (ε / (4 * (‖E0‖ + 1))) 1 := by positivity
  let η : ℝ := min (ε / (4 * (‖E0‖ + 1))) 1
  have hη_pos : 0 < η := hη_target
  have hδ₁_pos : 0 < η / (2 * (‖hw.toLp w‖ + 1)) := by positivity
  rcases Metric.uniformContinuousOn_iff.mp hK_uc (η / (2 * (‖hw.toLp w‖ + 1))) hδ₁_pos
    with ⟨δ_u, hδ_u, huc⟩
  let δ_sup : ℝ := min (ρ - ‖σ r₀‖) (δ_u / 2)
  have hδ_sup : 0 < δ_sup := lt_min hgap (half_pos hδ_u)
  let δ_l2 : ℝ := min (δ_sup / (2 * (Real.sqrt L + 1))) (η / (4 * M))
  have hδ_l2 : 0 < δ_l2 := lt_min (by positivity) (by positivity)
  rcases Metric.mem_closure_iff.mp (hdense (hw.toLp w)) δ_l2 hδ_l2 with ⟨_, ⟨g, rfl⟩, hgd⟩
  rw [dist_eq_norm] at hgd
  let c₀ : ℂ := (L : ℂ)⁻¹ * (zStar - ∫ τ in (0 : ℝ)..L, (g : ℝ → ℂ) τ)
  let wm : ℝ → ℂ := fun r => g r + c₀
  have hwm_cont : Continuous wm := g.continuous.add continuous_const
  have hg_mem : MeasureTheory.MemLp (fun r => (g : ℝ → ℂ) r) 2 μ := bcf_memLp_Icc L g
  have hdiff_gw : MeasureTheory.MemLp (fun r => w r - g r) 2 μ := hw.sub hg_mem
  have hgw_norm : ‖hdiff_gw.toLp _‖ = ‖hw.toLp w - bcfToLpIcc L g‖ := by
    refine congr_arg norm (MeasureTheory.Lp.ext_iff.mpr ?_)
    exact (by
      filter_upwards [hdiff_gw.coeFn_toLp, MeasureTheory.Lp.coeFn_sub (hw.toLp w)
        (bcfToLpIcc L g), hw.coeFn_toLp,
        bcfToLpIcc_coeFn L g] with r h1 h2 h3 h4
      rw [h1, h2, Pi.sub_apply, h3, h4])
  have hc₀_norm : ‖c₀‖ ≤ (Real.sqrt L)⁻¹ * δ_l2 := by
    have hsub_int : zStar - ∫ τ in (0 : ℝ)..L, (g : ℝ → ℂ) τ =
        ∫ τ in (0 : ℝ)..L, (w τ - g τ) := by
      rw [← hend, ← intervalIntegral.integral_sub
        (intervalIntegrable_of_memLp_two hw ⟨le_rfl, hL.le⟩ ⟨hL.le, le_rfl⟩)
        (g.continuous.intervalIntegrable 0 L)]
    have h1 : ‖zStar - ∫ τ in (0 : ℝ)..L, (g : ℝ → ℂ) τ‖ ≤ Real.sqrt L * δ_l2 := by
      rw [hsub_int]
      calc ‖∫ τ in (0 : ℝ)..L, (w τ - g τ)‖
          ≤ Real.sqrt (L - 0) * ‖hdiff_gw.toLp _‖ :=
            norm_setIntegral_le_sqrt_mul_L2 hL.le hdiff_gw le_rfl hL.le le_rfl
        _ ≤ Real.sqrt L * δ_l2 := by
            rw [sub_zero, hgw_norm]
            exact mul_le_mul_of_nonneg_left hgd.le (Real.sqrt_nonneg _)
    dsimp [c₀]
    rw [norm_mul, norm_inv, Complex.norm_real, Real.norm_of_nonneg hL.le]
    have hsqL : 0 < Real.sqrt L := Real.sqrt_pos.mpr hL
    calc L⁻¹ * ‖zStar - ∫ τ in (0 : ℝ)..L, (g : ℝ → ℂ) τ‖
        ≤ L⁻¹ * (Real.sqrt L * δ_l2) := mul_le_mul_of_nonneg_left h1 (inv_nonneg.mpr hL.le)
      _ = (Real.sqrt L)⁻¹ * δ_l2 := by
          have hLL : L⁻¹ = (Real.sqrt L)⁻¹ * (Real.sqrt L)⁻¹ := by
            rw [← mul_inv, Real.mul_self_sqrt hL.le]
          rw [hLL, mul_assoc, inv_mul_cancel_left₀ hsqL.ne']
  have hwm_mem : MeasureTheory.MemLp wm 2 μ := hg_mem.add (memLp_const_Icc L c₀)
  have hdiff_wm : MeasureTheory.MemLp (fun r => wm r - w r) 2 μ := hwm_mem.sub hw
  have hwm_l2 : ‖hdiff_wm.toLp _‖ ≤ 2 * δ_l2 := by
    have hc_mem : MeasureTheory.MemLp (fun _ : ℝ => c₀) 2 μ := memLp_const_Icc L c₀
    have hc_l2 : ‖hc_mem.toLp _‖ ≤ δ_l2 := by
      have hsq : ‖hc_mem.toLp (fun _ => c₀)‖ ^ 2 = L * ‖c₀‖ ^ 2 := by
        rw [l2_norm_sq_eq_integral hc_mem]; simp [Real.volume_real_Icc_of_le hL.le]
      have h1 : ‖hc_mem.toLp (fun _ => c₀)‖ = Real.sqrt L * ‖c₀‖ := by
        rw [← Real.sqrt_sq (norm_nonneg (hc_mem.toLp (fun _ => c₀))), hsq,
            Real.sqrt_mul hL.le, Real.sqrt_sq (norm_nonneg c₀)]
      rw [h1]
      have hsqL : 0 < Real.sqrt L := Real.sqrt_pos.mpr hL
      calc Real.sqrt L * ‖c₀‖ ≤ Real.sqrt L * ((Real.sqrt L)⁻¹ * δ_l2) :=
            mul_le_mul_of_nonneg_left hc₀_norm hsqL.le
        _ = δ_l2 := mul_inv_cancel_left₀ hsqL.ne' δ_l2
    have heq : hdiff_wm.toLp _ = hc_mem.toLp _ - hdiff_gw.toLp _ :=
      MeasureTheory.Lp.ext_iff.mpr (by
        filter_upwards [hdiff_wm.coeFn_toLp, MeasureTheory.Lp.coeFn_sub (hc_mem.toLp _)
          (hdiff_gw.toLp _), hc_mem.coeFn_toLp, hdiff_gw.coeFn_toLp] with r h1 h2 h3 h4
        rw [h1, h2, Pi.sub_apply, h3, h4]; dsimp [wm]; ring)
    rw [heq]
    calc ‖hc_mem.toLp _ - hdiff_gw.toLp _‖
        ≤ ‖hc_mem.toLp _‖ + ‖hdiff_gw.toLp _‖ := norm_sub_le _ _
      _ ≤ δ_l2 + δ_l2 := add_le_add hc_l2 (hgw_norm ▸ hgd.le)
      _ = 2 * δ_l2 := by ring
  let σm : ℝ → ℂ := fun r => ∫ τ in (0 : ℝ)..r, wm τ
  have hσm_diff : ∀ r ∈ Set.Icc 0 L, ‖σm r - σ r‖ ≤ δ_sup := fun r hr => by
    have hsub_int : σm r - σ r = ∫ τ in (0 : ℝ)..r, (wm τ - w τ) :=
      (intervalIntegral.integral_sub (hwm_cont.intervalIntegrable 0 r)
        (intervalIntegrable_of_memLp_two hw ⟨le_rfl, hL.le⟩ hr)).symm
    rw [hsub_int]
    have hsr : Real.sqrt r ≤ Real.sqrt L := Real.sqrt_le_sqrt hr.2
    have hd1 : δ_l2 ≤ δ_sup / (2 * (Real.sqrt L + 1)) := min_le_left _ _
    calc ‖∫ τ in (0 : ℝ)..r, (wm τ - w τ)‖
        ≤ Real.sqrt (r - 0) * ‖hdiff_wm.toLp _‖ :=
          norm_setIntegral_le_sqrt_mul_L2 hL.le hdiff_wm le_rfl hr.1 hr.2
      _ ≤ Real.sqrt L * (2 * δ_l2) := by
          rw [sub_zero]
          exact mul_le_mul hsr hwm_l2 (norm_nonneg _) (Real.sqrt_nonneg _)
      _ ≤ (Real.sqrt L + 1) * (2 * (δ_sup / (2 * (Real.sqrt L + 1)))) :=
          mul_le_mul (by linarith) (by linarith) (by positivity) (by positivity)
      _ = δ_sup := by field_simp
  have hσm_K : ∀ r ∈ Set.Icc 0 L, σm r ∈ K := fun r hr => by
    rw [Metric.mem_closedBall, dist_zero_right]
    have h1 := norm_add_le (σ r) (σm r - σ r)
    simp only [add_sub_cancel] at h1
    have h2 : δ_sup ≤ ρ - ‖σ r₀‖ := min_le_left _ _
    linarith [hσm_diff r hr, hσ_ρ r hr]
  have hσm_hd : ∀ r : ℝ, HasDerivAt σm (wm r) r := fun r =>
    intervalIntegral.integral_hasDerivAt_right (hwm_cont.intervalIntegrable 0 r)
      (hwm_cont.stronglyMeasurableAtFilter _ _) hwm_cont.continuousAt
  have hσm_c1 : ContDiff ℝ 1 σm :=
    contDiff_one_iff_deriv.mpr ⟨fun r => (hσm_hd r).differentiableAt,
      by convert hwm_cont using 1; ext r; exact (hσm_hd r).deriv⟩
  have hσmL : σm L = zStar := by
    dsimp [σm, wm]
    rw [intervalIntegral.integral_add (g.continuous.intervalIntegrable 0 L)
      intervalIntegrable_const]
    simp only [intervalIntegral.integral_const, sub_zero, Complex.real_smul, c₀]
    have hLc : (L : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hL.ne'
    rw [← mul_assoc, mul_inv_cancel₀ hLc, one_mul, add_sub_cancel]
  let γm : ℝ → ℂ := fun t => σm (L * t)
  have hγm_pw : IsDiscPWCurve γm 0 zStar := by
    refine isDiscPWCurve_of_contDiffOn
      (hσm_c1.comp (contDiff_const.mul contDiff_id)).contDiffOn
      (fun t ht => hK_sub (hσm_K (L * t)
        ⟨mul_nonneg hL.le ht.1, mul_le_of_le_one_right hL.le ht.2⟩))
      (by simp [γm, σm]) (by simp [γm, hσmL])
  have hγm_len : discLength u γm = ∫ r in (0 : ℝ)..L, Real.exp (u (σm r)) * ‖wm r‖ := by
    unfold discLength
    have hder : ∀ t : ℝ, Real.exp (u (γm t)) * ‖deriv γm t‖ =
        L * (Real.exp (u (σm (L * t))) * ‖wm (L * t)‖) := fun t => by
      have hlin : HasDerivAt (fun τ : ℝ => L * τ) L t := by
        simpa using (hasDerivAt_id t).const_mul L
      have hd : HasDerivAt γm (L • wm (L * t)) t := (hσm_hd (L * t)).scomp t hlin
      rw [hd.deriv, norm_smul, Real.norm_of_nonneg hL.le]; dsimp [γm]; ring
    simp only [hder]
    rw [intervalIntegral.integral_const_mul,
        intervalIntegral.integral_comp_mul_left
          (fun r => Real.exp (u (σm r)) * ‖wm r‖) hL.ne']
    simp [mul_inv_cancel_left₀ hL.ne']
  have hexp_wm : MeasureTheory.MemLp (fun r => Real.exp (u (σm r)) • wm r) 2 μ := by
    have hc : ContinuousOn (fun r => Real.exp (u (σm r))) (Set.Icc 0 L) :=
      Real.continuous_exp.comp_continuousOn
        (hu.comp hσm_c1.continuous.continuousOn fun r hr => hK_sub (hσm_K r hr))
    exact MeasureTheory.MemLp.smul (r := 2) (p := ⊤) (q := 2) hwm_mem
      (MeasureTheory.memLp_top_of_bound (hc.aestronglyMeasurable measurableSet_Icc) M
        ((MeasureTheory.ae_restrict_iff' measurableSet_Icc).mpr
          (Filter.Eventually.of_forall fun r hr => by
            rw [Real.norm_of_nonneg (Real.exp_nonneg _)]; exact hM_bd _ (hσm_K r hr))))
  let Em : MeasureTheory.Lp ℂ 2 μ := hexp_wm.toLp _
  have hL_le_Em : L ≤ ‖Em‖ ^ 2 := by
    have hlen_ge : L ≤ ∫ r in (0 : ℝ)..L, Real.exp (u (σm r)) * ‖wm r‖ := by
      rw [← hγm_len, ← hdist]; exact discDist_le_discLength hγm_pw
    have h1_mem : MeasureTheory.MemLp (fun _ : ℝ => (1 : ℝ)) 2 μ := memLp_const_Icc L (1 : ℝ)
    have hcs := abs_real_inner_le_norm (h1_mem.toLp _) (hexp_wm.norm.toLp _)
    have hin_eq : @inner ℝ (MeasureTheory.Lp ℝ 2 μ) _ (h1_mem.toLp _) (hexp_wm.norm.toLp _) =
        ∫ r in (0 : ℝ)..L, Real.exp (u (σm r)) * ‖wm r‖ := by
      rw [MeasureTheory.L2.inner_def]
      have hae : (fun r => @inner ℝ ℝ _ (h1_mem.toLp _ r) (hexp_wm.norm.toLp _ r)) =ᵐ[μ]
          fun r => Real.exp (u (σm r)) * ‖wm r‖ := by
        filter_upwards [h1_mem.coeFn_toLp, hexp_wm.norm.coeFn_toLp] with r h1 h2
        rw [h1, h2]; simp
      rw [MeasureTheory.integral_congr_ae hae, intervalIntegral.integral_of_le hL.le,
          MeasureTheory.integral_Icc_eq_integral_Ioc]
    have h1_sq : ‖h1_mem.toLp _‖ ^ 2 = L := by
      rw [← real_inner_self_eq_norm_sq, MeasureTheory.L2.inner_def]
      have hae : (fun r => @inner ℝ ℝ _ (h1_mem.toLp _ r) (h1_mem.toLp _ r)) =ᵐ[μ]
          fun _ => (1 : ℝ) := by
        filter_upwards [h1_mem.coeFn_toLp] with r hr; rw [hr]; simp
      rw [MeasureTheory.integral_congr_ae hae]
      simp [μ, Real.volume_real_Icc_of_le hL.le]
    have hn_sq : ‖hexp_wm.norm.toLp _‖ ^ 2 = ‖Em‖ ^ 2 := by
      rw [← real_inner_self_eq_norm_sq, MeasureTheory.L2.inner_def, l2_norm_sq_eq_integral hexp_wm]
      refine MeasureTheory.integral_congr_ae ?_
      filter_upwards [hexp_wm.norm.coeFn_toLp] with r hr; rw [hr]; simp [sq]
    have hsq_le : L ^ 2 ≤ L * ‖Em‖ ^ 2 := by
      rw [hin_eq] at hcs
      have h0 : L ≤ |∫ r in (0 : ℝ)..L, Real.exp (u (σm r)) * ‖wm r‖| :=
        hlen_ge.trans (le_abs_self _)
      have hmul := mul_self_le_mul_self hL.le (h0.trans hcs)
      rw [← sq, mul_mul_mul_comm, ← sq, ← sq, h1_sq, hn_sq] at hmul
      exact hmul
    exact le_of_mul_le_mul_left (by simpa [sq] using hsq_le) hL
  have hEm_close : ‖Em - E0‖ ≤ η := by
    have hd1_mem : MeasureTheory.MemLp (fun r => Real.exp (u (σm r)) • (wm r - w r)) 2 μ := by
      have hc : ContinuousOn (fun r => Real.exp (u (σm r))) (Set.Icc 0 L) :=
        Real.continuous_exp.comp_continuousOn
          (hu.comp hσm_c1.continuous.continuousOn fun r hr => hK_sub (hσm_K r hr))
      exact MeasureTheory.MemLp.smul (r := 2) (p := ⊤) (q := 2) hdiff_wm
        (MeasureTheory.memLp_top_of_bound (hc.aestronglyMeasurable measurableSet_Icc) M
          ((MeasureTheory.ae_restrict_iff' measurableSet_Icc).mpr
            (Filter.Eventually.of_forall fun r hr => by
              rw [Real.norm_of_nonneg (Real.exp_nonneg _)]; exact hM_bd _ (hσm_K r hr))))
    have hd2_mem : MeasureTheory.MemLp
        (fun r => (Real.exp (u (σm r)) - Real.exp (u (σ r))) • w r) 2 μ := by
      have hc : ContinuousOn (fun r => Real.exp (u (σm r)) - Real.exp (u (σ r))) (Set.Icc 0 L) :=
        (Real.continuous_exp.comp_continuousOn
          (hu.comp hσm_c1.continuous.continuousOn fun r hr => hK_sub (hσm_K r hr))).sub
          (Real.continuous_exp.comp_continuousOn (hu.comp hσ_cont hin))
      exact MeasureTheory.MemLp.smul (r := 2) (p := ⊤) (q := 2) hw
        (MeasureTheory.memLp_top_of_bound (hc.aestronglyMeasurable measurableSet_Icc)
          (η / (2 * (‖hw.toLp w‖ + 1)))
          ((MeasureTheory.ae_restrict_iff' measurableSet_Icc).mpr
            (Filter.Eventually.of_forall fun r hr => by
              have hσK : σ r ∈ K := by
                rw [Metric.mem_closedBall, dist_zero_right]; linarith [hσ_ρ r hr]
              have hd_lt : dist (σm r) (σ r) < δ_u := by
                rw [dist_eq_norm]
                have : δ_sup ≤ δ_u / 2 := min_le_right _ _
                linarith [hσm_diff r hr]
              exact le_of_lt (by simpa [Real.dist_eq] using huc (σm r) (hσm_K r hr) (σ r) hσK hd_lt))))
    have hsplit : Em - E0 = hd1_mem.toLp _ + hd2_mem.toLp _ :=
      MeasureTheory.Lp.ext_iff.mpr (by
        filter_upwards [MeasureTheory.Lp.coeFn_sub Em E0, hexp_wm.coeFn_toLp, hexp_w.coeFn_toLp,
          MeasureTheory.Lp.coeFn_add (hd1_mem.toLp _) (hd2_mem.toLp _),
          hd1_mem.coeFn_toLp, hd2_mem.coeFn_toLp] with r h1 h2 h3 h4 h5 h6
        rw [h1, Pi.sub_apply, h2, h3, h4, Pi.add_apply, h5, h6]; module)
    have hn1 : ‖hd1_mem.toLp _‖ ≤ η / 2 := by
      have hsq : ‖hd1_mem.toLp _‖ ^ 2 ≤ (M * ‖hdiff_wm.toLp _‖) ^ 2 := by
        rw [l2_norm_sq_eq_integral hd1_mem, mul_pow, l2_norm_sq_eq_integral hdiff_wm,
            ← MeasureTheory.integral_const_mul]
        refine MeasureTheory.integral_mono_of_nonneg
          (Filter.Eventually.of_forall fun _ => sq_nonneg _)
          ((hdiff_wm.integrable_norm_pow (by norm_num)).const_mul (M ^ 2)) ?_
        exact (MeasureTheory.ae_restrict_iff' measurableSet_Icc).mpr
          (Filter.Eventually.of_forall fun r hr => by
            dsimp only; rw [norm_smul, mul_pow, Real.norm_of_nonneg (Real.exp_nonneg _)]
            exact mul_le_mul_of_nonneg_right
              (pow_le_pow_left₀ (Real.exp_nonneg _) (hM_bd _ (hσm_K r hr)) 2) (sq_nonneg _))
      have h1 : ‖hd1_mem.toLp _‖ ≤ M * ‖hdiff_wm.toLp _‖ := by
        nlinarith [norm_nonneg (hd1_mem.toLp _), mul_nonneg hM_pos.le (norm_nonneg (hdiff_wm.toLp _))]
      have h2 : δ_l2 ≤ η / (4 * M) := min_le_right _ _
      calc ‖hd1_mem.toLp _‖ ≤ M * (2 * δ_l2) :=
            h1.trans (mul_le_mul_of_nonneg_left hwm_l2 hM_pos.le)
        _ ≤ M * (2 * (η / (4 * M))) := mul_le_mul_of_nonneg_left (by linarith) hM_pos.le
        _ = η / 2 := by field_simp; ring
    have hn2 : ‖hd2_mem.toLp _‖ ≤ η / 2 := by
      let q : ℝ := η / (2 * (‖hw.toLp w‖ + 1))
      have hq0 : 0 < q := hδ₁_pos
      have hsq : ‖hd2_mem.toLp _‖ ^ 2 ≤ (q * ‖hw.toLp w‖) ^ 2 := by
        rw [l2_norm_sq_eq_integral hd2_mem, mul_pow, l2_norm_sq_eq_integral hw,
            ← MeasureTheory.integral_const_mul]
        refine MeasureTheory.integral_mono_of_nonneg
          (Filter.Eventually.of_forall fun _ => sq_nonneg _)
          ((hw.integrable_norm_pow (by norm_num)).const_mul (q ^ 2)) ?_
        exact (MeasureTheory.ae_restrict_iff' measurableSet_Icc).mpr
          (Filter.Eventually.of_forall fun r hr => by
            dsimp only; rw [norm_smul, mul_pow]
            have hσK : σ r ∈ K := by
              rw [Metric.mem_closedBall, dist_zero_right]; linarith [hσ_ρ r hr]
            have hd_lt : dist (σm r) (σ r) < δ_u := by
              rw [dist_eq_norm]
              have : δ_sup ≤ δ_u / 2 := min_le_right _ _
              linarith [hσm_diff r hr]
            have hle : ‖Real.exp (u (σm r)) - Real.exp (u (σ r))‖ ≤ q := by
              rw [Real.norm_eq_abs, ← Real.dist_eq]
              exact le_of_lt (huc (σm r) (hσm_K r hr) (σ r) hσK hd_lt)
            exact mul_le_mul_of_nonneg_right (pow_le_pow_left₀ (norm_nonneg _) hle 2) (sq_nonneg _))
      have h1 : ‖hd2_mem.toLp _‖ ≤ q * ‖hw.toLp w‖ := by
        nlinarith [norm_nonneg (hd2_mem.toLp _), mul_nonneg hq0.le (norm_nonneg (hw.toLp w))]
      calc ‖hd2_mem.toLp _‖ ≤ q * (‖hw.toLp w‖ + 1) :=
            h1.trans (mul_le_mul_of_nonneg_left (by linarith) hq0.le)
        _ = η / 2 := by dsimp [q]; field_simp
    rw [hsplit]
    exact (norm_add_le _ _).trans (by linarith)
  have hE0_eq : ‖E0‖ ^ 2 = ∫ r in Set.Icc 0 L, Real.exp (2 * u (σ r)) * ‖w r‖ ^ 2 := by
    rw [l2_norm_sq_eq_integral hexp_w]
    refine MeasureTheory.integral_congr_ae (Filter.Eventually.of_forall fun r => ?_)
    dsimp only; rw [norm_smul, mul_pow, Real.norm_of_nonneg (Real.exp_nonneg _), ← Real.exp_nat_mul]
    push_cast; rfl
  have hEm_le : ‖Em‖ ≤ ‖E0‖ + η := by
    have := norm_add_le E0 (Em - E0); simp only [add_sub_cancel] at this; linarith
  have hη1 : η ≤ 1 := min_le_right _ _
  have hη2 : η ≤ ε / (4 * (‖E0‖ + 1)) := min_le_left _ _
  have hsq_bound : ‖Em‖ ^ 2 < ‖E0‖ ^ 2 + ε := by
    have h1 : ‖Em‖ ^ 2 ≤ (‖E0‖ + η) ^ 2 :=
      pow_le_pow_left₀ (norm_nonneg _) hEm_le 2
    have h2 : 2 * ‖E0‖ * η + η ^ 2 ≤ (2 * ‖E0‖ + 1) * η := by nlinarith
    have h3 : (2 * ‖E0‖ + 1) * η < 4 * (‖E0‖ + 1) * η :=
      mul_lt_mul_of_pos_right (by linarith [norm_nonneg E0]) hη_pos
    have h4 : 4 * (‖E0‖ + 1) * η ≤ ε := by
      calc 4 * (‖E0‖ + 1) * η ≤ 4 * (‖E0‖ + 1) * (ε / (4 * (‖E0‖ + 1))) :=
            mul_le_mul_of_nonneg_left hη2 (by positivity)
        _ = ε := by field_simp
    nlinarith
  exact lt_of_le_of_lt hL_le_Em (hE0_eq ▸ hsq_bound)

lemma setIntegral_inner_left {e : ℂ} {f : ℝ → ℂ} {s : Set ℝ}
    (hf : MeasureTheory.IntegrableOn f s MeasureTheory.volume) :
    ∫ τ in s, @inner ℝ ℂ _ e (f τ) = @inner ℝ ℂ _ e (∫ τ in s, f τ) :=
  by simpa only [innerSL_apply_apply] using (innerSL ℝ e).integral_comp_comm hf

lemma bootstrap_geodesic_regularity {u : ℂ → ℝ} (hu : ContDiffOn ℝ smoothOrder u unitDisc)
    {zStar : ℂ} {L : ℝ} (hL : 0 < L) {γ v W : ℝ → ℂ} {cMom : ℂ}
    (hγ_cont : ContinuousOn γ (Set.Icc 0 L)) (hγ0 : γ 0 = 0) (hγL : γ L = zStar)
    (hγ_in : ∀ r ∈ Set.Icc 0 L, γ r ∈ unitDisc)
    (hv_ftc : ∀ r ∈ Set.Icc 0 L, ∫ τ in (0 : ℝ)..r, v τ = γ r)
    (hv_energy_eq : ∫ r in Set.Icc 0 L, Real.exp (2 * u (γ r)) * ‖v r‖ ^ 2 = L)
    (hW_cont : ContinuousOn W (Set.Icc 0 L))
    (hW_def : ∀ r ∈ Set.Icc 0 L,
      W r = ∫ τ in (0 : ℝ)..r, (Real.exp (2 * u (γ τ)) * ‖v τ‖ ^ 2) • gradU u (γ τ))
    (hv_ae : v =ᵐ[MeasureTheory.volume.restrict (Set.Icc 0 L)]
      fun r => Real.exp (-2 * u (γ r)) • (cMom + W r)) :
    ∃ γ' v₀ a₀ : ℝ → ℂ,
      ContinuousOn γ' (Set.Icc 0 L) ∧
      ContinuousOn v₀ (Set.Icc 0 L) ∧
      ContinuousOn a₀ (Set.Icc 0 L) ∧
      γ' 0 = 0 ∧ γ' L = zStar ∧
      (∀ r ∈ Set.Icc 0 L, γ' r ∈ unitDisc) ∧
      (∀ r ∈ Set.Icc 0 L, HasDerivWithinAt γ' (v₀ r) (Set.Icc 0 L) r) ∧
      (∀ r ∈ Set.Icc 0 L, HasDerivWithinAt v₀ (a₀ r) (Set.Icc 0 L) r) ∧
      (∀ r ∈ Set.Icc 0 L,
        a₀ r = (‖v₀ r‖ ^ 2) • gradU u (γ' r) -
          (2 * @inner ℝ ℂ _ (gradU u (γ' r)) (v₀ r)) • v₀ r) ∧
      (∀ r ∈ Set.Icc 0 L, Real.exp (u (γ' r)) * ‖v₀ r‖ = 1) := by
  have huc : ContinuousOn u unitDisc := hu.continuousOn
  let I := Set.Icc (0 : ℝ) L
  let μ := MeasureTheory.volume.restrict I
  let gForce : ℝ → ℂ := fun r => (Real.exp (2 * u (γ r)) * ‖v r‖ ^ 2) • gradU u (γ r)
  let v₀ : ℝ → ℂ := fun r => Real.exp (-2 * u (γ r)) • (cMom + W r)
  -- Bootstrap: v₀ is continuous -> γ is C^1 -> W is C^1 -> v₀ is C^1 with geodesic equation!
  have hv₀_cont : ContinuousOn v₀ I :=
    (Real.continuous_exp.comp_continuousOn
      (continuousOn_const.mul (huc.comp hγ_cont hγ_in))).smul
      (continuousOn_const.add hW_cont)
  have hγ_prim : ∀ r ∈ I, γ r = ∫ τ in (0 : ℝ)..r, v₀ τ := fun r hr => by
    rw [← hv_ftc r hr, intervalIntegral.integral_of_le hr.1, intervalIntegral.integral_of_le hr.1]
    have hsub : Set.Ioc 0 r ⊆ I := fun τ hτ => ⟨hτ.1.le, hτ.2.trans hr.2⟩
    exact MeasureTheory.integral_congr_ae
      (MeasureTheory.ae_mono (MeasureTheory.Measure.restrict_mono hsub le_rfl) hv_ae)
  have hftc_Icc : ∀ {f : ℝ → ℂ}, ContinuousOn f I → ∀ r ∈ I,
      HasDerivWithinAt (fun q => ∫ τ in (0 : ℝ)..q, f τ) (f r) I r := by
    intro f hf r hr
    let fext : ℝ → ℂ := fun q => f (max 0 (min L q))
    have hmap : ∀ q : ℝ, max 0 (min L q) ∈ I := fun q =>
      ⟨le_max_left _ _, max_le hL.le (min_le_left _ _)⟩
    have hfext_c : Continuous fext :=
      hf.comp_continuous (continuous_const.max (continuous_const.min continuous_id)) hmap
    have heq_f : ∀ q ∈ I, fext q = f q := fun q hq => by
      simp [fext, min_eq_right hq.2, max_eq_right hq.1]
    have hd : HasDerivWithinAt (fun q => ∫ τ in (0 : ℝ)..q, fext τ) (f r) I r := by
      rw [← heq_f r hr]
      exact (intervalIntegral.integral_hasDerivAt_right (hfext_c.intervalIntegrable 0 r)
        (hfext_c.stronglyMeasurableAtFilter _ _) hfext_c.continuousAt).hasDerivWithinAt
    refine hd.congr (fun q hq => intervalIntegral.integral_congr fun τ hτ => ?_)
      (intervalIntegral.integral_congr fun τ hτ => by
        rw [Set.uIcc_of_le hr.1] at hτ; exact (heq_f τ ⟨hτ.1, hτ.2.trans hr.2⟩).symm)
    rw [Set.uIcc_of_le hq.1] at hτ
    exact (heq_f τ ⟨hτ.1, hτ.2.trans hq.2⟩).symm
  have hγ_hd : ∀ r ∈ I, HasDerivWithinAt γ (v₀ r) I r := fun r hr =>
    (hftc_Icc hv₀_cont r hr).congr (fun q hq => hγ_prim q hq) (hγ_prim r hr)
  let g₀ : ℝ → ℂ := fun r => (Real.exp (2 * u (γ r)) * ‖v₀ r‖ ^ 2) • gradU u (γ r)
  have hg₀_cont : ContinuousOn g₀ I :=
    ((Real.continuous_exp.comp_continuousOn
      (continuousOn_const.mul (huc.comp hγ_cont hγ_in))).mul (hv₀_cont.norm.pow 2)).smul
      ((contDiffOn_gradU hu).continuousOn.comp hγ_cont hγ_in)
  have hW_prim : ∀ r ∈ I, W r = ∫ τ in (0 : ℝ)..r, g₀ τ := fun r hr => by
    rw [hW_def r hr]
    rw [intervalIntegral.integral_of_le hr.1, intervalIntegral.integral_of_le hr.1]
    have hg_ae : gForce =ᵐ[μ] g₀ := by
      filter_upwards [hv_ae] with τ hτ; change (Real.exp (2 * u (γ τ)) * ‖v τ‖ ^ 2) • _ = (Real.exp (2 * u (γ τ)) * ‖v₀ τ‖ ^ 2) • _; rw [hτ]
    have hsub : Set.Ioc 0 r ⊆ I := fun τ hτ => ⟨hτ.1.le, hτ.2.trans hr.2⟩
    exact MeasureTheory.integral_congr_ae
      (MeasureTheory.ae_mono (MeasureTheory.Measure.restrict_mono hsub le_rfl) hg_ae)
  have hW_hd : ∀ r ∈ I, HasDerivWithinAt W (g₀ r) I r := fun r hr =>
    (hftc_Icc hg₀_cont r hr).congr (fun q hq => hW_prim q hq) (hW_prim r hr)
  let a₀ : ℝ → ℂ := fun r =>
    (‖v₀ r‖ ^ 2) • gradU u (γ r) - (2 * @inner ℝ ℂ _ (gradU u (γ r)) (v₀ r)) • v₀ r
  have ha₀_cont : ContinuousOn a₀ I :=
    ((hv₀_cont.norm.pow 2).smul ((contDiffOn_gradU hu).continuousOn.comp hγ_cont hγ_in)).sub
      (((continuousOn_const (c := (2 : ℝ))).mul (continuous_inner.comp_continuousOn
        (((contDiffOn_gradU hu).continuousOn.comp hγ_cont hγ_in).prodMk hv₀_cont))).smul hv₀_cont)
  have hv₀_hd : ∀ r ∈ I, HasDerivWithinAt v₀ (a₀ r) I r := fun r hr => by
    have hu_d := hasDerivWithinAt_u_comp hu (hγ_in r hr) (hγ_hd r hr)
    have hexp_d : HasDerivWithinAt (fun q => Real.exp (-2 * u (γ q)))
        (Real.exp (-2 * u (γ r)) * (-2 * @inner ℝ ℂ _ (gradU u (γ r)) (v₀ r))) I r :=
      (hu_d.const_mul (-2 : ℝ)).exp
    have hcW_d : HasDerivWithinAt (fun q => cMom + W q) (g₀ r) I r :=
      (hW_hd r hr).const_add cMom
    refine (hexp_d.smul hcW_d).congr_deriv ?_
    change Real.exp (-2 * u (γ r)) • ((Real.exp (2 * u (γ r)) * ‖v₀ r‖ ^ 2) • gradU u (γ r)) +
      (Real.exp (-2 * u (γ r)) * (-2 * @inner ℝ ℂ _ (gradU u (γ r)) (v₀ r))) • (cMom + W r) =
      ‖v₀ r‖ ^ 2 • gradU u (γ r) -
        (2 * @inner ℝ ℂ _ (gradU u (γ r)) (v₀ r)) • (Real.exp (-2 * u (γ r)) • (cMom + W r))
    rw [smul_smul, smul_smul, ← mul_assoc, ← Real.exp_add,
        show -2 * u (γ r) + 2 * u (γ r) = 0 by ring, Real.exp_zero, one_mul,
        sub_eq_add_neg, ← neg_smul]
    congr 2; ring
  -- Constant unit speed: d/dr (exp(2 u(γ r)) * ‖v₀ r‖^2) = 0 and integral = L
  let Sfn : ℝ → ℝ := fun r => Real.exp (2 * u (γ r)) * ‖v₀ r‖ ^ 2
  have hS_cont : ContinuousOn Sfn I :=
    (Real.continuous_exp.comp_continuousOn
      (continuousOn_const.mul (huc.comp hγ_cont hγ_in))).mul (hv₀_cont.norm.pow 2)
  have hS_deriv0 : ∀ r ∈ Set.Ioo 0 L, HasDerivWithinAt Sfn 0 (Set.Ioo 0 L) r := by
    intro r hr
    have hrI : r ∈ I := Set.Ioo_subset_Icc_self hr
    have hu_d := (hasDerivWithinAt_u_comp hu (hγ_in r hrI) (hγ_hd r hrI)).mono
      Set.Ioo_subset_Icc_self
    have hexp_d := (hu_d.const_mul (2 : ℝ)).exp
    have hns_d := ((hv₀_hd r hrI).mono Set.Ioo_subset_Icc_self).norm_sq
    have hin_a : @inner ℝ ℂ _ (v₀ r) (a₀ r) =
        -(‖v₀ r‖ ^ 2 * @inner ℝ ℂ _ (gradU u (γ r)) (v₀ r)) := by
      dsimp only [a₀]
      rw [inner_sub_right, real_inner_smul_right, real_inner_smul_right,
          real_inner_self_eq_norm_sq, real_inner_comm (v₀ r)]
      ring
    exact (hexp_d.mul hns_d).congr_deriv (by rw [hin_a]; ring)
  have hS_const : ∀ r ∈ I, Sfn r = Sfn 0 := by
    have hioo : ∀ r ∈ Set.Ioo 0 L, Sfn r = Sfn (L / 2) := fun r hr =>
      (convex_Ioo 0 L).is_const_of_fderivWithin_eq_zero
        (fun q hq => (hS_deriv0 q hq).differentiableWithinAt)
        (fun q hq => by
          have hfw := (hS_deriv0 q hq).hasFDerivWithinAt.fderivWithin
            (uniqueDiffWithinAt_Ioo hq)
          rw [hfw]; ext1; simp)
        hr ⟨by linarith, by linarith⟩
    have h0eq : Sfn 0 = Sfn (L / 2) := by
      have ht : Filter.Tendsto (fun n : ℕ => L / ((n : ℝ) + 2)) Filter.atTop (nhds 0) := by
        rw [Metric.tendsto_atTop]; intro ε hε
        rcases exists_nat_one_div_lt (div_pos hε hL) with ⟨N, hN⟩
        refine ⟨N, fun n hn => ?_⟩
        rw [Real.dist_eq, sub_zero, abs_of_pos (by positivity)]
        have h1 : (L / ((n : ℝ) + 2)) ≤ L * (1 / ((N : ℝ) + 1)) := by
          rw [div_eq_mul_inv, one_div]
          exact mul_le_mul_of_nonneg_left
            (inv_anti₀ (by positivity) (by linarith [show (N : ℝ) ≤ n from Nat.cast_le.mpr hn]))
            hL.le
        have h2 : L * (1 / ((N : ℝ) + 1)) < ε := by
          have := mul_lt_mul_of_pos_left hN hL; rwa [mul_div_cancel₀ _ hL.ne'] at this
        linarith
      have hmem : ∀ n : ℕ, L / ((n : ℝ) + 2) ∈ Set.Ioo 0 L := fun n =>
        ⟨by positivity, div_lt_self hL (by linarith [Nat.cast_nonneg (α := ℝ) n])⟩
      have hsc := (hS_cont 0 ⟨le_rfl, hL.le⟩).tendsto.comp
        (Filter.tendsto_inf.mpr ⟨ht, Filter.tendsto_principal.mpr
          (Filter.Eventually.of_forall fun n => Set.Ioo_subset_Icc_self (hmem n))⟩)
      exact tendsto_nhds_unique hsc (by
        have : (Sfn ∘ fun n : ℕ => L / ((n : ℝ) + 2)) = fun _ => Sfn (L / 2) := by
          ext n; exact hioo _ (hmem n)
        rw [this]; exact tendsto_const_nhds)
    have hLeq : Sfn L = Sfn (L / 2) := by
      have ht : Filter.Tendsto (fun n : ℕ => L - L / ((n : ℝ) + 2)) Filter.atTop (nhds L) := by
        rw [Metric.tendsto_atTop]; intro ε hε
        rcases exists_nat_one_div_lt (div_pos hε hL) with ⟨N, hN⟩
        refine ⟨N, fun n hn => ?_⟩
        rw [Real.dist_eq, sub_sub_cancel_left, abs_neg, abs_of_pos (by positivity)]
        have h1 : L / ((n : ℝ) + 2) ≤ L * (1 / ((N : ℝ) + 1)) := by
          rw [div_eq_mul_inv, one_div]
          exact mul_le_mul_of_nonneg_left
            (inv_anti₀ (by positivity) (by linarith [show (N : ℝ) ≤ n from Nat.cast_le.mpr hn]))
            hL.le
        have h2 : L * (1 / ((N : ℝ) + 1)) < ε := by
          have := mul_lt_mul_of_pos_left hN hL; rwa [mul_div_cancel₀ _ hL.ne'] at this
        linarith
      have hmem : ∀ n : ℕ, L - L / ((n : ℝ) + 2) ∈ Set.Ioo 0 L := fun n =>
        ⟨sub_pos.mpr (div_lt_self hL (by linarith [Nat.cast_nonneg (α := ℝ) n])),
         sub_lt_self L (by positivity)⟩
      have hsc := (hS_cont L ⟨hL.le, le_rfl⟩).tendsto.comp
        (Filter.tendsto_inf.mpr ⟨ht, Filter.tendsto_principal.mpr
          (Filter.Eventually.of_forall fun n => Set.Ioo_subset_Icc_self (hmem n))⟩)
      exact tendsto_nhds_unique hsc (by
        have : (Sfn ∘ fun n : ℕ => L - L / ((n : ℝ) + 2)) = fun _ => Sfn (L / 2) := by
          ext n; exact hioo _ (hmem n)
        rw [this]; exact tendsto_const_nhds)
    intro r hr
    rcases eq_or_lt_of_le hr.1 with rfl | h1
    · rfl
    · rcases eq_or_lt_of_le hr.2 with rfl | h2
      · rw [hLeq, h0eq]
      · rw [hioo r ⟨h1, h2⟩, h0eq]
  have hS_one : Sfn 0 = 1 := by
    have hint_eq : ∫ r in I, Sfn r = L := by
      rw [← hv_energy_eq]
      refine MeasureTheory.integral_congr_ae ?_
      filter_upwards [hv_ae] with r hr; change Real.exp (2 * u (γ r)) * ‖v₀ r‖ ^ 2 = _; rw [hr]
    have hconst_int : ∫ r in I, Sfn r = L * Sfn 0 := by
      rw [MeasureTheory.setIntegral_congr_fun measurableSet_Icc (fun r hr => hS_const r hr)]
      simp [Real.volume_real_Icc_of_le hL.le]
    exact mul_left_cancel₀ hL.ne' (by linarith)
  have hunit : ∀ r ∈ I, Real.exp (u (γ r)) * ‖v₀ r‖ = 1 := fun r hr => by
    have hsq : (Real.exp (u (γ r)) * ‖v₀ r‖) ^ 2 = 1 := by
      rw [mul_pow, ← Real.exp_nat_mul]
      simpa [Sfn, hS_one] using hS_const r hr
    nlinarith [mul_nonneg (Real.exp_nonneg (u (γ r))) (norm_nonneg (v₀ r))]
  exact ⟨γ, v₀, a₀, hγ_cont, hv₀_cont, ha₀_cont, hγ0, hγL, hγ_in, hγ_hd, hv₀_hd,
    fun _ _ => rfl, hunit⟩

lemma exists_minimizing_geodesic {u : ℂ → ℝ} (hu : ContDiffOn ℝ smoothOrder u unitDisc)
    (hcomp : ∀ seq : ℕ → ℂ, (∀ m : ℕ, seq m ∈ unitDisc) →
      (∀ ε : ℝ, 0 < ε → ∃ N : ℕ, ∀ m ≥ N, ∀ k ≥ N, discDist u (seq m) (seq k) < ε) →
      ∃ y ∈ unitDisc, Filter.Tendsto (fun m => discDist u (seq m) y) Filter.atTop (nhds 0))
    {zStar : ℂ} (hz : zStar ∈ unitDisc) {L : ℝ} (hL : 0 < L)
    (hdist : discDist u 0 zStar = L) :
    ∃ γ v₀ a₀ : ℝ → ℂ,
      ContinuousOn γ (Set.Icc 0 L) ∧
      ContinuousOn v₀ (Set.Icc 0 L) ∧
      ContinuousOn a₀ (Set.Icc 0 L) ∧
      γ 0 = 0 ∧ γ L = zStar ∧
      (∀ r ∈ Set.Icc 0 L, γ r ∈ unitDisc) ∧
      (∀ r ∈ Set.Icc 0 L, HasDerivWithinAt γ (v₀ r) (Set.Icc 0 L) r) ∧
      (∀ r ∈ Set.Icc 0 L, HasDerivWithinAt v₀ (a₀ r) (Set.Icc 0 L) r) ∧
      (∀ r ∈ Set.Icc 0 L,
        a₀ r = (‖v₀ r‖ ^ 2) • gradU u (γ r) -
          (2 * @inner ℝ ℂ _ (gradU u (γ r)) (v₀ r)) • v₀ r) ∧
      (∀ r ∈ Set.Icc 0 L, Real.exp (u (γ r)) * ‖v₀ r‖ = 1) := by
  have huc : ContinuousOn u unitDisc := hu.continuousOn
  let Kball : Set ℂ := discClosedBall u (L + 1)
  have hKball : IsCompact Kball := isCompact_discClosedBall huc hcomp (L + 1) (by linarith)
  have hKsub : Kball ⊆ unitDisc := fun _ h => h.1
  have h0K : (0 : ℂ) ∈ Kball :=
    ⟨zero_mem_unitDisc, by rw [discDist_self zero_mem_unitDisc]; linarith⟩
  rcases hKball.exists_isMinOn ⟨0, h0K⟩
    (Real.continuous_exp.comp_continuousOn (huc.mono hKsub)) with ⟨zmin, hzmin, hmin_exp⟩
  let mExp : ℝ := Real.exp (u zmin)
  have hmExp : 0 < mExp := Real.exp_pos _
  let εn : ℕ → ℝ := fun n => (2 * ((n : ℝ) + 1))⁻¹
  have hεn_pos : ∀ n : ℕ, 0 < εn n := fun n => by dsimp [εn]; positivity
  have hεn_le : ∀ n : ℕ, εn n ≤ 1 := fun n => by
    dsimp [εn]; exact inv_le_one_of_one_le₀ (by linarith [Nat.cast_nonneg (α := ℝ) n])
  have hseq_ex : ∀ n : ℕ, ∃ η w : ℝ → ℂ,
      ContinuousOn η (Set.Icc 0 L) ∧ η 0 = 0 ∧ η L = zStar ∧
      (∀ r ∈ Set.Icc 0 L, η r ∈ Kball) ∧
      MeasureTheory.AEStronglyMeasurable w (MeasureTheory.volume.restrict (Set.Icc 0 L)) ∧
      (∀ r ∈ Set.Icc 0 L, Real.exp (u (η r)) * ‖w r‖ ≤ (L + 2 * εn n) / L) ∧
      (∀ r ∈ Set.Icc 0 L, η r = ∫ τ in (0 : ℝ)..r, w τ) := by
    intro n
    rcases exists_discPWCurve_lt (u := u) zero_mem_unitDisc hz (hεn_pos n) with ⟨γn, hγn, hln⟩
    rw [hdist] at hln
    rcases reparam_discPWCurve huc hL (hεn_pos n) hγn hln
      with ⟨η, w, hc, h0, h1, hb, haesm, hspd, hftc⟩
    exact ⟨η, w, hc, h0, h1,
      fun r hr => ⟨(hb r hr).1, (hb r hr).2.trans (by linarith [hεn_le n])⟩,
      haesm, hspd, hftc⟩
  choose ηn wn hη_c hη_0 hη_L hη_K hw_aesm hw_spd hw_ftc using hseq_ex
  let Mlip : ℝ := mExp⁻¹ * ((L + 2) / L)
  have hMlip : 0 < Mlip := by dsimp [Mlip]; positivity
  have hwn_bd : ∀ (n : ℕ), ∀ r ∈ Set.Icc 0 L, ‖wn n r‖ ≤ Mlip := fun n r hr => by
    have h1 : mExp ≤ Real.exp (u (ηn n r)) := hmin_exp (hη_K n r hr)
    have h2 : Real.exp (u (ηn n r)) * ‖wn n r‖ ≤ (L + 2) / L :=
      (hw_spd n r hr).trans (div_le_div_of_nonneg_right (by linarith [hεn_le n]) hL.le)
    have h3 : mExp * ‖wn n r‖ ≤ (L + 2) / L :=
      (mul_le_mul_of_nonneg_right h1 (norm_nonneg _)).trans h2
    exact (le_inv_mul_iff₀ hmExp).mpr h3
  let μ := MeasureTheory.volume.restrict (Set.Icc 0 L)
  have hwn_mem : ∀ n : ℕ, MeasureTheory.MemLp (wn n) 2 μ := fun n =>
    memLp_of_bdd_Icc
      ((MeasureTheory.ae_restrict_iff' measurableSet_Icc).mpr
        (Filter.Eventually.of_forall (hwn_bd n))) (hw_aesm n)
  have hη_lip : ∀ (n : ℕ), ∀ r₁ ∈ Set.Icc 0 L, ∀ r₂ ∈ Set.Icc 0 L,
      ‖ηn n r₂ - ηn n r₁‖ ≤ Mlip * |r₂ - r₁| := by
    intro n r₁ hr₁ r₂ hr₂
    have hle_case : ∀ a ∈ Set.Icc 0 L, ∀ b ∈ Set.Icc 0 L, a ≤ b →
        ‖ηn n b - ηn n a‖ ≤ Mlip * (b - a) := by
      intro a ha b hb hab
      have hsub : ηn n b - ηn n a = ∫ τ in a..b, wn n τ := by
        rw [hw_ftc n b hb, hw_ftc n a ha, ← intervalIntegral.integral_add_adjacent_intervals
          (intervalIntegrable_of_memLp_two (hwn_mem n) ⟨le_rfl, hL.le⟩ ha)
          (intervalIntegrable_of_memLp_two (hwn_mem n) ha hb)]
        abel
      rw [hsub]
      calc ‖∫ τ in a..b, wn n τ‖ ≤ ∫ τ in a..b, ‖wn n τ‖ :=
            intervalIntegral.norm_integral_le_integral_norm hab
        _ ≤ ∫ _ in a..b, Mlip := intervalIntegral.integral_mono_on hab
            (intervalIntegrable_of_memLp_two (hwn_mem n) ha hb).norm intervalIntegrable_const
            fun τ hτ => hwn_bd n τ ⟨ha.1.trans hτ.1, hτ.2.trans hb.2⟩
        _ = Mlip * (b - a) := by simp [mul_comm]
    rcases le_total r₁ r₂ with h | h
    · rw [abs_of_nonneg (sub_nonneg.mpr h)]; exact hle_case r₁ hr₁ r₂ hr₂ h
    · rw [norm_sub_rev, abs_sub_comm, abs_of_nonneg (sub_nonneg.mpr h)]
      exact hle_case r₂ hr₂ r₁ hr₁ h
  let I := Set.Icc (0 : ℝ) L
  have _ : CompactSpace I := isCompact_iff_compactSpace.mp isCompact_Icc
  let fn : ℕ → BoundedContinuousFunction I ℂ := fun n =>
    BoundedContinuousFunction.mkOfCompact ⟨fun p : I => ηn n p.1,
      (hη_c n).comp_continuous continuous_subtype_val fun p => p.2⟩
  let A : Set (BoundedContinuousFunction I ℂ) := closure (Set.range fn)
  have hA_in : ∀ (f : BoundedContinuousFunction I ℂ) (p : I), f ∈ A → f p ∈ Kball := by
    intro f p hf
    have hcl : IsClosed {g : BoundedContinuousFunction I ℂ | g p ∈ Kball} :=
      hKball.isClosed.preimage ((BoundedContinuousFunction.evalCLM ℝ p).continuous)
    exact closure_minimal (by rintro _ ⟨n, rfl⟩; exact hη_K n p.1 p.2) hcl hf
  have hA_lip : ∀ f ∈ A, ∀ p q : I, dist (f p) (f q) ≤ Mlip * dist p q := by
    intro f hf p q
    have hcl : IsClosed {g : BoundedContinuousFunction I ℂ | dist (g p) (g q) ≤ Mlip * dist p q} :=
      isClosed_le (((BoundedContinuousFunction.evalCLM ℝ p).continuous).dist
        ((BoundedContinuousFunction.evalCLM ℝ q).continuous)) continuous_const
    refine closure_minimal ?_ hcl hf
    rintro _ ⟨n, rfl⟩
    simpa [fn, dist_eq_norm, Subtype.dist_eq, Real.dist_eq, norm_sub_rev, abs_sub_comm]
      using hη_lip n q.1 q.2 p.1 p.2
  have hA_equi : Equicontinuous (fun f : A => (f.1 : I → ℂ)) := by
    intro p
    rw [Metric.equicontinuousAt_iff]
    intro ε hε
    refine ⟨ε / (Mlip + 1), by positivity, fun q hq f => ?_⟩
    calc dist (f.1 p) (f.1 q) ≤ Mlip * dist p q := hA_lip f.1 f.2 p q
      _ ≤ (Mlip + 1) * dist p q := mul_le_mul_of_nonneg_right (by linarith) dist_nonneg
      _ < (Mlip + 1) * (ε / (Mlip + 1)) := by
          rw [dist_comm]; exact mul_lt_mul_of_pos_left hq (by positivity)
      _ = ε := by field_simp
  have hA_comp : IsCompact A :=
    BoundedContinuousFunction.arzela_ascoli₂ Kball hKball A isClosed_closure hA_in hA_equi
  rcases hA_comp.isSeqCompact (fun n => subset_closure ⟨n, rfl⟩) with ⟨fLim, hfLim, φ, hφ, hf_tend⟩
  let γ : ℝ → ℂ := fun r => if hr : r ∈ I then fLim ⟨r, hr⟩ else 0
  have hγ_on : ∀ r (hr : r ∈ I), γ r = fLim ⟨r, hr⟩ := fun r hr => dif_pos hr
  have hγ_cont : ContinuousOn γ I := by
    intro r hr
    rw [Metric.continuousWithinAt_iff]
    intro ε hε
    rcases Metric.continuousAt_iff.mp (fLim.continuous.continuousAt (x := ⟨r, hr⟩)) ε hε
      with ⟨δ, hδ, h⟩
    refine ⟨δ, hδ, fun q hq hd => ?_⟩
    rw [hγ_on q hq, hγ_on r hr]
    exact h (by simpa [Subtype.dist_eq] using hd)
  have hη_unif : ∀ ε : ℝ, 0 < ε → ∃ N : ℕ, ∀ k ≥ N, ∀ r ∈ I, ‖ηn (φ k) r - γ r‖ < ε := by
    intro ε hε
    rcases Metric.tendsto_atTop.mp hf_tend ε hε with ⟨N, hN⟩
    refine ⟨N, fun k hk r hr => ?_⟩
    rw [hγ_on r hr, ← dist_eq_norm]
    exact lt_of_le_of_lt (BoundedContinuousFunction.dist_coe_le_dist (f := fn (φ k)) (g := fLim) ⟨r, hr⟩) (hN k hk)
  have hγ0 : γ 0 = 0 := by
    have h0I : (0 : ℝ) ∈ I := ⟨le_rfl, hL.le⟩
    refine tendsto_nhds_unique (f := fun k => ηn (φ k) 0) (l := Filter.atTop) ?_
      (by simp [hη_0])
    rw [Metric.tendsto_atTop]; intro ε hε
    rcases hη_unif ε hε with ⟨N, hN⟩
    exact ⟨N, fun k hk => by simpa [dist_eq_norm] using hN k hk 0 h0I⟩
  have hγL : γ L = zStar := by
    have hLI : L ∈ I := ⟨hL.le, le_rfl⟩
    refine tendsto_nhds_unique (f := fun k => ηn (φ k) L) (l := Filter.atTop) ?_
      (by simp [hη_L])
    rw [Metric.tendsto_atTop]; intro ε hε
    rcases hη_unif ε hε with ⟨N, hN⟩
    exact ⟨N, fun k hk => by simpa [dist_eq_norm] using hN k hk L hLI⟩
  have hγ_K : ∀ r ∈ I, γ r ∈ Kball := fun r hr => by
    rw [hγ_on r hr]; exact hA_in fLim ⟨r, hr⟩ hfLim
  have hγ_in : ∀ r ∈ I, γ r ∈ unitDisc := fun r hr => hKsub (hγ_K r hr)
  have hξ_mem : ∀ k : ℕ,
      MeasureTheory.MemLp (fun r => Real.exp (u (ηn (φ k) r)) • wn (φ k) r) 2 μ := by
    intro k
    have hc : ContinuousOn (fun r => Real.exp (u (ηn (φ k) r))) I :=
      Real.continuous_exp.comp_continuousOn
        (huc.comp (hη_c (φ k)) fun r hr => hKsub (hη_K (φ k) r hr))
    exact memLp_of_bdd_Icc (C := (L + 2) / L)
      ((MeasureTheory.ae_restrict_iff' measurableSet_Icc).mpr
        (Filter.Eventually.of_forall fun r hr => by
          rw [norm_smul, Real.norm_of_nonneg (Real.exp_nonneg _)]
          exact (hw_spd (φ k) r hr).trans
            (div_le_div_of_nonneg_right (by linarith [hεn_le (φ k)]) hL.le)))
      ((hc.aestronglyMeasurable measurableSet_Icc).smul (hw_aesm (φ k)))
  let ξk : ℕ → MeasureTheory.Lp ℂ 2 μ := fun k => (hξ_mem k).toLp _
  have hξ_norm : ∀ k : ℕ, ‖ξk k‖ ≤ Real.sqrt L * ((L + 2 * εn (φ k)) / L) := by
    intro k
    let B : ℝ := (L + 2 * εn (φ k)) / L
    have hB : 0 < B := by dsimp [B]; positivity
    have hsq : ‖ξk k‖ ^ 2 ≤ (Real.sqrt L * B) ^ 2 := by
      rw [l2_norm_sq_eq_integral (hξ_mem k), mul_pow, Real.sq_sqrt hL.le]
      calc ∫ r in I, ‖Real.exp (u (ηn (φ k) r)) • wn (φ k) r‖ ^ 2
          ≤ ∫ _ in I, B ^ 2 := by
            refine MeasureTheory.integral_mono_of_nonneg
              (Filter.Eventually.of_forall fun _ => sq_nonneg _)
              (MeasureTheory.integrableOn_const
                (hs := Real.volume_Icc ▸ ENNReal.ofReal_ne_top)) ?_
            exact (MeasureTheory.ae_restrict_iff' measurableSet_Icc).mpr
              (Filter.Eventually.of_forall fun r hr => by
                dsimp only; rw [norm_smul, Real.norm_of_nonneg (Real.exp_nonneg _)]
                exact pow_le_pow_left₀ (by positivity) (hw_spd (φ k) r hr) 2)
        _ = L * B ^ 2 := by simp [I, Real.volume_real_Icc_of_le hL.le]
    nlinarith [norm_nonneg (ξk k), mul_nonneg (Real.sqrt_nonneg L) hB.le]
  let Cξ : ℝ := Real.sqrt L * ((L + 2) / L)
  have hCξ : 0 ≤ Cξ := by dsimp [Cξ]; positivity
  have hξ_bd : ∀ k : ℕ, ‖ξk k‖ ≤ Cξ := fun k =>
    (hξ_norm k).trans (mul_le_mul_of_nonneg_left
      (div_le_div_of_nonneg_right (by linarith [hεn_le (φ k)]) hL.le) (Real.sqrt_nonneg L))
  rcases exists_weak_subseq_hilbert (exists_countable_dense_L2_Icc hL) hCξ hξ_bd with ⟨ψ, ξ, hψ, hξ_weak, _⟩
  have hε_tend : Filter.Tendsto (fun j => εn (φ (ψ j))) Filter.atTop (nhds 0) := by
    rw [Metric.tendsto_atTop]; intro δ hδ
    rcases exists_nat_one_div_lt hδ with ⟨N, hN⟩
    refine ⟨N, fun j hj => ?_⟩
    have hge : (N : ℝ) ≤ (φ (ψ j) : ℝ) :=
      Nat.cast_le.mpr (hj.trans ((hφ.comp hψ).id_le j))
    rw [Real.dist_eq, sub_zero, abs_of_pos (hεn_pos _)]
    dsimp [εn]
    calc (2 * ((φ (ψ j) : ℝ) + 1))⁻¹ ≤ ((N : ℝ) + 1)⁻¹ :=
          inv_anti₀ (by positivity) (by linarith)
      _ < δ := by simpa [one_div] using hN
  have hξ_sq_le : ‖ξ‖ ^ 2 ≤ L := by
    have hlim : Filter.Tendsto (fun j => Real.sqrt L * ((L + 2 * εn (φ (ψ j))) / L) * ‖ξ‖)
        Filter.atTop (nhds (Real.sqrt L * ‖ξ‖)) := by
      have h1 : Filter.Tendsto (fun j => (L + 2 * εn (φ (ψ j))) / L) Filter.atTop (nhds 1) := by
        have := (((tendsto_const_nhds (x := L)).add (hε_tend.const_mul 2)).div_const L)
        simpa [div_self hL.ne'] using this
      simpa using (h1.const_mul (Real.sqrt L)).mul_const ‖ξ‖
    have hsq : ‖ξ‖ ^ 2 ≤ Real.sqrt L * ‖ξ‖ := by
      rw [← @real_inner_self_eq_norm_sq (MeasureTheory.Lp ℂ 2 μ)]
      refine le_of_tendsto_of_tendsto (hξ_weak ξ) hlim (Filter.Eventually.of_forall fun j => ?_)
      exact (le_abs_self _).trans ((abs_real_inner_le_norm (ξk (ψ j)) ξ).trans
        (mul_le_mul_of_nonneg_right (hξ_norm (ψ j)) (norm_nonneg ξ)))
    by_cases h0 : ‖ξ‖ = 0
    · rw [h0]; norm_num; exact hL.le
    · have hp : 0 < ‖ξ‖ := lt_of_le_of_ne (norm_nonneg _) (Ne.symm h0)
      have hle : ‖ξ‖ ≤ Real.sqrt L := le_of_mul_le_mul_right (by simpa [sq] using hsq) hp
      exact (pow_le_pow_left₀ (norm_nonneg _) hle 2).trans (Real.sq_sqrt hL.le).le
  let v : ℝ → ℂ := fun r => Real.exp (-u (γ r)) • (ξ : ℝ → ℂ) r
  rcases hKball.exists_bound_of_continuousOn
    (Real.continuous_exp.comp_continuousOn (huc.mono hKsub).neg) with ⟨Mneg, hMneg⟩
  have hv_mem : MeasureTheory.MemLp v 2 μ := by
    have hc : ContinuousOn (fun r => Real.exp (-u (γ r))) I :=
      Real.continuous_exp.comp_continuousOn (huc.comp hγ_cont hγ_in).neg
    exact MeasureTheory.MemLp.smul (r := 2) (p := ⊤) (q := 2) (MeasureTheory.Lp.memLp ξ)
      (MeasureTheory.memLp_top_of_bound (hc.aestronglyMeasurable measurableSet_Icc) (max Mneg 1)
        ((MeasureTheory.ae_restrict_iff' measurableSet_Icc).mpr
          (Filter.Eventually.of_forall fun r hr => by
            have h0 : ‖Real.exp (-u (γ r))‖ ≤ Mneg := hMneg (γ r) (hγ_K r hr)
            exact h0.trans (le_max_left _ _))))
  have hv_ftc : ∀ r ∈ I, ∫ τ in (0 : ℝ)..r, v τ = γ r := by
    intro r hr
    have hinner_test : ∀ e : ℂ,
        @inner ℝ ℂ _ e (∫ τ in (0 : ℝ)..r, v τ) = @inner ℝ ℂ _ e (γ r) := by
      intro e
      let zf : ℝ → ℂ := Set.indicator (Set.Ioc 0 r) fun τ => Real.exp (-u (γ τ)) • e
      have hzf_mem : MeasureTheory.MemLp zf 2 μ := by
        have hc : ContinuousOn (fun τ => Real.exp (-u (γ τ)) • e) I :=
          (Real.continuous_exp.comp_continuousOn (huc.comp hγ_cont hγ_in).neg).smul
            continuousOn_const
        exact (memLp_of_bdd_Icc
          ((MeasureTheory.ae_restrict_iff' measurableSet_Icc).mpr
            (Filter.Eventually.of_forall fun τ hτ => by
              rw [norm_smul, Real.norm_of_nonneg (Real.exp_nonneg _)]
              have h0 : ‖Real.exp (-u (γ τ))‖ ≤ Mneg := hMneg (γ τ) (hγ_K τ hτ)
              rw [Real.norm_of_nonneg (Real.exp_nonneg _)] at h0
              exact mul_le_mul_of_nonneg_right (h0.trans (le_max_left _ 1)) (norm_nonneg _)))
          (hc.aestronglyMeasurable measurableSet_Icc)).indicator measurableSet_Ioc
      have hsub_r : Set.Ioc 0 r ⊆ I := fun τ hτ => ⟨hτ.1.le, hτ.2.trans hr.2⟩
      have hlhs : @inner ℝ (MeasureTheory.Lp ℂ 2 μ) _ ξ (hzf_mem.toLp zf) =
          @inner ℝ ℂ _ e (∫ τ in (0 : ℝ)..r, v τ) := by
        rw [MeasureTheory.L2.inner_def]
        have hae : (fun τ => @inner ℝ ℂ _ (ξ τ) (hzf_mem.toLp zf τ)) =ᵐ[μ]
            Set.indicator (Set.Ioc 0 r) fun τ => @inner ℝ ℂ _ e (v τ) := by
          filter_upwards [hzf_mem.coeFn_toLp] with τ hτ
          rw [hτ]
          by_cases h : τ ∈ Set.Ioc 0 r
          · simp only [zf, Set.indicator_of_mem h, v, inner_smul_right, real_inner_comm e]
          · simp [zf, Set.indicator_of_notMem h]
        rw [MeasureTheory.integral_congr_ae hae,
            MeasureTheory.integral_indicator measurableSet_Ioc,
            MeasureTheory.Measure.restrict_restrict_of_subset hsub_r,
            intervalIntegral.integral_of_le hr.1]
        have hint : MeasureTheory.Integrable (fun τ => v τ)
            (MeasureTheory.volume.restrict (Set.Ioc 0 r)) :=
          (intervalIntegrable_of_memLp_two hv_mem ⟨le_rfl, hL.le⟩ hr).1
        exact setIntegral_inner_left hint
      have huc_neg : UniformContinuousOn (fun z => Real.exp (-u z)) Kball :=
        hKball.uniformContinuousOn_of_continuous
          (Real.continuous_exp.comp_continuousOn (huc.mono hKsub).neg)
      have hdiff_zero : Filter.Tendsto (fun j =>
          @inner ℝ (MeasureTheory.Lp ℂ 2 μ) _ (ξk (ψ j)) (hzf_mem.toLp zf) -
            @inner ℝ ℂ _ e (ηn (φ (ψ j)) r)) Filter.atTop (nhds 0) := by
        rw [Metric.tendsto_atTop]; intro ε hε
        let denom : ℝ := (Cξ + 1) * (Real.sqrt L + 1) * (‖e‖ + 1)
        have hden : 0 < denom := by dsimp [denom]; positivity
        rcases Metric.uniformContinuousOn_iff.mp huc_neg (ε / denom) (div_pos hε hden)
          with ⟨δ, hδ, hδ_uc⟩
        rcases hη_unif δ hδ with ⟨N, hN⟩
        refine ⟨N, fun j hj => ?_⟩
        let idx := φ (ψ j)
        have hj_ge : N ≤ ψ j := hj.trans (hψ.id_le j)
        have hrep : @inner ℝ (MeasureTheory.Lp ℂ 2 μ) _ (ξk (ψ j)) (hzf_mem.toLp zf) -
            @inner ℝ ℂ _ e (ηn idx r) =
            ∫ τ in Set.Ioc 0 r, (Real.exp (-u (γ τ)) - Real.exp (-u (ηn idx τ))) *
              @inner ℝ ℂ _ (Real.exp (u (ηn idx τ)) • wn idx τ) e := by
          rw [MeasureTheory.L2.inner_def, hw_ftc idx r hr]
          have h1 : @inner ℝ ℂ _ e (∫ τ in (0 : ℝ)..r, wn idx τ) =
              ∫ τ in Set.Ioc 0 r, @inner ℝ ℂ _ e (wn idx τ) := by
            rw [intervalIntegral.integral_of_le hr.1]
            exact (setIntegral_inner_left
              (intervalIntegrable_of_memLp_two (hwn_mem idx) ⟨le_rfl, hL.le⟩ hr).1).symm
          have h2 : ∫ τ, @inner ℝ ℂ _ (ξk (ψ j) τ) (hzf_mem.toLp zf τ) ∂μ =
              ∫ τ in Set.Ioc 0 r, Real.exp (-u (γ τ)) *
                @inner ℝ ℂ _ (Real.exp (u (ηn idx τ)) • wn idx τ) e := by
            have hae : (fun τ => @inner ℝ ℂ _ (ξk (ψ j) τ) (hzf_mem.toLp zf τ)) =ᵐ[μ]
                Set.indicator (Set.Ioc 0 r) fun τ => Real.exp (-u (γ τ)) *
                  @inner ℝ ℂ _ (Real.exp (u (ηn idx τ)) • wn idx τ) e := by
              filter_upwards [(hξ_mem (ψ j)).coeFn_toLp, hzf_mem.coeFn_toLp] with τ ha hb
              rw [ha, hb]
              by_cases h : τ ∈ Set.Ioc 0 r
              · simp only [zf, Set.indicator_of_mem h, real_inner_smul_right, idx]
              · simp [zf, Set.indicator_of_notMem h]
            rw [MeasureTheory.integral_congr_ae hae,
                MeasureTheory.integral_indicator measurableSet_Ioc,
                MeasureTheory.Measure.restrict_restrict_of_subset hsub_r]
          have h3 : ∀ τ : ℝ, @inner ℝ ℂ _ e (wn idx τ) = Real.exp (-u (ηn idx τ)) *
              @inner ℝ ℂ _ (Real.exp (u (ηn idx τ)) • wn idx τ) e := fun τ => by
            rw [inner_smul_left, real_inner_comm]; simp [← mul_assoc, ← Real.exp_add]
          rw [h1, h2]
          simp_rw [h3]
          have hi_a : MeasureTheory.IntegrableOn
              (fun τ => Real.exp (-u (γ τ)) *
                @inner ℝ ℂ _ (Real.exp (u (ηn idx τ)) • wn idx τ) e)
              (Set.Ioc 0 r) MeasureTheory.volume := by
            have hc : ContinuousOn (fun τ => Real.exp (-u (γ τ))) I :=
              Real.continuous_exp.comp_continuousOn (huc.comp hγ_cont hγ_in).neg
            have hint1 := integrableOn_Icc_of_memLp_two (hξ_mem (ψ j))
            have hclm : MeasureTheory.IntegrableOn
                (fun τ => @inner ℝ ℂ _ (Real.exp (u (ηn idx τ)) • wn idx τ) e) I
                MeasureTheory.volume := by
              have h0 := ContinuousLinearMap.integrable_comp (innerSL ℝ e) hint1
              exact MeasureTheory.Integrable.congr h0
                (Filter.Eventually.of_forall fun τ => by change @inner ℝ ℂ _ e _ = _; exact real_inner_comm _ e)
            have hbm : MeasureTheory.IntegrableOn
                (fun τ => Real.exp (-u (γ τ)) *
                  @inner ℝ ℂ _ (Real.exp (u (ηn idx τ)) • wn idx τ) e) I MeasureTheory.volume :=
              MeasureTheory.Integrable.bdd_mul (c := max Mneg 1) hclm
                (hc.aestronglyMeasurable measurableSet_Icc)
                ((MeasureTheory.ae_restrict_iff' measurableSet_Icc).mpr
                  (Filter.Eventually.of_forall fun τ hτ => by
                    have h0 : ‖Real.exp (-u (γ τ))‖ ≤ Mneg := hMneg (γ τ) (hγ_K τ hτ)
                    exact h0.trans (le_max_left Mneg 1)))
            exact hbm.mono_set hsub_r
          have hi_b : MeasureTheory.IntegrableOn
              (fun τ => Real.exp (-u (ηn idx τ)) *
                @inner ℝ ℂ _ (Real.exp (u (ηn idx τ)) • wn idx τ) e)
              (Set.Ioc 0 r) MeasureTheory.volume := by
            simp_rw [← h3]
            exact ((innerSL ℝ e).integrable_comp
              (intervalIntegrable_of_memLp_two (hwn_mem idx) ⟨le_rfl, hL.le⟩ hr).1)
          rw [← MeasureTheory.integral_sub hi_a hi_b]
          exact MeasureTheory.integral_congr_ae
            (Filter.Eventually.of_forall fun τ => by ring)
        rw [Real.dist_eq, sub_zero, hrep, ← Real.norm_eq_abs]
        have hpt : ∀ τ ∈ Set.Ioc 0 r,
            ‖(Real.exp (-u (γ τ)) - Real.exp (-u (ηn idx τ))) *
              @inner ℝ ℂ _ (Real.exp (u (ηn idx τ)) • wn idx τ) e‖ ≤
              (ε / denom) * ‖e‖ * ‖Real.exp (u (ηn idx τ)) • wn idx τ‖ := by
          intro τ hτ
          have hτI := hsub_r hτ
          have hd_lt : dist (γ τ) (ηn idx τ) < δ := by
            rw [dist_comm, dist_eq_norm]; exact hN (ψ j) hj_ge τ hτI
          have hle1 : |Real.exp (-u (γ τ)) - Real.exp (-u (ηn idx τ))| ≤ ε / denom :=
            le_of_lt (by have hh := hδ_uc (γ τ) (hγ_K τ hτI) (ηn idx τ) (hη_K idx τ hτI) hd_lt; simpa [Real.dist_eq] using hh)
          have hle2 : |@inner ℝ ℂ _ (Real.exp (u (ηn idx τ)) • wn idx τ) e| ≤
              ‖Real.exp (u (ηn idx τ)) • wn idx τ‖ * ‖e‖ := abs_real_inner_le_norm _ _
          rw [Real.norm_eq_abs, abs_mul]
          calc |Real.exp (-u (γ τ)) - Real.exp (-u (ηn idx τ))| *
                |@inner ℝ ℂ _ (Real.exp (u (ηn idx τ)) • wn idx τ) e|
              ≤ (ε / denom) * (‖Real.exp (u (ηn idx τ)) • wn idx τ‖ * ‖e‖) :=
                mul_le_mul hle1 hle2 (abs_nonneg _) (by positivity)
            _ = (ε / denom) * ‖e‖ * ‖Real.exp (u (ηn idx τ)) • wn idx τ‖ := by ring
        have hint_n : MeasureTheory.IntegrableOn
            (fun τ => ‖Real.exp (u (ηn idx τ)) • wn idx τ‖) (Set.Ioc 0 r)
            MeasureTheory.volume :=
          MeasureTheory.IntegrableOn.mono_set (integrableOn_Icc_of_memLp_two (hξ_mem (ψ j))).norm hsub_r
        have hint_l1 : ∫ τ in Set.Ioc 0 r, ‖Real.exp (u (ηn idx τ)) • wn idx τ‖ ≤
            Real.sqrt L * Cξ := by
          have hnc : MeasureTheory.MemLp
              (fun τ => ((‖Real.exp (u (ηn idx τ)) • wn idx τ‖ : ℝ) : ℂ)) 2 μ :=
            Complex.ofRealCLM.lipschitz.comp_memLp (map_zero _) (hξ_mem (ψ j)).norm
          have h0 := norm_setIntegral_le_sqrt_mul_L2 hL.le hnc le_rfl hr.1 hr.2
          have hor : ∫ τ in Set.Ioc 0 r,
              ((‖Real.exp (u (ηn idx τ)) • wn idx τ‖ : ℝ) : ℂ) =
              ((∫ τ in Set.Ioc 0 r, ‖Real.exp (u (ηn idx τ)) • wn idx τ‖ : ℝ) : ℂ) :=
            Complex.ofRealCLM.integral_comp_comm hint_n
          rw [intervalIntegral.integral_of_le hr.1, hor, Complex.norm_real] at h0
          have hnn : 0 ≤ ∫ τ in Set.Ioc 0 r, ‖Real.exp (u (ηn idx τ)) • wn idx τ‖ :=
            MeasureTheory.setIntegral_nonneg measurableSet_Ioc fun _ _ => norm_nonneg _
          rw [Real.norm_of_nonneg hnn, sub_zero] at h0
          have hnorm_eq : ‖hnc.toLp _‖ = ‖ξk (ψ j)‖ := by
            have h1 := l2_norm_sq_eq_integral hnc
            simp only [Complex.norm_real, Real.norm_of_nonneg (norm_nonneg _)] at h1
            have h2 := l2_norm_sq_eq_integral (hξ_mem (ψ j))
            nlinarith [norm_nonneg (hnc.toLp _), norm_nonneg (ξk (ψ j))]
          rw [hnorm_eq] at h0
          exact h0.trans (mul_le_mul (Real.sqrt_le_sqrt hr.2) (hξ_bd (ψ j))
            (norm_nonneg _) (Real.sqrt_nonneg _))
        calc ‖∫ τ in Set.Ioc 0 r, (Real.exp (-u (γ τ)) - Real.exp (-u (ηn idx τ))) *
                @inner ℝ ℂ _ (Real.exp (u (ηn idx τ)) • wn idx τ) e‖
            ≤ ∫ τ in Set.Ioc 0 r,
                ‖(Real.exp (-u (γ τ)) - Real.exp (-u (ηn idx τ))) *
                  @inner ℝ ℂ _ (Real.exp (u (ηn idx τ)) • wn idx τ) e‖ :=
              MeasureTheory.norm_integral_le_integral_norm _
          _ ≤ ∫ τ in Set.Ioc 0 r,
                (ε / denom) * ‖e‖ * ‖Real.exp (u (ηn idx τ)) • wn idx τ‖ :=
              MeasureTheory.setIntegral_mono_on
                (by
                  refine MeasureTheory.Integrable.mono' (hint_n.const_mul ((ε / denom) * ‖e‖)) ?_
                    ((MeasureTheory.ae_restrict_iff' measurableSet_Ioc).mpr
                      (Filter.Eventually.of_forall fun τ hτ => by
                        rw [Real.norm_of_nonneg (norm_nonneg _)]; exact hpt τ hτ))
                  have hc1 : ContinuousOn
                      (fun τ => Real.exp (-u (γ τ)) - Real.exp (-u (ηn idx τ))) I :=
                    (Real.continuous_exp.comp_continuousOn (huc.comp hγ_cont hγ_in).neg).sub
                      (Real.continuous_exp.comp_continuousOn
                        (huc.comp (hη_c idx) fun τ hτ => hKsub (hη_K idx τ hτ)).neg)
                  have hm2 : MeasureTheory.AEStronglyMeasurable
                      (fun τ => @inner ℝ ℂ _ (Real.exp (u (ηn idx τ)) • wn idx τ) e) μ := by
                    simpa [real_inner_comm] using
                      (innerSL ℝ e).continuous.comp_aestronglyMeasurable
                        (hξ_mem (ψ j)).1
                  have hm12 : MeasureTheory.AEStronglyMeasurable
                      (fun τ => (Real.exp (-u (γ τ)) - Real.exp (-u (ηn idx τ))) *
                        @inner ℝ ℂ _ (Real.exp (u (ηn idx τ)) • wn idx τ) e)
                      (MeasureTheory.volume.restrict I) :=
                    (hc1.aestronglyMeasurable measurableSet_Icc).mul hm2
                  exact hm12.norm.mono_set hsub_r)
                (hint_n.const_mul _) measurableSet_Ioc hpt
          _ = (ε / denom) * ‖e‖ * ∫ τ in Set.Ioc 0 r,
                ‖Real.exp (u (ηn idx τ)) • wn idx τ‖ := MeasureTheory.integral_const_mul _ _
          _ ≤ (ε / denom) * ‖e‖ * (Real.sqrt L * Cξ) :=
              mul_le_mul_of_nonneg_left hint_l1 (by positivity)
          _ < (ε / denom) * denom := by
              have hlt_d : ‖e‖ * (Real.sqrt L * Cξ) < denom := by
                dsimp [denom]
                have h1 : Real.sqrt L * Cξ < (Cξ + 1) * (Real.sqrt L + 1) := by
                  nlinarith [Real.sqrt_nonneg L, hCξ]
                have h2 : ‖e‖ * (Real.sqrt L * Cξ) ≤ ‖e‖ * ((Cξ + 1) * (Real.sqrt L + 1)) :=
                  mul_le_mul_of_nonneg_left h1.le (norm_nonneg e)
                have h3 : 0 < (Cξ + 1) * (Real.sqrt L + 1) := by positivity
                nlinarith
              rw [mul_assoc]
              exact mul_lt_mul_of_pos_left hlt_d (div_pos hε hden)
          _ = ε := div_mul_cancel₀ ε hden.ne'
      have hη_pt : Filter.Tendsto (fun j => @inner ℝ ℂ _ e (ηn (φ (ψ j)) r))
          Filter.atTop (nhds (@inner ℝ ℂ _ e (γ r))) := by
        refine ((innerSL ℝ e).continuous.tendsto (γ r)).comp ?_
        rw [Metric.tendsto_atTop]; intro ε hε
        rcases hη_unif ε hε with ⟨N, hN⟩
        exact ⟨N, fun j hj => by
          simpa [dist_eq_norm] using hN (ψ j) (hj.trans (hψ.id_le j)) r hr⟩
      have hsum := hdiff_zero.add hη_pt
      simp only [sub_add_cancel, zero_add] at hsum
      rw [← hlhs]
      exact tendsto_nhds_unique (hξ_weak (hzf_mem.toLp zf)) hsum
    have h1 := hinner_test 1
    have hI := hinner_test Complex.I
    simp only [Complex.inner, map_one, Complex.conj_I, mul_one, Complex.mul_re,
      Complex.neg_re, Complex.neg_im, Complex.I_re, Complex.I_im] at h1 hI
    apply Complex.ext
    · linarith
    · linarith
  have hv_energy_eq : ∫ r in I, Real.exp (2 * u (γ r)) * ‖v r‖ ^ 2 = L := by
    have hpt : ∀ r : ℝ, Real.exp (2 * u (γ r)) * ‖v r‖ ^ 2 = ‖(ξ : ℝ → ℂ) r‖ ^ 2 := fun r => by
      change Real.exp (2 * u (γ r)) * ‖Real.exp (-u (γ r)) • (ξ : ℝ → ℂ) r‖ ^ 2 = _
      rw [norm_smul, mul_pow, Real.norm_of_nonneg (Real.exp_nonneg _), ← mul_assoc,
          ← Real.exp_nat_mul, ← Real.exp_add]
      have : 2 * u (γ r) + (2 : ℕ) * -u (γ r) = 0 := by push_cast; ring
      rw [this, Real.exp_zero, one_mul]
    have hle : ∫ r in I, Real.exp (2 * u (γ r)) * ‖v r‖ ^ 2 ≤ L := by
      simp_rw [hpt]; rw [← l2_norm_sq_eq_integral (MeasureTheory.Lp.memLp ξ)]
      have hto : (MeasureTheory.Lp.memLp ξ).toLp ξ = ξ := MeasureTheory.Lp.ext_iff.mpr (MeasureTheory.Lp.memLp ξ).coeFn_toLp
      rwa [hto]
    have hge := energy_lower_bound_L2 huc hz hL hdist hv_mem
      (fun r hr => by rw [hv_ftc r hr]; exact hγ_in r hr)
      (by rw [hv_ftc L ⟨hL.le, le_rfl⟩]; exact hγL)
    have hge' : L ≤ ∫ r in I, Real.exp (2 * u (γ r)) * ‖v r‖ ^ 2 := by
      refine hge.trans_eq (MeasureTheory.setIntegral_congr_fun measurableSet_Icc fun r hr => ?_)
      rw [hv_ftc r hr]
    exact le_antisymm hle hge'
  -- First variation of energy at (γ, v) for all continuous mean-zero variations ω
  let gForce : ℝ → ℂ := fun r => (Real.exp (2 * u (γ r)) * ‖v r‖ ^ 2) • gradU u (γ r)
  have hgForce_int : MeasureTheory.IntegrableOn gForce I MeasureTheory.volume := by
    have hcg : ContinuousOn (fun r => Real.exp (2 * u (γ r)) • gradU u (γ r)) I :=
      (Real.continuous_exp.comp_continuousOn
        (continuousOn_const.mul (huc.comp hγ_cont hγ_in))).smul
        ((contDiffOn_gradU hu).continuousOn.comp hγ_cont hγ_in)
    rcases isCompact_Icc.exists_bound_of_continuousOn hcg with ⟨Mg, hMg⟩
    have hrew : gForce = fun r => ‖v r‖ ^ 2 • (Real.exp (2 * u (γ r)) • gradU u (γ r)) := by
      ext r; change (Real.exp (2 * u (γ r)) * ‖v r‖ ^ 2) • gradU u (γ r) = _; rw [mul_comm, mul_smul]
    rw [hrew]
    have hv2 : MeasureTheory.Integrable (fun r => ‖v r‖ ^ 2) μ :=
      hv_mem.integrable_norm_pow (by norm_num)
    refine MeasureTheory.Integrable.mono' (hv2.const_mul (max Mg 0))
      ((hv2.1.smul (hcg.aestronglyMeasurable measurableSet_Icc))) ?_
    rw [MeasureTheory.ae_restrict_iff' measurableSet_Icc]
    exact Filter.Eventually.of_forall fun r hr => by
      rw [norm_smul, Real.norm_of_nonneg (sq_nonneg _), mul_comm]
      exact mul_le_mul_of_nonneg_right ((hMg r hr).trans (le_max_left _ _)) (sq_nonneg _)
  let W : ℝ → ℂ := fun r => ∫ τ in (0 : ℝ)..r, gForce τ
  have hW_int : ∀ a ∈ I, ∀ b ∈ I, IntervalIntegrable gForce MeasureTheory.volume a b :=
    fun a ha b hb =>
      ⟨hgForce_int.mono_set (Set.Ioc_subset_Icc_self.trans
        (Set.Icc_subset_uIcc.trans (Set.uIcc_subset_Icc ha hb))),
       hgForce_int.mono_set (Set.Ioc_subset_Icc_self.trans
        (Set.Icc_subset_uIcc'.trans (Set.uIcc_subset_Icc ha hb)))⟩
  have hW_cont : ContinuousOn W I :=
    (intervalIntegral.continuousOn_primitive_interval'
      (hW_int 0 ⟨le_rfl, hL.le⟩ L ⟨hL.le, le_rfl⟩) Set.left_mem_uIcc).mono (by rw [Set.uIcc_of_le hL.le])
  have hel : ∀ ω : ℝ → ℂ, Continuous ω → ∫ τ in (0 : ℝ)..L, ω τ = 0 →
      ∫ r in I, (@inner ℝ ℂ _ (gForce r) (∫ τ in (0 : ℝ)..r, ω τ) +
        @inner ℝ ℂ _ (Real.exp (2 * u (γ r)) • v r) (ω r)) = 0 := by
    intro ω hω hω0
    let φv : ℝ → ℂ := fun r => ∫ τ in (0 : ℝ)..r, ω τ
    have hφ_cont : Continuous φv :=
      intervalIntegral.continuous_primitive (fun a b => hω.intervalIntegrable a b) 0
    have hφL : φv L = 0 := hω0
    rcases isCompact_Icc.exists_bound_of_continuousOn hφ_cont.continuousOn with ⟨Mφ, hMφ⟩
    rcases isCompact_Icc.exists_bound_of_continuousOn hω.continuousOn with ⟨Mω, hMω⟩
    rcases (isCompact_Icc.image_of_continuousOn hγ_cont.norm).exists_isMaxOn
      ⟨‖γ 0‖, Set.mem_image_of_mem _ ⟨le_rfl, hL.le⟩⟩ continuousOn_id
      with ⟨_, ⟨rm, hrm, rfl⟩, hrm_max⟩
    have hrm_lt : ‖γ rm‖ < 1 := hγ_in rm hrm
    let ρ : ℝ := (1 + ‖γ rm‖) / 2
    have hρ_lt : ρ < 1 := by dsimp [ρ]; linarith
    let δs : ℝ := (1 - ‖γ rm‖) / (4 * (max Mφ 1))
    have hδs : 0 < δs := by dsimp [δs]; positivity
    have hvar_ball : ∀ s ∈ Metric.closedBall (0 : ℝ) δs, ∀ r ∈ I,
        γ r + s • φv r ∈ Metric.closedBall (0 : ℂ) ρ := by
      intro s hs r hr
      rw [Metric.mem_closedBall, Real.dist_eq, sub_zero] at hs
      rw [Metric.mem_closedBall, dist_zero_right]
      have h1 : ‖γ r‖ ≤ ‖γ rm‖ := hrm_max (Set.mem_image_of_mem _ hr)
      have h2 : ‖φv r‖ ≤ max Mφ 1 := (hMφ r hr).trans (le_max_left _ _)
      have h3 : |s| * ‖φv r‖ ≤ (1 - ‖γ rm‖) / 4 := by
        calc |s| * ‖φv r‖ ≤ δs * max Mφ 1 :=
              mul_le_mul hs h2 (norm_nonneg _) (by positivity)
          _ = (1 - ‖γ rm‖) / 4 := by dsimp [δs]; field_simp
      calc ‖γ r + s • φv r‖ ≤ ‖γ r‖ + ‖s • φv r‖ := norm_add_le _ _
        _ = ‖γ r‖ + |s| * ‖φv r‖ := by rw [norm_smul, Real.norm_eq_abs]
        _ ≤ ρ := by dsimp [ρ]; linarith
    have hKρ_sub : Metric.closedBall (0 : ℂ) ρ ⊆ unitDisc := fun z hzb => by
      rw [Metric.mem_closedBall, dist_zero_right] at hzb; change ‖z‖ < 1; linarith
    rcases (isCompact_closedBall (0 : ℂ) ρ).exists_bound_of_continuousOn
      (Real.continuous_exp.comp_continuousOn
        (continuousOn_const.mul (huc.mono hKρ_sub))) with ⟨Me2, hMe2⟩
    rcases (isCompact_closedBall (0 : ℂ) ρ).exists_bound_of_continuousOn
      ((contDiffOn_gradU hu).continuousOn.mono hKρ_sub) with ⟨Mgr, hMgr⟩
    let F : ℝ → ℝ → ℝ := fun s r =>
      Real.exp (2 * u (γ r + s • φv r)) * ‖v r + s • ω r‖ ^ 2
    let F' : ℝ → ℝ → ℝ := fun s r =>
      2 * (Real.exp (2 * u (γ r + s • φv r)) *
        (@inner ℝ ℂ _ (gradU u (γ r + s • φv r)) (φv r) * ‖v r + s • ω r‖ ^ 2 +
          @inner ℝ ℂ _ (v r + s • ω r) (ω r)))
    have hF_diff : ∀ r ∈ I, ∀ s ∈ Metric.closedBall (0 : ℝ) δs,
        HasDerivAt (fun τ => F τ r) (F' s r) s := by
      intro r hr s hs
      have hzin : γ r + s • φv r ∈ unitDisc := hKρ_sub (hvar_ball s hs r hr)
      have hlin1 : HasDerivAt (fun τ : ℝ => γ r + τ • φv r) (φv r) s := by
        simpa using ((hasDerivAt_id s).smul_const (φv r)).const_add (γ r)
      have hu_d := hasDerivAt_u_comp hu (γ := fun τ => γ r + τ • φv r) hzin hlin1
      have hexp_d : HasDerivAt (fun τ : ℝ => Real.exp (2 * u (γ r + τ • φv r)))
          (Real.exp (2 * u (γ r + s • φv r)) *
            (2 * @inner ℝ ℂ _ (gradU u (γ r + s • φv r)) (φv r))) s :=
        (hu_d.const_mul 2).exp
      have hlin2 : HasDerivAt (fun τ : ℝ => v r + τ • ω r) (ω r) s := by
        simpa using ((hasDerivAt_id s).smul_const (ω r)).const_add (v r)
      have hns_d : HasDerivAt (fun τ : ℝ => ‖v r + τ • ω r‖ ^ 2)
          (2 * @inner ℝ ℂ _ (v r + s • ω r) (ω r)) s := hlin2.norm_sq
      exact (hexp_d.mul hns_d).congr_deriv (by dsimp only [F']; ring)
    let C1 : ℝ := max Me2 1
    let C2 : ℝ := max Mgr 1
    let C3 : ℝ := max Mφ 1
    let C4 : ℝ := max Mω 1
    let bound : ℝ → ℝ := fun r =>
      2 * C1 * (C2 * C3 * (2 * ‖v r‖ ^ 2 + 2 * (δs * C4) ^ 2) +
        (‖v r‖ + δs * C4) * C4)
    have hbound_int : MeasureTheory.Integrable bound μ := by
      have hv2 : MeasureTheory.Integrable (fun r => ‖v r‖ ^ 2) μ :=
        hv_mem.integrable_norm_pow (by norm_num)
      have hv1 : MeasureTheory.Integrable (fun r => ‖v r‖) μ :=
        (integrableOn_Icc_of_memLp_two hv_mem).norm
      have hc : MeasureTheory.Integrable (fun _ : ℝ => (1 : ℝ)) μ :=
        integrable_const_Icc L 1
      refine (((((hv2.const_mul 2).add (hc.const_mul (2 * (δs * C4) ^ 2))).const_mul
        (C2 * C3)).add (((hv1.add (hc.const_mul (δs * C4))).mul_const C4))).const_mul
        (2 * C1)).congr (Filter.Eventually.of_forall fun r => by dsimp [bound]; ring)
    have hF'_bd : ∀ᵐ r ∂μ, ∀ s ∈ Metric.closedBall (0 : ℝ) δs, ‖F' s r‖ ≤ bound r := by
      rw [MeasureTheory.ae_restrict_iff' measurableSet_Icc]
      refine Filter.Eventually.of_forall fun r hr s hs => ?_
      have hzb := hvar_ball s hs r hr
      rw [Metric.mem_closedBall, Real.dist_eq, sub_zero] at hs
      have he : Real.exp (2 * u (γ r + s • φv r)) ≤ C1 := by
        have h0 : ‖Real.exp (2 * u (γ r + s • φv r))‖ ≤ Me2 := hMe2 _ hzb
        rw [Real.norm_of_nonneg (Real.exp_nonneg _)] at h0
        exact h0.trans (le_max_left _ _)
      have hg : ‖gradU u (γ r + s • φv r)‖ ≤ C2 := (hMgr _ hzb).trans (le_max_left _ _)
      have hp : ‖φv r‖ ≤ C3 := (hMφ r hr).trans (le_max_left _ _)
      have ho : ‖ω r‖ ≤ C4 := (hMω r hr).trans (le_max_left _ _)
      have hvn : ‖v r + s • ω r‖ ≤ ‖v r‖ + δs * C4 := by
        calc ‖v r + s • ω r‖ ≤ ‖v r‖ + |s| * ‖ω r‖ := by
              simpa [norm_smul, Real.norm_eq_abs] using norm_add_le (v r) (s • ω r)
          _ ≤ ‖v r‖ + δs * C4 := by
              exact add_le_add_right (mul_le_mul hs ho (norm_nonneg _) hδs.le) _
      have hvsq : ‖v r + s • ω r‖ ^ 2 ≤ 2 * ‖v r‖ ^ 2 + 2 * (δs * C4) ^ 2 := by
        have := pow_le_pow_left₀ (norm_nonneg _) hvn 2
        nlinarith [sq_nonneg (‖v r‖ - δs * C4)]
      have hi1 : |@inner ℝ ℂ _ (gradU u (γ r + s • φv r)) (φv r)| ≤ C2 * C3 :=
        (abs_real_inner_le_norm _ _).trans
          (mul_le_mul hg hp (norm_nonneg _) (by dsimp [C2]; positivity))
      have hi2 : |@inner ℝ ℂ _ (v r + s • ω r) (ω r)| ≤ (‖v r‖ + δs * C4) * C4 :=
        (abs_real_inner_le_norm _ _).trans
          (mul_le_mul hvn ho (norm_nonneg _) (add_nonneg (norm_nonneg _) (by positivity)))
      change ‖2 * (Real.exp (2 * u (γ r + s • φv r)) *
        (@inner ℝ ℂ _ (gradU u (γ r + s • φv r)) (φv r) * ‖v r + s • ω r‖ ^ 2 +
          @inner ℝ ℂ _ (v r + s • ω r) (ω r)))‖ ≤ bound r
      dsimp only [bound]
      rw [Real.norm_eq_abs, abs_mul, abs_mul,
          show |(2 : ℝ)| = 2 by norm_num, abs_of_pos (Real.exp_pos _)]
      have hterm_a : |@inner ℝ ℂ _ (gradU u (γ r + s • φv r)) (φv r) * ‖v r + s • ω r‖ ^ 2| ≤
          C2 * C3 * (2 * ‖v r‖ ^ 2 + 2 * (δs * C4) ^ 2) := by
        rw [abs_mul, abs_of_nonneg (sq_nonneg ‖v r + s • ω r‖)]
        exact mul_le_mul hi1 hvsq (sq_nonneg _) (by dsimp [C2, C3]; positivity)
      have hsum_abs := (abs_add_le
        (@inner ℝ ℂ _ (gradU u (γ r + s • φv r)) (φv r) * ‖v r + s • ω r‖ ^ 2)
        (@inner ℝ ℂ _ (v r + s • ω r) (ω r))).trans (add_le_add hterm_a hi2)
      have hmul : Real.exp (2 * u (γ r + s • φv r)) *
            |@inner ℝ ℂ _ (gradU u (γ r + s • φv r)) (φv r) * ‖v r + s • ω r‖ ^ 2 +
              @inner ℝ ℂ _ (v r + s • ω r) (ω r)| ≤
          C1 * (C2 * C3 * (2 * ‖v r‖ ^ 2 + 2 * (δs * C4) ^ 2) + (‖v r‖ + δs * C4) * C4) :=
        mul_le_mul he hsum_abs (abs_nonneg _) (by dsimp [C1]; positivity)
      linarith
    have hF_meas : ∀ᶠ s in nhds (0 : ℝ), MeasureTheory.AEStronglyMeasurable (F s) μ := by
      filter_upwards [Metric.closedBall_mem_nhds (0 : ℝ) hδs] with s hs
      have hc : ContinuousOn (fun r => Real.exp (2 * u (γ r + s • φv r))) I :=
        Real.continuous_exp.comp_continuousOn (continuousOn_const.mul
          (huc.comp (hγ_cont.add ((continuousOn_const (c := s)).smul hφ_cont.continuousOn))
            fun r hr => hKρ_sub (hvar_ball s hs r hr)))
      have hvm : MeasureTheory.AEStronglyMeasurable (fun r => ‖v r + s • ω r‖ ^ 2) μ :=
        ((hv_mem.1.add (hω.continuousOn.aestronglyMeasurable measurableSet_Icc |>.const_smul s)).norm).pow 2
      exact (hc.aestronglyMeasurable measurableSet_Icc).mul hvm
    have hF0_int : MeasureTheory.Integrable (F 0) μ := by
      have hc : ContinuousOn (fun r => Real.exp (2 * u (γ r))) I :=
        Real.continuous_exp.comp_continuousOn (continuousOn_const.mul (huc.comp hγ_cont hγ_in))
      have h0b : (0 : ℝ) ∈ Metric.closedBall (0 : ℝ) δs := Metric.mem_closedBall_self hδs.le
      refine (MeasureTheory.Integrable.bdd_mul (c := C1)
        (hv_mem.integrable_norm_pow (by norm_num))
        (hc.aestronglyMeasurable measurableSet_Icc)
        ((MeasureTheory.ae_restrict_iff' measurableSet_Icc).mpr
          (Filter.Eventually.of_forall fun r hr => by
            have h0 : ‖Real.exp (2 * u (γ r))‖ ≤ Me2 :=
              hMe2 _ (by simpa using hvar_ball 0 h0b r hr)
            exact h0.trans (le_max_left Me2 1)))).congr
        (Filter.Eventually.of_forall fun r => by simp [F])
    have hF'0_meas : MeasureTheory.AEStronglyMeasurable (F' 0) μ := by
      have hc1 : ContinuousOn (fun r => Real.exp (2 * u (γ r))) I :=
        Real.continuous_exp.comp_continuousOn (continuousOn_const.mul (huc.comp hγ_cont hγ_in))
      have hc2 : ContinuousOn (fun r => @inner ℝ ℂ _ (gradU u (γ r)) (φv r)) I :=
        continuous_inner.comp_continuousOn
          (((contDiffOn_gradU hu).continuousOn.comp hγ_cont hγ_in).prodMk hφ_cont.continuousOn)
      have hm3 : MeasureTheory.AEStronglyMeasurable (fun r => @inner ℝ ℂ _ (v r) (ω r)) μ :=
        continuous_inner.comp_aestronglyMeasurable
          (hv_mem.1.prodMk (hω.continuousOn.aestronglyMeasurable measurableSet_Icc))
      have hm := ((hc1.aestronglyMeasurable measurableSet_Icc).mul
        (((hc2.aestronglyMeasurable measurableSet_Icc).mul (hv_mem.1.norm.pow 2)).add hm3)).const_mul 2
      exact hm.congr (Filter.Eventually.of_forall fun r => by simp [F'])
    have hderiv := (hasDerivAt_integral_of_dominated_loc_of_deriv_le
      (Metric.closedBall_mem_nhds (0 : ℝ) hδs) hF_meas hF0_int hF'0_meas hF'_bd hbound_int
      ((MeasureTheory.ae_restrict_iff' measurableSet_Icc).mpr
        (Filter.Eventually.of_forall fun r hr s hs => hF_diff r hr s hs))).2
    have hmin : IsLocalMin (fun s => ∫ r, F s r ∂μ) 0 := by
      filter_upwards [Metric.closedBall_mem_nhds (0 : ℝ) hδs] with s hs
      have h0eq : ∫ r, F 0 r ∂μ = L := by
        simpa [F, μ] using hv_energy_eq
      rw [h0eq]
      have hvs_mem : MeasureTheory.MemLp (fun r => v r + s • ω r) 2 μ :=
        hv_mem.add ((memLp_of_bdd_Icc
          ((MeasureTheory.ae_restrict_iff' measurableSet_Icc).mpr
            (Filter.Eventually.of_forall fun r hr => hMω r hr))
          (hω.continuousOn.aestronglyMeasurable measurableSet_Icc)).const_smul s)
      have hprim : ∀ r ∈ I, ∫ τ in (0 : ℝ)..r, (v τ + s • ω τ) = γ r + s • φv r := fun r hr => by
        have hi1 := intervalIntegrable_of_memLp_two hv_mem ⟨le_rfl, hL.le⟩ hr
        have hi2 : IntervalIntegrable (fun τ => s • ω τ) MeasureTheory.volume 0 r :=
          (hω.const_smul s).intervalIntegrable 0 r
        rw [intervalIntegral.integral_add hi1 hi2, intervalIntegral.integral_smul, hv_ftc r hr]
      have hlb := energy_lower_bound_L2 huc hz hL hdist hvs_mem
        (fun r hr => by rw [hprim r hr]; exact hKρ_sub (hvar_ball s hs r hr))
        (by rw [hprim L ⟨hL.le, le_rfl⟩, hγL, hφL, smul_zero, add_zero])
      refine hlb.trans_eq (MeasureTheory.setIntegral_congr_fun measurableSet_Icc fun r hr => ?_)
      rw [hprim r hr]
    have hzero : ∫ r, F' 0 r ∂μ = 0 := hmin.hasDerivAt_eq_zero hderiv
    have hrew : ∫ r, F' 0 r ∂μ = 2 * ∫ r in I,
        (@inner ℝ ℂ _ (gForce r) (φv r) +
          @inner ℝ ℂ _ (Real.exp (2 * u (γ r)) • v r) (ω r)) := by
      change (∫ r in I, F' 0 r) = _
      rw [← MeasureTheory.integral_const_mul]
      refine MeasureTheory.setIntegral_congr_fun measurableSet_Icc fun r _ => ?_
      simp only [F', zero_smul, add_zero, gForce, inner_smul_left, RCLike.conj_to_real]
      ring
    rw [hrew] at hzero; linarith
  -- Fubini integration by parts: ∫_I ⟨gForce r, ∫_0^r ω⟩ = -∫_I ⟨W τ, ω τ⟩ when ∫_0^L ω = 0
  have hibp : ∀ ω : ℝ → ℂ, Continuous ω → ∫ τ in (0 : ℝ)..L, ω τ = 0 →
      ∫ r in I, @inner ℝ ℂ _ (gForce r) (∫ τ in (0 : ℝ)..r, ω τ) =
        -∫ τ in I, @inner ℝ ℂ _ (W τ) (ω τ) := by
    intro ω hω hω0
    let K2 : ℝ × ℝ → ℝ := fun p =>
      if p.2 ≤ p.1 then @inner ℝ ℂ _ (gForce p.1) (ω p.2) else 0
    rcases isCompact_Icc.exists_bound_of_continuousOn hω.continuousOn with ⟨Mω, hMω⟩
    have hprod_int : MeasureTheory.Integrable K2 (μ.prod μ) := by
      have hdom : MeasureTheory.Integrable
          (fun p : ℝ × ℝ => ‖gForce p.1‖ * max Mω 0) (μ.prod μ) :=
        hgForce_int.norm.mul_prod (integrable_const_Icc L (max Mω 0))
      have hm_inner : MeasureTheory.AEStronglyMeasurable
          (fun p : ℝ × ℝ => @inner ℝ ℂ _ (gForce p.1) (ω p.2)) (μ.prod μ) :=
        continuous_inner.comp_aestronglyMeasurable
          ((hgForce_int.1.comp_quasiMeasurePreserving MeasureTheory.Measure.quasiMeasurePreserving_fst).prodMk
           ((hω.continuousOn.aestronglyMeasurable measurableSet_Icc).comp_quasiMeasurePreserving
             MeasureTheory.Measure.quasiMeasurePreserving_snd))
      have hms : MeasurableSet {p : ℝ × ℝ | p.2 ≤ p.1} :=
        isClosed_le continuous_snd continuous_fst |>.measurableSet
      have hmK : MeasureTheory.AEStronglyMeasurable K2 (μ.prod μ) := by
        have : K2 = Set.indicator {p : ℝ × ℝ | p.2 ≤ p.1}
            (fun p => @inner ℝ ℂ _ (gForce p.1) (ω p.2)) := by
          ext p; by_cases h : p.2 ≤ p.1 <;> simp [K2, h]
        rw [this]; exact hm_inner.indicator hms
      refine hdom.mono' hmK ?_
      have hae2 : ∀ᵐ p ∂(μ.prod μ), p.2 ∈ I :=
        MeasureTheory.Measure.quasiMeasurePreserving_snd.ae
          ((MeasureTheory.ae_restrict_iff' measurableSet_Icc).mpr
            (Filter.Eventually.of_forall fun τ hτ => hτ))
      filter_upwards [hae2] with p hp2
      dsimp [K2]
      split_ifs
      · exact (abs_real_inner_le_norm _ _).trans
          (mul_le_mul_of_nonneg_left ((hMω p.2 hp2).trans (le_max_left _ _)) (norm_nonneg _))
      · rw [abs_zero]; exact mul_nonneg (norm_nonneg _) (le_max_right _ _)
    have hswap := MeasureTheory.integral_integral_swap (f := fun r τ => K2 (r, τ)) hprod_int
    have hlhs : ∫ r, (∫ τ, K2 (r, τ) ∂μ) ∂μ =
        ∫ r in I, @inner ℝ ℂ _ (gForce r) (∫ τ in (0 : ℝ)..r, ω τ) := by
      refine MeasureTheory.setIntegral_congr_fun measurableSet_Icc fun r hr => ?_
      have h1 : (fun τ => K2 (r, τ)) =
          Set.indicator (Set.Iic r) (fun τ => @inner ℝ ℂ _ (gForce r) (ω τ)) := by
        ext τ; by_cases h : τ ≤ r <;> simp [K2, h]
      rw [h1, MeasureTheory.integral_indicator measurableSet_Iic,
          MeasureTheory.Measure.restrict_restrict measurableSet_Iic]
      have hset : Set.Iic r ∩ I = Set.Icc 0 r := by
        ext τ; simp only [Set.mem_inter_iff, Set.mem_Iic, Set.mem_Icc, I]
        exact ⟨fun ⟨h1, h2, _⟩ => ⟨h2, h1⟩, fun ⟨h1, h2⟩ => ⟨h2, h1, h2.trans hr.2⟩⟩
      rw [hset, MeasureTheory.integral_Icc_eq_integral_Ioc, intervalIntegral.integral_of_le hr.1]
      exact setIntegral_inner_left (hω.intervalIntegrable 0 r).1
    have hrhs : ∫ τ, (∫ r, K2 (r, τ) ∂μ) ∂μ = -∫ τ in I, @inner ℝ ℂ _ (W τ) (ω τ) := by
      have h1 : ∫ τ, (∫ r, K2 (r, τ) ∂μ) ∂μ =
          ∫ τ in I, @inner ℝ ℂ _ (W L - W τ) (ω τ) := by
        refine MeasureTheory.setIntegral_congr_fun measurableSet_Icc fun τ hτ => ?_
        have hk : (fun r => K2 (r, τ)) =
            Set.indicator (Set.Ici τ) (fun r => @inner ℝ ℂ _ (gForce r) (ω τ)) := by
          ext r; by_cases h : τ ≤ r <;> simp [K2, h]
        rw [hk, MeasureTheory.integral_indicator measurableSet_Ici,
            MeasureTheory.Measure.restrict_restrict measurableSet_Ici]
        have hset : Set.Ici τ ∩ I = Set.Icc τ L := by
          ext r; simp only [Set.mem_inter_iff, Set.mem_Ici, Set.mem_Icc, I]
          exact ⟨fun ⟨h1, _, h2⟩ => ⟨h1, h2⟩, fun ⟨h1, h2⟩ => ⟨h1, hτ.1.trans h1, h2⟩⟩
        rw [hset, MeasureTheory.integral_Icc_eq_integral_Ioc]
        have hcomm : ∫ r in Set.Ioc τ L, @inner ℝ ℂ _ (gForce r) (ω τ) =
            @inner ℝ ℂ _ (∫ r in τ..L, gForce r) (ω τ) := by
          rw [intervalIntegral.integral_of_le hτ.2, real_inner_comm]
          have h0 : ∫ r in Set.Ioc τ L, @inner ℝ ℂ _ (ω τ) (gForce r) =
              @inner ℝ ℂ _ (ω τ) (∫ r in Set.Ioc τ L, gForce r) :=
            setIntegral_inner_left (hW_int τ hτ L ⟨hL.le, le_rfl⟩).1
          rw [← h0]
          exact MeasureTheory.setIntegral_congr_fun measurableSet_Ioc fun r _ =>
            real_inner_comm _ _
        have hsubW : ∫ r in τ..L, gForce r = W L - W τ := by
          dsimp [W]
          rw [← intervalIntegral.integral_add_adjacent_intervals
            (hW_int 0 ⟨le_rfl, hL.le⟩ τ hτ) (hW_int τ hτ L ⟨hL.le, le_rfl⟩)]
          abel
        rw [hcomm, hsubW]
      rw [h1]
      have hconst0 : ∫ τ in I, @inner ℝ ℂ _ (W L) (ω τ) = 0 := by
        rw [MeasureTheory.integral_Icc_eq_integral_Ioc]
        rw [setIntegral_inner_left (hω.continuousOn.integrableOn_Icc.mono_set
            Set.Ioc_subset_Icc_self),
          ← intervalIntegral.integral_of_le hL.le, hω0, inner_zero_right]
      have hi1 : MeasureTheory.IntegrableOn (fun τ => @inner ℝ ℂ _ (W L) (ω τ)) I
          MeasureTheory.volume :=
        (continuous_inner.comp_continuousOn
          (continuousOn_const.prodMk hω.continuousOn)).integrableOn_Icc
      have hi2 : MeasureTheory.IntegrableOn (fun τ => @inner ℝ ℂ _ (W τ) (ω τ)) I
          MeasureTheory.volume :=
        (continuous_inner.comp_continuousOn
          (hW_cont.prodMk hω.continuousOn)).integrableOn_Icc
      simp_rw [inner_sub_left]
      rw [MeasureTheory.integral_sub hi1 hi2, hconst0, zero_sub]
    rw [← hlhs, hswap, hrhs]
  -- du Bois-Reymond lemma: exp(2 u(γ)) v - W = c₀ a.e. on [0, L]
  let pMom : ℝ → ℂ := fun r => Real.exp (2 * u (γ r)) • v r - W r
  have hpMom_mem : MeasureTheory.MemLp pMom 2 μ := by
    have hc1 : ContinuousOn (fun r => Real.exp (2 * u (γ r))) I :=
      Real.continuous_exp.comp_continuousOn (continuousOn_const.mul (huc.comp hγ_cont hγ_in))
    rcases isCompact_Icc.exists_bound_of_continuousOn hc1 with ⟨Mc, hMc⟩
    rcases isCompact_Icc.exists_bound_of_continuousOn hW_cont with ⟨Mw, hMw⟩
    refine (MeasureTheory.MemLp.smul (r := 2) (p := ⊤) (q := 2) hv_mem
      (MeasureTheory.memLp_top_of_bound (hc1.aestronglyMeasurable measurableSet_Icc) (max Mc 1)
        ((MeasureTheory.ae_restrict_iff' measurableSet_Icc).mpr
          (Filter.Eventually.of_forall fun r hr =>
            (hMc r hr).trans (le_max_left _ _))))).sub
      (memLp_of_bdd_Icc
        ((MeasureTheory.ae_restrict_iff' measurableSet_Icc).mpr
          (Filter.Eventually.of_forall fun r hr => hMw r hr))
        (hW_cont.aestronglyMeasurable measurableSet_Icc))
  let cMom : ℂ := L⁻¹ • ∫ r in (0 : ℝ)..L, pMom r
  have hdiff_mom : MeasureTheory.MemLp (fun r => pMom r - cMom) 2 μ :=
    hpMom_mem.sub (memLp_const_Icc L cMom)
  have horth_bcf : ∀ ψb : BoundedContinuousFunction ℝ ℂ,
      @inner ℝ (MeasureTheory.Lp ℂ 2 μ) _ (hdiff_mom.toLp _)
        (bcfToLpIcc L ψb) = 0 := by
    intro ψb
    let mψ : ℂ := L⁻¹ • ∫ τ in (0 : ℝ)..L, (ψb : ℝ → ℂ) τ
    let ω : ℝ → ℂ := fun r => ψb r - mψ
    have hω_cont : Continuous ω := ψb.continuous.sub continuous_const
    have hω0 : ∫ τ in (0 : ℝ)..L, ω τ = 0 := by
      dsimp [ω]
      rw [intervalIntegral.integral_sub (ψb.continuous.intervalIntegrable 0 L)
        intervalIntegrable_const, intervalIntegral.integral_const, sub_zero, smul_smul,
        mul_inv_cancel₀ hL.ne', one_smul, sub_self]
    have h1 := hel ω hω_cont hω0
    have hsplit_el : ∫ r in I, (@inner ℝ ℂ _ (gForce r) (∫ τ in (0 : ℝ)..r, ω τ) +
        @inner ℝ ℂ _ (Real.exp (2 * u (γ r)) • v r) (ω r)) =
        (∫ r in I, @inner ℝ ℂ _ (gForce r) (∫ τ in (0 : ℝ)..r, ω τ)) +
          ∫ r in I, @inner ℝ ℂ _ (Real.exp (2 * u (γ r)) • v r) (ω r) := by
      have hφc : Continuous (fun r => ∫ τ in (0 : ℝ)..r, ω τ) :=
        intervalIntegral.continuous_primitive (fun a b => hω_cont.intervalIntegrable a b) 0
      rcases isCompact_Icc.exists_bound_of_continuousOn hφc.continuousOn with ⟨Mp, hMp⟩
      have hgi : MeasureTheory.IntegrableOn
          (fun r => @inner ℝ ℂ _ (gForce r) (∫ τ in (0 : ℝ)..r, ω τ)) I MeasureTheory.volume :=
        (hgForce_int.norm.mul_const (max Mp 0)).mono'
          (continuous_inner.comp_aestronglyMeasurable
            (hgForce_int.1.prodMk (hφc.continuousOn.aestronglyMeasurable measurableSet_Icc)))
          ((MeasureTheory.ae_restrict_iff' measurableSet_Icc).mpr
            (Filter.Eventually.of_forall fun r hr => by
              rw [Real.norm_eq_abs]
              exact (abs_real_inner_le_norm _ _).trans (mul_le_mul_of_nonneg_left
                ((hMp r hr).trans (le_max_left Mp 0)) (norm_nonneg _))))
      have hvi : MeasureTheory.IntegrableOn
          (fun r => @inner ℝ ℂ _ (Real.exp (2 * u (γ r)) • v r) (ω r)) I MeasureTheory.volume := by
        rcases isCompact_Icc.exists_bound_of_continuousOn hW_cont with ⟨Mw, hMw⟩
        have hm1 := hpMom_mem.add (memLp_of_bdd_Icc (C := Mw)
          ((MeasureTheory.ae_restrict_iff' measurableSet_Icc).mpr
            (Filter.Eventually.of_forall fun r hr => hMw r hr))
          (hW_cont.aestronglyMeasurable measurableSet_Icc))
        rcases isCompact_Icc.exists_bound_of_continuousOn hω_cont.continuousOn with ⟨Mo, hMo⟩
        have hm2 := memLp_of_bdd_Icc (L := L) (C := Mo)
          ((MeasureTheory.ae_restrict_iff' measurableSet_Icc).mpr
            (Filter.Eventually.of_forall fun r hr => hMo r hr))
          hω_cont.aestronglyMeasurable
        exact (MeasureTheory.L2.integrable_inner (𝕜 := ℝ) (hm1.toLp _) (hm2.toLp _)).congr
          (by filter_upwards [hm1.coeFn_toLp, hm2.coeFn_toLp] with r ha hb; rw [ha, hb]; simp [pMom])
      exact MeasureTheory.integral_add hgi hvi
    rw [hsplit_el, hibp ω hω_cont hω0] at h1
    have hp_orth : ∫ r in I, @inner ℝ ℂ _ (pMom r) (ω r) = 0 := by
      have hi1 : MeasureTheory.IntegrableOn
          (fun r => @inner ℝ ℂ _ (Real.exp (2 * u (γ r)) • v r) (ω r)) I
          MeasureTheory.volume := by
        have hmem1 := hpMom_mem.add (by
          rcases isCompact_Icc.exists_bound_of_continuousOn hW_cont with ⟨Mw, hMw⟩
          exact memLp_of_bdd_Icc
            ((MeasureTheory.ae_restrict_iff' measurableSet_Icc).mpr
              (Filter.Eventually.of_forall fun r hr => hMw r hr))
            (hW_cont.aestronglyMeasurable measurableSet_Icc))
        rcases isCompact_Icc.exists_bound_of_continuousOn hω_cont.continuousOn with ⟨Mo, hMo⟩
        have hωm : MeasureTheory.MemLp ω 2 μ := memLp_of_bdd_Icc
          ((MeasureTheory.ae_restrict_iff' measurableSet_Icc).mpr
            (Filter.Eventually.of_forall fun r hr => hMo r hr))
          (hω_cont.continuousOn.aestronglyMeasurable measurableSet_Icc)
        have hint := MeasureTheory.L2.integrable_inner (𝕜 := ℝ) (hmem1.toLp _) (hωm.toLp _)
        refine hint.congr ?_
        filter_upwards [hmem1.coeFn_toLp, hωm.coeFn_toLp] with r ha hb
        rw [ha, hb]; simp [pMom]
      have hi2 : MeasureTheory.IntegrableOn (fun r => @inner ℝ ℂ _ (W r) (ω r)) I
          MeasureTheory.volume :=
        (continuous_inner.comp_continuousOn (hW_cont.prodMk hω_cont.continuousOn)).integrableOn_Icc
      have heq : ∫ r in I, @inner ℝ ℂ _ (pMom r) (ω r) =
          (∫ r in I, @inner ℝ ℂ _ (Real.exp (2 * u (γ r)) • v r) (ω r)) -
            ∫ r in I, @inner ℝ ℂ _ (W r) (ω r) := by
        rw [← MeasureTheory.integral_sub hi1 hi2]
        exact MeasureTheory.setIntegral_congr_fun measurableSet_Icc fun r _ => by
          simp [pMom, inner_sub_left]
      linarith
    have hc_orth : ∫ r in I, @inner ℝ ℂ _ cMom (ω r) = 0 := by
      rw [MeasureTheory.integral_Icc_eq_integral_Ioc]
      rw [setIntegral_inner_left (hω_cont.continuousOn.integrableOn_Icc.mono_set Set.Ioc_subset_Icc_self),
          ← intervalIntegral.integral_of_le hL.le, hω0, inner_zero_right]
    have hm_zero : ∫ r in I, @inner ℝ ℂ _ (pMom r - cMom) mψ = 0 := by
      have hmean : ∫ r in (0 : ℝ)..L, (pMom r - cMom) = 0 := by
        rw [intervalIntegral.integral_sub
          (intervalIntegrable_of_memLp_two hpMom_mem ⟨le_rfl, hL.le⟩ ⟨hL.le, le_rfl⟩)
          intervalIntegrable_const, intervalIntegral.integral_const,
          sub_zero, smul_smul, mul_inv_cancel₀ hL.ne', one_smul, sub_self]
      rw [MeasureTheory.integral_Icc_eq_integral_Ioc,
          MeasureTheory.setIntegral_congr_fun measurableSet_Ioc
            (fun r _ => real_inner_comm mψ (pMom r - cMom)),
          setIntegral_inner_left
            (intervalIntegrable_of_memLp_two hdiff_mom ⟨le_rfl, hL.le⟩ ⟨hL.le, le_rfl⟩).1,
          ← intervalIntegral.integral_of_le hL.le, hmean, inner_zero_right]
    rw [MeasureTheory.L2.inner_def]
    have hae : (fun r => @inner ℝ ℂ _ (hdiff_mom.toLp _ r)
        (bcfToLpIcc L ψb r)) =ᵐ[μ]
        fun r => (@inner ℝ ℂ _ (pMom r) (ω r) - @inner ℝ ℂ _ cMom (ω r)) +
          @inner ℝ ℂ _ (pMom r - cMom) mψ := by
      filter_upwards [hdiff_mom.coeFn_toLp, bcfToLpIcc_coeFn L ψb] with r ha hb
      rw [ha, hb]
      have : (ψb : ℝ → ℂ) r = ω r + mψ := by simp [ω]
      rw [this, inner_add_right, inner_sub_left]
    rw [MeasureTheory.integral_congr_ae hae]
    have hi_sub : MeasureTheory.Integrable (fun r => @inner ℝ ℂ _ (pMom r - cMom) (ω r)) μ := by
      rcases isCompact_Icc.exists_bound_of_continuousOn hω_cont.continuousOn with ⟨Mo, hMo⟩
      have hωm : MeasureTheory.MemLp ω 2 μ := memLp_of_bdd_Icc
        ((MeasureTheory.ae_restrict_iff' measurableSet_Icc).mpr
          (Filter.Eventually.of_forall fun r hr => hMo r hr))
        (hω_cont.continuousOn.aestronglyMeasurable measurableSet_Icc)
      exact (MeasureTheory.L2.integrable_inner (𝕜 := ℝ) (hdiff_mom.toLp _) (hωm.toLp _)).congr
        (by filter_upwards [hdiff_mom.coeFn_toLp, hωm.coeFn_toLp] with r ha hb; rw [ha, hb])
    have hi_c : MeasureTheory.Integrable (fun r => @inner ℝ ℂ _ cMom (ω r)) μ :=
      (continuous_inner.comp_continuousOn
        (continuousOn_const.prodMk hω_cont.continuousOn)).integrableOn_Icc
    have hi_p : MeasureTheory.Integrable (fun r => @inner ℝ ℂ _ (pMom r) (ω r)) μ :=
      (hi_sub.add hi_c).congr (Filter.Eventually.of_forall fun r => by simp [inner_sub_left])
    have hi_m : MeasureTheory.Integrable (fun r => @inner ℝ ℂ _ (pMom r - cMom) mψ) μ := by
      simpa [real_inner_comm] using
        (innerSL ℝ mψ).integrable_comp (integrableOn_Icc_of_memLp_two hdiff_mom)
    have hadd1 : (∫ r, ((@inner ℝ ℂ _ (pMom r) (ω r) - @inner ℝ ℂ _ cMom (ω r)) +
        @inner ℝ ℂ _ (pMom r - cMom) mψ) ∂μ) =
        (∫ r, (@inner ℝ ℂ _ (pMom r) (ω r) - @inner ℝ ℂ _ cMom (ω r)) ∂μ) +
          ∫ r, @inner ℝ ℂ _ (pMom r - cMom) mψ ∂μ :=
      MeasureTheory.integral_add (hi_p.sub hi_c) hi_m
    have hsub1 : (∫ r, (@inner ℝ ℂ _ (pMom r) (ω r) - @inner ℝ ℂ _ cMom (ω r)) ∂μ) =
        (∫ r, @inner ℝ ℂ _ (pMom r) (ω r) ∂μ) - ∫ r, @inner ℝ ℂ _ cMom (ω r) ∂μ :=
      MeasureTheory.integral_sub hi_p hi_c
    rw [hadd1, hsub1]
    change (∫ r in I, @inner ℝ ℂ _ (pMom r) (ω r)) - (∫ r in I, @inner ℝ ℂ _ cMom (ω r)) +
      (∫ r in I, @inner ℝ ℂ _ (pMom r - cMom) mψ) = 0
    rw [hp_orth, hc_orth, hm_zero]; ring
  have hmom_zero : hdiff_mom.toLp _ = 0 := by
    have hdense := bcfToLpIcc_dense L
    have hcl : IsClosed {z : MeasureTheory.Lp ℂ 2 μ |
        @inner ℝ (MeasureTheory.Lp ℂ 2 μ) _ (hdiff_mom.toLp _) z = 0} :=
      isClosed_eq (continuous_const.inner continuous_id) continuous_const
    have hself : @inner ℝ (MeasureTheory.Lp ℂ 2 μ) _ (hdiff_mom.toLp _) (hdiff_mom.toLp _) = 0 :=
      DenseRange.induction_on hdense (p := fun z => @inner ℝ (MeasureTheory.Lp ℂ 2 μ) _ (hdiff_mom.toLp _) z = 0) (hdiff_mom.toLp _) hcl horth_bcf
    exact inner_self_eq_zero.mp hself
  let v₀ : ℝ → ℂ := fun r => Real.exp (-2 * u (γ r)) • (cMom + W r)
  have hv_ae : v =ᵐ[μ] v₀ := by
    have h0 : (fun r => pMom r - cMom) =ᵐ[μ] (0 : ℝ → ℂ) := by
      filter_upwards [hdiff_mom.coeFn_toLp, MeasureTheory.Lp.coeFn_zero ℂ 2 μ] with r hr hz0
      rw [← hr, hmom_zero, hz0]
    filter_upwards [h0] with r hr
    have hp : Real.exp (2 * u (γ r)) • v r = cMom + W r := by
      have : Real.exp (2 * u (γ r)) • v r - W r = cMom := sub_eq_zero.mp hr
      rw [← this, sub_add_cancel]
    change v r = Real.exp (-2 * u (γ r)) • (cMom + W r)
    rw [← hp, smul_smul, ← Real.exp_add]
    have hsum0 : -2 * u (γ r) + 2 * u (γ r) = 0 := by ring
    rw [hsum0, Real.exp_zero, one_smul]
  exact bootstrap_geodesic_regularity hu hL hγ_cont hγ0 hγL hγ_in hv_ftc hv_energy_eq hW_cont (fun _ _ => rfl) hv_ae

/-! ### Section 6: Exact second variation & Yau's Ahlfors-Schwarz contradiction -/

noncomputable def hessU (u : ℂ → ℝ) (z v : ℂ) : ℝ :=
  fderiv ℝ (fun w => fderiv ℝ u w v) z v

lemma hessU_trace {u : ℂ → ℝ} {z : ℂ} (hu : ContDiffAt ℝ 2 u z) (v : ℂ) :
    hessU u z v + hessU u z (Complex.I * v) = ‖v‖ ^ 2 * laplacian u z := by
  have hdu : DifferentiableAt ℝ (fderiv ℝ u) z :=
    (hu.fderiv_right (m := 1) le_rfl).differentiableAt one_ne_zero
  have hd1 : DifferentiableAt ℝ (fun w => fderiv ℝ u w 1) z :=
    hdu.clm_apply (differentiableAt_const _)
  have hdI : DifferentiableAt ℝ (fun w => fderiv ℝ u w Complex.I) z :=
    hdu.clm_apply (differentiableAt_const _)
  have hexp : ∀ q : ℂ, hessU u z q =
      q.re ^ 2 * fderiv ℝ (fun w => fderiv ℝ u w 1) z 1 +
      q.re * q.im * (fderiv ℝ (fun w => fderiv ℝ u w 1) z Complex.I +
        fderiv ℝ (fun w => fderiv ℝ u w Complex.I) z 1) +
      q.im ^ 2 * fderiv ℝ (fun w => fderiv ℝ u w Complex.I) z Complex.I := by
    intro q
    have hfn : (fun w => fderiv ℝ u w q) =
        fun w => q.re * fderiv ℝ u w 1 + q.im * fderiv ℝ u w Complex.I := by
      ext w; exact fderiv_complex_decomp q
    unfold hessU
    rw [hfn, fderiv_complex_decomp q]
    have hfd : HasFDerivAt (fun w => q.re * fderiv ℝ u w 1 + q.im * fderiv ℝ u w Complex.I) _ z :=
      (hd1.hasFDerivAt.const_mul q.re).add (hdI.hasFDerivAt.const_mul q.im)
    rw [hfd.fderiv]
    simp only [add_apply, smul_apply, smul_eq_mul]; ring
  rw [hexp v, hexp (Complex.I * v)]
  have hre : (Complex.I * v).re = -v.im := by simp [Complex.mul_re]
  have him : (Complex.I * v).im = v.re := by simp [Complex.mul_im]
  rw [hre, him, Complex.sq_norm, Complex.normSq_apply]
  unfold laplacian; ring

lemma snd_deriv_nonpos_of_local_max {g g' : ℝ → ℝ} {g'' : ℝ}
    (hmax : IsLocalMax g 0)
    (hg : ∀ᶠ s in nhds (0 : ℝ), HasDerivAt g (g' s) s)
    (hg' : HasDerivAt g' g'' 0) : g'' ≤ 0 := by
  have hg0 : g' 0 = 0 := hmax.hasDerivAt_eq_zero hg.self_of_nhds
  by_contra hpos
  have hgt : 0 < g'' := lt_of_not_ge hpos
  have hslope : ∀ᶠ τ in nhdsWithin (0 : ℝ) (Set.Ioi 0), 0 < τ⁻¹ • (g' (0 + τ) - g' 0) :=
    hg'.tendsto_slope_zero_right.eventually (Ioi_mem_nhds hgt)
  have hall : ∀ᶠ τ in nhds (0 : ℝ), τ ∈ Set.Ioi (0 : ℝ) →
      0 < τ⁻¹ • (g' τ - g' 0) ∧ g τ ≤ g 0 ∧ HasDerivAt g (g' τ) τ := by
    have h1 : ∀ᶠ τ in nhds (0 : ℝ), τ ∈ Set.Ioi (0 : ℝ) → 0 < τ⁻¹ • (g' (0 + τ) - g' 0) :=
      eventually_nhdsWithin_iff.mp hslope
    filter_upwards [h1, hmax, hg] with τ hτ1 hτ2 hτ3 hτp
    simp only [zero_add] at hτ1
    exact ⟨hτ1 hτp, hτ2, hτ3⟩
  rcases Metric.eventually_nhds_iff.mp hall with ⟨δ, hδ, hball⟩
  let s : ℝ := δ / 2
  have hs0 : 0 < s := half_pos hδ
  have hsδ : dist s 0 < δ := by rw [Real.dist_eq, sub_zero, abs_of_pos hs0]; dsimp [s]; linarith
  have hpos_g' : ∀ τ ∈ Set.Ioo 0 s, 0 < g' τ := fun τ hτ => by
    have hτδ : dist τ 0 < δ := by rw [Real.dist_eq, sub_zero, abs_of_pos hτ.1]; dsimp [s] at hτ; linarith [hτ.2]
    have hsp := (hball hτδ hτ.1).1
    simp only [hg0, sub_zero, smul_eq_mul] at hsp
    exact pos_of_mul_pos_right hsp (inv_nonneg.mpr hτ.1.le)
  have hcont_g : ContinuousOn g (Set.Icc 0 s) := fun τ hτ => by
    have hτδ : dist τ 0 < δ := by rw [Real.dist_eq, sub_zero, abs_of_nonneg hτ.1]; dsimp [s] at hτ; linarith [hτ.2]
    rcases eq_or_lt_of_le hτ.1 with rfl | hτ0
    · exact hg.self_of_nhds.continuousAt.continuousWithinAt
    · exact (hball hτδ hτ0).2.2.continuousAt.continuousWithinAt
  have hdiff_g : ∀ τ ∈ Set.Ioo 0 s, HasDerivAt g (g' τ) τ := fun τ hτ => by
    have hτδ : dist τ 0 < δ := by rw [Real.dist_eq, sub_zero, abs_of_pos hτ.1]; dsimp [s] at hτ; linarith [hτ.2]
    exact (hball hτδ hτ.1).2.2
  rcases exists_hasDerivAt_eq_slope g g' hs0 hcont_g hdiff_g with ⟨c, hc, hceq⟩
  have hgs_le : g s ≤ g 0 := (hball hsδ hs0).2.1
  have hgc_pos : 0 < g' c := hpos_g' c hc
  rw [eq_div_iff (sub_ne_zero.mpr hs0.ne'), sub_zero] at hceq
  nlinarith

lemma log_barrier_snd_deriv_bound {R r : ℝ} (hr0 : 0 ≤ r) (hrR : r < R)
    {q q' : ℝ → ℝ} {q'' : ℝ} {c : ℝ → ℂ} {V : ℂ}
    {f : ℂ → ℝ} (hf_pos : ∀ z ∈ unitDisc, 0 < f z)
    (hf_smooth : ContDiffOn ℝ 2 f unitDisc)
    {zStar : ℂ} (hz : zStar ∈ unitDisc)
    (hc : ∀ s : ℝ, c s = zStar + s • V)
    (hq0 : q 0 = r)
    (hq_d : ∀ᶠ s in nhds (0 : ℝ), HasDerivAt q (q' s) s)
    (hq'_d : HasDerivAt q' q'' 0)
    (hmax : ∀ᶠ s in nhds (0 : ℝ),
      (R ^ 2 - q s ^ 2) ^ 2 * f (c s) ≤ (R ^ 2 - r ^ 2) ^ 2 * f zStar) :
    0 ≤ 4 * ((R ^ 2 - r ^ 2) * (q' 0 ^ 2 + r * q'') + 2 * r ^ 2 * q' 0 ^ 2) /
        (R ^ 2 - r ^ 2) ^ 2 - hessU (fun z => Real.log (f z)) zStar V := by
  have hgap : 0 < R ^ 2 - r ^ 2 := by nlinarith
  have hc0 : c 0 = zStar := by simp [hc]
  have hc_cont : Continuous c := by
    have : c = fun s => zStar + s • V := funext hc
    rw [this]; fun_prop
  have hq_cont : ContinuousAt q 0 := hq_d.self_of_nhds.continuousAt
  have hev_gap : ∀ᶠ s in nhds (0 : ℝ), 0 < R ^ 2 - q s ^ 2 := by
    have ht : Filter.Tendsto (fun s => R ^ 2 - q s ^ 2) (nhds 0) (nhds (R ^ 2 - r ^ 2)) := by
      rw [← hq0]; exact tendsto_const_nhds.sub (hq_cont.tendsto.pow 2)
    exact ht.eventually (Ioi_mem_nhds hgap)
  have hev_in : ∀ᶠ s in nhds (0 : ℝ), c s ∈ unitDisc :=
    hc_cont.continuousAt.eventually (hc0.symm ▸ isOpen_unitDisc.mem_nhds hz)
  let lf : ℂ → ℝ := fun z => Real.log (f z)
  have hlf_c2 : ContDiffAt ℝ 2 lf zStar :=
    (hf_smooth.contDiffAt (isOpen_unitDisc.mem_nhds hz)).log (hf_pos zStar hz).ne'
  have hlf_ev : ∀ᶠ z in nhds zStar, DifferentiableAt ℝ lf z :=
    (hlf_c2.eventually (by simp)).mono fun z h => h.differentiableAt (by norm_num)
  have hev_lfd : ∀ᶠ s in nhds (0 : ℝ), DifferentiableAt ℝ lf (c s) :=
    hc_cont.continuousAt.eventually (hc0.symm ▸ hlf_ev)
  let G : ℝ → ℝ := fun s => 2 * Real.log (R ^ 2 - q s ^ 2) + lf (c s)
  let G' : ℝ → ℝ := fun s => (-4 * q s * q' s) / (R ^ 2 - q s ^ 2) + fderiv ℝ lf (c s) V
  have hG_max : IsLocalMax G 0 := by
    filter_upwards [hmax, hev_gap, hev_in] with s hms hgs hcs
    have hpos_s : 0 < (R ^ 2 - q s ^ 2) ^ 2 * f (c s) := mul_pos (sq_pos_of_pos hgs) (hf_pos _ hcs)
    have hlog := Real.log_le_log hpos_s hms
    rw [Real.log_mul (sq_pos_of_pos hgs).ne' (hf_pos _ hcs).ne',
        Real.log_mul (sq_pos_of_pos hgap).ne' (hf_pos _ hz).ne',
        Real.log_pow, Real.log_pow] at hlog
    dsimp [G, lf]; rw [hq0, hc0]; push_cast at hlog; exact hlog
  have hG_d : ∀ᶠ s in nhds (0 : ℝ), HasDerivAt G (G' s) s := by
    filter_upwards [hq_d, hev_gap, hev_lfd] with s hqs hgs hlfs
    have h1 : HasDerivAt (fun τ => R ^ 2 - q τ ^ 2) (-(2 * q s * q' s)) s := by
      have hsq : HasDerivAt (fun τ => q τ ^ 2) (2 * q s * q' s) s :=
        (hqs.pow 2).congr_deriv (by push_cast; ring)
      exact ((hasDerivAt_const s (R ^ 2)).sub hsq).congr_deriv (by ring)
    have hlog1 : HasDerivAt (fun τ => 2 * Real.log (R ^ 2 - q τ ^ 2))
        ((-4 * q s * q' s) / (R ^ 2 - q s ^ 2)) s := by
      exact ((h1.log hgs.ne').const_mul (2 : ℝ)).congr_deriv (by ring)
    have hlin : HasDerivAt c V s := by
      have : c = fun τ => zStar + τ • V := funext hc
      rw [this]; simpa using ((hasDerivAt_id s).smul_const V).const_add zStar
    exact hlog1.add (hlfs.hasFDerivAt.comp_hasDerivAt s hlin)
  have hG'_d : HasDerivAt G'
      (-4 * ((R ^ 2 - r ^ 2) * (q' 0 ^ 2 + r * q'') + 2 * r ^ 2 * q' 0 ^ 2) /
        (R ^ 2 - r ^ 2) ^ 2 + hessU lf zStar V) 0 := by
    have hq0_d : HasDerivAt q (q' 0) 0 := hq_d.self_of_nhds
    have hnum : HasDerivAt (fun s => -4 * q s * q' s) (-4 * (q' 0 ^ 2 + r * q'')) 0 :=
      ((hq0_d.const_mul (-4 : ℝ)).mul hq'_d).congr_deriv (by rw [hq0]; ring)
    have hden : HasDerivAt (fun s => R ^ 2 - q s ^ 2) (-(2 * r * q' 0)) 0 := by
      have hsq : HasDerivAt (fun s => q s ^ 2) (2 * r * q' 0) 0 :=
        (hq0_d.pow 2).congr_deriv (by rw [hq0]; push_cast; ring)
      exact ((hasDerivAt_const (0 : ℝ) (R ^ 2)).sub hsq).congr_deriv (by ring)
    have hquo := hnum.div hden (by rw [hq0]; exact hgap.ne')
    have hdlf : DifferentiableAt ℝ (fun z => fderiv ℝ lf z V) zStar :=
      ((hlf_c2.fderiv_right (m := 1) le_rfl).differentiableAt one_ne_zero).clm_apply
        (differentiableAt_const _)
    have hlin0 : HasDerivAt c V 0 := by
      have : c = fun τ => zStar + τ • V := funext hc
      rw [this]; simpa using ((hasDerivAt_id (0 : ℝ)).smul_const V).const_add zStar
    have hdlf' : HasFDerivAt (fun z => fderiv ℝ lf z V)
        (fderiv ℝ (fun z => fderiv ℝ lf z V) zStar) (c 0) := by
      rw [hc0]; exact hdlf.hasFDerivAt
    have h2 : HasDerivAt (fun s => fderiv ℝ lf (c s) V) (hessU lf zStar V) 0 :=
      hdlf'.comp_hasDerivAt 0 hlin0
    refine (hquo.add h2).congr_deriv ?_
    rw [hq0]; congr 1; field_simp [hgap.ne']; ring
  have hle := snd_deriv_nonpos_of_local_max hG_max hG_d hG'_d
  have : -4 * ((R ^ 2 - r ^ 2) * (q' 0 ^ 2 + r * q'') + 2 * r ^ 2 * q' 0 ^ 2) /
      (R ^ 2 - r ^ 2) ^ 2 =
      -(4 * ((R ^ 2 - r ^ 2) * (q' 0 ^ 2 + r * q'') + 2 * r ^ 2 * q' 0 ^ 2) /
        (R ^ 2 - r ^ 2) ^ 2) := by ring
  linarith

lemma contDiffOn_Icc_of_hasDerivWithinAt {f f' : ℝ → ℂ} {a b : ℝ} (hab : a ≤ b)
    (hf' : ContinuousOn f' (Set.Icc a b))
    (hd : ∀ r ∈ Set.Icc a b, HasDerivWithinAt f (f' r) (Set.Icc a b) r) :
    ContDiffOn ℝ 1 f (Set.Icc a b) := by
  let g' : ℝ → ℂ := fun r => f' (max a (min b r))
  have hmap : ∀ r : ℝ, max a (min b r) ∈ Set.Icc a b := fun r =>
    ⟨le_max_left _ _, max_le hab (min_le_left _ _)⟩
  have hg'_c : Continuous g' :=
    hf'.comp_continuous (continuous_const.max (continuous_const.min continuous_id)) hmap
  have hg'_on : ∀ r ∈ Set.Icc a b, g' r = f' r := fun r hr => by
    simp [g', min_eq_right hr.2, max_eq_right hr.1]
  let g : ℝ → ℂ := fun r => f a + ∫ τ in a..r, g' τ
  have hg_hd : ∀ r : ℝ, HasDerivAt g (g' r) r := fun r => by
    simpa [g] using (intervalIntegral.integral_hasDerivAt_right (hg'_c.intervalIntegrable a r)
      (hg'_c.stronglyMeasurableAtFilter _ _) hg'_c.continuousAt).const_add (f a)
  have hg_c1 : ContDiff ℝ 1 g := contDiff_one_iff_deriv.mpr
    ⟨fun r => (hg_hd r).differentiableAt,
      by convert hg'_c using 1; ext r; exact (hg_hd r).deriv⟩
  have hfg : ∀ r ∈ Set.Icc a b, f r = g r := by
    intro r hr
    rcases eq_or_lt_of_le hab with rfl | hlt
    · have : r = a := le_antisymm hr.2 hr.1; subst this; simp [g]
    · have hfc : ContinuousOn f (Set.Icc a r) := fun q hq =>
        ((hd q ⟨hq.1, hq.2.trans hr.2⟩).continuousWithinAt).mono
          fun τ hτ => ⟨hτ.1, hτ.2.trans hr.2⟩
      have hfd_oo : ∀ q ∈ Set.Ioo a r, HasDerivAt f (g' q) q := fun q hq => by
        have hqI : q ∈ Set.Icc a b := ⟨hq.1.le, hq.2.le.trans hr.2⟩
        rw [hg'_on q hqI]
        exact (hd q hqI).hasDerivAt (Icc_mem_nhds hq.1 (lt_of_lt_of_le hq.2 hr.2))
      have hint := intervalIntegral.integral_eq_sub_of_hasDerivAt_of_le hr.1 hfc hfd_oo
        (hg'_c.intervalIntegrable a r)
      dsimp [g]; rw [hint, add_sub_cancel]
  exact hg_c1.contDiffOn.congr hfg

lemma variation_pointwise_derivs {u : ℂ → ℝ} (hu : ContDiffOn ℝ smoothOrder u unitDisc)
    {z₀ w v₀ w' : ℂ} {s : ℝ} (hzin : z₀ + s • w ∈ unitDisc) (hnv : 0 < ‖v₀ + s • w'‖) :
    HasDerivAt (fun τ : ℝ => Real.exp (u (z₀ + τ • w)) * ‖v₀ + τ • w'‖)
      (Real.exp (u (z₀ + s • w)) *
        (@inner ℝ ℂ _ (gradU u (z₀ + s • w)) w * ‖v₀ + s • w'‖ +
          @inner ℝ ℂ _ (v₀ + s • w') w' / ‖v₀ + s • w'‖)) s ∧
    HasDerivAt (fun τ : ℝ => Real.exp (u (z₀ + τ • w)) *
        (@inner ℝ ℂ _ (gradU u (z₀ + τ • w)) w * ‖v₀ + τ • w'‖ +
          @inner ℝ ℂ _ (v₀ + τ • w') w' / ‖v₀ + τ • w'‖))
      (let z := z₀ + s • w
       let v := v₀ + s • w'
       let nv := ‖v‖
       let a := @inner ℝ ℂ _ (gradU u z) w
       let inp := @inner ℝ ℂ _ v w'
       Real.exp (u z) * a * (a * nv + inp / nv) +
         Real.exp (u z) * (hessU u z w * nv + a * (inp / nv) +
           (‖w'‖ ^ 2 * nv - inp * (inp / nv)) / nv ^ 2)) s := by
  let z := z₀ + s • w
  have hl1 : HasDerivAt (fun τ : ℝ => z₀ + τ • w) w s :=
    (((hasDerivAt_id s).smul_const w).const_add z₀).congr_deriv (by simp)
  have he := (hasDerivAt_u_comp hu (γ := fun τ => z₀ + τ • w) hzin hl1).exp
  have hl2 : HasDerivAt (fun τ : ℝ => v₀ + τ • w') w' s :=
    (((hasDerivAt_id s).smul_const w').const_add v₀).congr_deriv (by simp)
  have hn : HasDerivAt (fun τ : ℝ => ‖v₀ + τ • w'‖)
      (@inner ℝ ℂ _ (v₀ + s • w') w' / ‖v₀ + s • w'‖) s := by
    have hrt := hl2.norm_sq.sqrt (sq_pos_of_pos hnv).ne'
    have heq : (fun τ : ℝ => Real.sqrt (‖v₀ + τ • w'‖ ^ 2)) = fun τ : ℝ => ‖v₀ + τ • w'‖ := by
      ext τ; exact Real.sqrt_sq (norm_nonneg _)
    rw [heq, Real.sqrt_sq hnv.le] at hrt
    exact hrt.congr_deriv (by
      change (2 * @inner ℝ ℂ _ (v₀ + s • w') w') / (2 * ‖v₀ + s • w'‖) = _
      rw [mul_div_mul_left _ _ (by norm_num : (2 : ℝ) ≠ 0)])
  refine ⟨(he.mul hn).congr_deriv (by ring), ?_⟩
  have ha_d : HasDerivAt (fun τ : ℝ => @inner ℝ ℂ _ (gradU u (z₀ + τ • w)) w)
      (hessU u z w) s := by
    have heq : (fun τ : ℝ => @inner ℝ ℂ _ (gradU u (z₀ + τ • w)) w) =
        fun τ : ℝ => fderiv ℝ u (z₀ + τ • w) w := by ext τ; exact inner_gradU _ _ _
    rw [heq]
    have hdu : DifferentiableAt ℝ (fun q => fderiv ℝ u q w) z :=
      ((((hu.contDiffAt (isOpen_unitDisc.mem_nhds hzin)).of_le
        (WithTop.coe_le_coe.mpr le_top)).fderiv_right (m := 1) le_rfl).differentiableAt
        one_ne_zero).clm_apply (differentiableAt_const _)
    exact hdu.hasFDerivAt.comp_hasDerivAt s hl1
  have hinp_d : HasDerivAt (fun τ : ℝ => @inner ℝ ℂ _ (v₀ + τ • w') w') (‖w'‖ ^ 2) s := by
    simpa [real_inner_self_eq_norm_sq] using HasDerivAt.inner ℝ hl2 (hasDerivAt_const s w')
  have hquot_d : HasDerivAt
      (fun τ : ℝ => @inner ℝ ℂ _ (v₀ + τ • w') w' / ‖v₀ + τ • w'‖)
      ((‖w'‖ ^ 2 * ‖v₀ + s • w'‖ -
        @inner ℝ ℂ _ (v₀ + s • w') w' * (@inner ℝ ℂ _ (v₀ + s • w') w' / ‖v₀ + s • w'‖)) /
        ‖v₀ + s • w'‖ ^ 2) s :=
    hinp_d.div hn hnv.ne'
  have hsum_d := (ha_d.mul hn).add hquot_d
  exact (he.mul hsum_d).congr_deriv (by dsimp only [z, Pi.add_apply, Pi.mul_apply])

noncomputable def varF (u : ℂ → ℝ) (γ v₀ w w' : ℝ → ℂ) (s r : ℝ) : ℝ :=
  Real.exp (u (γ r + s • w r)) * ‖v₀ r + s • w' r‖

noncomputable def varF1 (u : ℂ → ℝ) (γ v₀ w w' : ℝ → ℂ) (s r : ℝ) : ℝ :=
  Real.exp (u (γ r + s • w r)) *
    (@inner ℝ ℂ _ (gradU u (γ r + s • w r)) (w r) * ‖v₀ r + s • w' r‖ +
      @inner ℝ ℂ _ (v₀ r + s • w' r) (w' r) / ‖v₀ r + s • w' r‖)

noncomputable def varF2 (u : ℂ → ℝ) (γ v₀ w w' : ℝ → ℂ) (s r : ℝ) : ℝ :=
  let z := γ r + s • w r
  let v := v₀ r + s • w' r
  let nv := ‖v‖
  let a := @inner ℝ ℂ _ (gradU u z) (w r)
  let inp := @inner ℝ ℂ _ v (w' r)
  Real.exp (u z) * a * (a * nv + inp / nv) +
    Real.exp (u z) * (hessU u z (w r) * nv + a * (inp / nv) +
      (‖w' r‖ ^ 2 * nv - inp * (inp / nv)) / nv ^ 2)

lemma variation_joint_bounds {u : ℂ → ℝ} (hu : ContDiffOn ℝ smoothOrder u unitDisc)
    {L δ mv : ℝ} (hδ : 0 < δ) (hmv : 0 < mv) {γ v₀ w w' : ℝ → ℂ}
    (hγ_c : ContinuousOn γ (Set.Icc 0 L)) (hv₀_c : ContinuousOn v₀ (Set.Icc 0 L))
    (hw_c : ContinuousOn w (Set.Icc 0 L)) (hw'_c : ContinuousOn w' (Set.Icc 0 L))
    (hJ_in : ∀ s ∈ Metric.closedBall (0 : ℝ) δ, ∀ r ∈ Set.Icc 0 L, γ r + s • w r ∈ unitDisc)
    (hJ_vpos : ∀ s ∈ Metric.closedBall (0 : ℝ) δ, ∀ r ∈ Set.Icc 0 L,
      mv / 2 ≤ ‖v₀ r + s • w' r‖) :
    (∃ B1 : ℝ, ∀ p ∈ Metric.closedBall (0 : ℝ) δ ×ˢ Set.Icc 0 L,
      ‖varF1 u γ v₀ w w' p.1 p.2‖ ≤ B1) ∧
    (∃ B2 : ℝ, ∀ p ∈ Metric.closedBall (0 : ℝ) δ ×ˢ Set.Icc 0 L,
      ‖varF2 u γ v₀ w w' p.1 p.2‖ ≤ B2) ∧
    (∀ s ∈ Metric.closedBall (0 : ℝ) δ, ContinuousOn (varF1 u γ v₀ w w' s) (Set.Icc 0 L)) ∧
    ContinuousOn (varF2 u γ v₀ w w' 0) (Set.Icc 0 L) := by
  let F' := varF1 u γ v₀ w w'
  let F'' := varF2 u γ v₀ w w'
  let I := Set.Icc (0 : ℝ) L
  let J := Metric.closedBall (0 : ℝ) δ
  have huc : ContinuousOn u unitDisc := hu.continuousOn
  have hzc : ContinuousOn (fun p : ℝ × ℝ => γ p.2 + p.1 • w p.2) (J ×ˢ I) :=
    (hγ_c.comp continuous_snd.continuousOn fun p hp => hp.2).add
      (continuous_fst.continuousOn.smul (hw_c.comp continuous_snd.continuousOn fun p hp => hp.2))
  have hvc : ContinuousOn (fun p : ℝ × ℝ => v₀ p.2 + p.1 • w' p.2) (J ×ˢ I) :=
    (hv₀_c.comp continuous_snd.continuousOn fun p hp => hp.2).add
      (continuous_fst.continuousOn.smul (hw'_c.comp continuous_snd.continuousOn fun p hp => hp.2))
  have hwc : ContinuousOn (fun p : ℝ × ℝ => w p.2) (J ×ˢ I) :=
    hw_c.comp continuous_snd.continuousOn fun p hp => hp.2
  have hw'c : ContinuousOn (fun p : ℝ × ℝ => w' p.2) (J ×ˢ I) :=
    hw'_c.comp continuous_snd.continuousOn fun p hp => hp.2
  have hgc : ContinuousOn (fun p : ℝ × ℝ => gradU u (γ p.2 + p.1 • w p.2)) (J ×ˢ I) :=
    (contDiffOn_gradU hu).continuousOn.comp hzc fun p hp => hJ_in p.1 hp.1 p.2 hp.2
  have hec : ContinuousOn (fun p : ℝ × ℝ => Real.exp (u (γ p.2 + p.1 • w p.2))) (J ×ˢ I) :=
    Real.continuous_exp.comp_continuousOn (huc.comp hzc fun p hp => hJ_in p.1 hp.1 p.2 hp.2)
  have hnv_ne : ∀ p ∈ J ×ˢ I, ‖v₀ p.2 + p.1 • w' p.2‖ ≠ 0 := fun p hp =>
    (lt_of_lt_of_le (half_pos hmv) (hJ_vpos p.1 hp.1 p.2 hp.2)).ne'
  have hnc : ContinuousOn (fun p : ℝ × ℝ => ‖v₀ p.2 + p.1 • w' p.2‖) (J ×ˢ I) := hvc.norm
  have hac : ContinuousOn (fun p : ℝ × ℝ =>
      @inner ℝ ℂ _ (gradU u (γ p.2 + p.1 • w p.2)) (w p.2)) (J ×ˢ I) :=
    continuous_inner.comp_continuousOn (hgc.prodMk hwc)
  have hinpc : ContinuousOn (fun p : ℝ × ℝ =>
      @inner ℝ ℂ _ (v₀ p.2 + p.1 • w' p.2) (w' p.2)) (J ×ˢ I) :=
    continuous_inner.comp_continuousOn (hvc.prodMk hw'c)
  have hqc : ContinuousOn (fun p : ℝ × ℝ =>
      @inner ℝ ℂ _ (v₀ p.2 + p.1 • w' p.2) (w' p.2) / ‖v₀ p.2 + p.1 • w' p.2‖) (J ×ˢ I) :=
    hinpc.div hnc hnv_ne
  have hhess_cont : ContinuousOn (fun p : ℝ × ℝ => hessU u (γ p.2 + p.1 • w p.2) (w p.2))
      (J ×ˢ I) := by
    have hfd1 := hu.fderiv_of_isOpen (m := smoothOrder) isOpen_unitDisc smoothOrder_add_one_le
    have hfd2 := hfd1.fderiv_of_isOpen (m := smoothOrder) isOpen_unitDisc smoothOrder_add_one_le
    refine (((hfd2.continuousOn.comp hzc fun p hp => hJ_in p.1 hp.1 p.2 hp.2).clm_apply
      hwc).clm_apply hwc).congr ?_
    rintro ⟨s, r⟩ ⟨hs, hr⟩
    have hdu : DifferentiableAt ℝ (fderiv ℝ u) (γ r + s • w r) :=
      (hfd1.contDiffAt (isOpen_unitDisc.mem_nhds (hJ_in s hs r hr))).differentiableAt
        (by simp [smoothOrder] : smoothOrder ≠ 0)
    dsimp only; unfold hessU; rw [fderiv_clm_apply hdu (differentiableAt_const _)]; simp
  have hF'_joint : ContinuousOn (fun p : ℝ × ℝ => F' p.1 p.2) (J ×ˢ I) :=
    hec.mul ((hac.mul hnc).add hqc)
  have hF''_joint : ContinuousOn (fun p : ℝ × ℝ => F'' p.1 p.2) (J ×ˢ I) := by
    have hterm1 := (hec.mul hac).mul ((hac.mul hnc).add hqc)
    have hfrac := (((hw'c.norm.pow 2).mul hnc).sub (hinpc.mul hqc)).div
      (hnc.pow 2) fun p hp => pow_ne_zero 2 (hnv_ne p hp)
    exact hterm1.add (hec.mul (((hhess_cont.mul hnc).add (hac.mul hqc)).add hfrac))
  have hJI_comp : IsCompact (J ×ˢ I) := (isCompact_closedBall (0 : ℝ) δ).prod isCompact_Icc
  rcases hJI_comp.exists_bound_of_continuousOn hF'_joint with ⟨B1, hB1⟩
  rcases hJI_comp.exists_bound_of_continuousOn hF''_joint with ⟨B2, hB2⟩
  exact ⟨⟨B1, hB1⟩, ⟨B2, hB2⟩,
    fun s hs => hF'_joint.comp (continuousOn_const.prodMk continuousOn_id) fun r hr => ⟨hs, hr⟩,
    hF''_joint.comp (continuousOn_const.prodMk continuousOn_id)
      fun r hr => ⟨Metric.mem_closedBall_self hδ.le, hr⟩⟩

lemma variation_snd_at_zero_alg {A IP H N W2 : ℝ} (hN : N ≠ 0) :
    N⁻¹ * A * (A * N + IP / N) +
      N⁻¹ * (H * N + A * (IP / N) + (W2 * N - IP * (IP / N)) / N ^ 2) =
    H + (A + IP / N ^ 2) ^ 2 + W2 / N ^ 2 - 2 * (IP / N ^ 2) ^ 2 := by
  field_simp [hN]; ring

lemma variation_dist_le {u : ℂ → ℝ} {L s : ℝ} (hL : 0 < L) {zStar V : ℂ}
    {γ v₀ w w' : ℝ → ℂ} (hγ0 : γ 0 = 0) (hγL : γ L = zStar) (hw0 : w 0 = 0) (hwL : w L = V)
    (hv₀_c : ContinuousOn v₀ (Set.Icc 0 L)) (hw'_c : ContinuousOn w' (Set.Icc 0 L))
    (hγ_hd : ∀ r ∈ Set.Icc 0 L, HasDerivWithinAt γ (v₀ r) (Set.Icc 0 L) r)
    (hw_hd : ∀ r ∈ Set.Icc 0 L, HasDerivWithinAt w (w' r) (Set.Icc 0 L) r)
    (hin : ∀ r ∈ Set.Icc 0 L, γ r + s • w r ∈ unitDisc) :
    discDist u 0 (zStar + s • V) ≤
      ∫ r in Set.Icc 0 L, Real.exp (u (γ r + s • w r)) * ‖v₀ r + s • w' r‖ := by
  let I := Set.Icc (0 : ℝ) L
  let σ : ℝ → ℂ := fun r => γ r + s • w r
  let σ' : ℝ → ℂ := fun r => v₀ r + s • w' r
  have hσ_hd : ∀ r ∈ I, HasDerivWithinAt σ (σ' r) I r := fun r hr =>
    (hγ_hd r hr).add ((hw_hd r hr).const_smul s)
  have hσ'_c : ContinuousOn σ' I := hv₀_c.add ((continuousOn_const (c := s)).smul hw'_c)
  let γs : ℝ → ℂ := fun t => σ (L * t)
  have hmapL : Set.MapsTo (fun t : ℝ => L * t) (Set.Icc 0 1) I := fun t ht =>
    ⟨mul_nonneg hL.le ht.1, mul_le_of_le_one_right hL.le ht.2⟩
  have hγs_c1 : ContDiffOn ℝ 1 γs (Set.Icc 0 1) :=
    (contDiffOn_Icc_of_hasDerivWithinAt hL.le hσ'_c hσ_hd).comp
      (contDiff_const.mul contDiff_id).contDiffOn hmapL
  have hγs_pw : IsDiscPWCurve γs 0 (zStar + s • V) :=
    isDiscPWCurve_of_contDiffOn hγs_c1 (fun t ht => hin (L * t) (hmapL ht))
      (by simp [γs, σ, hγ0, hw0]) (by simp [γs, σ, hγL, hwL])
  refine (discDist_le_discLength hγs_pw).trans_eq ?_
  unfold discLength
  let Fs : ℝ → ℝ := fun r => Real.exp (u (γ r + s • w r)) * ‖v₀ r + s • w' r‖
  have hae : ∀ᵐ t ∂MeasureTheory.volume, t ∈ Set.uIoc (0 : ℝ) 1 →
      Real.exp (u (γs t)) * ‖deriv γs t‖ = L * Fs (L * t) := by
    have h1 : ∀ᵐ t ∂MeasureTheory.volume, t ≠ (1 : ℝ) := by rw [MeasureTheory.ae_iff]; simp
    filter_upwards [h1] with t ht1 htI
    rw [Set.uIoc_of_le zero_le_one] at htI
    have htoo : t ∈ Set.Ioo (0 : ℝ) 1 := ⟨htI.1, lt_of_le_of_ne htI.2 ht1⟩
    have hLt : L * t ∈ Set.Ioo 0 L :=
      ⟨mul_pos hL htoo.1, mul_lt_of_lt_one_right hL htoo.2⟩
    have hlin : HasDerivAt (fun τ : ℝ => L * τ) L t := by
      simpa using (hasDerivAt_id t).const_mul L
    have hdσ : HasDerivAt σ (σ' (L * t)) (L * t) :=
      (hσ_hd (L * t) (Set.Ioo_subset_Icc_self hLt)).hasDerivAt (Icc_mem_nhds hLt.1 hLt.2)
    have hdγs : HasDerivAt γs (L • σ' (L * t)) t := hdσ.scomp t hlin
    rw [hdγs.deriv, norm_smul, Real.norm_of_nonneg hL.le]
    dsimp only [γs, σ, σ', Fs]; ring
  rw [intervalIntegral.integral_congr_ae hae, intervalIntegral.integral_const_mul,
      intervalIntegral.integral_comp_mul_left Fs hL.ne', mul_zero,
      smul_eq_mul, mul_one, mul_inv_cancel_left₀ hL.ne', intervalIntegral.integral_of_le hL.le,
      MeasureTheory.integral_Icc_eq_integral_Ioc]

lemma hasDerivAt_integral_Icc_of_bdd {L δ B s : ℝ} {G G' : ℝ → ℝ → ℝ}
    (hs : s ∈ Metric.ball (0 : ℝ) δ)
    (hG_c : ∀ τ ∈ Metric.closedBall (0 : ℝ) δ, ContinuousOn (G τ) (Set.Icc 0 L))
    (hG'_c : ContinuousOn (G' s) (Set.Icc 0 L))
    (hbd : ∀ r ∈ Set.Icc 0 L, ∀ τ ∈ Metric.closedBall (0 : ℝ) δ, ‖G' τ r‖ ≤ B)
    (hd : ∀ r ∈ Set.Icc 0 L, ∀ τ ∈ Metric.closedBall (0 : ℝ) δ,
      HasDerivAt (fun x => G x r) (G' τ r) τ) :
    HasDerivAt (fun x => ∫ r in Set.Icc 0 L, G x r) (∫ r in Set.Icc 0 L, G' s r) s := by
  have hnh : Metric.closedBall (0 : ℝ) δ ∈ nhds s := Metric.closedBall_mem_nhds_of_mem hs
  have hsJ : s ∈ Metric.closedBall (0 : ℝ) δ := Metric.ball_subset_closedBall hs
  exact (hasDerivAt_integral_of_dominated_loc_of_deriv_le hnh
    (Filter.eventually_of_mem hnh fun τ hτ => (hG_c τ hτ).aestronglyMeasurable measurableSet_Icc)
    (hG_c s hsJ).integrableOn_Icc
    (hG'_c.aestronglyMeasurable measurableSet_Icc)
    ((MeasureTheory.ae_restrict_iff' measurableSet_Icc).mpr (Filter.Eventually.of_forall hbd))
    (integrable_const_Icc L B)
    ((MeasureTheory.ae_restrict_iff' measurableSet_Icc).mpr (Filter.Eventually.of_forall hd))).2

lemma variation_length_derivs {u : ℂ → ℝ} (hu : ContDiffOn ℝ smoothOrder u unitDisc)
    {L : ℝ} (hL : 0 < L) {zStar : ℂ} (_ : zStar ∈ unitDisc)
    {γ v₀ w w' : ℝ → ℂ} {V : ℂ}
    (hγ_c : ContinuousOn γ (Set.Icc 0 L))
    (hv₀_c : ContinuousOn v₀ (Set.Icc 0 L))
    (hw_c : ContinuousOn w (Set.Icc 0 L))
    (hw'_c : ContinuousOn w' (Set.Icc 0 L))
    (hγ0 : γ 0 = 0) (hγL : γ L = zStar) (hw0 : w 0 = 0) (hwL : w L = V)
    (hγ_in : ∀ r ∈ Set.Icc 0 L, γ r ∈ unitDisc)
    (hγ_hd : ∀ r ∈ Set.Icc 0 L, HasDerivWithinAt γ (v₀ r) (Set.Icc 0 L) r)
    (hw_hd : ∀ r ∈ Set.Icc 0 L, HasDerivWithinAt w (w' r) (Set.Icc 0 L) r)
    (hunit : ∀ r ∈ Set.Icc 0 L, Real.exp (u (γ r)) * ‖v₀ r‖ = 1) :
    ∃ (q q' : ℝ → ℝ) (q'' : ℝ),
      q 0 = L ∧
      q' 0 = ∫ r in Set.Icc 0 L,
        (@inner ℝ ℂ _ (gradU u (γ r)) (w r) +
          @inner ℝ ℂ _ (v₀ r) (w' r) / ‖v₀ r‖ ^ 2) ∧
      q'' = ∫ r in Set.Icc 0 L,
        (hessU u (γ r) (w r) +
          (@inner ℝ ℂ _ (gradU u (γ r)) (w r) +
            @inner ℝ ℂ _ (v₀ r) (w' r) / ‖v₀ r‖ ^ 2) ^ 2 +
          ‖w' r‖ ^ 2 / ‖v₀ r‖ ^ 2 -
          2 * (@inner ℝ ℂ _ (v₀ r) (w' r) / ‖v₀ r‖ ^ 2) ^ 2) ∧
      (∀ᶠ s in nhds (0 : ℝ), discDist u 0 (zStar + s • V) ≤ q s ∧
        HasDerivAt q (q' s) s) ∧
      HasDerivAt q' q'' 0 := by
  let I := Set.Icc (0 : ℝ) L
  let μ := MeasureTheory.volume.restrict I
  have huc : ContinuousOn u unitDisc := hu.continuousOn
  have hv₀_pos : ∀ r ∈ I, 0 < ‖v₀ r‖ := fun r hr => by
    by_contra h; have h0 : ‖v₀ r‖ = 0 := le_antisymm (le_of_not_gt h) (norm_nonneg _)
    have := hunit r hr; rw [h0, mul_zero] at this; norm_num at this
  rcases isCompact_Icc.exists_isMinOn ⟨0, le_rfl, hL.le⟩ hv₀_c.norm with ⟨rmin, hrmin, hvmin⟩
  let mv : ℝ := ‖v₀ rmin‖
  have hmv : 0 < mv := hv₀_pos rmin hrmin
  rcases isCompact_Icc.exists_isMaxOn ⟨0, le_rfl, hL.le⟩ hγ_c.norm with ⟨rmax, hrmax, hγmax⟩
  have hrm_lt : ‖γ rmax‖ < 1 := hγ_in rmax hrmax
  let ρ : ℝ := (1 + ‖γ rmax‖) / 2
  have hρ_lt : ρ < 1 := by dsimp [ρ]; linarith
  have hK_sub : Metric.closedBall (0 : ℂ) ρ ⊆ unitDisc := fun z hzb => by
    rw [Metric.mem_closedBall, dist_zero_right] at hzb; change ‖z‖ < 1; linarith
  rcases isCompact_Icc.exists_bound_of_continuousOn hw_c with ⟨Mw, hMw⟩
  rcases isCompact_Icc.exists_bound_of_continuousOn hw'_c with ⟨Mw', hMw'⟩
  let δ : ℝ := min ((1 - ‖γ rmax‖) / (4 * max Mw 1)) (mv / (2 * max Mw' 1))
  have hδ : 0 < δ := lt_min (by positivity) (by positivity)
  let J := Metric.closedBall (0 : ℝ) δ
  have hJ_in : ∀ s ∈ J, ∀ r ∈ I, γ r + s • w r ∈ Metric.closedBall (0 : ℂ) ρ := by
    intro s hs r hr
    rw [Metric.mem_closedBall, Real.dist_eq, sub_zero] at hs
    rw [Metric.mem_closedBall, dist_zero_right]
    have h1 : ‖γ r‖ ≤ ‖γ rmax‖ := hγmax hr
    have h2 : |s| * ‖w r‖ ≤ (1 - ‖γ rmax‖) / 4 := by
      calc |s| * ‖w r‖ ≤ ((1 - ‖γ rmax‖) / (4 * max Mw 1)) * max Mw 1 :=
            mul_le_mul (hs.trans (min_le_left _ _)) ((hMw r hr).trans (le_max_left _ _))
              (norm_nonneg _) (by positivity)
        _ = (1 - ‖γ rmax‖) / 4 := by field_simp
    calc ‖γ r + s • w r‖ ≤ ‖γ r‖ + |s| * ‖w r‖ := by
          simpa [norm_smul, Real.norm_eq_abs] using norm_add_le (γ r) (s • w r)
      _ ≤ ρ := by dsimp [ρ]; linarith
  have hJ_vpos : ∀ s ∈ J, ∀ r ∈ I, mv / 2 ≤ ‖v₀ r + s • w' r‖ := by
    intro s hs r hr
    rw [Metric.mem_closedBall, Real.dist_eq, sub_zero] at hs
    have h1 : mv ≤ ‖v₀ r‖ := hvmin hr
    have h2 : |s| * ‖w' r‖ ≤ mv / 2 := by
      calc |s| * ‖w' r‖ ≤ (mv / (2 * max Mw' 1)) * max Mw' 1 :=
            mul_le_mul (hs.trans (min_le_right _ _)) ((hMw' r hr).trans (le_max_left _ _))
              (norm_nonneg _) (by positivity)
        _ = mv / 2 := by field_simp
    have h3 : ‖v₀ r‖ ≤ ‖v₀ r + s • w' r‖ + |s| * ‖w' r‖ := by
      have := norm_add_le (v₀ r + s • w' r) (-(s • w' r))
      simpa [norm_smul, Real.norm_eq_abs] using this
    linarith
  let F : ℝ → ℝ → ℝ := varF u γ v₀ w w'
  let F' : ℝ → ℝ → ℝ := varF1 u γ v₀ w w'
  let F'' : ℝ → ℝ → ℝ := varF2 u γ v₀ w w'
  have hF_d : ∀ r ∈ I, ∀ s ∈ J, HasDerivAt (fun τ => F τ r) (F' s r) s :=
    fun r hr s hs => (variation_pointwise_derivs hu (hK_sub (hJ_in s hs r hr))
      (lt_of_lt_of_le (half_pos hmv) (hJ_vpos s hs r hr))).1
  have hF'_d : ∀ r ∈ I, ∀ s ∈ J, HasDerivAt (fun τ => F' τ r) (F'' s r) s :=
    fun r hr s hs => (variation_pointwise_derivs hu (hK_sub (hJ_in s hs r hr))
      (lt_of_lt_of_le (half_pos hmv) (hJ_vpos s hs r hr))).2
  rcases variation_joint_bounds hu hδ hmv hγ_c hv₀_c hw_c hw'_c
    (fun s hs r hr => hK_sub (hJ_in s hs r hr)) hJ_vpos
    with ⟨⟨B1, hB1⟩, ⟨B2, hB2⟩, hF'_cont_s, hF''_cont_0⟩
  let q : ℝ → ℝ := fun s => ∫ r, F s r ∂μ
  let q' : ℝ → ℝ := fun s => ∫ r, F' s r ∂μ
  let q'' : ℝ := ∫ r, F'' 0 r ∂μ
  have hF_cont_s : ∀ s ∈ J, ContinuousOn (F s) I := fun s hs =>
    (Real.continuous_exp.comp_continuousOn
      (huc.comp (hγ_c.add ((continuousOn_const (c := s)).smul hw_c))
        fun r hr => hK_sub (hJ_in s hs r hr))).mul
      (hv₀_c.add ((continuousOn_const (c := s)).smul hw'_c)).norm
  have hq_hd : ∀ s ∈ Metric.ball (0 : ℝ) δ, HasDerivAt q (q' s) s := fun s hs =>
    hasDerivAt_integral_Icc_of_bdd hs hF_cont_s (hF'_cont_s s (Metric.ball_subset_closedBall hs))
      (fun r hr τ hτ => hB1 (τ, r) ⟨hτ, hr⟩) hF_d
  have hq'_hd : HasDerivAt q' q'' 0 :=
    hasDerivAt_integral_Icc_of_bdd (Metric.mem_ball_self hδ) hF'_cont_s hF''_cont_0
      (fun r hr τ hτ => hB2 (τ, r) ⟨hτ, hr⟩) hF'_d
  have hq0 : q 0 = L := by
    change ∫ r in I, F 0 r = L
    have h1 : ∀ r ∈ I, F 0 r = 1 := fun r hr => by simpa [F, varF] using hunit r hr
    rw [MeasureTheory.setIntegral_congr_fun measurableSet_Icc h1]
    simp [Real.volume_real_Icc_of_le hL.le]
  have hq'0 : q' 0 = ∫ r in I,
      (@inner ℝ ℂ _ (gradU u (γ r)) (w r) +
        @inner ℝ ℂ _ (v₀ r) (w' r) / ‖v₀ r‖ ^ 2) := by
    refine MeasureTheory.setIntegral_congr_fun measurableSet_Icc fun r hr => ?_
    have hnv : ‖v₀ r‖ ≠ 0 := (hv₀_pos r hr).ne'
    have he : Real.exp (u (γ r)) = ‖v₀ r‖⁻¹ :=
      mul_right_cancel₀ hnv (by rw [hunit r hr, inv_mul_cancel₀ hnv])
    dsimp only [F', varF1]
    rw [zero_smul, add_zero, zero_smul, add_zero, he]
    field_simp [hnv]
  have hq''_eq : q'' = ∫ r in I,
      (hessU u (γ r) (w r) +
        (@inner ℝ ℂ _ (gradU u (γ r)) (w r) +
          @inner ℝ ℂ _ (v₀ r) (w' r) / ‖v₀ r‖ ^ 2) ^ 2 +
        ‖w' r‖ ^ 2 / ‖v₀ r‖ ^ 2 -
        2 * (@inner ℝ ℂ _ (v₀ r) (w' r) / ‖v₀ r‖ ^ 2) ^ 2) := by
    refine MeasureTheory.setIntegral_congr_fun measurableSet_Icc fun r hr => ?_
    have hnv : ‖v₀ r‖ ≠ 0 := (hv₀_pos r hr).ne'
    have he : Real.exp (u (γ r)) = ‖v₀ r‖⁻¹ :=
      mul_right_cancel₀ hnv (by rw [hunit r hr, inv_mul_cancel₀ hnv])
    dsimp only [F'', varF2]
    rw [zero_smul, add_zero, zero_smul, add_zero, he]
    exact variation_snd_at_zero_alg hnv
  have hdist_le : ∀ s ∈ J, discDist u 0 (zStar + s • V) ≤ q s := fun s hs =>
    variation_dist_le hL hγ0 hγL hw0 hwL hv₀_c hw'_c hγ_hd hw_hd
      (fun r hr => hK_sub (hJ_in s hs r hr))
  refine ⟨q, q', q'', hq0, hq'0, hq''_eq, ?_, hq'_hd⟩
  filter_upwards [Metric.ball_mem_nhds (0 : ℝ) hδ] with s hs
  exact ⟨hdist_le s (Metric.ball_subset_closedBall hs), hq_hd s hs⟩

lemma geodesic_second_variation {u : ℂ → ℝ} (hu : ContDiffOn ℝ smoothOrder u unitDisc)
    (hlap : ∀ z ∈ unitDisc, laplacian u z ≤ 0)
    (hcomp : ∀ seq : ℕ → ℂ, (∀ m : ℕ, seq m ∈ unitDisc) →
      (∀ ε : ℝ, 0 < ε → ∃ N : ℕ, ∀ m ≥ N, ∀ k ≥ N, discDist u (seq m) (seq k) < ε) →
      ∃ y ∈ unitDisc, Filter.Tendsto (fun m => discDist u (seq m) y) Filter.atTop (nhds 0))
    {zStar : ℂ} (hz : zStar ∈ unitDisc) {L : ℝ} (hL : 0 < L)
    (hdist : discDist u 0 zStar = L) :
    ∃ (T : ℂ) (q₁ q₁' q₂ q₂' : ℝ → ℝ) (q₁'' q₂'' : ℝ),
      ‖T‖ ^ 2 = Real.exp (-2 * u zStar) ∧
      q₁ 0 = L ∧ q₂ 0 = L ∧ q₁' 0 = 1 ∧ q₂' 0 = 0 ∧
      (∀ᶠ s in nhds (0 : ℝ), discDist u 0 (zStar + s • T) ≤ q₁ s ∧
        HasDerivAt q₁ (q₁' s) s) ∧
      (∀ᶠ s in nhds (0 : ℝ), discDist u 0 (zStar + s • (Complex.I * T)) ≤ q₂ s ∧
        HasDerivAt q₂ (q₂' s) s) ∧
      HasDerivAt q₁' q₁'' 0 ∧ HasDerivAt q₂' q₂'' 0 ∧
      q₁'' + q₂'' ≤ 1 / L := by
  rcases exists_minimizing_geodesic hu hcomp hz hL hdist
    with ⟨γ, v₀, a₀, hγ_c, hv₀_c, ha₀_c, hγ0, hγL, hγ_in, hγ_hd, hv₀_hd, ha₀_eq, hunit⟩
  let I := Set.Icc (0 : ℝ) L
  let T : ℂ := v₀ L
  have hT_sq : ‖T‖ ^ 2 = Real.exp (-2 * u zStar) := by
    have hu1 : Real.exp (u zStar) * ‖T‖ = 1 := by simpa [T, hγL] using hunit L ⟨hL.le, le_rfl⟩
    have hn : ‖T‖ = Real.exp (-u zStar) := mul_left_cancel₀ (Real.exp_pos (u zStar)).ne'
      (by rw [hu1, ← Real.exp_add, add_neg_cancel, Real.exp_zero])
    rw [hn, ← Real.exp_nat_mul]; congr 1; push_cast; ring
  let w₁ : ℝ → ℂ := fun r => (r / L) • v₀ r
  let w₁' : ℝ → ℂ := fun r => (1 / L) • v₀ r + (r / L) • a₀ r
  let w₂ : ℝ → ℂ := fun r => Complex.I * w₁ r
  let w₂' : ℝ → ℂ := fun r => Complex.I * w₁' r
  have hw₁_c : ContinuousOn w₁ I := (continuousOn_id.div_const L).smul hv₀_c
  have hw₁'_c : ContinuousOn w₁' I :=
    ((continuousOn_const (c := 1 / L)).smul hv₀_c).add ((continuousOn_id.div_const L).smul ha₀_c)
  have hw₁_hd : ∀ r ∈ I, HasDerivWithinAt w₁ (w₁' r) I r := fun r hr => by
    have hlin : HasDerivWithinAt (fun τ : ℝ => τ / L) (1 / L) I r := by
      simpa [div_eq_mul_inv] using (hasDerivWithinAt_id r I).mul_const L⁻¹
    exact (hlin.smul (hv₀_hd r hr)).congr_deriv (by dsimp [w₁']; abel)
  have hw₂_hd : ∀ r ∈ I, HasDerivWithinAt w₂ (w₂' r) I r := fun r hr =>
    (hw₁_hd r hr).const_mul Complex.I
  have hw₂_c : ContinuousOn w₂ I := continuousOn_const.mul hw₁_c
  have hw₂'_c : ContinuousOn w₂' I := continuousOn_const.mul hw₁'_c
  rcases variation_length_derivs hu hL hz hγ_c hv₀_c hw₁_c hw₁'_c (V := T)
    hγ0 hγL (by simp [w₁]) (by change (L / L) • v₀ L = v₀ L; rw [div_self hL.ne', one_smul])
    hγ_in hγ_hd hw₁_hd hunit
    with ⟨q₁, q₁', q₁'', hq₁0, hq₁'0, hq₁'', hq₁_ev, hq₁'_d⟩
  rcases variation_length_derivs hu hL hz hγ_c hv₀_c hw₂_c hw₂'_c (V := Complex.I * T)
    hγ0 hγL (by simp [w₂, w₁]) (by change Complex.I * ((L / L) • v₀ L) = Complex.I * v₀ L; rw [div_self hL.ne', one_smul])
    hγ_in hγ_hd hw₂_hd hunit
    with ⟨q₂, q₂', q₂'', hq₂0, hq₂'0, hq₂'', hq₂_ev, hq₂'_d⟩
  have hv₀_ne : ∀ r ∈ I, ‖v₀ r‖ ≠ 0 := fun r hr h0 => by
    have := hunit r hr; rw [h0, mul_zero] at this; norm_num at this
  have hAB1 : ∀ r ∈ I,
      @inner ℝ ℂ _ (gradU u (γ r)) (w₁ r) + @inner ℝ ℂ _ (v₀ r) (w₁' r) / ‖v₀ r‖ ^ 2 =
        1 / L := by
    intro r hr
    have hnv := hv₀_ne r hr
    dsimp only [w₁, w₁']
    rw [ha₀_eq r hr, real_inner_smul_right, inner_add_right, real_inner_smul_right, real_inner_smul_right, inner_sub_right, real_inner_smul_right, real_inner_smul_right, real_inner_self_eq_norm_sq, real_inner_comm (v₀ r)]
    field_simp [hnv]; ring
  have hAB2 : ∀ r ∈ I,
      @inner ℝ ℂ _ (gradU u (γ r)) (w₂ r) + @inner ℝ ℂ _ (v₀ r) (w₂' r) / ‖v₀ r‖ ^ 2 = 0 := by
    intro r hr
    have hnv := hv₀_ne r hr
    have horth : @inner ℝ ℂ _ (v₀ r) (Complex.I * v₀ r) = 0 := by
      simp [Complex.inner, Complex.mul_re, Complex.mul_im]; ring
    have hskew : @inner ℝ ℂ _ (v₀ r) (Complex.I * gradU u (γ r)) =
        -@inner ℝ ℂ _ (gradU u (γ r)) (Complex.I * v₀ r) := by
      simp [Complex.inner, Complex.mul_re, Complex.mul_im]; ring
    dsimp only [w₂, w₂', w₁, w₁']
    rw [ha₀_eq r hr, mul_smul_comm, mul_add, mul_smul_comm, mul_smul_comm, mul_sub, mul_smul_comm, mul_smul_comm, real_inner_smul_right, inner_add_right, real_inner_smul_right, real_inner_smul_right, inner_sub_right, real_inner_smul_right, real_inner_smul_right, horth, hskew]
    field_simp [hnv]; ring
  have hq₁'0_val : q₁' 0 = 1 := by
    rw [hq₁'0, MeasureTheory.setIntegral_congr_fun measurableSet_Icc hAB1]
    simp [Real.volume_real_Icc_of_le hL.le, mul_inv_cancel₀ hL.ne']
  have hq₂'0_val : q₂' 0 = 0 := by
    rw [hq₂'0, MeasureTheory.setIntegral_congr_fun measurableSet_Icc hAB2]; simp
  have hsum_le : q₁'' + q₂'' ≤ 1 / L := by
    let f1 : ℝ → ℝ := fun r =>
      hessU u (γ r) (w₁ r) +
        (@inner ℝ ℂ _ (gradU u (γ r)) (w₁ r) + @inner ℝ ℂ _ (v₀ r) (w₁' r) / ‖v₀ r‖ ^ 2) ^ 2 +
        ‖w₁' r‖ ^ 2 / ‖v₀ r‖ ^ 2 -
        2 * (@inner ℝ ℂ _ (v₀ r) (w₁' r) / ‖v₀ r‖ ^ 2) ^ 2
    let f2 : ℝ → ℝ := fun r =>
      hessU u (γ r) (w₂ r) +
        (@inner ℝ ℂ _ (gradU u (γ r)) (w₂ r) + @inner ℝ ℂ _ (v₀ r) (w₂' r) / ‖v₀ r‖ ^ 2) ^ 2 +
        ‖w₂' r‖ ^ 2 / ‖v₀ r‖ ^ 2 -
        2 * (@inner ℝ ℂ _ (v₀ r) (w₂' r) / ‖v₀ r‖ ^ 2) ^ 2
    have hpt : ∀ r ∈ I, f1 r + f2 r ≤ (1 / L) ^ 2 := by
      intro r hr
      have hnv := hv₀_ne r hr
      have hparseval : @inner ℝ ℂ _ (v₀ r) (w₁' r) ^ 2 +
          @inner ℝ ℂ _ (v₀ r) (Complex.I * w₁' r) ^ 2 = ‖v₀ r‖ ^ 2 * ‖w₁' r‖ ^ 2 := by
        simp only [Complex.inner, Complex.sq_norm, Complex.normSq_apply,
          Complex.mul_re, Complex.mul_im, Complex.conj_re, Complex.conj_im,
          Complex.I_re, Complex.I_im]
        ring
      have hnw2 : ‖w₂' r‖ = ‖w₁' r‖ := by simp [w₂']
      have hcu2 : ContDiffAt ℝ 2 u (γ r) :=
        (hu.contDiffAt (isOpen_unitDisc.mem_nhds (hγ_in r hr))).of_le (WithTop.coe_le_coe.mpr le_top)
      have hht : hessU u (γ r) (w₁ r) + hessU u (γ r) (w₂ r) =
          ‖w₁ r‖ ^ 2 * laplacian u (γ r) := hessU_trace hcu2 (w₁ r)
      have hht_le : hessU u (γ r) (w₁ r) + hessU u (γ r) (w₂ r) ≤ 0 := by
        rw [hht]; exact mul_nonpos_of_nonneg_of_nonpos (sq_nonneg _) (hlap (γ r) (hγ_in r hr))
      have halg : (‖w₁' r‖ ^ 2 / ‖v₀ r‖ ^ 2 -
            2 * (@inner ℝ ℂ _ (v₀ r) (w₁' r) / ‖v₀ r‖ ^ 2) ^ 2) +
          (‖w₂' r‖ ^ 2 / ‖v₀ r‖ ^ 2 -
            2 * (@inner ℝ ℂ _ (v₀ r) (w₂' r) / ‖v₀ r‖ ^ 2) ^ 2) = 0 := by
        rw [hnw2]; dsimp [w₂']
        have hnv2 : ‖v₀ r‖ ^ 2 ≠ 0 := pow_ne_zero 2 hnv
        set P1 : ℝ := @inner ℝ ℂ _ (v₀ r) (w₁' r)
        set P2 : ℝ := @inner ℝ ℂ _ (v₀ r) (Complex.I * w₁' r)
        set N2 : ℝ := ‖v₀ r‖ ^ 2
        set W2 : ℝ := ‖w₁' r‖ ^ 2
        calc (W2 / N2 - 2 * (P1 / N2) ^ 2) + (W2 / N2 - 2 * (P2 / N2) ^ 2)
            = 2 * (N2 * W2 - (P1 ^ 2 + P2 ^ 2)) / N2 ^ 2 := by
                have hN2 : N2 ≠ 0 := hnv2; field_simp [hN2]; ring
          _ = 0 := by rw [hparseval, sub_self, mul_zero, zero_div]
      dsimp only [f1, f2]
      rw [hAB1 r hr, hAB2 r hr]
      linarith
    have hhess_c : ∀ {wf : ℝ → ℂ}, ContinuousOn wf I →
        ContinuousOn (fun r => hessU u (γ r) (wf r)) I := by
      intro wf hwf
      have hfd2 : ContDiffOn ℝ smoothOrder (fderiv ℝ (fderiv ℝ u)) unitDisc :=
        (hu.fderiv_of_isOpen (m := smoothOrder) isOpen_unitDisc smoothOrder_add_one_le).fderiv_of_isOpen (m := smoothOrder)
          isOpen_unitDisc smoothOrder_add_one_le
      refine (((hfd2.continuousOn.comp hγ_c hγ_in).clm_apply hwf).clm_apply hwf).congr
        fun r hr => ?_
      have hdu : DifferentiableAt ℝ (fderiv ℝ u) (γ r) :=
        ((hu.fderiv_of_isOpen (m := smoothOrder) isOpen_unitDisc smoothOrder_add_one_le).contDiffAt
          (isOpen_unitDisc.mem_nhds (hγ_in r hr))).differentiableAt (by simp [smoothOrder] : smoothOrder ≠ 0)
      unfold hessU; rw [fderiv_clm_apply hdu (differentiableAt_const _)]; simp
    have hcont_f : ∀ {wf wf' : ℝ → ℂ}, ContinuousOn wf I → ContinuousOn wf' I →
        ContinuousOn (fun r =>
          hessU u (γ r) (wf r) +
            (@inner ℝ ℂ _ (gradU u (γ r)) (wf r) + @inner ℝ ℂ _ (v₀ r) (wf' r) / ‖v₀ r‖ ^ 2) ^ 2 +
            ‖wf' r‖ ^ 2 / ‖v₀ r‖ ^ 2 -
            2 * (@inner ℝ ℂ _ (v₀ r) (wf' r) / ‖v₀ r‖ ^ 2) ^ 2) I := by
      intro wf wf' hwf hwf'
      have hgc := (contDiffOn_gradU hu).continuousOn.comp hγ_c hγ_in
      have hdn : ∀ r ∈ I, ‖v₀ r‖ ^ 2 ≠ 0 := fun r hr => pow_ne_zero 2 (hv₀_ne r hr)
      have hq := (continuous_inner.comp_continuousOn (hv₀_c.prodMk hwf')).div
        (hv₀_c.norm.pow 2) hdn
      exact (((hhess_c hwf).add
        (((continuous_inner.comp_continuousOn (hgc.prodMk hwf)).add hq).pow 2)).add
        ((hwf'.norm.pow 2).div (hv₀_c.norm.pow 2) hdn)).sub
        (continuousOn_const.mul (hq.pow 2))
    have hi1 : MeasureTheory.IntegrableOn f1 I MeasureTheory.volume :=
      (hcont_f hw₁_c hw₁'_c).integrableOn_Icc
    have hi2 : MeasureTheory.IntegrableOn f2 I MeasureTheory.volume :=
      (hcont_f hw₂_c hw₂'_c).integrableOn_Icc
    rw [hq₁'', hq₂'']
    change (∫ r in I, f1 r) + (∫ r in I, f2 r) ≤ 1 / L
    rw [← MeasureTheory.integral_add hi1 hi2]
    calc ∫ r in I, (f1 r + f2 r) ≤ ∫ _ in I, (1 / L) ^ 2 :=
          MeasureTheory.setIntegral_mono_on (hi1.add hi2)
            (MeasureTheory.integrableOn_const (hs := Real.volume_Icc ▸ ENNReal.ofReal_ne_top))
            measurableSet_Icc hpt
      _ = L * (1 / L) ^ 2 := by simp [I, Real.volume_real_Icc_of_le hL.le]
      _ = 1 / L := by field_simp [hL.ne']
  exact ⟨T, q₁, q₁', q₂, q₂', q₁'', q₂'', hT_sq, hq₁0, hq₂0, hq₁'0_val, hq₂'0_val,
    hq₁_ev, hq₂_ev, hq₁'_d, hq₂'_d, hsum_le⟩

theorem no_complete_superharmonic_disc_metric {u : ℂ → ℝ}
    (hu : ContDiffOn ℝ smoothOrder u unitDisc)
    (hlap : ∀ z ∈ unitDisc, laplacian u z ≤ 0)
    (hcomp : ∀ seq : ℕ → ℂ, (∀ m : ℕ, seq m ∈ unitDisc) →
      (∀ ε : ℝ, 0 < ε → ∃ N : ℕ, ∀ m ≥ N, ∀ k ≥ N, discDist u (seq m) (seq k) < ε) →
      ∃ y ∈ unitDisc, Filter.Tendsto (fun m => discDist u (seq m) y) Filter.atTop (nhds 0)) :
    False := by
  let f : ℂ → ℝ := fun z => 4 * Real.exp (-2 * u z) / (1 - ‖z‖ ^ 2) ^ 2
  have h1sub_pos : ∀ z ∈ unitDisc, 0 < 1 - ‖z‖ ^ 2 := fun z hz => by
    have hz' : ‖z‖ < 1 := hz; nlinarith [norm_nonneg z]
  have hf_pos : ∀ z ∈ unitDisc, 0 < f z := fun z hz => by
    have := h1sub_pos z hz; dsimp [f]; positivity
  have hnormSq_cd : ContDiff ℝ 2 (fun z : ℂ => ‖z‖ ^ 2) := by
    have : (fun z : ℂ => ‖z‖ ^ 2) = fun z : ℂ => z.re * z.re + z.im * z.im := by
      ext z; rw [Complex.sq_norm, Complex.normSq_apply]
    rw [this]
    exact (Complex.reCLM.contDiff.mul Complex.reCLM.contDiff).add
      (Complex.imCLM.contDiff.mul Complex.imCLM.contDiff)
  have hu_c2 : ContDiffOn ℝ 2 u unitDisc := hu.of_le (WithTop.coe_le_coe.mpr le_top)
  have hf_c2 : ContDiffOn ℝ 2 f unitDisc :=
    (contDiffOn_const.mul ((contDiffOn_const.mul hu_c2).exp)).div
      ((contDiffOn_const.sub hnormSq_cd.contDiffOn).pow 2)
      fun z hz => pow_ne_zero 2 (h1sub_pos z hz).ne'
  have hlap_logf : ∀ z ∈ unitDisc,
      2 * Real.exp (2 * u z) * f z ≤ laplacian (fun w => Real.log (f w)) z := by
    intro z hz
    have hnh : unitDisc ∈ nhds z := isOpen_unitDisc.mem_nhds hz
    have heq : (fun w => Real.log (f w)) =ᶠ[nhds z]
        fun w => (Real.log 4 + -2 * u w) - 2 * Real.log (1 - ‖w‖ ^ 2) := by
      filter_upwards [hnh] with w hw
      have hp := h1sub_pos w hw
      dsimp [f]
      rw [Real.log_div (by positivity) (pow_ne_zero 2 hp.ne'),
          Real.log_mul (by norm_num) (Real.exp_pos _).ne',
          Real.log_exp, Real.log_pow]
      push_cast; ring
    have hc1 : ContDiffAt ℝ 2 (fun w => Real.log 4 + -2 * u w) z :=
      contDiffAt_const.add (contDiffAt_const.mul (hu_c2.contDiffAt hnh))
    have hcl : ContDiffAt ℝ 2 (fun w => Real.log (1 - ‖w‖ ^ 2)) z :=
      (contDiffAt_const.sub hnormSq_cd.contDiffAt).log (h1sub_pos z hz).ne'
    rw [laplacian_congr heq, laplacian_sub hc1 (contDiffAt_const.mul hcl),
        laplacian_const_add, laplacian_const_mul (-2) (hu_c2.contDiffAt hnh),
        laplacian_const_mul 2 hcl, laplacian_log_one_sub_normSq z hz]
    have hprod : 2 * Real.exp (2 * u z) * f z = 8 / (1 - ‖z‖ ^ 2) ^ 2 := by
      dsimp [f]
      have h0 : Real.exp (2 * u z) * Real.exp (-2 * u z) = 1 := by
        rw [← Real.exp_add]; have : 2 * u z + -2 * u z = 0 := by ring
        rw [this, Real.exp_zero]
      have hd : (1 - ‖z‖ ^ 2) ^ 2 ≠ 0 := pow_ne_zero 2 (h1sub_pos z hz).ne'
      rw [← mul_div_assoc]; congr 1
      calc 2 * Real.exp (2 * u z) * (4 * Real.exp (-2 * u z))
          = 8 * (Real.exp (2 * u z) * Real.exp (-2 * u z)) := by ring
        _ = 8 := by rw [h0]; ring
    have hlu : laplacian u z ≤ 0 := hlap z hz
    rw [hprod]
    have : -2 * (-4 / (1 - ‖z‖ ^ 2) ^ 2) = 8 / (1 - ‖z‖ ^ 2) ^ 2 := by ring
    linarith
  have hbound : ∀ R : ℝ, 0 < R → f 0 ≤ 4 / R ^ 2 := by
    intro R hR
    let Φ : ℂ → ℝ := fun z => (R ^ 2 - discDist u 0 z ^ 2) ^ 2 * f z
    have hKR : IsCompact (discClosedBall u R) :=
      isCompact_discClosedBall hu.continuousOn hcomp R hR.le
    have h0R : (0 : ℂ) ∈ discClosedBall u R :=
      ⟨zero_mem_unitDisc, by rw [discDist_self zero_mem_unitDisc]; exact hR.le⟩
    have hΦ_cont : ContinuousOn Φ (discClosedBall u R) :=
      ((continuousOn_const.sub
        (((continuousOn_discDist hu.continuousOn zero_mem_unitDisc).mono fun _ h => h.1).pow 2)).pow
        2).mul (hf_c2.continuousOn.mono fun _ h => h.1)
    rcases hKR.exists_isMaxOn ⟨0, h0R⟩ hΦ_cont with ⟨zStar, hzR, hΦ_max⟩
    have hz : zStar ∈ unitDisc := hzR.1
    let rStar : ℝ := discDist u 0 zStar
    have hr0 : 0 ≤ rStar := discDist_nonneg zero_mem_unitDisc hz
    have hΦ0 : Φ 0 = R ^ 4 * f 0 := by
      dsimp [Φ]; rw [discDist_self zero_mem_unitDisc]; ring
    have hΦ0_pos : 0 < Φ 0 := by rw [hΦ0]; have := hf_pos 0 zero_mem_unitDisc; positivity
    have hrR : rStar < R := lt_of_le_of_ne hzR.2 fun hEq => by
      have h0z : Φ zStar = 0 := by dsimp [Φ]; change (R ^ 2 - rStar ^ 2) ^ 2 * _ = 0; rw [hEq]; ring
      have hle0 : Φ 0 ≤ Φ zStar := hΦ_max h0R; linarith
    have hlf_c2 : ContDiffAt ℝ 2 (fun w => Real.log (f w)) zStar :=
      (hf_c2.contDiffAt (isOpen_unitDisc.mem_nhds hz)).log (hf_pos zStar hz).ne'
    rcases eq_or_lt_of_le hr0 with hr_zero | hr_pos
    · have hz0 : zStar = 0 :=
        ((discDist_eq_zero_iff hu.continuousOn zero_mem_unitDisc hz).mp hr_zero.symm).symm
      subst hz0
      have hdir : ∀ V : ℂ, ‖V‖ = 1 →
          0 ≤ 4 * Real.exp (2 * u 0) / R ^ 2 -
            hessU (fun w => Real.log (f w)) 0 V := by
        intro V hV
        let c : ℝ → ℂ := fun s => (0 : ℂ) + s • V
        let q' : ℝ → ℝ := fun s => Real.exp (u (c s))
        let q : ℝ → ℝ := fun s => ∫ τ in (0 : ℝ)..s, q' τ
        have hq'0 : q' 0 = Real.exp (u 0) := by simp [q', c]
        have hq'_d : HasDerivAt q' (Real.exp (u 0) * @inner ℝ ℂ _ (gradU u 0) V) 0 := by
          have hl : HasDerivAt c V 0 := by
            simpa [c] using ((hasDerivAt_id (0 : ℝ)).smul_const V).const_add (0 : ℂ)
          have hu0 := hasDerivAt_u_comp hu (by simpa [c] using zero_mem_unitDisc) hl
          exact (hu0.exp : HasDerivAt q' _ 0).congr_deriv (by simp [c])
        have hqc : ContinuousOn q' (Set.Icc (-(2⁻¹ : ℝ)) 2⁻¹) :=
          Real.continuous_exp.comp_continuousOn (hu.continuousOn.comp (by fun_prop) fun s hs => by
            change ‖(0 : ℂ) + s • V‖ < 1
            rw [zero_add, norm_smul, hV, mul_one, Real.norm_eq_abs, abs_lt]
            constructor <;> linarith [hs.1, hs.2])
        have hq_d : ∀ᶠ s in nhds (0 : ℝ), HasDerivAt q (q' s) s := by
          filter_upwards [isOpen_Ioo.mem_nhds (by norm_num : (0 : ℝ) ∈ Set.Ioo (-(2⁻¹ : ℝ)) 2⁻¹)]
            with s hs
          have hint : IntervalIntegrable q' MeasureTheory.volume 0 s :=
            (hqc.mono (Set.uIcc_subset_Icc (by norm_num) ⟨hs.1.le, hs.2.le⟩)).intervalIntegrable
          have hsm : StronglyMeasurableAtFilter q' (nhds s) MeasureTheory.volume :=
            ⟨Set.Ioo (-2⁻¹) 2⁻¹, isOpen_Ioo.mem_nhds hs,
              (hqc.aestronglyMeasurable measurableSet_Icc).mono_set Set.Ioo_subset_Icc_self⟩
          exact intervalIntegral.integral_hasDerivAt_right hint hsm
            (hqc.continuousAt (Icc_mem_nhds hs.1 hs.2))
        have hq_cont : ContinuousAt q 0 := hq_d.self_of_nhds.continuousAt
        have hq_ltR : ∀ᶠ s in nhds (0 : ℝ), |q s| < R := by
          have ht : Filter.Tendsto (fun s => |q s|) (nhds 0) (nhds 0) := by
            simpa [q] using hq_cont.tendsto.abs
          exact ht.eventually (Iio_mem_nhds hR)
        have hmax_ev : ∀ᶠ s in nhds (0 : ℝ),
            (R ^ 2 - q s ^ 2) ^ 2 * f (c s) ≤ (R ^ 2 - 0 ^ 2) ^ 2 * f 0 := by
          filter_upwards [isOpen_Ioo.mem_nhds (by norm_num : (0 : ℝ) ∈ Set.Ioo (-(2⁻¹ : ℝ)) 2⁻¹),
            hq_ltR] with s hs hqs
          have hcs : c s ∈ unitDisc := by
            change ‖(0 : ℂ) + s • V‖ < 1
            rw [zero_add, norm_smul, hV, mul_one, Real.norm_eq_abs, abs_lt]
            constructor <;> linarith [hs.1, hs.2]
          have hd_le : discDist u 0 (c s) ≤ |q s| := by
            have hseg := isDiscPWCurve_segment zero_mem_unitDisc hcs
            have hseq : ∀ t : ℝ, (1 - t) • (0 : ℂ) + t • c s = c (s * t) := fun t => by
              dsimp only [c]; rw [smul_zero, zero_add, smul_add, smul_zero, zero_add, zero_add, smul_smul, mul_comm]
            refine (discDist_le_discLength hseg).trans_eq ?_
            unfold discLength
            rcases eq_or_lt_of_le (abs_nonneg s) with hs0 | hsp
            · have : s = 0 := abs_eq_zero.mp hs0.symm; subst this; simp [q, c]
            · have hsne : s ≠ 0 := abs_pos.mp hsp
              have hder : ∀ t : ℝ, deriv (fun τ => (1 - τ) • (0 : ℂ) + τ • c s) t = s • V :=
                fun t => by
                  have : (fun τ : ℝ => (1 - τ) • (0 : ℂ) + τ • c s) = fun τ => (s * τ) • V := by
                    ext τ; dsimp only [c]; rw [smul_zero, zero_add, smul_add, smul_zero, zero_add, smul_smul, mul_comm]
                  rw [this]
                  have hd0 : HasDerivAt (fun τ : ℝ => (s * τ) • V) (s • V) t := by
                    simpa using ((hasDerivAt_id t).const_mul s).smul_const V
                  exact hd0.deriv
              simp_rw [hder, hseq, norm_smul, hV, mul_one, Real.norm_eq_abs]
              have hpull : (fun t => Real.exp (u (c (s * t))) * |s|) =
                  fun t => |s| * q' (s * t) := by ext t; dsimp [q']; ring
              rw [hpull, intervalIntegral.integral_const_mul,
                  intervalIntegral.integral_comp_mul_left q' hsne, mul_zero]
              rcases lt_or_gt_of_ne hsne with hsn | hsp'
              · have hnn : 0 ≤ ∫ τ in s..0, q' τ :=
                  intervalIntegral.integral_nonneg hsn.le fun _ _ => Real.exp_nonneg _
                rw [abs_of_neg hsn, show |q s| = ∫ τ in s..0, q' τ from by
                  dsimp [q]; rw [intervalIntegral.integral_symm, abs_neg, abs_of_nonneg hnn],
                  intervalIntegral.integral_symm]
                simp [smul_eq_mul, mul_inv_cancel_left₀ hsne]
              · have hnn : 0 ≤ q s :=
                  intervalIntegral.integral_nonneg hsp'.le fun _ _ => Real.exp_nonneg _
                rw [abs_of_pos hsp', abs_of_nonneg hnn]
                dsimp [q]; simp [mul_inv_cancel_left₀ hsne]
          have hcs_R : c s ∈ discClosedBall u R := ⟨hcs, hd_le.trans hqs.le⟩
          have hsq_le : discDist u 0 (c s) ^ 2 ≤ q s ^ 2 := by
            rw [← sq_abs (q s)]
            exact pow_le_pow_left₀ (discDist_nonneg zero_mem_unitDisc hcs) hd_le 2
          have hgap_s : 0 ≤ R ^ 2 - q s ^ 2 := by
            have := pow_lt_pow_left₀ hqs (abs_nonneg (q s)) (by norm_num : 2 ≠ 0)
            rw [sq_abs] at this; linarith
          have h1 : (R ^ 2 - q s ^ 2) ^ 2 ≤ (R ^ 2 - discDist u 0 (c s) ^ 2) ^ 2 :=
            pow_le_pow_left₀ hgap_s (by linarith) 2
          calc (R ^ 2 - q s ^ 2) ^ 2 * f (c s)
              ≤ Φ (c s) := mul_le_mul_of_nonneg_right h1 (hf_pos _ hcs).le
            _ ≤ Φ 0 := hΦ_max hcs_R
            _ = (R ^ 2 - 0 ^ 2) ^ 2 * f 0 := by
                dsimp [Φ]; rw [discDist_self zero_mem_unitDisc]
        have hb := log_barrier_snd_deriv_bound le_rfl hR hf_pos hf_c2 zero_mem_unitDisc
          (fun _ => rfl) (by simp [q]) hq_d hq'_d hmax_ev
        have hsimp : 4 * ((R ^ 2 - 0 ^ 2) * (q' 0 ^ 2 + 0 *
            (Real.exp (u 0) * @inner ℝ ℂ _ (gradU u 0) V)) + 2 * 0 ^ 2 * q' 0 ^ 2) /
            (R ^ 2 - 0 ^ 2) ^ 2 = 4 * Real.exp (2 * u 0) / R ^ 2 := by
          rw [hq'0, ← Real.exp_nat_mul]; push_cast; field_simp [hR.ne']; ring
        rwa [hsimp] at hb
      have hb1 := hdir 1 norm_one
      have hb2 := hdir (Complex.I * 1) (by simp)
      have htr := hessU_trace hlf_c2 1
      rw [norm_one, one_pow, one_mul] at htr
      have hll := hlap_logf 0 zero_mem_unitDisc
      have hsum : 2 * Real.exp (2 * u 0) * f 0 ≤ 8 * Real.exp (2 * u 0) / R ^ 2 := by
        have : 4 * Real.exp (2 * u 0) / R ^ 2 + 4 * Real.exp (2 * u 0) / R ^ 2 =
            8 * Real.exp (2 * u 0) / R ^ 2 := by ring
        linarith
      have he0 : 0 < 2 * Real.exp (2 * u 0) := by positivity
      have hrew : 8 * Real.exp (2 * u 0) / R ^ 2 = 2 * Real.exp (2 * u 0) * (4 / R ^ 2) := by ring
      rw [hrew] at hsum
      exact le_of_mul_le_mul_left hsum he0
    · rcases geodesic_second_variation hu hlap hcomp hz hr_pos rfl
        with ⟨T, q₁, q₁', q₂, q₂', q₁'', q₂'', hT_sq, hq₁0, hq₂0, hq₁'0, hq₂'0,
          hq₁_ev, hq₂_ev, hq₁'_d, hq₂'_d, hq_sum⟩
      have hmk_max : ∀ {V : ℂ} {q q' : ℝ → ℝ}, q 0 = rStar →
          (∀ᶠ s in nhds (0 : ℝ), discDist u 0 (zStar + s • V) ≤ q s ∧ HasDerivAt q (q' s) s) →
          ∀ᶠ s in nhds (0 : ℝ),
            (R ^ 2 - q s ^ 2) ^ 2 * f (zStar + s • V) ≤ (R ^ 2 - rStar ^ 2) ^ 2 * f zStar := by
        intro V q q' hq0 hev
        have hqc : ContinuousAt q 0 := hev.self_of_nhds.2.continuousAt
        have hltR : ∀ᶠ s in nhds (0 : ℝ), q s < R :=
          hqc.tendsto.eventually (hq0.symm ▸ Iio_mem_nhds hrR)
        have hin : ∀ᶠ s in nhds (0 : ℝ), zStar + s • V ∈ unitDisc :=
          (show Continuous fun s : ℝ => zStar + s • V by fun_prop).continuousAt.eventually
            (by simpa using isOpen_unitDisc.mem_nhds hz)
        filter_upwards [hev, hltR, hin] with s ⟨hd_le, _⟩ hqs hcs
        have hd0 : 0 ≤ discDist u 0 (zStar + s • V) := discDist_nonneg zero_mem_unitDisc hcs
        have hq0s : 0 ≤ q s := hd0.trans hd_le
        have hcsR : zStar + s • V ∈ discClosedBall u R := ⟨hcs, hd_le.trans hqs.le⟩
        have hsq_le : discDist u 0 (zStar + s • V) ^ 2 ≤ q s ^ 2 :=
          pow_le_pow_left₀ hd0 hd_le 2
        have hgap_s : 0 ≤ R ^ 2 - q s ^ 2 := by nlinarith
        calc (R ^ 2 - q s ^ 2) ^ 2 * f (zStar + s • V)
            ≤ Φ (zStar + s • V) := mul_le_mul_of_nonneg_right
                (pow_le_pow_left₀ hgap_s (by linarith) 2) (hf_pos _ hcs).le
          _ ≤ Φ zStar := hΦ_max hcsR
      have hb1 := log_barrier_snd_deriv_bound hr0 hrR hf_pos hf_c2 hz (fun _ => rfl) hq₁0
        (hq₁_ev.mono fun _ h => h.2) hq₁'_d (hmk_max hq₁0 hq₁_ev)
      have hb2 := log_barrier_snd_deriv_bound hr0 hrR hf_pos hf_c2 hz (fun _ => rfl) hq₂0
        (hq₂_ev.mono fun _ h => h.2) hq₂'_d (hmk_max hq₂0 hq₂_ev)
      rw [hq₁'0] at hb1; rw [hq₂'0] at hb2
      have hgap : 0 < R ^ 2 - rStar ^ 2 := by nlinarith
      have htr := hessU_trace hlf_c2 T
      have hlhs : 2 * f zStar ≤ hessU (fun w => Real.log (f w)) zStar T +
          hessU (fun w => Real.log (f w)) zStar (Complex.I * T) := by
        rw [htr, hT_sq]
        have h1 := mul_le_mul_of_nonneg_left (hlap_logf zStar hz)
          (Real.exp_nonneg (-2 * u zStar))
        have h2 : Real.exp (-2 * u zStar) * (2 * Real.exp (2 * u zStar) * f zStar) =
            2 * f zStar := by
          have : Real.exp (-2 * u zStar) * Real.exp (2 * u zStar) = 1 := by
            rw [← Real.exp_add]; have : -2 * u zStar + 2 * u zStar = 0 := by ring
            rw [this, Real.exp_zero]
          linear_combination 2 * f zStar * this
        rwa [h2] at h1
      have hrhs : 4 * ((R ^ 2 - rStar ^ 2) * (1 ^ 2 + rStar * q₁'') + 2 * rStar ^ 2 * 1 ^ 2) /
            (R ^ 2 - rStar ^ 2) ^ 2 +
          4 * ((R ^ 2 - rStar ^ 2) * (0 ^ 2 + rStar * q₂'') + 2 * rStar ^ 2 * 0 ^ 2) /
            (R ^ 2 - rStar ^ 2) ^ 2 ≤ 8 * R ^ 2 / (R ^ 2 - rStar ^ 2) ^ 2 := by
        have hrq : rStar * (q₁'' + q₂'') ≤ 1 := by
          have := mul_le_mul_of_nonneg_left hq_sum hr_pos.le
          rwa [mul_one_div_cancel hr_pos.ne'] at this
        rw [← add_div]
        refine div_le_div_of_nonneg_right ?_ (sq_nonneg _)
        nlinarith
      have hf_le : 2 * f zStar ≤ 8 * R ^ 2 / (R ^ 2 - rStar ^ 2) ^ 2 := by linarith
      have hΦ_le : Φ zStar ≤ 4 * R ^ 2 := by
        have := mul_le_mul_of_nonneg_right hf_le (sq_pos_of_pos hgap).le
        rw [div_mul_cancel₀ _ (sq_pos_of_pos hgap).ne'] at this
        dsimp [Φ]; change (R ^ 2 - rStar ^ 2) ^ 2 * f zStar ≤ 4 * R ^ 2; linarith
      have hR4 : R ^ 4 * f 0 ≤ 4 * R ^ 2 := by rw [← hΦ0]; exact (hΦ_max h0R).trans hΦ_le
      rw [le_div_iff₀ (sq_pos_of_pos hR)]
      have hR2 : 0 < R ^ 2 := sq_pos_of_pos hR
      exact le_of_mul_le_mul_left (by linarith : R ^ 2 * (f 0 * R ^ 2) ≤ R ^ 2 * 4) hR2
  have hf0 : 0 < f 0 := hf_pos 0 zero_mem_unitDisc
  let R : ℝ := 3 / Real.sqrt (f 0)
  have hR : 0 < R := div_pos (by norm_num) (Real.sqrt_pos.mpr hf0)
  have hc := hbound R hR
  have hval : 4 / R ^ 2 = (4 / 9) * f 0 := by
    dsimp [R]; rw [div_pow, Real.sq_sqrt hf0.le]; field_simp [hf0.ne']; ring
  rw [hval] at hc; linarith

/-! ### Section 7: Final disproof of `OMA.S_mo_373698.main` -/

lemma disproof_univ (hmain : type_of% @OMA.S_mo_373698.main.{u}) : False := by
  have hc_pos : 0 < cThreshold := by unfold cThreshold; positivity
  rcases hmain 1 zero_lt_one CP1.{u} cp1Atlas.{u} isProjectiveManifold_cp1.{u}
    lineBundleO1.{u} metricFS.{u} hasPositiveCurvature_metricFS.{u}
    secZ0.{u} hasSmoothDivisor_secZ0.{u} cThreshold hc_pos domainXc_nonempty.{u}
    with ⟨g, hcomp, hscal, _⟩
  rcases extract_disc_metric.{u} g hcomp hscal with ⟨u, hu, hlap, hdu_comp⟩
  exact no_complete_superharmonic_disc_metric hu hlap hdu_comp

end MO373698Proof

theorem OMA.disproof : ¬ (type_of% @OMA.S_mo_373698.main) :=
  fun h => MO373698Proof.disproof_univ h
