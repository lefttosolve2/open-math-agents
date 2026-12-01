import OMAStatements.S_mo_62581
import Mathlib.Analysis.Complex.CoveringMap
import Mathlib.Analysis.Complex.Circle
import Mathlib.Topology.UnitInterval
import Mathlib.Topology.Homotopy.Lifting
import Mathlib.Analysis.Normed.Module.Connected
import Mathlib.Topology.Algebra.Module.LocallyConvex
import Mathlib.Topology.ContinuousMap.Algebra

open Complex Metric Set Topology
open scoped unitInterval

noncomputable section

def circleLoop : C(I, Circle) where
  toFun t := Circle.exp (2 * Real.pi * (t : ℝ))
  continuous_toFun := by
    fun_prop

theorem no_continuous_log_circle (L : Circle → ℂ) (hL : Continuous L)
    (hexp : ∀ z : Circle, Complex.exp (L z) = (z : ℂ)) : False := by
  let p : ℂ → {z : ℂ // z ≠ 0} := fun z ↦ ⟨Complex.exp z, z.exp_ne_zero⟩
  let g₁ : I → ℂ := fun t ↦ L (circleLoop t)
  let g₀ : I → ℂ := fun t ↦ (2 * Real.pi * (t : ℝ)) * Complex.I + L 1
  have hg₁ : Continuous g₁ := hL.comp circleLoop.continuous
  have hg₀ : Continuous g₀ := by fun_prop
  have hcomp : p ∘ g₁ = p ∘ g₀ := by
    funext t
    apply Subtype.ext
    simp only [Function.comp_apply]
    have hbase : Complex.exp (g₁ t) = (circleLoop t : ℂ) := hexp (circleLoop t)
    change Complex.exp (g₁ t) = Complex.exp (g₀ t) at *
    rw [hbase]
    dsimp [g₀, circleLoop]
    rw [Complex.exp_add, hexp 1]
    simp [Circle.coe_exp, mul_comm, mul_left_comm]
  have hloop0 : circleLoop (0 : I) = 1 := by
    apply Circle.ext
    simp [circleLoop]
  have hstart : g₁ 0 = g₀ 0 := by
    simp [g₀, g₁, hloop0]
  have huniq := Complex.isCoveringMap_exp.eq_of_comp_eq hg₁ hg₀ hcomp 0 hstart
  have h_end := congr_fun huniq 1
  have hloop1 : circleLoop (1 : I) = 1 := by
    apply Circle.ext
    simp [circleLoop, Complex.exp_two_pi_mul_I]
  have hg1_end : g₁ 1 = L 1 := by
    simp [g₁, hloop1]
  have hg0_end : g₀ 1 = (2 * Real.pi) * Complex.I + L 1 := by
    simp [g₀]
  rw [hg1_end, hg0_end] at h_end
  have hpiI : (2 * Real.pi) * Complex.I ≠ 0 := by
    simp [Real.pi_pos.ne']
  have hcancel : (2 * Real.pi) * Complex.I + L 1 = 0 + L 1 := by
    rw [h_end.symm]
    simp
  have hz : (2 * Real.pi) * Complex.I = 0 := add_right_cancel hcancel
  exact hpiI hz

abbrev Disk : Type := Metric.closedBall (0 : ℂ) 1

def circleInDisk : C(Circle, Disk) where
  toFun z := ⟨(z : ℂ), by
    rw [mem_closedBall_zero_iff]
    exact z.norm_coe.le⟩
  continuous_toFun := by
    apply Continuous.subtype_mk
    exact continuous_subtype_val

theorem no_continuous_extension_circle
    (F : C(Disk, ℂ)) (hF0 : ∀ z, F z ≠ 0)
    (hFboundary : ∀ z : Circle, F (circleInDisk z) = (z : ℂ)) : False := by
  classical
  haveI : ContractibleSpace Disk :=
    Metric.contractibleSpace_closedBall (x := (0 : ℂ)) (r := 1) zero_le_one
  haveI : LocallyPathConnectedSpace Disk :=
    (convex_closedBall (0 : ℂ) 1).locallyPathConnectedSpace
  let Fnz : C(Disk, {z : ℂ // z ≠ 0}) :=
    ⟨fun z ↦ ⟨F z, hF0 z⟩, by
      apply Continuous.subtype_mk
      exact F.continuous⟩
  let z0 : Disk := ⟨0, by simp⟩
  have hz0 : Complex.exp (Complex.log (F z0)) = F z0 := Complex.exp_log (hF0 z0)
  have hz0sub : (fun z : ℂ ↦ (⟨Complex.exp z, z.exp_ne_zero⟩ : {z : ℂ // z ≠ 0}))
      (Complex.log (F z0)) = Fnz z0 := by
    apply Subtype.ext
    exact hz0
  rcases IsCoveringMap.existsUnique_continuousMap_lifts Complex.isCoveringMap_exp Fnz z0
      (Complex.log (F z0)) hz0sub with ⟨Lmap, hLprop, -⟩
  let Lcircle : Circle → ℂ := fun z ↦ Lmap (circleInDisk z)
  have hLcircle_cont : Continuous Lcircle := Lmap.continuous.comp circleInDisk.continuous
  have hLcircle_exp : ∀ z : Circle, Complex.exp (Lcircle z) = (z : ℂ) := by
    intro z
    have hz := congr_fun hLprop.2 (circleInDisk z)
    have hzval : Complex.exp (Lmap (circleInDisk z)) = F (circleInDisk z) := by
      exact congrArg Subtype.val hz
    rw [hFboundary z] at hzval
    exact hzval
  exact no_continuous_log_circle Lcircle hLcircle_cont hLcircle_exp

def discRe : C(Disk, ℝ) where
  toFun z := (z : ℂ).re
  continuous_toFun := by fun_prop

def discIm : C(Disk, ℝ) where
  toFun z := (z : ℂ).im
  continuous_toFun := by fun_prop

def discRad : C(Disk, ℝ) := discRe ^ 2 + discIm ^ 2 - 1

def discJ : Ideal C(Disk, ℝ) := Ideal.span {discRad}

def discQ : C(Disk, ℝ) →+* C(Disk, ℝ) ⧸ discJ := Ideal.Quotient.mk discJ

def targetMatrix : Matrix (Fin 2) (Fin 2) (C(Disk, ℝ) ⧸ discJ) :=
  !![discQ discRe, -discQ discIm; discQ discIm, discQ discRe]

lemma targetMatrix_det : targetMatrix.det = 1 := by
  have hrq : discQ discRad = 0 := by
    apply Ideal.Quotient.eq_zero_iff_mem.mpr
    exact Ideal.mem_span_singleton_self discRad
  have hqsum : discQ (discRe ^ 2 + discIm ^ 2) = 1 := by
    have h : discQ ((discRe ^ 2 + discIm ^ 2) - 1) = 0 := hrq
    rw [map_sub, map_one] at h
    exact sub_eq_zero.mp h
  rw [targetMatrix, Matrix.det_fin_two_of]
  have e : discQ discRe * discQ discRe - -discQ discIm * discQ discIm =
      discQ (discRe ^ 2 + discIm ^ 2) := by
    simp [pow_two, discQ]
    ring
  rw [e, hqsum]

def targetSL : Matrix.SpecialLinearGroup (Fin 2) (C(Disk, ℝ) ⧸ discJ) :=
  ⟨targetMatrix, targetMatrix_det⟩

lemma discJ_ne_bot : discJ ≠ ⊥ := by
  intro hbot
  have hrmem : discRad ∈ discJ := Ideal.mem_span_singleton_self discRad
  rw [hbot] at hrmem
  have hr0 : discRad = 0 := by simpa using hrmem
  let z0 : Disk := ⟨0, by simp⟩
  have hz := congrArg (fun f : C(Disk, ℝ) => f z0) hr0
  simp [discRad, discRe, discIm, z0] at hz

lemma discJ_ne_top : discJ ≠ ⊤ := by
  intro htop
  have hone : (1 : C(Disk, ℝ)) ∈ discJ := by
    rw [htop]
    exact Submodule.mem_top
  rw [discJ, Ideal.mem_span_singleton] at hone
  rcases hone with ⟨c, hc⟩
  let z1 : Disk := ⟨1, by simp⟩
  have hz := congrArg (fun f : C(Disk, ℝ) => f z1) hc
  simp [discRad, discRe, discIm, z1] at hz

lemma discRad_boundary (z : Circle) : discRad (circleInDisk z) = 0 := by
  simp [discRad, discRe, discIm, circleInDisk, pow_two, ← Complex.normSq_apply]

def firstCol (G : Matrix.SpecialLinearGroup (Fin 2) C(Disk, ℝ)) : C(Disk, ℂ) where
  toFun z := (((G.1 0 0) z : ℝ) : ℂ) + Complex.I * (((G.1 1 0) z : ℝ) : ℂ)
  continuous_toFun := by fun_prop

lemma firstCol_re (G : Matrix.SpecialLinearGroup (Fin 2) C(Disk, ℝ)) (z : Disk) :
    (firstCol G z).re = (G.1 0 0) z := by
  simp [firstCol]

lemma firstCol_im (G : Matrix.SpecialLinearGroup (Fin 2) C(Disk, ℝ)) (z : Disk) :
    (firstCol G z).im = (G.1 1 0) z := by
  simp [firstCol]

lemma specialLinear_det_apply (G : Matrix.SpecialLinearGroup (Fin 2) C(Disk, ℝ)) (z : Disk) :
    (G.1 0 0) z * (G.1 1 1) z - (G.1 0 1) z * (G.1 1 0) z = 1 := by
  have h := congrArg (fun f : C(Disk, ℝ) => f z) G.2
  simpa only [Matrix.det_fin_two, ContinuousMap.sub_apply, ContinuousMap.mul_apply,
    ContinuousMap.one_apply] using h

lemma firstCol_ne_zero (G : Matrix.SpecialLinearGroup (Fin 2) C(Disk, ℝ)) (z : Disk) :
    firstCol G z ≠ 0 := by
  intro hz
  have h00z : (G.1 0 0) z = 0 := by
    have hr := congrArg Complex.re hz
    simpa [firstCol] using hr
  have h10z : (G.1 1 0) z = 0 := by
    have hi := congrArg Complex.im hz
    simpa [firstCol] using hi
  have hdet := specialLinear_det_apply G z
  rw [h00z, h10z] at hdet
  norm_num at hdet

theorem target_not_lifted (G : Matrix.SpecialLinearGroup (Fin 2) C(Disk, ℝ))
    (hG : Matrix.SpecialLinearGroup.map discQ G = targetSL) : False := by
  have e00 : discQ (G.1 0 0) = discQ discRe := by
    have h := congrArg (fun H : Matrix.SpecialLinearGroup (Fin 2) (C(Disk, ℝ) ⧸ discJ) =>
      H 0 0) hG
    change discQ (G.1 0 0) = discQ discRe
    exact h
  have e10 : discQ (G.1 1 0) = discQ discIm := by
    have h := congrArg (fun H : Matrix.SpecialLinearGroup (Fin 2) (C(Disk, ℝ) ⧸ discJ) =>
      H 1 0) hG
    change discQ (G.1 1 0) = discQ discIm
    exact h
  have hb : ∀ z : Circle, firstCol G (circleInDisk z) = (z : ℂ) := by
    intro z
    have d00mem : (G.1 0 0) - discRe ∈ discJ := Ideal.Quotient.eq.mp e00
    have d10mem : (G.1 1 0) - discIm ∈ discJ := Ideal.Quotient.eq.mp e10
    rw [discJ, Ideal.mem_span_singleton] at d00mem d10mem
    rcases d00mem with ⟨c00, hc00⟩
    rcases d10mem with ⟨c10, hc10⟩
    have hrad : discRad (circleInDisk z) = 0 := discRad_boundary z
    have hd00 : (G.1 0 0) (circleInDisk z) - discRe (circleInDisk z) = 0 := by
      have hz := congrArg (fun f : C(Disk, ℝ) => f (circleInDisk z)) hc00
      simpa [hrad] using hz
    have hd10 : (G.1 1 0) (circleInDisk z) - discIm (circleInDisk z) = 0 := by
      have hz := congrArg (fun f : C(Disk, ℝ) => f (circleInDisk z)) hc10
      simpa [hrad] using hz
    have h00 : (G.1 0 0) (circleInDisk z) = discRe (circleInDisk z) := sub_eq_zero.mp hd00
    have h10 : (G.1 1 0) (circleInDisk z) = discIm (circleInDisk z) := sub_eq_zero.mp hd10
    apply Complex.ext
    · calc (firstCol G (circleInDisk z)).re = (G.1 0 0) (circleInDisk z) := firstCol_re G _
        _ = discRe (circleInDisk z) := h00
        _ = (z : ℂ).re := rfl
    · calc (firstCol G (circleInDisk z)).im = (G.1 1 0) (circleInDisk z) := firstCol_im G _
        _ = discIm (circleInDisk z) := h10
        _ = (z : ℂ).im := rfl
  exact no_continuous_extension_circle (firstCol G) (firstCol_ne_zero G) hb

theorem target_reduction_not_surjective :
    ¬ Function.Surjective (Matrix.SpecialLinearGroup.map (n := Fin 2) (Ideal.Quotient.mk discJ)) := by
  intro hs
  rcases hs targetSL with ⟨G, hG⟩
  have hG' : Matrix.SpecialLinearGroup.map discQ G = targetSL := hG
  exact target_not_lifted G hG'

theorem OMA.solution : type_of% @OMA.S_mo_62581.main := by
  refine ⟨C(Disk, ℝ), inferInstance, discJ, 2, discJ_ne_bot, discJ_ne_top,
    target_reduction_not_surjective⟩

end
