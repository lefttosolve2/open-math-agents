import OMAStatements.S_mo_256642
import Mathlib.Algebra.Module.ZLattice.Basic
import Mathlib.AlgebraicTopology.FundamentalGroupoid.SimplyConnected
import Mathlib.Analysis.Calculus.ContDiff.Basic
import Mathlib.Analysis.Calculus.Deriv.Inv
import Mathlib.Analysis.Calculus.Deriv.Slope
import Mathlib.Analysis.Calculus.Monotone
import Mathlib.Analysis.Real.Pi.Bounds
import Mathlib.Analysis.SpecialFunctions.Arcosh
import Mathlib.Analysis.SpecialFunctions.Arsinh
import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.Analysis.SpecialFunctions.Log.Deriv
import Mathlib.Analysis.SpecialFunctions.SmoothTransition
import Mathlib.Analysis.SpecialFunctions.Trigonometric.ArctanDeriv
import Mathlib.Analysis.SpecialFunctions.Trigonometric.DerivHyp
import Mathlib.LinearAlgebra.Determinant
import Mathlib.LinearAlgebra.Matrix.Determinant.Basic
import Mathlib.MeasureTheory.Function.Jacobian
import Mathlib.MeasureTheory.Group.GeometryOfNumbers
import Mathlib.MeasureTheory.Integral.Bochner.Basic
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import Mathlib.MeasureTheory.Integral.Prod
import Mathlib.MeasureTheory.Measure.Lebesgue.Basic
import Mathlib.MeasureTheory.Measure.MutuallySingular
import Mathlib.Topology.ContinuousMap.Basic
import Mathlib.Topology.Covering.Basic

/-! ### Disproof of MathOverflow 256642 -/
namespace MO256642

open MeasureTheory Filter Set OMA.S_mo_256642
open scoped ENNReal Topology Classical

/-! #### Section 1: Upper half-plane, `SL_2(R)` Moebius isometries, and hyperbolic distance -/

abbrev UHP : Type := {z : ℝ × ℝ // 0 < z.2}

def iPt : UHP := ⟨(0, 1), zero_lt_one⟩

def uhpOpen : Set (ℝ × ℝ) := {z : ℝ × ℝ | 0 < z.2}

lemma isOpen_uhpOpen : IsOpen uhpOpen := isOpen_lt continuous_const continuous_snd

noncomputable def uhpHomeo : (ℝ × ℝ) ≃ₜ UHP where
  toFun u := ⟨(u.1, Real.exp u.2), Real.exp_pos u.2⟩
  invFun z := (z.1.1, Real.log z.1.2)
  left_inv u := by ext <;> simp
  right_inv z := Subtype.ext (Prod.ext rfl (Real.exp_log z.2))
  continuous_toFun := by fun_prop
  continuous_invFun := Continuous.prodMk (continuous_fst.comp continuous_subtype_val)
    (Continuous.log (continuous_snd.comp continuous_subtype_val) (fun z => ne_of_gt z.2))

instance instSimplyConnectedUHP : SimplyConnectedSpace UHP := by
  have : ContractibleSpace (ℝ × ℝ) :=
    ⟨⟨{ toFun := fun _ => (), continuous_toFun := continuous_const },
      { toFun := fun _ => (0, 0), continuous_toFun := continuous_const },
      ⟨⟨{ toFun := fun p => p.1.1 • p.2, continuous_toFun := by fun_prop },
        fun _ => by ext <;> simp, fun _ => by ext <;> simp⟩⟩,
      ⟨ContinuousMap.Homotopy.refl _⟩⟩⟩
  have : ContractibleSpace UHP := uhpHomeo.symm.contractibleSpace
  infer_instance

lemma det_linearMap_prod (a b c d : ℝ) (L : (ℝ × ℝ) →L[ℝ] (ℝ × ℝ))
    (h1 : L (1, 0) = (a, c)) (h2 : L (0, 1) = (b, d)) :
    LinearMap.det L.toLinearMap = a * d - b * c := by
  let B : Module.Basis (Fin 2) ℝ (ℝ × ℝ) :=
    (Module.Basis.finTwoProd ℝ).map (LinearEquiv.refl ℝ (ℝ × ℝ))
  rw [← LinearMap.det_toMatrix B, Matrix.det_fin_two]
  have hB0 : B 0 = (1, 0) := by simp [B]
  have hB1 : B 1 = (0, 1) := by simp [B]
  have hM00 : LinearMap.toMatrix B B L.toLinearMap 0 0 = a := by
    rw [LinearMap.toMatrix_apply, hB0]; change (B.repr (L (1, 0))) 0 = a; rw [h1]; simp [B]
  have hM10 : LinearMap.toMatrix B B L.toLinearMap 1 0 = c := by
    rw [LinearMap.toMatrix_apply, hB0]; change (B.repr (L (1, 0))) 1 = c; rw [h1]; simp [B]
  have hM01 : LinearMap.toMatrix B B L.toLinearMap 0 1 = b := by
    rw [LinearMap.toMatrix_apply, hB1]; change (B.repr (L (0, 1))) 0 = b; rw [h2]; simp [B]
  have hM11 : LinearMap.toMatrix B B L.toLinearMap 1 1 = d := by
    rw [LinearMap.toMatrix_apply, hB1]; change (B.repr (L (0, 1))) 1 = d; rw [h2]; simp [B]
  rw [hM00, hM01, hM10, hM11]

structure SL2 where
  a : ℝ
  b : ℝ
  c : ℝ
  d : ℝ
  det_eq : a * d - b * c = 1

namespace SL2

lemma ext {g h : SL2} (ha : g.a = h.a) (hb : g.b = h.b) (hc : g.c = h.c) (hd : g.d = h.d) :
    g = h := by
  cases g; cases h; simp_all

def one : SL2 := ⟨1, 0, 0, 1, by norm_num⟩

def mul (g h : SL2) : SL2 :=
  ⟨g.a * h.a + g.b * h.c, g.a * h.b + g.b * h.d,
   g.c * h.a + g.d * h.c, g.c * h.b + g.d * h.d,
   by
     have hg := g.det_eq; have hh := h.det_eq
     calc (g.a * h.a + g.b * h.c) * (g.c * h.b + g.d * h.d) -
            (g.a * h.b + g.b * h.d) * (g.c * h.a + g.d * h.c)
         = (g.a * g.d - g.b * g.c) * (h.a * h.d - h.b * h.c) := by ring
       _ = 1 := by rw [hg, hh, mul_one]⟩

def inv (g : SL2) : SL2 := ⟨g.d, -g.b, -g.c, g.a, by linear_combination g.det_eq⟩

instance : Group SL2 where
  one := one
  mul := mul
  inv := inv
  mul_assoc g h k := by
    show mul (mul g h) k = mul g (mul h k); refine SL2.ext ?_ ?_ ?_ ?_ <;> dsimp [mul] <;> ring
  one_mul g := by
    show mul one g = g; refine SL2.ext ?_ ?_ ?_ ?_ <;> dsimp [mul, one] <;> ring
  mul_one g := by
    show mul g one = g; refine SL2.ext ?_ ?_ ?_ ?_ <;> dsimp [mul, one] <;> ring
  inv_mul_cancel g := by
    have hg := g.det_eq
    show mul (inv g) g = one; refine SL2.ext ?_ ?_ ?_ ?_ <;> dsimp [mul, inv, one] <;> linarith

noncomputable def upperTri (z : UHP) : SL2 where
  a := Real.sqrt z.1.2
  b := z.1.1 / Real.sqrt z.1.2
  c := 0
  d := 1 / Real.sqrt z.1.2
  det_eq := by
    have hs : Real.sqrt z.1.2 ≠ 0 := ne_of_gt (Real.sqrt_pos.mpr z.2)
    field_simp; ring

end SL2

def mobDen (g : SL2) (z : ℝ × ℝ) : ℝ :=
  (g.c * z.1 + g.d) ^ 2 + (g.c * z.2) ^ 2

lemma mobDen_pos (g : SL2) {z : ℝ × ℝ} (hz : 0 < z.2) : 0 < mobDen g z := by
  unfold mobDen
  by_contra h
  push Not at h
  have h1 : g.c * z.1 + g.d = 0 := by nlinarith [sq_nonneg (g.c * z.1 + g.d), sq_nonneg (g.c * z.2)]
  have h2 : g.c * z.2 = 0 := by nlinarith [sq_nonneg (g.c * z.1 + g.d), sq_nonneg (g.c * z.2)]
  have hc : g.c = 0 := (mul_eq_zero.mp h2).resolve_right (ne_of_gt hz)
  have hd : g.d = 0 := by simpa [hc] using h1
  have := g.det_eq
  simp [hc, hd] at this

noncomputable def mobRaw (g : SL2) (z : ℝ × ℝ) : ℝ × ℝ :=
  (((g.a * z.1 + g.b) * (g.c * z.1 + g.d) + g.a * g.c * z.2 ^ 2) / mobDen g z,
   z.2 / mobDen g z)

lemma mobRaw_snd_pos (g : SL2) {z : ℝ × ℝ} (hz : 0 < z.2) : 0 < (mobRaw g z).2 :=
  div_pos hz (mobDen_pos g hz)

noncomputable def mob (g : SL2) (z : UHP) : UHP :=
  ⟨mobRaw g z.1, mobRaw_snd_pos g z.2⟩

lemma mob_one (z : UHP) : mob 1 z = z := by
  ext <;> simp [mob, mobRaw, mobDen, show (1 : SL2).a = 1 from rfl,
    show (1 : SL2).b = 0 from rfl, show (1 : SL2).c = 0 from rfl,
    show (1 : SL2).d = 1 from rfl]

lemma mobDen_mul (g h : SL2) {z : ℝ × ℝ} (hz : 0 < z.2) :
    mobDen (g * h) z = mobDen g (mobRaw h z) * mobDen h z := by
  have hd : mobDen h z ≠ 0 := ne_of_gt (mobDen_pos h hz)
  have hh : h.a * h.d - h.b * h.c = 1 := h.det_eq
  have hmul : mobDen (g * h) z * mobDen h z =
      (g.c * ((h.a * z.1 + h.b) * (h.c * z.1 + h.d) + h.a * h.c * z.2 ^ 2) +
        g.d * mobDen h z) ^ 2 + (g.c * z.2) ^ 2 := by
    calc (((g.c * h.a + g.d * h.c) * z.1 + (g.c * h.b + g.d * h.d)) ^ 2 +
            ((g.c * h.a + g.d * h.c) * z.2) ^ 2) *
            ((h.c * z.1 + h.d) ^ 2 + (h.c * z.2) ^ 2)
        = (g.c * ((h.a * z.1 + h.b) * (h.c * z.1 + h.d) + h.a * h.c * z.2 ^ 2) +
            g.d * ((h.c * z.1 + h.d) ^ 2 + (h.c * z.2) ^ 2)) ^ 2 +
            (g.c * z.2) ^ 2 * (h.a * h.d - h.b * h.c) ^ 2 := by ring
      _ = _ := by rw [hh]; unfold mobDen; ring
  have hrhs : mobDen g (mobRaw h z) * (mobDen h z) ^ 2 =
      (g.c * ((h.a * z.1 + h.b) * (h.c * z.1 + h.d) + h.a * h.c * z.2 ^ 2) +
        g.d * mobDen h z) ^ 2 + (g.c * z.2) ^ 2 := by
    set D := mobDen h z
    have hD : D ≠ 0 := hd
    change ((g.c * (((h.a * z.1 + h.b) * (h.c * z.1 + h.d) + h.a * h.c * z.2 ^ 2) / D) + g.d) ^ 2 +
        (g.c * (z.2 / D)) ^ 2) * D ^ 2 = _
    field_simp [hD]
  exact mul_right_cancel₀ hd (by nlinarith)

lemma mob_mul (g h : SL2) (z : UHP) : mob (g * h) z = mob g (mob h z) := by
  have hd1 : mobDen h z.1 ≠ 0 := ne_of_gt (mobDen_pos h z.2)
  have hd2 : mobDen g (mobRaw h z.1) ≠ 0 := ne_of_gt (mobDen_pos g (mobRaw_snd_pos h z.2))
  have hdm : mobDen (g * h) z.1 = mobDen g (mobRaw h z.1) * mobDen h z.1 := mobDen_mul g h z.2
  have hhd : h.a * h.d - h.b * h.c = 1 := h.det_eq
  apply Subtype.ext; apply Prod.ext
  · change (((g.a * h.a + g.b * h.c) * z.1.1 + (g.a * h.b + g.b * h.d)) *
        ((g.c * h.a + g.d * h.c) * z.1.1 + (g.c * h.b + g.d * h.d)) +
        (g.a * h.a + g.b * h.c) * (g.c * h.a + g.d * h.c) * z.1.2 ^ 2) / mobDen (g * h) z.1 =
      ((g.a * (mobRaw h z.1).1 + g.b) * (g.c * (mobRaw h z.1).1 + g.d) +
        g.a * g.c * (mobRaw h z.1).2 ^ 2) / mobDen g (mobRaw h z.1)
    rw [hdm, div_eq_div_iff (mul_ne_zero hd2 hd1) hd2]
    set P := (h.a * z.1.1 + h.b) * (h.c * z.1.1 + h.d) + h.a * h.c * z.1.2 ^ 2
    set D := mobDen h z.1
    have hL : (((g.a * h.a + g.b * h.c) * z.1.1 + (g.a * h.b + g.b * h.d)) *
        ((g.c * h.a + g.d * h.c) * z.1.1 + (g.c * h.b + g.d * h.d)) +
        (g.a * h.a + g.b * h.c) * (g.c * h.a + g.d * h.c) * z.1.2 ^ 2) * D =
        (g.a * P + g.b * D) * (g.c * P + g.d * D) + g.a * g.c * z.1.2 ^ 2 := by
      calc _ = (g.a * P + g.b * D) * (g.c * P + g.d * D) +
          g.a * g.c * z.1.2 ^ 2 * (h.a * h.d - h.b * h.c) ^ 2 := by
            dsimp [P, D, mobDen]; ring
        _ = _ := by rw [hhd]; ring
    have hR : ((g.a * (P / D) + g.b) * (g.c * (P / D) + g.d) +
        g.a * g.c * (z.1.2 / D) ^ 2) * D ^ 2 =
        (g.a * P + g.b * D) * (g.c * P + g.d * D) + g.a * g.c * z.1.2 ^ 2 := by
      field_simp [show D ≠ 0 from hd1]
    change _ = ((g.a * (P / D) + g.b) * (g.c * (P / D) + g.d) +
      g.a * g.c * (z.1.2 / D) ^ 2) * (mobDen g (mobRaw h z.1) * D)
    exact mul_right_cancel₀ hd1 (by linear_combination mobDen g (mobRaw h z.1) * (hL - hR))
  · change z.1.2 / mobDen (g * h) z.1 = (z.1.2 / mobDen h z.1) / mobDen g (mobRaw h z.1)
    rw [hdm, div_div, mul_comm]

lemma mob_inv_left (g : SL2) (z : UHP) : mob g⁻¹ (mob g z) = z := by
  rw [← mob_mul, inv_mul_cancel, mob_one]

lemma mob_inv_right (g : SL2) (z : UHP) : mob g (mob g⁻¹ z) = z := by
  rw [← mob_mul, mul_inv_cancel, mob_one]

lemma mob_upperTri_iPt (z : UHP) : mob (SL2.upperTri z) iPt = z := by
  have hs : Real.sqrt z.1.2 ≠ 0 := ne_of_gt (Real.sqrt_pos.mpr z.2)
  have hsq : Real.sqrt z.1.2 ^ 2 = z.1.2 := Real.sq_sqrt (le_of_lt z.2)
  apply Subtype.ext; apply Prod.ext <;>
    (simp [mob, mobRaw, mobDen, SL2.upperTri, iPt]; field_simp; try linarith)

lemma contDiffOn_mobRaw (g : SL2) : ContDiffOn ℝ (⊤ : ℕ∞) (mobRaw g) uhpOpen := by
  intro z hz
  have hd : mobDen g z ≠ 0 := ne_of_gt (mobDen_pos g hz)
  have hden : ContDiffAt ℝ (⊤ : ℕ∞) (mobDen g) z := by unfold mobDen; fun_prop
  refine (ContDiffAt.prodMk ?_ ?_).contDiffWithinAt
  · exact ContDiffAt.div (by fun_prop) hden hd
  · exact ContDiffAt.div (by fun_prop) hden hd

lemma continuous_mob (g : SL2) : Continuous (mob g) :=
  Continuous.subtype_mk
    ((contDiffOn_mobRaw g).continuousOn.comp_continuous continuous_subtype_val (fun z => z.2))
    (fun z => mobRaw_snd_pos g z.2)

noncomputable def mobDerivCLM (g : SL2) (z : ℝ × ℝ) : (ℝ × ℝ) →L[ℝ] (ℝ × ℝ) :=
  let A := g.c * z.1 + g.d
  let B := g.c * z.2
  let D := mobDen g z
  let p := (A ^ 2 - B ^ 2) / D ^ 2
  let q := 2 * A * B / D ^ 2
  (p • ContinuousLinearMap.fst ℝ ℝ ℝ + q • ContinuousLinearMap.snd ℝ ℝ ℝ).prod
    ((-q) • ContinuousLinearMap.fst ℝ ℝ ℝ + p • ContinuousLinearMap.snd ℝ ℝ ℝ)

lemma hasFDerivAt_mobRaw (g : SL2) {z : ℝ × ℝ} (hz : 0 < z.2) :
    HasFDerivAt (mobRaw g) (mobDerivCLM g z) z := by
  have hd : mobDen g z ≠ 0 := ne_of_gt (mobDen_pos g hz)
  have h1 : HasFDerivAt (fun w : ℝ × ℝ => w.1) (ContinuousLinearMap.fst ℝ ℝ ℝ) z :=
    hasFDerivAt_fst
  have h2 : HasFDerivAt (fun w : ℝ × ℝ => w.2) (ContinuousLinearMap.snd ℝ ℝ ℝ) z :=
    hasFDerivAt_snd
  have hA : HasFDerivAt (fun w : ℝ × ℝ => g.c * w.1 + g.d)
      (g.c • ContinuousLinearMap.fst ℝ ℝ ℝ) z := by
    simpa using (h1.const_mul g.c).add_const g.d
  have hB : HasFDerivAt (fun w : ℝ × ℝ => g.c * w.2)
      (g.c • ContinuousLinearMap.snd ℝ ℝ ℝ) z := h2.const_mul g.c
  have hD : HasFDerivAt (mobDen g)
      ((2 * (g.c * z.1 + g.d) * g.c) • ContinuousLinearMap.fst ℝ ℝ ℝ +
       (2 * (g.c * z.2) * g.c) • ContinuousLinearMap.snd ℝ ℝ ℝ) z := by
    have hA2 := hA.pow 2
    have hB2 := hB.pow 2
    exact (hA2.add hB2).congr_fderiv (ContinuousLinearMap.ext fun v => by simp; ring)
  have hP : HasFDerivAt (fun w : ℝ × ℝ => g.a * w.1 + g.b)
      (g.a • ContinuousLinearMap.fst ℝ ℝ ℝ) z := by
    simpa using (h1.const_mul g.a).add_const g.b
  have hNum : HasFDerivAt
      (fun w : ℝ × ℝ => (g.a * w.1 + g.b) * (g.c * w.1 + g.d) + g.a * g.c * w.2 ^ 2)
      ((g.a * (g.c * z.1 + g.d) + (g.a * z.1 + g.b) * g.c) • ContinuousLinearMap.fst ℝ ℝ ℝ +
       (2 * g.a * g.c * z.2) • ContinuousLinearMap.snd ℝ ℝ ℝ) z := by
    exact ((hP.mul hA).add ((h2.pow 2).const_mul (g.a * g.c))).congr_fderiv
      (ContinuousLinearMap.ext fun v => by simp; ring)
  have hDinv : HasFDerivAt (fun w : ℝ × ℝ => (mobDen g w)⁻¹)
      ((-(mobDen g z ^ 2)⁻¹) •
        ((2 * (g.c * z.1 + g.d) * g.c) • ContinuousLinearMap.fst ℝ ℝ ℝ +
         (2 * (g.c * z.2) * g.c) • ContinuousLinearMap.snd ℝ ℝ ℝ)) z :=
    (hasDerivAt_inv hd).comp_hasFDerivAt z hD
  have hFst := hNum.mul hDinv
  have hSnd := h2.mul hDinv
  change HasFDerivAt (fun w : ℝ × ℝ =>
    ((g.a * w.1 + g.b) * (g.c * w.1 + g.d) + g.a * g.c * w.2 ^ 2) * (mobDen g w)⁻¹) _ z at hFst
  change HasFDerivAt (fun w : ℝ × ℝ => w.2 * (mobDen g w)⁻¹) _ z at hSnd
  simp only [← div_eq_mul_inv] at hFst hSnd
  refine (hFst.prodMk hSnd).congr_fderiv (ContinuousLinearMap.ext fun v => ?_)
  have hdet := g.det_eq
  have hd_eq : mobDen g z = (g.c * z.1 + g.d) ^ 2 + (g.c * z.2) ^ 2 := rfl
  apply Prod.ext <;> simp [mobDerivCLM] <;> field_simp [hd] <;> rw [hd_eq]
  · linear_combination
      (v.1 * ((g.c * z.1 + g.d) ^ 2 - (g.c * z.2) ^ 2) +
        2 * v.2 * (g.c * z.1 + g.d) * (g.c * z.2)) * hdet
  · ring

lemma mobDerivCLM_det (g : SL2) {z : ℝ × ℝ} (hz : 0 < z.2) :
    LinearMap.det (mobDerivCLM g z).toLinearMap = 1 / (mobDen g z) ^ 2 := by
  have hd : mobDen g z ≠ 0 := ne_of_gt (mobDen_pos g hz)
  have hd_eq : mobDen g z = (g.c * z.1 + g.d) ^ 2 + (g.c * z.2) ^ 2 := rfl
  rw [det_linearMap_prod
    (((g.c * z.1 + g.d) ^ 2 - (g.c * z.2) ^ 2) / mobDen g z ^ 2)
    (2 * (g.c * z.1 + g.d) * (g.c * z.2) / mobDen g z ^ 2)
    (-(2 * (g.c * z.1 + g.d) * (g.c * z.2) / mobDen g z ^ 2))
    (((g.c * z.1 + g.d) ^ 2 - (g.c * z.2) ^ 2) / mobDen g z ^ 2)
    (mobDerivCLM g z) (by simp [mobDerivCLM]) (by simp [mobDerivCLM])]
  field_simp [hd]
  rw [hd_eq]; ring

lemma mobDerivCLM_norm_sq (g : SL2) {z : ℝ × ℝ} (hz : 0 < z.2) (ξ : ℝ × ℝ) :
    ((mobDerivCLM g z ξ).1 ^ 2 + (mobDerivCLM g z ξ).2 ^ 2) / (mobRaw g z).2 ^ 2 =
      (ξ.1 ^ 2 + ξ.2 ^ 2) / z.2 ^ 2 := by
  have hd : mobDen g z ≠ 0 := ne_of_gt (mobDen_pos g hz)
  have hy : z.2 ≠ 0 := ne_of_gt hz
  have hd_eq : mobDen g z = (g.c * z.1 + g.d) ^ 2 + (g.c * z.2) ^ 2 := rfl
  simp only [mobDerivCLM, mobRaw, ContinuousLinearMap.prod_apply, add_apply,
    smul_apply, ContinuousLinearMap.coe_fst', ContinuousLinearMap.coe_snd',
    smul_eq_mul]
  field_simp [hd, hy]
  rw [hd_eq]; ring

/-- Hyperbolic `cosh`-distance and distance on the upper half-plane. -/
noncomputable def hypCosh (z w : UHP) : ℝ :=
  1 + ((z.1.1 - w.1.1) ^ 2 + (z.1.2 - w.1.2) ^ 2) / (2 * z.1.2 * w.1.2)

noncomputable def hypDist (z w : UHP) : ℝ := Real.arcosh (hypCosh z w)

lemma one_le_hypCosh (z w : UHP) : 1 ≤ hypCosh z w := by
  unfold hypCosh
  exact le_add_of_nonneg_right (div_nonneg (by positivity) (by have := z.2; have := w.2; positivity))

lemma hypCosh_comm (z w : UHP) : hypCosh z w = hypCosh w z := by
  unfold hypCosh; ring

lemma hypCosh_self (z : UHP) : hypCosh z z = 1 := by unfold hypCosh; simp

lemma hypDist_nonneg (z w : UHP) : 0 ≤ hypDist z w :=
  Real.arcosh_nonneg (one_le_hypCosh z w)

lemma hypDist_self (z : UHP) : hypDist z z = 0 := by
  rw [hypDist, hypCosh_self, Real.arcosh]; norm_num

lemma hypDist_comm (z w : UHP) : hypDist z w = hypDist w z := by
  simp [hypDist, hypCosh_comm]

lemma cosh_hypDist (z w : UHP) : Real.cosh (hypDist z w) = hypCosh z w :=
  Real.cosh_arcosh (one_le_hypCosh z w)

lemma hypDist_eq_zero_iff (z w : UHP) : hypDist z w = 0 ↔ z = w := by
  refine ⟨fun h => ?_, fun h => h ▸ hypDist_self z⟩
  have hc : hypCosh z w = 1 := by
    have := congrArg Real.cosh h; rwa [cosh_hypDist, Real.cosh_zero] at this
  have hpos : 0 < 2 * z.1.2 * w.1.2 := by have := z.2; have := w.2; positivity
  have hnum : (z.1.1 - w.1.1) ^ 2 + (z.1.2 - w.1.2) ^ 2 = 0 := by
    unfold hypCosh at hc
    have : ((z.1.1 - w.1.1) ^ 2 + (z.1.2 - w.1.2) ^ 2) / (2 * z.1.2 * w.1.2) = 0 := by linarith
    exact (div_eq_zero_iff.mp this).resolve_right (ne_of_gt hpos)
  apply Subtype.ext; apply Prod.ext
  · nlinarith [sq_nonneg (z.1.1 - w.1.1), sq_nonneg (z.1.2 - w.1.2)]
  · nlinarith [sq_nonneg (z.1.1 - w.1.1), sq_nonneg (z.1.2 - w.1.2)]

lemma hypCosh_mob (g : SL2) (z w : UHP) : hypCosh (mob g z) (mob g w) = hypCosh z w := by
  have hdz : mobDen g z.1 ≠ 0 := ne_of_gt (mobDen_pos g z.2)
  have hdw : mobDen g w.1 ≠ 0 := ne_of_gt (mobDen_pos g w.2)
  have hyz : z.1.2 ≠ 0 := ne_of_gt z.2
  have hyw : w.1.2 ≠ 0 := ne_of_gt w.2
  have hdet := g.det_eq
  have hsub : ((mobRaw g z.1).1 - (mobRaw g w.1).1) ^ 2 +
      ((mobRaw g z.1).2 - (mobRaw g w.1).2) ^ 2 =
      ((z.1.1 - w.1.1) ^ 2 + (z.1.2 - w.1.2) ^ 2) / (mobDen g z.1 * mobDen g w.1) := by
    have hnum : (((g.a * z.1.1 + g.b) * (g.c * z.1.1 + g.d) + g.a * g.c * z.1.2 ^ 2) *
            mobDen g w.1 -
          ((g.a * w.1.1 + g.b) * (g.c * w.1.1 + g.d) + g.a * g.c * w.1.2 ^ 2) *
            mobDen g z.1) ^ 2 +
         (z.1.2 * mobDen g w.1 - w.1.2 * mobDen g z.1) ^ 2 =
        ((z.1.1 - w.1.1) ^ 2 + (z.1.2 - w.1.2) ^ 2) * mobDen g z.1 * mobDen g w.1 := by
      have hid : (((g.a * z.1.1 + g.b) * (g.c * z.1.1 + g.d) + g.a * g.c * z.1.2 ^ 2) *
              mobDen g w.1 -
            ((g.a * w.1.1 + g.b) * (g.c * w.1.1 + g.d) + g.a * g.c * w.1.2 ^ 2) *
              mobDen g z.1) ^ 2 +
           (z.1.2 * mobDen g w.1 - w.1.2 * mobDen g z.1) ^ 2 =
          (g.a * g.d - g.b * g.c) ^ 2 * ((z.1.1 - w.1.1) ^ 2 + (z.1.2 - w.1.2) ^ 2) *
              mobDen g z.1 * mobDen g w.1 +
            (1 - (g.a * g.d - g.b * g.c) ^ 2) *
              (z.1.2 * mobDen g w.1 - w.1.2 * mobDen g z.1) ^ 2 := by
        unfold mobDen; ring
      rw [hid, hdet]; ring
    unfold mobRaw; field_simp [hdz, hdw]; linarith
  unfold hypCosh mob; rw [hsub]
  change 1 + _ / (2 * (z.1.2 / mobDen g z.1) * (w.1.2 / mobDen g w.1)) = _
  field_simp [hdz, hdw, hyz, hyw]

lemma hypDist_mob (g : SL2) (z w : UHP) : hypDist (mob g z) (mob g w) = hypDist z w := by
  simp [hypDist, hypCosh_mob]

lemma hypCosh_iPt (z : UHP) : hypCosh z iPt = (z.1.1 ^ 2 + z.1.2 ^ 2 + 1) / (2 * z.1.2) := by
  have hy : z.1.2 ≠ 0 := ne_of_gt z.2
  unfold hypCosh iPt; dsimp; field_simp; ring

lemma hypDist_triangle (z₁ z₂ z₃ : UHP) : hypDist z₁ z₃ ≤ hypDist z₁ z₂ + hypDist z₂ z₃ := by
  let g := (SL2.upperTri z₂)⁻¹
  have hg2 : mob g z₂ = iPt := by
    have := mob_inv_left (SL2.upperTri z₂) iPt; rwa [mob_upperTri_iPt] at this
  rw [← hypDist_mob g z₁ z₃, ← hypDist_mob g z₁ z₂, ← hypDist_mob g z₂ z₃, hg2]
  set u := mob g z₁
  set v := mob g z₃
  have hd1 := hypDist_nonneg u iPt
  have hd2 := hypDist_nonneg iPt v
  have hc_iff : hypDist u v ≤ hypDist u iPt + hypDist iPt v ↔
      Real.cosh (hypDist u v) ≤ Real.cosh (hypDist u iPt + hypDist iPt v) := by
    rw [Real.cosh_le_cosh, abs_of_nonneg (hypDist_nonneg u v), abs_of_nonneg (add_nonneg hd1 hd2)]
  rw [hc_iff, Real.cosh_add, cosh_hypDist, cosh_hypDist, cosh_hypDist, hypCosh_comm iPt v]
  have hs1 : 0 ≤ Real.sinh (hypDist u iPt) := Real.sinh_nonneg_iff.mpr hd1
  have hs2 : 0 ≤ Real.sinh (hypDist iPt v) := Real.sinh_nonneg_iff.mpr hd2
  suffices h : (hypCosh u v - hypCosh u iPt * hypCosh v iPt) ≤
      Real.sinh (hypDist u iPt) * Real.sinh (hypDist iPt v) by linarith
  by_cases hneg : hypCosh u v - hypCosh u iPt * hypCosh v iPt ≤ 0
  · exact hneg.trans (mul_nonneg hs1 hs2)
  · push Not at hneg
    have hsq1 : Real.sinh (hypDist u iPt) ^ 2 = hypCosh u iPt ^ 2 - 1 := by
      have := Real.cosh_sq_sub_sinh_sq (hypDist u iPt)
      rw [cosh_hypDist] at this; linarith
    have hsq2 : Real.sinh (hypDist iPt v) ^ 2 = hypCosh v iPt ^ 2 - 1 := by
      have := Real.cosh_sq_sub_sinh_sq (hypDist iPt v)
      rw [cosh_hypDist, hypCosh_comm] at this; linarith
    nlinarith [mul_nonneg hs1 hs2,
      show (hypCosh u iPt ^ 2 - 1) * (hypCosh v iPt ^ 2 - 1) -
          (hypCosh u v - hypCosh u iPt * hypCosh v iPt) ^ 2 ≥ 0 by
        have hu : u.1.2 ≠ 0 := ne_of_gt u.2
        have hv : v.1.2 ≠ 0 := ne_of_gt v.2
        rw [hypCosh_iPt u, hypCosh_iPt v]; unfold hypCosh
        have hnum : 0 ≤ (u.1.1 * (v.1.1 ^ 2 + v.1.2 ^ 2 - 1) -
            v.1.1 * (u.1.1 ^ 2 + u.1.2 ^ 2 - 1)) ^ 2 := sq_nonneg _
        have hden : 0 < 4 * u.1.2 ^ 2 * v.1.2 ^ 2 := by positivity
        have heq : (u.1.1 ^ 2 + u.1.2 ^ 2 + 1) ^ 2 / (2 * u.1.2) ^ 2 - 1 =
            (4 * u.1.1 ^ 2 + (u.1.1 ^ 2 + u.1.2 ^ 2 - 1) ^ 2) / (4 * u.1.2 ^ 2) := by
          field_simp; ring
        suffices h0 : ((u.1.1 ^ 2 + u.1.2 ^ 2 + 1) / (2 * u.1.2)) ^ 2 *
            ((v.1.1 ^ 2 + v.1.2 ^ 2 + 1) / (2 * v.1.2)) ^ 2 -
            ((u.1.1 ^ 2 + u.1.2 ^ 2 + 1) / (2 * u.1.2)) ^ 2 -
            ((v.1.1 ^ 2 + v.1.2 ^ 2 + 1) / (2 * v.1.2)) ^ 2 + 1 -
            (1 + ((u.1.1 - v.1.1) ^ 2 + (u.1.2 - v.1.2) ^ 2) / (2 * u.1.2 * v.1.2) -
              (u.1.1 ^ 2 + u.1.2 ^ 2 + 1) / (2 * u.1.2) *
                ((v.1.1 ^ 2 + v.1.2 ^ 2 + 1) / (2 * v.1.2))) ^ 2 =
            (u.1.1 * (v.1.1 ^ 2 + v.1.2 ^ 2 - 1) -
              v.1.1 * (u.1.1 ^ 2 + u.1.2 ^ 2 - 1)) ^ 2 / (4 * u.1.2 ^ 2 * v.1.2 ^ 2) by
          linarith [div_nonneg hnum (le_of_lt hden)]
        field_simp; ring]

lemma one_add_half_sq_le_cosh (u : ℝ) : 1 + u ^ 2 / 2 ≤ Real.cosh u := by
  let f : ℝ → ℝ := fun t => Real.cosh t - (1 + t ^ 2 / 2)
  let g : ℝ → ℝ := fun t => Real.sinh t - t
  have hgd : Differentiable ℝ g := by unfold g; fun_prop
  have hg_mono : MonotoneOn g (Ici 0) :=
    monotoneOn_of_deriv_nonneg (convex_Ici 0) hgd.continuous.continuousOn hgd.differentiableOn
      fun t _ => by
        have hdg : HasDerivAt g (Real.cosh t - 1) t :=
          (Real.hasDerivAt_sinh t).sub (hasDerivAt_id t)
        rw [hdg.deriv]; linarith [Real.one_le_cosh t]
  have hfd : Differentiable ℝ f := by unfold f; fun_prop
  have hf_mono : MonotoneOn f (Ici 0) :=
    monotoneOn_of_deriv_nonneg (convex_Ici 0) hfd.continuous.continuousOn hfd.differentiableOn
      fun t ht => by
        have ht0 : (0 : ℝ) ≤ t := le_of_lt (by simpa using ht)
        have hdf : HasDerivAt f (Real.sinh t - t) t := by
          have hp : HasDerivAt (fun s : ℝ => 1 + s ^ 2 / 2) t t := by
            have h0 := (hasDerivAt_const t (1 : ℝ)).add ((hasDerivAt_pow 2 t).div_const 2)
            exact h0.congr_deriv (by ring)
          exact (Real.hasDerivAt_cosh t).sub hp
        rw [hdf.deriv]
        have := hg_mono (mem_Ici.mpr le_rfl) (mem_Ici.mpr ht0) ht0
        simpa [g] using this
  have h := hf_mono (mem_Ici.mpr le_rfl) (mem_Ici.mpr (abs_nonneg u)) (abs_nonneg u)
  simp only [f, Real.cosh_zero, Real.cosh_abs, sq_abs] at h
  linarith

lemma hypDist_le_euclid (z w : UHP) :
    hypDist z w ≤
      Real.sqrt ((z.1.1 - w.1.1) ^ 2 + (z.1.2 - w.1.2) ^ 2) / Real.sqrt (z.1.2 * w.1.2) := by
  set u := Real.sqrt ((z.1.1 - w.1.1) ^ 2 + (z.1.2 - w.1.2) ^ 2) / Real.sqrt (z.1.2 * w.1.2)
  have hu : 0 ≤ u := by positivity
  have hc_iff : hypDist z w ≤ u ↔ Real.cosh (hypDist z w) ≤ Real.cosh u := by
    rw [Real.cosh_le_cosh, abs_of_nonneg (hypDist_nonneg z w), abs_of_nonneg hu]
  rw [hc_iff, cosh_hypDist]
  refine le_trans ?_ (one_add_half_sq_le_cosh u)
  have hprod : 0 < z.1.2 * w.1.2 := mul_pos z.2 w.2
  have hsq : u ^ 2 = ((z.1.1 - w.1.1) ^ 2 + (z.1.2 - w.1.2) ^ 2) / (z.1.2 * w.1.2) := by
    rw [div_pow, Real.sq_sqrt (by positivity), Real.sq_sqrt (le_of_lt hprod)]
  unfold hypCosh; rw [hsq]
  have : ((z.1.1 - w.1.1) ^ 2 + (z.1.2 - w.1.2) ^ 2) / (2 * z.1.2 * w.1.2) =
      ((z.1.1 - w.1.1) ^ 2 + (z.1.2 - w.1.2) ^ 2) / (z.1.2 * w.1.2) / 2 := by ring
  linarith

lemma continuous_hypDist : Continuous (fun p : UHP × UHP => hypDist p.1 p.2) := by
  have hc : Continuous (fun p : UHP × UHP => hypCosh p.1 p.2) := by
    unfold hypCosh
    refine continuous_const.add (Continuous.div (by fun_prop) ?_ ?_)
    · exact (continuous_const.mul
        (continuous_snd.comp (continuous_subtype_val.comp continuous_fst))).mul
        (continuous_snd.comp (continuous_subtype_val.comp continuous_snd))
    · intro p; exact ne_of_gt (mul_pos (mul_pos zero_lt_two p.1.2) p.2.2)
  have heq : (fun p : UHP × UHP => hypDist p.1 p.2) = fun p =>
      Real.log (hypCosh p.1 p.2 + Real.sqrt (hypCosh p.1 p.2 ^ 2 - 1)) := by
    ext p; rfl
  rw [heq]
  refine Continuous.log (hc.add (Real.continuous_sqrt.comp ((hc.pow 2).sub continuous_const))) ?_
  intro p; linarith [one_le_hypCosh p.1 p.2, Real.sqrt_nonneg (hypCosh p.1 p.2 ^ 2 - 1)]

def hypBall (z : UHP) (r : ℝ) : Set UHP := {w : UHP | hypDist z w < r}

lemma continuous_hypDist_right (z : UHP) : Continuous (fun w : UHP => hypDist z w) :=
  let g : UHP × UHP → ℝ := fun p => hypDist p.1 p.2
  let f : UHP → UHP × UHP := fun w => (z, w)
  have hf : Continuous f := continuous_const.prodMk continuous_id
  show Continuous (g ∘ f) from Continuous.comp continuous_hypDist hf

lemma isOpen_hypBall (z : UHP) (r : ℝ) : IsOpen (hypBall z r) :=
  isOpen_Iio.preimage (continuous_hypDist_right z)

lemma mem_hypBall_self (z : UHP) {r : ℝ} (hr : 0 < r) : z ∈ hypBall z r := by
  simp [hypBall, hypDist_self, hr]

lemma mob_image_hypBall (g : SL2) (z : UHP) (r : ℝ) :
    mob g '' hypBall z r = hypBall (mob g z) r := by
  ext w; simp only [mem_image, hypBall, mem_ofPred_eq]
  refine ⟨?_, fun hw => ⟨mob g⁻¹ w, ?_, mob_inv_right g w⟩⟩
  · rintro ⟨u, hu, rfl⟩; rwa [hypDist_mob]
  · rw [← hypDist_mob g, mob_inv_right]; exact hw

lemma exists_hypBall_subset {z : UHP} {U : Set UHP} (hU : IsOpen U) (hz : z ∈ U) :
    ∃ r : ℝ, 0 < r ∧ hypBall z r ⊆ U := by
  rw [Metric.isOpen_iff] at hU
  obtain ⟨ε, hε, hsub⟩ := hU z hz
  let δ := min (ε / 2) (z.1.2 / 2)
  have hδ : 0 < δ := lt_min (half_pos hε) (half_pos z.2)
  let r := Real.arcosh (1 + δ ^ 2 / (2 * z.1.2 * (z.1.2 + δ)))
  have hpos : 0 < δ ^ 2 / (2 * z.1.2 * (z.1.2 + δ)) := by have := z.2; positivity
  have hr_pos : 0 < r := by
    refine lt_of_le_of_ne (Real.arcosh_nonneg (by linarith)) (Ne.symm fun h0 => ?_)
    have := congrArg Real.cosh h0
    rw [Real.cosh_zero, Real.cosh_arcosh (by linarith)] at this; linarith
  refine ⟨r, hr_pos, fun w hw => hsub ?_⟩
  have hlt : hypCosh z w < 1 + δ ^ 2 / (2 * z.1.2 * (z.1.2 + δ)) := by
    have hc := (Real.cosh_lt_cosh).mpr
      (show |hypDist z w| < |r| by
        rw [abs_of_nonneg (hypDist_nonneg z w),
            abs_of_nonneg (Real.arcosh_nonneg (by linarith))]
        exact hw)
    rwa [cosh_hypDist, Real.cosh_arcosh (by linarith)] at hc
  unfold hypCosh at hlt
  have hfrac : ((z.1.1 - w.1.1) ^ 2 + (z.1.2 - w.1.2) ^ 2) / (2 * z.1.2 * w.1.2) <
      δ ^ 2 / (2 * z.1.2 * (z.1.2 + δ)) := by linarith
  have hw2 : w.1.2 < z.1.2 + δ := by
    by_contra hge; push Not at hge
    have h1 : (z.1.2 - w.1.2) ^ 2 ≥ δ ^ 2 := by nlinarith
    have h2 : (w.1.2 - z.1.2) ^ 2 * (z.1.2 + δ) < δ ^ 2 * w.1.2 := by
      have hd1 : 0 < 2 * z.1.2 * w.1.2 := by have := z.2; have := w.2; positivity
      have hd2 : 0 < 2 * z.1.2 * (z.1.2 + δ) := by have := z.2; positivity
      rw [div_lt_div_iff₀ hd1 hd2] at hfrac
      nlinarith [sq_nonneg (z.1.1 - w.1.1), z.2]
    have ht : w.1.2 - z.1.2 ≥ δ := by linarith
    nlinarith [z.2, hδ, mul_le_mul_of_nonneg_left ht (sub_nonneg.mpr ht)]
  have hsq : (z.1.1 - w.1.1) ^ 2 + (z.1.2 - w.1.2) ^ 2 < δ ^ 2 := by
    have hd1 : 0 < 2 * z.1.2 * w.1.2 := by have := z.2; have := w.2; positivity
    have hd2 : 0 < 2 * z.1.2 * (z.1.2 + δ) := by have := z.2; positivity
    rw [div_lt_div_iff₀ hd1 hd2] at hfrac
    have h1 : ((z.1.1 - w.1.1) ^ 2 + (z.1.2 - w.1.2) ^ 2) * (z.1.2 + δ) < δ ^ 2 * w.1.2 := by
      nlinarith [z.2, w.2]
    have h2 : δ ^ 2 * w.1.2 < δ ^ 2 * (z.1.2 + δ) :=
      mul_lt_mul_of_pos_left hw2 (sq_pos_of_pos hδ)
    nlinarith [z.2, hδ]
  have hdx : |w.1.1 - z.1.1| < ε := by
    have : |w.1.1 - z.1.1| ≤ δ := by
      rw [← sq_le_sq₀ (abs_nonneg _) (le_of_lt hδ), sq_abs]; nlinarith
    linarith [min_le_left (ε / 2) (z.1.2 / 2)]
  have hdy : |w.1.2 - z.1.2| < ε := by
    have : |w.1.2 - z.1.2| ≤ δ := by
      rw [← sq_le_sq₀ (abs_nonneg _) (le_of_lt hδ), sq_abs]; nlinarith
    linarith [min_le_left (ε / 2) (z.1.2 / 2)]
  change max (dist w.1.1 z.1.1) (dist w.1.2 z.1.2) < ε
  simp [Real.dist_eq, hdx, hdy]

/-! #### Section 2: Arithmetic quaternion group `Gamma` for `B = (3, 5)/Q` and cocompactness -/

abbrev QuatZ : Type := ℤ × ℤ × ℤ × ℤ

def qOne : QuatZ := (1, 0, 0, 0)

def qConj (q : QuatZ) : QuatZ := (q.1, -q.2.1, -q.2.2.1, -q.2.2.2)

def qMul (p q : QuatZ) : QuatZ :=
  (p.1 * q.1 + 3 * p.2.1 * q.2.1 + 5 * p.2.2.1 * q.2.2.1 - 15 * p.2.2.2 * q.2.2.2,
   p.1 * q.2.1 + p.2.1 * q.1 - 5 * p.2.2.1 * q.2.2.2 + 5 * p.2.2.2 * q.2.2.1,
   p.1 * q.2.2.1 + 3 * p.2.1 * q.2.2.2 + p.2.2.1 * q.1 - 3 * p.2.2.2 * q.2.1,
   p.1 * q.2.2.2 + p.2.1 * q.2.2.1 - p.2.2.1 * q.2.1 + p.2.2.2 * q.1)

def qNorm (q : QuatZ) : ℤ :=
  q.1 ^ 2 - 3 * q.2.1 ^ 2 - 5 * q.2.2.1 ^ 2 + 15 * q.2.2.2 ^ 2

lemma qMul_assoc (p q r : QuatZ) : qMul (qMul p q) r = qMul p (qMul q r) := by
  rcases p with ⟨a1, b1, c1, d1⟩; rcases q with ⟨a2, b2, c2, d2⟩; rcases r with ⟨a3, b3, c3, d3⟩
  simp only [qMul, Prod.mk.injEq]; refine ⟨by ring, by ring, by ring, by ring⟩

lemma qConj_mul_self (q : QuatZ) : qMul (qConj q) q = (qNorm q, 0, 0, 0) := by
  rcases q with ⟨a, b, c, d⟩
  simp only [qMul, qConj, qNorm, Prod.mk.injEq]; refine ⟨by ring, by ring, by ring, by ring⟩

lemma qNorm_mul (p q : QuatZ) : qNorm (qMul p q) = qNorm p * qNorm q := by
  rcases p with ⟨a1, b1, c1, d1⟩; rcases q with ⟨a2, b2, c2, d2⟩
  simp only [qNorm, qMul]; ring

lemma qNorm_conj (q : QuatZ) : qNorm (qConj q) = qNorm q := by
  rcases q with ⟨a, b, c, d⟩; simp only [qNorm, qConj]; ring

/-- Mod-3 infinite descent: `a^2 - 3 b^2 - 5 c^2 + 15 d^2 = 0` has only the trivial solution. -/
lemma mod3_sq_add_sq {x y : ℤ} (h : (x ^ 2 + y ^ 2) % 3 = 0) : x % 3 = 0 ∧ y % 3 = 0 := by
  obtain ⟨qx, hx⟩ : ∃ q, x = 3 * q + x % 3 := ⟨x / 3, by omega⟩
  obtain ⟨qy, hy⟩ : ∃ q, y = 3 * q + y % 3 := ⟨y / 3, by omega⟩
  have hrx : x % 3 = 0 ∨ x % 3 = 1 ∨ x % 3 = 2 := by omega
  have hry : y % 3 = 0 ∨ y % 3 = 1 ∨ y % 3 = 2 := by omega
  have hred : ((x % 3) * (x % 3) + (y % 3) * (y % 3)) % 3 = 0 := by
    have : x ^ 2 + y ^ 2 = ((x % 3) * (x % 3) + (y % 3) * (y % 3)) +
        3 * (3 * qx ^ 2 + 2 * qx * (x % 3) + 3 * qy ^ 2 + 2 * qy * (y % 3)) := by
      conv_lhs => rw [hx, hy]
      ring
    omega
  rcases hrx with rx | rx | rx <;> rcases hry with ry | ry | ry <;>
    simp only [rx, ry] at hred <;> omega

lemma qNorm_eq_zero_iff (q : QuatZ) : qNorm q = 0 ↔ q = (0, 0, 0, 0) := by
  refine ⟨?_, fun h => by rw [h]; rfl⟩
  suffices ∀ (n : ℕ) (q : QuatZ),
      q.1.natAbs + q.2.1.natAbs + q.2.2.1.natAbs + q.2.2.2.natAbs ≤ n →
      qNorm q = 0 → q = (0, 0, 0, 0) from fun h => this _ q le_rfl h
  intro n
  induction n using Nat.strong_induction_on with
  | h n ih =>
    rintro ⟨a, b, c, d⟩ hle hq
    simp only [qNorm] at hq
    by_cases h0 : a = 0 ∧ b = 0 ∧ c = 0 ∧ d = 0
    · rcases h0 with ⟨rfl, rfl, rfl, rfl⟩; rfl
    have hac : a % 3 = 0 ∧ c % 3 = 0 := mod3_sq_add_sq (by
      have : a ^ 2 - 3 * b ^ 2 - 5 * c ^ 2 + 15 * d ^ 2 =
          (a ^ 2 + c ^ 2) + 3 * (-b ^ 2 - 2 * c ^ 2 + 5 * d ^ 2) := by ring
      omega)
    set a' := a / 3; set c' := c / 3
    have ha_eq : a = 3 * a' := by omega
    have hc_eq : c = 3 * c' := by omega
    have hq2 : 3 * a' ^ 2 - b ^ 2 - 15 * c' ^ 2 + 5 * d ^ 2 = 0 := by
      rw [ha_eq, hc_eq] at hq; linarith
    have hbd : b % 3 = 0 ∧ d % 3 = 0 := mod3_sq_add_sq (by
      have : 3 * a' ^ 2 - b ^ 2 - 15 * c' ^ 2 + 5 * d ^ 2 =
          2 * (b ^ 2 + d ^ 2) + 3 * (a' ^ 2 - b ^ 2 - 5 * c' ^ 2 + d ^ 2) := by ring
      omega)
    set b' := b / 3; set d' := d / 3
    have hb_eq : b = 3 * b' := by omega
    have hd_eq : d = 3 * d' := by omega
    have hq3 : qNorm (a', b', c', d') = 0 := by
      simp only [qNorm]; rw [hb_eq, hd_eq] at hq2; linarith
    have hlt : a'.natAbs + b'.natAbs + c'.natAbs + d'.natAbs < n := by
      simp only at hle; omega
    have hres := ih _ hlt (a', b', c', d') le_rfl hq3
    simp only [Prod.mk.injEq] at hres
    rcases hres with ⟨h1, h2, h3, h4⟩
    simp [ha_eq, hb_eq, hc_eq, hd_eq, h1, h2, h3, h4]

def IsGamma (q : QuatZ) : Prop :=
  qNorm q = 1 ∧ q.1 % 3 = 1 ∧ q.2.1 % 3 = 0 ∧ q.2.2.1 % 3 = 0 ∧ q.2.2.2 % 3 = 0

abbrev Gamma : Type := {q : QuatZ // IsGamma q}

instance instCountableGamma : Countable Gamma := inferInstance

lemma isGamma_one : IsGamma qOne := by simp [IsGamma, qNorm, qOne]

lemma isGamma_mul {p q : QuatZ} (hp : IsGamma p) (hq : IsGamma q) : IsGamma (qMul p q) := by
  rcases p with ⟨a1, b1, c1, d1⟩; rcases q with ⟨a2, b2, c2, d2⟩
  rcases hp with ⟨hn1, ha1, hb1, hc1, hd1⟩
  rcases hq with ⟨hn2, ha2, hb2, hc2, hd2⟩
  refine ⟨by rw [qNorm_mul, hn1, hn2, mul_one], ?_, ?_, ?_, ?_⟩
  all_goals dsimp [qMul] at *
  · obtain ⟨k1, rfl⟩ : ∃ k, a1 = 3 * k + 1 := ⟨a1 / 3, by omega⟩
    obtain ⟨k2, rfl⟩ : ∃ k, a2 = 3 * k + 1 := ⟨a2 / 3, by omega⟩
    obtain ⟨m1, rfl⟩ : ∃ k, c1 = 3 * k := ⟨c1 / 3, by omega⟩
    obtain ⟨m2, rfl⟩ : ∃ k, c2 = 3 * k := ⟨c2 / 3, by omega⟩
    have : (3 * k1 + 1) * (3 * k2 + 1) + 3 * b1 * b2 + 5 * (3 * m1) * (3 * m2) - 15 * d1 * d2 =
        1 + 3 * (3 * k1 * k2 + k1 + k2 + b1 * b2 + 15 * m1 * m2 - 5 * d1 * d2) := by ring
    omega
  · obtain ⟨m1, rfl⟩ : ∃ k, b1 = 3 * k := ⟨b1 / 3, by omega⟩
    obtain ⟨m2, rfl⟩ : ∃ k, b2 = 3 * k := ⟨b2 / 3, by omega⟩
    obtain ⟨l1, rfl⟩ : ∃ k, c1 = 3 * k := ⟨c1 / 3, by omega⟩
    obtain ⟨l2, rfl⟩ : ∃ k, d1 = 3 * k := ⟨d1 / 3, by omega⟩
    have : a1 * (3 * m2) + 3 * m1 * a2 - 5 * (3 * l1) * d2 + 5 * (3 * l2) * c2 =
        3 * (a1 * m2 + m1 * a2 - 5 * l1 * d2 + 5 * l2 * c2) := by ring
    omega
  · obtain ⟨m1, rfl⟩ : ∃ k, c1 = 3 * k := ⟨c1 / 3, by omega⟩
    obtain ⟨m2, rfl⟩ : ∃ k, c2 = 3 * k := ⟨c2 / 3, by omega⟩
    have : a1 * (3 * m2) + 3 * b1 * d2 + 3 * m1 * a2 - 3 * d1 * b2 =
        3 * (a1 * m2 + b1 * d2 + m1 * a2 - d1 * b2) := by ring
    omega
  · obtain ⟨m1, rfl⟩ : ∃ k, b1 = 3 * k := ⟨b1 / 3, by omega⟩
    obtain ⟨m2, rfl⟩ : ∃ k, c1 = 3 * k := ⟨c1 / 3, by omega⟩
    obtain ⟨l1, rfl⟩ : ∃ k, d1 = 3 * k := ⟨d1 / 3, by omega⟩
    obtain ⟨l2, rfl⟩ : ∃ k, d2 = 3 * k := ⟨d2 / 3, by omega⟩
    have : a1 * (3 * l2) + 3 * m1 * c2 - 3 * m2 * b2 + 3 * l1 * a2 =
        3 * (a1 * l2 + m1 * c2 - m2 * b2 + l1 * a2) := by ring
    omega

lemma isGamma_conj {q : QuatZ} (hq : IsGamma q) : IsGamma (qConj q) := by
  rcases q with ⟨a, b, c, d⟩
  rcases hq with ⟨hn, ha, hb, hc, hd⟩
  refine ⟨by rwa [qNorm_conj], ha, ?_, ?_, ?_⟩ <;> dsimp [qConj] at * <;> omega

instance : Group Gamma where
  one := ⟨qOne, isGamma_one⟩
  mul p q := ⟨qMul p.1 q.1, isGamma_mul p.2 q.2⟩
  inv q := ⟨qConj q.1, isGamma_conj q.2⟩
  mul_assoc p q r := Subtype.ext (qMul_assoc p.1 q.1 r.1)
  one_mul q := by
    apply Subtype.ext; rcases q with ⟨⟨a, b, c, d⟩, _⟩
    change qMul qOne (a, b, c, d) = (a, b, c, d); simp [qMul, qOne]
  mul_one q := by
    apply Subtype.ext; rcases q with ⟨⟨a, b, c, d⟩, _⟩
    change qMul (a, b, c, d) qOne = (a, b, c, d); simp [qMul, qOne]
  inv_mul_cancel q := by
    apply Subtype.ext
    change qMul (qConj q.1) q.1 = qOne
    rw [qConj_mul_self, q.2.1]; rfl

/-- Real `2 x 2` matrix embedding of `QuatZ`. -/
noncomputable def qMatA (q : QuatZ) : ℝ := (q.1 : ℝ) + (q.2.1 : ℝ) * Real.sqrt 3
noncomputable def qMatB (q : QuatZ) : ℝ := ((q.2.2.1 : ℝ) + (q.2.2.2 : ℝ) * Real.sqrt 3) * Real.sqrt 5
noncomputable def qMatC (q : QuatZ) : ℝ := ((q.2.2.1 : ℝ) - (q.2.2.2 : ℝ) * Real.sqrt 3) * Real.sqrt 5
noncomputable def qMatD (q : QuatZ) : ℝ := (q.1 : ℝ) - (q.2.1 : ℝ) * Real.sqrt 3

lemma qMat_det (q : QuatZ) : qMatA q * qMatD q - qMatB q * qMatC q = (qNorm q : ℝ) := by
  have h3 : Real.sqrt 3 ^ 2 = 3 := Real.sq_sqrt (by norm_num)
  have h5 : Real.sqrt 5 ^ 2 = 5 := Real.sq_sqrt (by norm_num)
  unfold qMatA qMatB qMatC qMatD qNorm; push_cast
  linear_combination (-(q.2.1 : ℝ) ^ 2 + (q.2.2.2 : ℝ) ^ 2 * Real.sqrt 5 ^ 2) * h3 +
    (-((q.2.2.1 : ℝ) ^ 2 - 3 * (q.2.2.2 : ℝ) ^ 2)) * h5

noncomputable def gammaSL2 : Gamma →* SL2 where
  toFun q := ⟨qMatA q.1, qMatB q.1, qMatC q.1, qMatD q.1, by rw [qMat_det, q.2.1]; norm_num⟩
  map_one' := by
    refine SL2.ext ?_ ?_ ?_ ?_ <;>
      simp [qMatA, qMatB, qMatC, qMatD, show (1 : Gamma).1 = qOne from rfl, qOne,
      show (1 : SL2) = SL2.one from rfl, SL2.one]
  map_mul' p q := by
    have h3 : Real.sqrt 3 ^ 2 = 3 := Real.sq_sqrt (by norm_num)
    have h5 : Real.sqrt 5 ^ 2 = 5 := Real.sq_sqrt (by norm_num)
    have hmul_def : ∀ x y : SL2, x * y = SL2.mul x y := fun _ _ => rfl
    have hgmul : (p * q).1 = qMul p.1 q.1 := rfl
    rw [hmul_def]
    refine SL2.ext ?_ ?_ ?_ ?_ <;>
      dsimp [SL2.mul, qMatA, qMatB, qMatC, qMatD] <;> rw [hgmul] <;>
      dsimp [qMul] <;> push_cast <;> ring_nf <;> simp only [h3, h5] <;> ring

noncomputable def gAct (q : Gamma) (z : UHP) : UHP := mob (gammaSL2 q) z

lemma gAct_one (z : UHP) : gAct 1 z = z := by simp [gAct, mob_one]

lemma gAct_mul (p q : Gamma) (z : UHP) : gAct (p * q) z = gAct p (gAct q z) := by
  simp [gAct, mob_mul]

lemma gAct_inv_left (q : Gamma) (z : UHP) : gAct q⁻¹ (gAct q z) = z := by
  rw [← gAct_mul, inv_mul_cancel, gAct_one]

lemma gAct_inv_right (q : Gamma) (z : UHP) : gAct q (gAct q⁻¹ z) = z := by
  rw [← gAct_mul, mul_inv_cancel, gAct_one]

lemma hypDist_gAct (q : Gamma) (z w : UHP) : hypDist (gAct q z) (gAct q w) = hypDist z w :=
  hypDist_mob (gammaSL2 q) z w

/-- Every non-identity element of `Gamma` has `|a| >= 2` (`|tr| >= 4 > 2`), hence acts freely. -/
lemma gamma_abs_fst_ge_two {q : Gamma} (hq : q ≠ 1) : 2 ≤ |q.1.1| := by
  rcases q with ⟨⟨a, b, c, d⟩, hn, ha, hb, hc, hd⟩
  dsimp at hn ha hb hc hd ⊢
  by_cases ha1 : a = 1
  · exfalso; apply hq; apply Subtype.ext
    have h0 : qNorm (0, b, c, d) = 0 := by simp only [qNorm] at hn ⊢; subst ha1; linarith
    have := (qNorm_eq_zero_iff (0, b, c, d)).mp h0
    simp only [Prod.mk.injEq] at this
    rcases this with ⟨_, rfl, rfl, rfl⟩; subst ha1; rfl
  · by_cases hpos : 0 ≤ a
    · rw [abs_of_nonneg hpos]; omega
    · rw [abs_of_neg (by omega)]; omega

lemma gAct_free {q : Gamma} {z : UHP} (hfix : gAct q z = z) : q = 1 := by
  by_contra hq
  have ha2 : (2 : ℝ) ≤ |(q.1.1 : ℝ)| := by exact_mod_cast gamma_abs_fst_ge_two hq
  set g := gammaSL2 q
  have htr : g.a + g.d = 2 * (q.1.1 : ℝ) := by change qMatA q.1 + qMatD q.1 = _; unfold qMatA qMatD; ring
  have hsnd : z.1.2 / mobDen g z.1 = z.1.2 := congrArg (fun w : UHP => w.1.2) hfix
  have hden1 : mobDen g z.1 = 1 := by
    have hy : z.1.2 ≠ 0 := ne_of_gt z.2
    have hd : mobDen g z.1 ≠ 0 := ne_of_gt (mobDen_pos g z.2)
    field_simp [hd] at hsnd; nlinarith
  have hfst : ((g.a * z.1.1 + g.b) * (g.c * z.1.1 + g.d) + g.a * g.c * z.1.2 ^ 2) = z.1.1 := by
    have := congrArg (fun w : UHP => w.1.1) hfix
    change _ / mobDen g z.1 = z.1.1 at this
    rwa [hden1, div_one] at this
  unfold mobDen at hden1
  by_cases hc : g.c = 0
  · have hd2 : g.d ^ 2 = 1 := by simpa [hc] using hden1
    have had : g.a * g.d = 1 := by have := g.det_eq; simp [hc] at this; linarith
    have : (g.a + g.d) ^ 2 = 4 := by nlinarith
    rw [htr] at this
    nlinarith [sq_abs (q.1.1 : ℝ)]
  · have hlin : g.c * z.1.1 + g.d = (g.a + g.d) / 2 := by
      have hdet := g.det_eq
      have hid : g.c * ((g.a * z.1.1 + g.b) * (g.c * z.1.1 + g.d) + g.a * g.c * z.1.2 ^ 2 - z.1.1) -
          g.a * ((g.c * z.1.1 + g.d) ^ 2 + (g.c * z.1.2) ^ 2 - 1) =
          g.c * ((g.a - g.d) / 2 - g.c * z.1.1) * 0 +
            (g.a - g.d - 2 * g.c * z.1.1) * 0 -
            (g.c * z.1.1 + g.d) * (g.a * g.d - g.b * g.c) + g.a - g.c * z.1.1 := by ring
      have h1 : (g.a * z.1.1 + g.b) * (g.c * z.1.1 + g.d) + g.a * g.c * z.1.2 ^ 2 - z.1.1 = 0 := by
        linarith
      have h2 : (g.c * z.1.1 + g.d) ^ 2 + (g.c * z.1.2) ^ 2 - 1 = 0 := by linarith
      rw [h1, h2, hdet] at hid; linarith
    have hcq : g.c * z.1.1 + g.d = (q.1.1 : ℝ) := by linarith
    rw [hcq] at hden1
    have : (q.1.1 : ℝ) ^ 2 ≤ 1 := by linarith [sq_nonneg (g.c * z.1.2)]
    nlinarith [sq_abs (q.1.1 : ℝ)]

/-- Proper discontinuity of `Gamma` on `UHP`. -/
lemma hypCosh_mob_iPt (g : SL2) :
    hypCosh (mob g iPt) iPt = (g.a ^ 2 + g.b ^ 2 + g.c ^ 2 + g.d ^ 2) / 2 := by
  have hd : mobDen g (0, 1) ≠ 0 := ne_of_gt (mobDen_pos g (show (0 : ℝ) < 1 by norm_num))
  rw [hypCosh_iPt]
  unfold mob mobRaw iPt; dsimp
  field_simp [hd]
  unfold mobDen; dsimp
  linear_combination -(g.a * g.d - g.b * g.c + 1) * g.det_eq

lemma hypCosh_gAct_iPt (q : Gamma) :
    hypCosh (gAct q iPt) iPt =
      (q.1.1 : ℝ) ^ 2 + 3 * (q.1.2.1 : ℝ) ^ 2 +
        5 * (q.1.2.2.1 : ℝ) ^ 2 + 15 * (q.1.2.2.2 : ℝ) ^ 2 := by
  rw [gAct, hypCosh_mob_iPt]
  change (qMatA q.1 ^ 2 + qMatB q.1 ^ 2 + qMatC q.1 ^ 2 + qMatD q.1 ^ 2) / 2 = _
  have h3 : Real.sqrt 3 ^ 2 = 3 := Real.sq_sqrt (by norm_num)
  have h5 : Real.sqrt 5 ^ 2 = 5 := Real.sq_sqrt (by norm_num)
  unfold qMatA qMatB qMatC qMatD
  linear_combination ((q.1.2.1 : ℝ) ^ 2 + (q.1.2.2.2 : ℝ) ^ 2 * Real.sqrt 5 ^ 2) * h3 +
    ((q.1.2.2.1 : ℝ) ^ 2 + 3 * (q.1.2.2.2 : ℝ) ^ 2) * h5

lemma finite_gamma_le (R : ℝ) : {q : Gamma | hypDist (gAct q iPt) iPt ≤ R}.Finite := by
  let B : ℤ := ⌈Real.cosh (max R 0)⌉
  let box : Set QuatZ :=
    Icc (-B) B ×ˢ (Icc (-B) B ×ˢ (Icc (-B) B ×ˢ Icc (-B) B))
  have hfin : box.Finite :=
    (finite_Icc _ _).prod ((finite_Icc _ _).prod ((finite_Icc _ _).prod (finite_Icc _ _)))
  refine (hfin.preimage Subtype.coe_injective.injOn).subset fun q hq => ?_
  have hR : hypDist (gAct q iPt) iPt ≤ max R 0 := le_trans hq (le_max_left R 0)
  have hc : hypCosh (gAct q iPt) iPt ≤ (B : ℝ) := by
    have h1 : Real.cosh (hypDist (gAct q iPt) iPt) ≤ Real.cosh (max R 0) :=
      Real.cosh_le_cosh.mpr (by
        rw [abs_of_nonneg (hypDist_nonneg _ _), abs_of_nonneg (le_max_right R 0)]; exact hR)
    rw [cosh_hypDist] at h1
    exact h1.trans (Int.le_ceil _)
  rw [hypCosh_gAct_iPt] at hc
  have hB0 : (0 : ℝ) ≤ (B : ℝ) := le_trans (by positivity) hc
  have bound : ∀ t : ℤ, (t : ℝ) ^ 2 ≤ (B : ℝ) → t ∈ Icc (-B) B := by
    intro t ht
    have htabs : |t| ≤ B := by
      by_cases ht0 : t = 0
      · subst ht0; simp; exact_mod_cast hB0
      · have h1 : (1 : ℝ) ≤ |(t : ℝ)| := by exact_mod_cast Int.one_le_abs ht0
        have : |(t : ℝ)| ≤ (B : ℝ) := by nlinarith [sq_abs (t : ℝ)]
        exact_mod_cast this
    exact abs_le.mp htabs
  have s1 := sq_nonneg (q.1.1 : ℝ); have s2 := sq_nonneg (q.1.2.1 : ℝ)
  have s3 := sq_nonneg (q.1.2.2.1 : ℝ); have s4 := sq_nonneg (q.1.2.2.2 : ℝ)
  exact ⟨bound _ (by linarith), bound _ (by linarith),
         bound _ (by linarith), bound _ (by linarith)⟩

lemma finite_gamma_pair (z w : UHP) (R : ℝ) : {q : Gamma | hypDist (gAct q z) w ≤ R}.Finite := by
  refine (finite_gamma_le (R + hypDist z iPt + hypDist w iPt)).subset fun q hq => ?_
  calc hypDist (gAct q iPt) iPt
      ≤ hypDist (gAct q iPt) (gAct q z) + hypDist (gAct q z) iPt := hypDist_triangle _ _ _
    _ ≤ hypDist (gAct q iPt) (gAct q z) + (hypDist (gAct q z) w + hypDist w iPt) := by
        linarith [hypDist_triangle (gAct q z) w iPt]
    _ = hypDist iPt z + hypDist (gAct q z) w + hypDist w iPt := by rw [hypDist_gAct]; ring
    _ ≤ R + hypDist z iPt + hypDist w iPt := by
        rw [hypDist_comm iPt z]; have hq' : hypDist (gAct q z) w ≤ R := hq; linarith

lemma exists_sep_radius (z w : UHP) (horb : ∀ q : Gamma, gAct q z ≠ w) :
    ∃ δ : ℝ, 0 < δ ∧ ∀ q : Gamma, Disjoint (hypBall w δ) (hypBall (gAct q z) δ) := by
  let S := {q : Gamma | hypDist (gAct q z) w ≤ 2}
  have hfin : S.Finite := finite_gamma_pair z w 2
  have hpos : ∀ q ∈ S, 0 < hypDist (gAct q z) w := fun q _ =>
    lt_of_le_of_ne (hypDist_nonneg _ _) (Ne.symm fun h => horb q ((hypDist_eq_zero_iff _ _).mp h))
  obtain ⟨δ, hδ, hle1, hle2⟩ : ∃ δ : ℝ, 0 < δ ∧ δ ≤ 1 ∧ ∀ q ∈ S, 2 * δ ≤ hypDist (gAct q z) w := by
    by_cases hne : hfin.toFinset.Nonempty
    · let m := hfin.toFinset.inf' hne (fun q => hypDist (gAct q z) w)
      have hm : 0 < m := (Finset.lt_inf'_iff hne).mpr fun q hq => hpos q (hfin.mem_toFinset.mp hq)
      refine ⟨min 1 (m / 2), lt_min zero_lt_one (half_pos hm), min_le_left _ _, fun q hq => ?_⟩
      have : m ≤ hypDist (gAct q z) w := Finset.inf'_le _ (hfin.mem_toFinset.mpr hq)
      linarith [min_le_right 1 (m / 2)]
    · refine ⟨1, zero_lt_one, le_rfl, fun q hq => ?_⟩
      exact absurd ⟨q, hfin.mem_toFinset.mpr hq⟩ hne
  refine ⟨δ, hδ, fun q => Set.disjoint_left.mpr fun u hu1 hu2 => ?_⟩
  have htri : hypDist (gAct q z) w < 2 * δ := by
    calc hypDist (gAct q z) w
        ≤ hypDist (gAct q z) u + hypDist u w := hypDist_triangle _ _ _
      _ = hypDist (gAct q z) u + hypDist w u := by rw [hypDist_comm u w]
      _ < δ + δ := add_lt_add hu2 hu1
      _ = 2 * δ := by ring
  have hqS : q ∈ S := le_of_lt (lt_of_lt_of_le htri (by linarith [hle1]))
  linarith [hle2 q hqS]

lemma exists_inj_radius (z : UHP) :
    ∃ δ : ℝ, 0 < δ ∧ ∀ q : Gamma, q ≠ 1 → Disjoint (hypBall z δ) (hypBall (gAct q z) δ) := by
  let S := {q : Gamma | q ≠ 1 ∧ hypDist (gAct q z) z ≤ 2}
  have hfin : S.Finite := (finite_gamma_pair z z 2).subset fun q hq => hq.2
  have hpos : ∀ q ∈ S, 0 < hypDist (gAct q z) z := fun q hq =>
    lt_of_le_of_ne (hypDist_nonneg _ _)
      (Ne.symm fun h => hq.1 (gAct_free ((hypDist_eq_zero_iff _ _).mp h)))
  obtain ⟨δ, hδ, h1, hle⟩ : ∃ δ : ℝ, 0 < δ ∧ δ ≤ 1 ∧ ∀ q ∈ S, 2 * δ ≤ hypDist (gAct q z) z := by
    by_cases hne : hfin.toFinset.Nonempty
    · let m := hfin.toFinset.inf' hne (fun q => hypDist (gAct q z) z)
      have hm : 0 < m := (Finset.lt_inf'_iff hne).mpr fun q hq => hpos q (hfin.mem_toFinset.mp hq)
      refine ⟨min 1 (m / 2), lt_min zero_lt_one (half_pos hm), min_le_left _ _, fun q hq => ?_⟩
      have hinf : m ≤ hypDist (gAct q z) z :=
        Finset.inf'_le (s := hfin.toFinset) (f := fun q => hypDist (gAct q z) z)
          (hfin.mem_toFinset.mpr hq)
      calc 2 * min 1 (m / 2) ≤ 2 * (m / 2) := by gcongr; exact min_le_right _ _
        _ = m := by ring
        _ ≤ hypDist (gAct q z) z := hinf
    · exact ⟨1, zero_lt_one, le_rfl, fun q hq => absurd ⟨q, hfin.mem_toFinset.mpr hq⟩ hne⟩
  refine ⟨δ, hδ, fun q hq => Set.disjoint_left.mpr fun u hu1 hu2 => ?_⟩
  have htri : hypDist (gAct q z) z < 2 * δ := by
    linarith [hypDist_triangle (gAct q z) u z, hypDist_comm u z,
      show hypDist z u < δ from hu1, show hypDist (gAct q z) u < δ from hu2]
  linarith [hle q ⟨hq, le_of_lt (lt_of_lt_of_le htri (by linarith))⟩]

noncomputable def injRad (z : UHP) : ℝ := Classical.choose (exists_inj_radius z)

lemma injRad_pos (z : UHP) : 0 < injRad z := (Classical.choose_spec (exists_inj_radius z)).1

lemma injRad_disjoint (z : UHP) {q : Gamma} (hq : q ≠ 1) :
    Disjoint (hypBall z (injRad z)) (hypBall (gAct q z) (injRad z)) :=
  (Classical.choose_spec (exists_inj_radius z)).2 q hq

/-- Minkowski's convex body theorem gives cocompactness of `Gamma` on `UHP`. -/
noncomputable def minkMat0 : Matrix (Fin 4) (Fin 4) ℝ :=
  Matrix.of ![![1, Real.sqrt 3, 0, 0],
              ![0, 0, Real.sqrt 5, Real.sqrt 3 * Real.sqrt 5],
              ![0, 0, Real.sqrt 5, -(Real.sqrt 3 * Real.sqrt 5)],
              ![1, -Real.sqrt 3, 0, 0]]

noncomputable def minkMat1 (z : UHP) : Matrix (Fin 4) (Fin 4) ℝ :=
  let s := Real.sqrt z.1.2
  Matrix.of ![![s, 0, 0, 0],
              ![z.1.1 / s, 1 / s, 0, 0],
              ![0, 0, s, 0],
              ![0, 0, z.1.1 / s, 1 / s]]

noncomputable def minkMapZ (z : UHP) : (Fin 4 → ℝ) →ₗ[ℝ] (Fin 4 → ℝ) :=
  (Matrix.toLin' (minkMat1 z)).comp (Matrix.toLin' minkMat0)

lemma det_minkMapZ (z : UHP) : |LinearMap.det (minkMapZ z)| = 60 := by
  rw [minkMapZ, LinearMap.det_comp, LinearMap.det_toLin', LinearMap.det_toLin']
  have hs : Real.sqrt z.1.2 ≠ 0 := ne_of_gt (Real.sqrt_pos.mpr z.2)
  have h3 : Real.sqrt 3 ^ 2 = 3 := Real.sq_sqrt (by norm_num)
  have h5 : Real.sqrt 5 ^ 2 = 5 := Real.sq_sqrt (by norm_num)
  have hd1 : (minkMat1 z).det = 1 := by
    simp [minkMat1, Matrix.det_succ_row_zero, Fin.sum_univ_succ]; field_simp
  have hd0 : minkMat0.det = 60 ∨ minkMat0.det = -60 := by
    have hval : minkMat0.det ^ 2 = 3600 := by
      simp [minkMat0, Matrix.det_succ_row_zero, Fin.sum_univ_succ, Fin.succAbove]
      calc _ = 16 * (Real.sqrt 3 ^ 2) ^ 2 * (Real.sqrt 5 ^ 2) ^ 2 := by ring
        _ = 3600 := by rw [h3, h5]; norm_num
    exact sq_eq_sq_iff_eq_or_eq_neg.mp (by rw [hval]; norm_num)
  rcases hd0 with h | h <;> rw [hd1, h] <;> norm_num

lemma minkowski_step (z : UHP) :
    ∃ q : QuatZ, q ≠ (0, 0, 0, 0) ∧
      let u := SL2.upperTri z
      |qMatA q * u.a + qMatB q * u.c| ≤ 3 ∧
      |qMatA q * u.b + qMatB q * u.d| ≤ 3 ∧
      |qMatC q * u.a + qMatD q * u.c| ≤ 3 ∧
      |qMatC q * u.b + qMatD q * u.d| ≤ 3 := by
  let L : AddSubgroup (Fin 4 → ℝ) :=
    { carrier := {v | ∀ i, ∃ k : ℤ, v i = (k : ℝ)}
      add_mem' := by
        rintro v w hv hw i
        obtain ⟨k1, hk1⟩ := hv i; obtain ⟨k2, hk2⟩ := hw i
        exact ⟨k1 + k2, by simp [hk1, hk2]⟩
      zero_mem' := fun i => ⟨0, by simp⟩
      neg_mem' := by
        rintro v hv i; obtain ⟨k, hk⟩ := hv i; exact ⟨-k, by simp [hk]⟩ }
  have : Countable L := by
    let toZ : L → (Fin 4 → ℤ) := fun x i => Classical.choose (x.2 i)
    refine Function.Injective.countable (f := toZ) fun x y hxy => Subtype.ext (funext fun i => ?_)
    have hx : x.1 i = (toZ x i : ℝ) := Classical.choose_spec (x.2 i)
    have hy : y.1 i = (toZ y i : ℝ) := Classical.choose_spec (y.2 i)
    rw [hx, hy, congrFun hxy i]
  let F : Set (Fin 4 → ℝ) := Set.univ.pi (fun _ => Ico (0 : ℝ) 1)
  have hFund : IsAddFundamentalDomain L F volume := by
    refine IsAddFundamentalDomain.mk'
      ((MeasurableSet.univ_pi fun _ => measurableSet_Ico).nullMeasurableSet) fun v => ?_
    let k : Fin 4 → ℤ := fun i => -⌊v i⌋
    have hk : (fun i => (k i : ℝ)) ∈ L := fun i => ⟨k i, rfl⟩
    refine ⟨⟨fun i => (k i : ℝ), hk⟩, fun i _ => ?_, ?_⟩
    · change (k i : ℝ) + v i ∈ Ico (0 : ℝ) 1
      simp only [k, Int.cast_neg, mem_Ico]
      exact ⟨by linarith [Int.floor_le (v i)], by linarith [Int.lt_floor_add_one (v i)]⟩
    · rintro ⟨w, hw⟩ hwF
      apply Subtype.ext; ext i
      obtain ⟨m, hm⟩ := hw i
      have h1 : w i + v i ∈ Ico (0 : ℝ) 1 := hwF i (mem_univ i)
      rw [hm, mem_Ico] at h1
      have hfl : m = -⌊v i⌋ := by
        have : ⌊v i⌋ = -m := Int.floor_eq_iff.mpr ⟨by push_cast; linarith, by push_cast; linarith⟩
        omega
      simp [hm, hfl, k]
  let cube : Set (Fin 4 → ℝ) := Set.univ.pi (fun _ => Icc (-3 : ℝ) 3)
  let s : Set (Fin 4 → ℝ) := (minkMapZ z) ⁻¹' cube
  have hsym : ∀ x ∈ s, -x ∈ s := by
    intro x hx i _
    have := hx i (mem_univ i)
    simp only [map_neg, Pi.neg_apply, mem_Icc] at this ⊢
    constructor <;> linarith
  have hconv : Convex ℝ s :=
    (convex_pi fun _ _ => convex_Icc (-3) 3).linear_preimage (minkMapZ z)
  have hdet : LinearMap.det (minkMapZ z) ≠ 0 := by
    intro h0; have := det_minkMapZ z; simp [h0] at this
  have hvolF : volume F = 1 := by
    dsimp [F]; rw [Real.volume_pi_Ico]; simp
  have hvolS : volume s = ENNReal.ofReal (1296 / 60) := by
    dsimp [s, cube]
    have hcube : volume cube = ENNReal.ofReal (6 ^ 4) := by
      dsimp [cube]; rw [volume_pi, Measure.pi_pi]
      simp only [Real.volume_Icc, Finset.prod_const, Finset.card_univ, Fintype.card_fin]
      rw [show (3 : ℝ) - -3 = 6 by norm_num, ENNReal.ofReal_pow (by norm_num)]
    rw [Measure.addHaar_preimage_linearMap volume hdet, abs_inv, det_minkMapZ, hcube,
      ← ENNReal.ofReal_mul (by norm_num : (0 : ℝ) ≤ 60⁻¹)]
    norm_num

  have hlt : volume F * 2 ^ Module.finrank ℝ (Fin 4 → ℝ) < volume s := by
    rw [hvolF, Module.finrank_fin_fun, hvolS, one_mul]
    have h16 : ((2 : ℝ≥0∞) ^ 4) = ENNReal.ofReal 16 := by norm_num
    rw [h16]
    exact (ENNReal.ofReal_lt_ofReal_iff (by norm_num)).mpr (by norm_num)
  obtain ⟨⟨v, hv⟩, hne, hvs⟩ :=
    exists_ne_zero_mem_lattice_of_measure_mul_two_pow_lt_measure hFund hsym hconv hlt
  let k : Fin 4 → ℤ := fun i => Classical.choose (hv i)
  have hk : ∀ i, v i = (k i : ℝ) := fun i => Classical.choose_spec (hv i)
  let q : QuatZ := (k 0, k 1, k 2, k 3)
  have hq0 : q ≠ (0, 0, 0, 0) := by
    intro h0; apply hne; apply Subtype.ext; ext i
    simp only [q, Prod.mk.injEq] at h0
    fin_cases i <;> simp [hk, h0]
  refine ⟨q, hq0, ?_⟩
  have hb : ∀ i : Fin 4, |minkMapZ z v i| ≤ 3 := fun i => abs_le.mpr (hvs i (mem_univ i))
  have h0 := hb 0; have h1 := hb 1; have h2 := hb 2; have h3 := hb 3
  simp only [minkMapZ, minkMat1, minkMat0, Matrix.of_apply, LinearMap.comp_apply, Matrix.toLin'_apply, Matrix.mulVec,
    dotProduct, Fin.sum_univ_succ, Fin.isValue, Matrix.cons_val_zero, Matrix.cons_val_one,
    Matrix.cons_val, hk] at h0 h1 h2 h3
  refine ⟨?_, ?_, ?_, ?_⟩
  · convert h0 using 2; simp [qMatA, qMatB, SL2.upperTri, q]; ring
  · convert h1 using 2; simp [qMatA, qMatB, SL2.upperTri, q]; ring
  · convert h2 using 2; simp [qMatC, qMatD, SL2.upperTri, q]; ring
  · convert h3 using 2; simp [qMatC, qMatD, SL2.upperTri, q]; ring

lemma exists_cocompact_radius :
    ∃ R₀ : ℝ, 0 < R₀ ∧ ∀ z : UHP, ∃ u : Gamma, hypCosh (gAct u z) iPt ≤ R₀ := by
  let Sig : Type := ℤ × ℤ × ℤ × ℤ × ℤ
  let sigOf : QuatZ → Sig := fun q =>
    let M : ℤ := 3 * |qNorm q|
    (qNorm q, q.1 % M, q.2.1 % M, q.2.2.1 % M, q.2.2.2 % M)
  let Good (q : QuatZ) : Prop := 1 ≤ |qNorm q| ∧ |qNorm q| ≤ 18
  let Sigs : Set Sig := {s | ∃ q : QuatZ, Good q ∧ sigOf q = s}
  have hSigsFin : Sigs.Finite := by
    let B : ℤ := 54
    let big : Set Sig := Icc (-18) 18 ×ˢ
      (Icc 0 B ×ˢ (Icc 0 B ×ˢ (Icc 0 B ×ˢ Icc 0 B)))
    have hbf : big.Finite :=
      (finite_Icc _ _).prod ((finite_Icc _ _).prod
        ((finite_Icc _ _).prod ((finite_Icc _ _).prod (finite_Icc _ _))))
    refine hbf.subset ?_
    rintro _ ⟨q, ⟨h1, h18⟩, rfl⟩
    have hM : 0 < 3 * |qNorm q| := by omega
    have hMB : 3 * |qNorm q| ≤ B := by omega
    refine ⟨abs_le.mp h18,
      ⟨Int.emod_nonneg _ (by omega), le_of_lt ((Int.emod_lt_of_pos _ hM).trans_le hMB)⟩,
      ⟨Int.emod_nonneg _ (by omega), le_of_lt ((Int.emod_lt_of_pos _ hM).trans_le hMB)⟩,
      ⟨Int.emod_nonneg _ (by omega), le_of_lt ((Int.emod_lt_of_pos _ hM).trans_le hMB)⟩,
      ⟨Int.emod_nonneg _ (by omega), le_of_lt ((Int.emod_lt_of_pos _ hM).trans_le hMB)⟩⟩
  let matBound (q : QuatZ) : ℝ :=
    max (max |qMatA (qConj q)| |qMatB (qConj q)|) (max |qMatC (qConj q)| |qMatD (qConj q)|)

  let fSig : Sig → ℝ := fun s =>
    if hs : s ∈ Sigs then matBound (Classical.choose hs) else 0
  have hfSig_nonneg : ∀ s, 0 ≤ fSig s := by
    intro s; dsimp [fSig]; split_ifs with hs
    · exact le_max_of_le_left (le_max_of_le_left (abs_nonneg _))
    · exact le_rfl
  let K : ℝ := 1 + ∑ s ∈ hSigsFin.toFinset, fSig s
  have hK_pos : 1 ≤ K :=
    le_add_of_nonneg_right (Finset.sum_nonneg fun s _ => hfSig_nonneg s)
  refine ⟨72 * K ^ 2, by positivity, fun z => ?_⟩
  obtain ⟨q, hq0, hb0, hb1, hb2, hb3⟩ := minkowski_step z
  have hN0 : qNorm q ≠ 0 := fun h => hq0 ((qNorm_eq_zero_iff q).mp h)
  have hN18 : |(qNorm q : ℝ)| ≤ 18 := by
    have hdet_prod :
        (qMatA q * (SL2.upperTri z).a + qMatB q * (SL2.upperTri z).c) *
          (qMatC q * (SL2.upperTri z).b + qMatD q * (SL2.upperTri z).d) -
        (qMatA q * (SL2.upperTri z).b + qMatB q * (SL2.upperTri z).d) *
          (qMatC q * (SL2.upperTri z).a + qMatD q * (SL2.upperTri z).c) =
        (qNorm q : ℝ) := by
      have hu := (SL2.upperTri z).det_eq
      rw [← qMat_det q]
      linear_combination (qMatA q * qMatD q - qMatB q * qMatC q) * hu
    rw [← hdet_prod]
    have hmul1 : |(qMatA q * (SL2.upperTri z).a + qMatB q * (SL2.upperTri z).c) *
        (qMatC q * (SL2.upperTri z).b + qMatD q * (SL2.upperTri z).d)| ≤ 9 := by
      rw [abs_mul]; nlinarith [abs_nonneg (qMatA q * (SL2.upperTri z).a + qMatB q * (SL2.upperTri z).c),
        abs_nonneg (qMatC q * (SL2.upperTri z).b + qMatD q * (SL2.upperTri z).d)]
    have hmul2 : |(qMatA q * (SL2.upperTri z).b + qMatB q * (SL2.upperTri z).d) *
        (qMatC q * (SL2.upperTri z).a + qMatD q * (SL2.upperTri z).c)| ≤ 9 := by
      rw [abs_mul]; nlinarith [abs_nonneg (qMatA q * (SL2.upperTri z).b + qMatB q * (SL2.upperTri z).d),
        abs_nonneg (qMatC q * (SL2.upperTri z).a + qMatD q * (SL2.upperTri z).c)]
    exact (abs_sub _ _).trans (by linarith)
  have hGood : Good q := ⟨Int.one_le_abs hN0, by exact_mod_cast hN18⟩
  have hs_mem : sigOf q ∈ Sigs := ⟨q, hGood, rfl⟩
  let q₀ : QuatZ := Classical.choose hs_mem
  have hq₀ : Good q₀ ∧ sigOf q₀ = sigOf q := Classical.choose_spec hs_mem
  have hq₀_bound : matBound q₀ ≤ K := by
    have : fSig (sigOf q) ≤ ∑ s ∈ hSigsFin.toFinset, fSig s :=
      Finset.single_le_sum (fun s _ => hfSig_nonneg s) (hSigsFin.mem_toFinset.mpr hs_mem)
    have heq : fSig (sigOf q) = matBound q₀ := dif_pos hs_mem
    linarith
  set N := qNorm q
  have hN_eq : qNorm q₀ = N := (Prod.mk.inj hq₀.2).1
  set M : ℤ := 3 * |N|
  have hmod : q₀.1 % M = q.1 % M ∧ q₀.2.1 % M = q.2.1 % M ∧
      q₀.2.2.1 % M = q.2.2.1 % M ∧ q₀.2.2.2 % M = q.2.2.2 % M := by
    have h2 := (Prod.mk.inj hq₀.2).2
    change (q₀.1 % (3 * |qNorm q₀|), q₀.2.1 % (3 * |qNorm q₀|),
        q₀.2.2.1 % (3 * |qNorm q₀|), q₀.2.2.2 % (3 * |qNorm q₀|)) =
      (q.1 % M, q.2.1 % M, q.2.2.1 % M, q.2.2.2 % M) at h2
    rw [hN_eq] at h2
    exact ⟨(Prod.mk.inj h2).1, (Prod.mk.inj (Prod.mk.inj h2).2).1,
      (Prod.mk.inj (Prod.mk.inj (Prod.mk.inj h2).2).2).1,
      (Prod.mk.inj (Prod.mk.inj (Prod.mk.inj h2).2).2).2⟩
  have hdvdN : ∀ x y : ℤ, x % M = y % M → ∃ r : ℤ, y = x + 3 * N * r := by
    intro x y hxy
    have hd : M ∣ (y - x) := by
      refine ⟨y / M - x / M, ?_⟩
      have hx := Int.mul_ediv_add_emod x M
      have hy := Int.mul_ediv_add_emod y M
      linarith
    obtain ⟨t, ht⟩ := hd
    rcases le_or_gt 0 N with hNp | hNn
    · rw [show M = 3 * N by simp [M, abs_of_nonneg hNp]] at ht
      exact ⟨t, by linarith⟩
    · rw [show M = -(3 * N) by simp [M, abs_of_neg hNn]] at ht
      exact ⟨-t, by linarith⟩
  obtain ⟨r1, hr1⟩ := hdvdN _ _ hmod.1
  obtain ⟨r2, hr2⟩ := hdvdN _ _ hmod.2.1
  obtain ⟨r3, hr3⟩ := hdvdN _ _ hmod.2.2.1
  obtain ⟨r4, hr4⟩ := hdvdN _ _ hmod.2.2.2
  let rQ : QuatZ := (r1, r2, r3, r4)
  let wQ : QuatZ := qMul (qConj q₀) rQ
  let uQ : QuatZ := (1 + 3 * wQ.1, 3 * wQ.2.1, 3 * wQ.2.2.1, 3 * wQ.2.2.2)
  have hprod_eq : qMul (qConj q₀) q = (N * uQ.1, N * uQ.2.1, N * uQ.2.2.1, N * uQ.2.2.2) := by
    have h0 := qConj_mul_self q₀
    rw [hN_eq] at h0
    have h1 := congrArg Prod.fst h0
    have h2 := congrArg (fun x : QuatZ => x.2.1) h0
    have h3 := congrArg (fun x : QuatZ => x.2.2.1) h0
    have h4 := congrArg (fun x : QuatZ => x.2.2.2) h0
    simp only [uQ, wQ, qMul, qConj, rQ, hr1, hr2, hr3, hr4, Prod.mk.injEq] at h1 h2 h3 h4 ⊢
    exact ⟨by linear_combination h1, by linear_combination h2,
           by linear_combination h3, by linear_combination h4⟩
  have hu_norm : qNorm uQ = 1 := by
    have h1 : qNorm (qMul (qConj q₀) q) = N ^ 2 := by
      rw [qNorm_mul, qNorm_conj, hN_eq]; ring
    have h2 : qNorm (qMul (qConj q₀) q) = N ^ 2 * qNorm uQ := by
      rw [hprod_eq]; unfold qNorm; ring
    have hN2 : N ^ 2 ≠ 0 := pow_ne_zero 2 hN0
    exact mul_left_cancel₀ hN2 (by linarith)
  have hu_gam : IsGamma uQ := ⟨hu_norm, by dsimp [uQ]; omega, by dsimp [uQ]; omega,
    by dsimp [uQ]; omega, by dsimp [uQ]; omega⟩
  let u : Gamma := ⟨uQ, hu_gam⟩
  refine ⟨u, ?_⟩
  let H : SL2 := gammaSL2 u * SL2.upperTri z
  have hHz : gAct u z = mob H iPt := by
    simp [H, gAct, mob_mul, mob_upperTri_iPt]
  rw [hHz, hypCosh_mob_iPt]
  have hNr : (N : ℝ) ≠ 0 := Int.cast_ne_zero.mpr hN0
  have hN1 : (1 : ℝ) ≤ |(N : ℝ)| := by exact_mod_cast hGood.1
  have h3s : Real.sqrt 3 ^ 2 = 3 := Real.sq_sqrt (by norm_num)
  have h5s : Real.sqrt 5 ^ 2 = 5 := Real.sq_sqrt (by norm_num)
  have hMatMul :
      (N : ℝ) * qMatA uQ = qMatA (qConj q₀) * qMatA q + qMatB (qConj q₀) * qMatC q ∧
      (N : ℝ) * qMatB uQ = qMatA (qConj q₀) * qMatB q + qMatB (qConj q₀) * qMatD q ∧
      (N : ℝ) * qMatC uQ = qMatC (qConj q₀) * qMatA q + qMatD (qConj q₀) * qMatC q ∧
      (N : ℝ) * qMatD uQ = qMatC (qConj q₀) * qMatB q + qMatD (qConj q₀) * qMatD q := by
    have hp1 : (qMul (qConj q₀) q).1 = N * uQ.1 := congrArg Prod.fst hprod_eq
    have hp2 : (qMul (qConj q₀) q).2.1 = N * uQ.2.1 := congrArg (fun x => x.2.1) hprod_eq
    have hp3 : (qMul (qConj q₀) q).2.2.1 = N * uQ.2.2.1 := congrArg (fun x => x.2.2.1) hprod_eq
    have hp4 : (qMul (qConj q₀) q).2.2.2 = N * uQ.2.2.2 := congrArg (fun x => x.2.2.2) hprod_eq
    have hr1' : ((qMul (qConj q₀) q).1 : ℝ) = (N : ℝ) * uQ.1 := by exact_mod_cast hp1
    have hr2' : ((qMul (qConj q₀) q).2.1 : ℝ) = (N : ℝ) * uQ.2.1 := by exact_mod_cast hp2
    have hr3' : ((qMul (qConj q₀) q).2.2.1 : ℝ) = (N : ℝ) * uQ.2.2.1 := by exact_mod_cast hp3
    have hr4' : ((qMul (qConj q₀) q).2.2.2 : ℝ) = (N : ℝ) * uQ.2.2.2 := by exact_mod_cast hp4
    unfold qMatA qMatB qMatC qMatD
    refine ⟨?_, ?_, ?_, ?_⟩
    · rw [show (N : ℝ) * (↑uQ.1 + ↑uQ.2.1 * Real.sqrt 3) =
          (N : ℝ) * ↑uQ.1 + ((N : ℝ) * ↑uQ.2.1) * Real.sqrt 3 by ring, ← hr1', ← hr2']
      simp only [qMul]; push_cast
      ring_nf; rw [h3s, h5s]; ring
    · rw [show (N : ℝ) * ((↑uQ.2.2.1 + ↑uQ.2.2.2 * Real.sqrt 3) * Real.sqrt 5) =
          ((N : ℝ) * ↑uQ.2.2.1 + ((N : ℝ) * ↑uQ.2.2.2) * Real.sqrt 3) * Real.sqrt 5 by ring,
          ← hr3', ← hr4']
      simp only [qMul]; push_cast; ring_nf; rw [h3s]; ring
    · rw [show (N : ℝ) * ((↑uQ.2.2.1 - ↑uQ.2.2.2 * Real.sqrt 3) * Real.sqrt 5) =
          ((N : ℝ) * ↑uQ.2.2.1 - ((N : ℝ) * ↑uQ.2.2.2) * Real.sqrt 3) * Real.sqrt 5 by ring,
          ← hr3', ← hr4']
      simp only [qMul]; push_cast; ring_nf; rw [h3s]; ring
    · rw [show (N : ℝ) * (↑uQ.1 - ↑uQ.2.1 * Real.sqrt 3) =
          (N : ℝ) * ↑uQ.1 - ((N : ℝ) * ↑uQ.2.1) * Real.sqrt 3 by ring, ← hr1', ← hr2']
      simp only [qMul]; push_cast; ring_nf; rw [h3s, h5s]; ring
  have hKA : |qMatA (qConj q₀)| ≤ K :=
    (le_max_of_le_left (le_max_left _ _)).trans hq₀_bound
  have hKB : |qMatB (qConj q₀)| ≤ K :=
    (le_max_of_le_left (le_max_right _ _)).trans hq₀_bound
  have hKC : |qMatC (qConj q₀)| ≤ K :=
    (le_max_of_le_right (le_max_left _ _)).trans hq₀_bound
  have hKD : |qMatD (qConj q₀)| ≤ K :=
    (le_max_of_le_right (le_max_right _ _)).trans hq₀_bound
  have boundEntry : ∀ x p1 p2 y1 y2 : ℝ,
      (N : ℝ) * x = p1 * y1 + p2 * y2 → |p1| ≤ K → |p2| ≤ K → |y1| ≤ 3 → |y2| ≤ 3 →
      |x| ≤ 6 * K := by
    intro x p1 p2 y1 y2 heq hp1 hp2 hy1 hy2
    have hNx : |(N : ℝ)| * |x| ≤ 6 * K := by
      rw [← abs_mul, heq]
      refine (abs_add_le _ _).trans ?_
      rw [abs_mul, abs_mul]
      nlinarith [abs_nonneg p1, abs_nonneg p2, abs_nonneg y1, abs_nonneg y2]
    nlinarith [abs_nonneg x]
  have hHa : |H.a| ≤ 6 * K := boundEntry H.a (qMatA (qConj q₀)) (qMatB (qConj q₀)) _ _
    (by change (N : ℝ) * (qMatA uQ * (SL2.upperTri z).a + qMatB uQ * (SL2.upperTri z).c) = _
        linear_combination (SL2.upperTri z).a * hMatMul.1 + (SL2.upperTri z).c * hMatMul.2.1)
    hKA hKB hb0 hb2
  have hHb : |H.b| ≤ 6 * K := boundEntry H.b (qMatA (qConj q₀)) (qMatB (qConj q₀)) _ _
    (by change (N : ℝ) * (qMatA uQ * (SL2.upperTri z).b + qMatB uQ * (SL2.upperTri z).d) = _
        linear_combination (SL2.upperTri z).b * hMatMul.1 + (SL2.upperTri z).d * hMatMul.2.1)
    hKA hKB hb1 hb3
  have hHc : |H.c| ≤ 6 * K := boundEntry H.c (qMatC (qConj q₀)) (qMatD (qConj q₀)) _ _
    (by change (N : ℝ) * (qMatC uQ * (SL2.upperTri z).a + qMatD uQ * (SL2.upperTri z).c) = _
        linear_combination (SL2.upperTri z).a * hMatMul.2.2.1 + (SL2.upperTri z).c * hMatMul.2.2.2)
    hKC hKD hb0 hb2
  have hHd : |H.d| ≤ 6 * K := boundEntry H.d (qMatC (qConj q₀)) (qMatD (qConj q₀)) _ _
    (by change (N : ℝ) * (qMatC uQ * (SL2.upperTri z).b + qMatD uQ * (SL2.upperTri z).d) = _
        linear_combination (SL2.upperTri z).b * hMatMul.2.2.1 + (SL2.upperTri z).d * hMatMul.2.2.2)
    hKC hKD hb1 hb3
  have hsq : ∀ t : ℝ, |t| ≤ 6 * K → t ^ 2 ≤ 36 * K ^ 2 := fun t ht => by
    rw [← sq_abs]; nlinarith [abs_nonneg t, hK_pos]
  linarith [hsq H.a hHa, hsq H.b hHb, hsq H.c hHc, hsq H.d hHd]

noncomputable def cocompR : ℝ := max 2 (Classical.choose exists_cocompact_radius)

def fundCompact : Set UHP := {w : UHP | hypCosh w iPt ≤ cocompR}

lemma exists_gAct_mem_fundCompact (z : UHP) : ∃ u : Gamma, gAct u z ∈ fundCompact := by
  obtain ⟨u, hu⟩ := (Classical.choose_spec exists_cocompact_radius).2 z
  exact ⟨u, hu.trans (le_max_right 2 _)⟩

lemma isCompact_fundCompact : IsCompact fundCompact := by
  have hR : 2 ≤ cocompR := le_max_left 2 _
  let box : Set (ℝ × ℝ) := Icc (-2 * cocompR) (2 * cocompR) ×ˢ Icc ((2 * cocompR)⁻¹) (2 * cocompR)
  have hbox_sub : ∀ p ∈ box, 0 < p.2 := fun p hp =>
    lt_of_lt_of_le (by positivity) hp.2.1
  let emb : box → UHP := fun p => ⟨p.1, hbox_sub p.1 p.2⟩
  have hemb_cont : Continuous emb := Continuous.subtype_mk continuous_subtype_val _
  have hbox_comp : IsCompact box := (isCompact_Icc.prod isCompact_Icc)
  have : CompactSpace box := isCompact_iff_compactSpace.mp hbox_comp
  have hclosed : IsClosed fundCompact :=
    isClosed_le (by
      have : Continuous (fun w : UHP => hypCosh w iPt) := by
        simp only [hypCosh_iPt]
        exact Continuous.div (by fun_prop)
          (continuous_const.mul (continuous_snd.comp continuous_subtype_val))
          (fun w => ne_of_gt (mul_pos zero_lt_two w.2))
      exact this) continuous_const
  refine (isCompact_range hemb_cont).of_isClosed_subset hclosed fun w hw => ?_
  have hc : (w.1.1 ^ 2 + w.1.2 ^ 2 + 1) / (2 * w.1.2) ≤ cocompR := by
    rwa [← hypCosh_iPt]
  have hmul : w.1.1 ^ 2 + w.1.2 ^ 2 + 1 ≤ 2 * cocompR * w.1.2 := by
    have := (div_le_iff₀ (mul_pos zero_lt_two w.2)).mp hc; linarith
  have hy_hi : w.1.2 ≤ 2 * cocompR := by nlinarith [sq_nonneg w.1.1, w.2]
  have hy_lo : (2 * cocompR)⁻¹ ≤ w.1.2 := by
    rw [inv_le_iff_one_le_mul₀ (by positivity)]
    nlinarith [sq_nonneg w.1.1, sq_nonneg w.1.2]
  have hx : w.1.1 ∈ Icc (-2 * cocompR) (2 * cocompR) := by
    have hsq : |w.1.1| ^ 2 ≤ (2 * cocompR) ^ 2 := by rw [sq_abs]; nlinarith
    have hab : |w.1.1| ≤ 2 * cocompR := (sq_le_sq₀ (abs_nonneg _) (by positivity)).mp hsq
    have hlo : -(2 * cocompR) ≤ w.1.1 := (abs_le.mp hab).1
    exact ⟨by ring_nf at hlo ⊢; exact hlo, (abs_le.mp hab).2⟩
  exact ⟨⟨w.1, hx, hy_lo, hy_hi⟩, rfl⟩

/-! #### Section 3: Diagonal geodesic, global Fermi coordinates, and wide embedded collar -/

def gamma0 : Gamma := ⟨(-26, -15, 0, 0), by simp [IsGamma, qNorm]⟩

noncomputable def lambda0 : ℝ := 26 + 15 * Real.sqrt 3

lemma lambda0_gt : 51 < lambda0 := by
  unfold lambda0
  have : (25 : ℝ) < 15 * Real.sqrt 3 := by
    rw [← sq_lt_sq₀ (by norm_num) (by positivity), mul_pow, Real.sq_sqrt (by norm_num)]
    norm_num
  linarith

noncomputable def L0 : ℝ := 2 * Real.log lambda0

lemma L0_gt_seven : 7 < L0 := by
  unfold L0
  have h1 : Real.exp (7 / 2) < lambda0 := by
    have he : Real.exp 1 < 3 := by
      have h1 : (5 / 6 : ℝ) ≤ Real.exp (-(1 / 6 : ℝ)) := by
        linarith [Real.add_one_le_exp (-(1 / 6 : ℝ))]
      have h6 : (5 / 6 : ℝ) ^ 6 ≤ Real.exp (-1) := by
        calc (5 / 6 : ℝ) ^ 6 ≤ Real.exp (-(1 / 6 : ℝ)) ^ 6 := by gcongr
          _ = Real.exp (-1) := by rw [← Real.exp_nat_mul]; norm_num
      have hmul : Real.exp 1 * Real.exp (-1) = 1 := by rw [← Real.exp_add]; simp
      nlinarith [Real.exp_pos 1]
    have h7 : Real.exp 7 < 3 ^ 7 := by
      rw [show (7 : ℝ) = (7 : ℕ) * 1 by norm_num, Real.exp_nat_mul]
      exact pow_lt_pow_left₀ he (le_of_lt (Real.exp_pos 1)) (by norm_num)
    have hsq : (Real.exp (7 / 2)) ^ 2 = Real.exp 7 := by
      rw [← Real.exp_nat_mul]; congr 1; norm_num
    have hl : (51 : ℝ) ^ 2 = 2601 := by norm_num
    have h37 : (3 : ℝ) ^ 7 = 2187 := by norm_num
    nlinarith [lambda0_gt, Real.exp_pos (7 / 2)]
  have := Real.log_lt_log (Real.exp_pos _) h1
  rw [Real.log_exp] at this; linarith

lemma L0_pos : 0 < L0 := by linarith [L0_gt_seven]

lemma gAct_gamma0 (z : UHP) :
    gAct gamma0 z = ⟨(Real.exp L0 * z.1.1, Real.exp L0 * z.1.2),
      mul_pos (Real.exp_pos L0) z.2⟩ := by
  have hl0 : 0 < lambda0 := by linarith [lambda0_gt]
  have hexp : Real.exp L0 = lambda0 ^ 2 := by
    calc Real.exp L0 = Real.exp (Real.log lambda0 + Real.log lambda0) := by
            unfold L0; congr 1; ring
      _ = lambda0 ^ 2 := by rw [Real.exp_add, Real.exp_log hl0]; ring
  have hprod : lambda0 * (26 - 15 * Real.sqrt 3) = 1 := by
    unfold lambda0
    have h3 : Real.sqrt 3 ^ 2 = 3 := Real.sq_sqrt (by norm_num)
    nlinarith
  have hd : 26 - 15 * Real.sqrt 3 = lambda0⁻¹ :=
    eq_inv_of_mul_eq_one_right hprod
  have hga : (gammaSL2 gamma0).a = -lambda0 := by
    change qMatA (-26, -15, 0, 0) = -lambda0; unfold qMatA lambda0; push_cast; ring
  have hgb : (gammaSL2 gamma0).b = 0 := by
    change qMatB (-26, -15, 0, 0) = 0; unfold qMatB; simp
  have hgc : (gammaSL2 gamma0).c = 0 := by
    change qMatC (-26, -15, 0, 0) = 0; unfold qMatC; simp
  have hgd : (gammaSL2 gamma0).d = -lambda0⁻¹ := by
    change qMatD (-26, -15, 0, 0) = -lambda0⁻¹; unfold qMatD; push_cast; linarith
  have hlne : lambda0 ≠ 0 := ne_of_gt hl0
  ext <;> simp [gAct, mob, mobRaw, mobDen, hga, hgb, hgc, hgd, hexp] <;> field_simp

lemma gAct_gamma0_zpow (k : ℤ) (z : UHP) :
    gAct (gamma0 ^ k) z =
      ⟨(Real.exp (k * L0) * z.1.1, Real.exp (k * L0) * z.1.2),
        mul_pos (Real.exp_pos _) z.2⟩ := by
  induction k using Int.induction_on with
  | zero => simp [gAct_one]
  | succ n ih =>
    rw [show ((n : ℤ) + 1) = 1 + (n : ℤ) by ring, zpow_add, zpow_one, gAct_mul, ih, gAct_gamma0]
    ext <;> dsimp <;> rw [← mul_assoc, ← Real.exp_add] <;> congr 2 <;> push_cast <;> ring
  | pred n ih =>
    have hstep : gAct (gamma0 ^ (-(n : ℤ) - 1)) z = gAct gamma0⁻¹ (gAct (gamma0 ^ (-(n : ℤ))) z) := by
      rw [← gAct_mul, ← zpow_neg_one, ← zpow_add]; congr 2; omega
    rw [hstep, ih]
    set w : UHP := ⟨(Real.exp ((-(n : ℤ) - 1 : ℤ) * L0) * z.1.1,
      Real.exp ((-(n : ℤ) - 1 : ℤ) * L0) * z.1.2), mul_pos (Real.exp_pos _) z.2⟩
    suffices gAct gamma0 w = ⟨(Real.exp ((-(n : ℤ) : ℤ) * L0) * z.1.1,
        Real.exp ((-(n : ℤ) : ℤ) * L0) * z.1.2), mul_pos (Real.exp_pos _) z.2⟩ by
      rw [← this, gAct_inv_left]
    rw [gAct_gamma0]
    ext <;> dsimp [w] <;> rw [← mul_assoc, ← Real.exp_add] <;> congr 2 <;> push_cast <;> ring

/-- Pell classification: every diagonal element `(a, b, 0, 0)` of `Gamma` is a power of `gamma0`. -/
def pellPow : ℕ → ℤ × ℤ
  | 0 => (1, 0)
  | n + 1 => (2 * (pellPow n).1 + 3 * (pellPow n).2, (pellPow n).1 + 2 * (pellPow n).2)

lemma pell_pos_classify (a b : ℤ) (h : a ^ 2 - 3 * b ^ 2 = 1) (ha : 0 < a) (hb : 0 ≤ b) :
    ∃ n : ℕ, (a, b) = pellPow n := by
  suffices ∀ (M : ℕ) (a b : ℤ), b.natAbs ≤ M → a ^ 2 - 3 * b ^ 2 = 1 → 0 < a → 0 ≤ b →
      ∃ n : ℕ, (a, b) = pellPow n from this b.natAbs a b le_rfl h ha hb
  intro M
  induction M using Nat.strong_induction_on with
  | h M ih =>
    intro a b hM h ha hb
    by_cases hb0 : b = 0
    · subst hb0; have : a = 1 := by nlinarith
      subst this; exact ⟨0, rfl⟩
    · have hb1 : 1 ≤ b := by omega
      have ha2 : a ≤ 2 * b := by nlinarith
      have hba : b < a := by nlinarith
      let a' := 2 * a - 3 * b
      let b' := 2 * b - a
      have h' : a' ^ 2 - 3 * b' ^ 2 = 1 := by dsimp [a', b']; linarith
      have ha' : 0 < a' := by dsimp [a']; nlinarith
      have hb' : 0 ≤ b' := by dsimp [b']; omega
      have hlt : b'.natAbs < M := by omega
      obtain ⟨n, hn⟩ := ih b'.natAbs hlt a' b' le_rfl h' ha' hb'
      refine ⟨n + 1, ?_⟩
      have h1 : a' = (pellPow n).1 := congrArg Prod.fst hn
      have h2 : b' = (pellPow n).2 := congrArg Prod.snd hn
      simp only [pellPow, ← h1, ← h2, a', b', Prod.mk.injEq]
      omega

lemma pellPow_mod3 (n : ℕ) :
    (n % 3 = 0 ∧ (pellPow n).2 % 3 = 0 ∧ (pellPow n).1 % 3 = if n % 6 = 0 then 1 else 2) ∨
    (n % 3 ≠ 0 ∧ (pellPow n).2 % 3 ≠ 0) := by
  induction n with
  | zero => left; simp [pellPow]
  | succ k ih =>
    have h6 : k % 6 = 0 ∨ k % 6 = 1 ∨ k % 6 = 2 ∨ k % 6 = 3 ∨ k % 6 = 4 ∨ k % 6 = 5 := by omega
    -- Compute (pellPow k mod 3) by 6-periodicity
    suffices hper : ((pellPow (k + 1)).1 % 3, (pellPow (k + 1)).2 % 3) =
        match (k + 1) % 6 with
        | 0 => (1, 0) | 1 => (2, 1) | 2 => (1, 1)
        | 3 => (2, 0) | 4 => (1, 2) | _ => (2, 2) by
      have hm : (k + 1) % 6 = 0 ∨ (k + 1) % 6 = 1 ∨ (k + 1) % 6 = 2 ∨
          (k + 1) % 6 = 3 ∨ (k + 1) % 6 = 4 ∨ (k + 1) % 6 = 5 := by omega
      rcases hm with h | h | h | h | h | h <;> simp [h] at hper <;> omega
    clear ih h6
    have step : ∀ m : ℕ, ((pellPow m).1 % 3, (pellPow m).2 % 3) =
        match m % 6 with
        | 0 => (1, 0) | 1 => (2, 1) | 2 => (1, 1)
        | 3 => (2, 0) | 4 => (1, 2) | _ => (2, 2) := by
      intro m; induction m with
      | zero => simp [pellPow]
      | succ j ihj =>
        have hj : j % 6 = 0 ∨ j % 6 = 1 ∨ j % 6 = 2 ∨ j % 6 = 3 ∨ j % 6 = 4 ∨ j % 6 = 5 := by
          omega
        rcases hj with h | h | h | h | h | h
        all_goals
          have hs : (j + 1) % 6 = ((j % 6) + 1) % 6 := Nat.add_mod j 1 6
          rw [h] at ihj hs; simp only [Prod.mk.injEq] at ihj
          norm_num at hs; rw [hs]; simp only [pellPow, Prod.mk.injEq]
          rcases ihj with ⟨ih1, ih2⟩
          have h1 : (2 * (pellPow j).1 + 3 * (pellPow j).2) % 3 =
              (2 * ((pellPow j).1 % 3)) % 3 := by
            rw [Int.add_mul_emod_self_left, Int.mul_emod]; norm_num
          have h2 : ((pellPow j).1 + 2 * (pellPow j).2) % 3 =
              ((pellPow j).1 % 3 + 2 * ((pellPow j).2 % 3)) % 3 := by
            rw [Int.add_emod, Int.mul_emod 2]; simp
          rw [h1, h2, ih1, ih2]; norm_num
    exact step (k + 1)

lemma gamma_pow_pell (m : ℕ) :
    (gamma0 ^ (m : ℤ)).1 =
      ((-1 : ℤ) ^ m * (pellPow (3 * m)).1, (-1 : ℤ) ^ m * (pellPow (3 * m)).2, 0, 0) := by
  induction m with
  | zero => simp [pellPow]; rfl
  | succ k ih =>
    rw [Nat.cast_succ, zpow_add_one]
    change qMul (gamma0 ^ (k : ℤ)).1 gamma0.1 = _
    rw [ih]
    have hstep : pellPow (3 * (k + 1)) =
        (26 * (pellPow (3 * k)).1 + 45 * (pellPow (3 * k)).2,
         15 * (pellPow (3 * k)).1 + 26 * (pellPow (3 * k)).2) := by
      rw [show 3 * (k + 1) = (3 * k) + 1 + 1 + 1 by ring]
      simp only [pellPow]; exact Prod.ext (by ring) (by ring)
    rw [hstep, pow_succ]; dsimp only [gamma0, qMul]
    exact Prod.ext (by ring) (Prod.ext (by ring) (Prod.ext (by ring) (by ring)))

lemma gamma_diag_mem_zpowers (q : Gamma) (hc : q.1.2.2.1 = 0) (hd : q.1.2.2.2 = 0) :
    ∃ k : ℤ, q = gamma0 ^ k := by
  rcases q with ⟨⟨a, b, c, d⟩, hn, ha, hb, _, _⟩
  dsimp at hc hd hn ha hb; subst c; subst d
  have hpell : a ^ 2 - 3 * b ^ 2 = 1 := by simp only [qNorm] at hn; linarith
  have ha0 : a ≠ 0 := by intro h; subst h; omega
  let sgn : ℤ := if 0 < a then 1 else -1
  let bsgn : ℤ := if 0 ≤ sgn * b then 1 else -1
  have ha' : 0 < sgn * a := by
    dsimp [sgn]; split_ifs with h; · omega
    · omega
  have hb' : 0 ≤ bsgn * (sgn * b) := by
    dsimp [bsgn]; split_ifs with h <;> linarith
  have hsgn2 : sgn ^ 2 = 1 := by dsimp [sgn]; split_ifs <;> norm_num
  have hbsgn2 : bsgn ^ 2 = 1 := by dsimp [bsgn]; split_ifs <;> norm_num
  have hp' : (sgn * a) ^ 2 - 3 * (bsgn * (sgn * b)) ^ 2 = 1 := by
    calc (sgn * a) ^ 2 - 3 * (bsgn * (sgn * b)) ^ 2
        = sgn ^ 2 * a ^ 2 - 3 * (bsgn ^ 2 * sgn ^ 2 * b ^ 2) := by ring
      _ = a ^ 2 - 3 * b ^ 2 := by rw [hsgn2, hbsgn2]; ring
      _ = 1 := hpell
  obtain ⟨n, hn_eq⟩ := pell_pos_classify _ _ hp' ha' hb'
  have h1 : sgn * a = (pellPow n).1 := congrArg Prod.fst hn_eq
  have h2 : bsgn * (sgn * b) = (pellPow n).2 := congrArg Prod.snd hn_eq
  have hpb3 : (pellPow n).2 % 3 = 0 := by
    rw [← h2]
    have : bsgn * sgn = 1 ∨ bsgn * sgn = -1 := by
      dsimp [bsgn, sgn]; split_ifs <;> simp
    rcases this with h | h
    · rw [show bsgn * (sgn * b) = (bsgn * sgn) * b by ring, h, one_mul]; exact hb
    · rw [show bsgn * (sgn * b) = (bsgn * sgn) * b by ring, h]; omega
  obtain ⟨hn3, _, hpa3⟩ := (pellPow_mod3 n).resolve_right (fun h => h.2 hpb3)
  let m : ℕ := n / 3
  have hnm : n = 3 * m := by omega
  have hsgn_eq : sgn = (-1 : ℤ) ^ m := by
    by_cases hev : Even m
    · obtain ⟨t, ht⟩ := hev
      have h6 : n % 6 = 0 := by omega
      rw [if_pos h6] at hpa3
      have : sgn = 1 := by
        dsimp [sgn] at h1 ⊢; split_ifs at h1 ⊢ with h <;> [rfl; omega]
      rw [this, Even.neg_one_pow ⟨t, ht⟩]
    · rw [Nat.not_even_iff_odd] at hev
      obtain ⟨t, ht⟩ := hev
      have h6 : n % 6 ≠ 0 := by omega
      rw [if_neg h6] at hpa3
      have : sgn = -1 := by
        dsimp [sgn] at h1 ⊢; split_ifs at h1 ⊢ with h <;> [omega; rfl]
      rw [this, Odd.neg_one_pow ⟨t, ht⟩]
  have ha_val : a = (-1 : ℤ) ^ m * (pellPow (3 * m)).1 := by
    rw [← hnm, ← h1, ← hsgn_eq, ← mul_assoc, ← sq, hsgn2, one_mul]
  have hb_val : b = bsgn * ((-1 : ℤ) ^ m * (pellPow (3 * m)).2) := by
    rw [← hnm, ← h2, ← hsgn_eq]
    calc b = bsgn ^ 2 * sgn ^ 2 * b := by rw [hbsgn2, hsgn2]; ring
      _ = bsgn * (sgn * (bsgn * (sgn * b))) := by ring
  have hbsgn_cases : bsgn = 1 ∨ bsgn = -1 := by dsimp [bsgn]; split_ifs <;> simp
  rcases hbsgn_cases with hbs | hbs
  · refine ⟨(m : ℤ), Subtype.ext ?_⟩
    change (a, b, 0, 0) = (gamma0 ^ (m : ℤ)).1
    rw [gamma_pow_pell, ha_val, hb_val, hbs, one_mul]
  · refine ⟨-(m : ℤ), Subtype.ext ?_⟩
    rw [zpow_neg]
    change (a, b, 0, 0) = qConj (gamma0 ^ (m : ℤ)).1
    rw [gamma_pow_pell, qConj, ha_val, hb_val, hbs]; simp

/-- Off-diagonal separation: any `q in Gamma` outside `<gamma0>` moves the imaginary axis by `> 4`. -/
lemma gamma_offdiag_cosh_ge (q : Gamma) (hnd : q.1.2.2.1 ≠ 0 ∨ q.1.2.2.2 ≠ 0)
    {y₁ y₂ : ℝ} (hy₁ : 0 < y₁) (hy₂ : 0 < y₂) :
    89 ≤ hypCosh (gAct q ⟨(0, y₁), hy₁⟩) ⟨(0, y₂), hy₂⟩ := by
  set g := gammaSL2 q
  have hformula : hypCosh (mob g ⟨(0, y₁), hy₁⟩) ⟨(0, y₂), hy₂⟩ =
      (g.a ^ 2 * y₁ ^ 2 + g.b ^ 2 + g.c ^ 2 * y₁ ^ 2 * y₂ ^ 2 + g.d ^ 2 * y₂ ^ 2) /
        (2 * y₁ * y₂) := by
    have hd : mobDen g (0, y₁) ≠ 0 := ne_of_gt (mobDen_pos g (show 0 < y₁ from hy₁))
    have h1 : y₁ ≠ 0 := ne_of_gt hy₁
    have h2 : y₂ ≠ 0 := ne_of_gt hy₂
    unfold hypCosh mob mobRaw; dsimp
    field_simp [hd, h1, h2]
    unfold mobDen; dsimp
    linear_combination -(y₁ ^ 2 * (g.a * g.d - g.b * g.c + 1)) * g.det_eq
  have hamgm : |g.a * g.d| + |g.b * g.c| ≤
      (g.a ^ 2 * y₁ ^ 2 + g.b ^ 2 + g.c ^ 2 * y₁ ^ 2 * y₂ ^ 2 + g.d ^ 2 * y₂ ^ 2) /
        (2 * y₁ * y₂) := by
    rw [le_div_iff₀ (by positivity)]
    have h1 : 2 * (|g.a * g.d| * (y₁ * y₂)) ≤ g.a ^ 2 * y₁ ^ 2 + g.d ^ 2 * y₂ ^ 2 := by
      have : 0 ≤ (|g.a| * y₁ - |g.d| * y₂) ^ 2 := sq_nonneg _
      rw [abs_mul]; nlinarith [sq_abs g.a, sq_abs g.d]
    have h2 : 2 * (|g.b * g.c| * (y₁ * y₂)) ≤ g.b ^ 2 + g.c ^ 2 * y₁ ^ 2 * y₂ ^ 2 := by
      rw [abs_mul]
      calc 2 * ((|g.b| * |g.c|) * (y₁ * y₂))
          = g.b ^ 2 + g.c ^ 2 * y₁ ^ 2 * y₂ ^ 2 - (|g.b| - |g.c| * (y₁ * y₂)) ^ 2 := by
            have hb2 := sq_abs g.b; have hc2 := sq_abs g.c
            linear_combination hb2 + (y₁ ^ 2 * y₂ ^ 2) * hc2
        _ ≤ g.b ^ 2 + g.c ^ 2 * y₁ ^ 2 * y₂ ^ 2 := sub_le_self _ (sq_nonneg _)
    linarith
  have hbc_val : g.b * g.c = 5 * ((q.1.2.2.1 : ℝ) ^ 2 - 3 * (q.1.2.2.2 : ℝ) ^ 2) := by
    change qMatB q.1 * qMatC q.1 = _
    have h3 : Real.sqrt 3 ^ 2 = 3 := Real.sq_sqrt (by norm_num)
    have h5 : Real.sqrt 5 ^ 2 = 5 := Real.sq_sqrt (by norm_num)
    unfold qMatB qMatC
    linear_combination -5 * (q.1.2.2.2 : ℝ) ^ 2 * h3 +
      ((q.1.2.2.1 : ℝ) ^ 2 - Real.sqrt 3 ^ 2 * (q.1.2.2.2 : ℝ) ^ 2) * h5
  have hc3 := q.2.2.2.1; have hd3 := q.2.2.2.2
  obtain ⟨c', hc'⟩ : ∃ k, q.1.2.2.1 = 3 * k := ⟨q.1.2.2.1 / 3, by omega⟩
  obtain ⟨d', hd'⟩ : ∃ k, q.1.2.2.2 = 3 * k := ⟨q.1.2.2.2 / 3, by omega⟩
  have hnz : c' ^ 2 - 3 * d' ^ 2 ≠ 0 := by
    intro h0
    have hq0 : qNorm (c', d', 0, 0) = 0 := by simp [qNorm, h0]
    have := (qNorm_eq_zero_iff (c', d', 0, 0)).mp hq0
    simp only [Prod.mk.injEq] at this
    rcases this with ⟨rfl, rfl, _, _⟩
    simp at hc' hd'; rcases hnd with h | h <;> exact h (by assumption)
  have h1 : (1 : ℝ) ≤ |(c' ^ 2 - 3 * d' ^ 2 : ℝ)| := by exact_mod_cast Int.one_le_abs hnz
  have hbc45 : 45 ≤ |g.b * g.c| := by
    rw [hbc_val, hc', hd']; push_cast
    rw [show (5 : ℝ) * ((3 * (c' : ℝ)) ^ 2 - 3 * (3 * (d' : ℝ)) ^ 2) =
        45 * ((c' : ℝ) ^ 2 - 3 * (d' : ℝ) ^ 2) by ring, abs_mul]
    norm_num; linarith
  have had44 : 44 ≤ |g.a * g.d| := by
    have : g.a * g.d = 1 + g.b * g.c := by linarith [g.det_eq]
    rw [this]
    have h1 : |g.b * g.c| ≤ |1 + g.b * g.c| + |(-1 : ℝ)| := by
      simpa using abs_add_le (1 + g.b * g.c) (-1 : ℝ)
    have h3 : |(-1 : ℝ)| = 1 := by norm_num
    linarith
  rw [gAct, hformula]; linarith

lemma cosh_four_lt : Real.cosh 4 < 89 := by
  rw [Real.cosh_eq]
  have he : Real.exp 1 < 3 := by
    have h6 : (5 / 6 : ℝ) ^ 6 ≤ Real.exp (-1) := by
      calc (5 / 6 : ℝ) ^ 6 ≤ Real.exp (-(1 / 6 : ℝ)) ^ 6 := by
            gcongr; linarith [Real.add_one_le_exp (-(1 / 6 : ℝ))]
        _ = Real.exp (-1) := by rw [← Real.exp_nat_mul]; norm_num
    have hmul : Real.exp 1 * Real.exp (-1) = 1 := by rw [← Real.exp_add]; simp
    nlinarith [Real.exp_pos 1]
  have h4 : Real.exp 4 < 81 := by
    rw [show (4 : ℝ) = (4 : ℕ) * 1 by norm_num, Real.exp_nat_mul]
    exact (pow_lt_pow_left₀ he (le_of_lt (Real.exp_pos 1)) (by norm_num)).trans_eq (by norm_num)
  have hn4 : Real.exp (-4) ≤ 1 := Real.exp_le_one_iff.mpr (by norm_num)
  linarith

lemma gamma_offdiag_dist_gt_four (q : Gamma) (hnd : ∀ k : ℤ, q ≠ gamma0 ^ k)
    {y₁ y₂ : ℝ} (hy₁ : 0 < y₁) (hy₂ : 0 < y₂) :
    4 < hypDist (gAct q ⟨(0, y₁), hy₁⟩) ⟨(0, y₂), hy₂⟩ := by
  have hcd : q.1.2.2.1 ≠ 0 ∨ q.1.2.2.2 ≠ 0 := by
    by_contra h; push Not at h
    obtain ⟨k, hk⟩ := gamma_diag_mem_zpowers q h.1 h.2
    exact hnd k hk
  have hc : Real.cosh 4 < Real.cosh (hypDist (gAct q ⟨(0, y₁), hy₁⟩) ⟨(0, y₂), hy₂⟩) := by
    rw [cosh_hypDist]; exact cosh_four_lt.trans_le (gamma_offdiag_cosh_ge q hcd hy₁ hy₂)
  have habs := Real.cosh_lt_cosh.mp hc
  rwa [abs_of_nonneg (by norm_num), abs_of_nonneg (hypDist_nonneg _ _)] at habs

/-- Global orientation-preserving Fermi diffeomorphism `fermiRaw : R x R -> UHP`. -/
noncomputable def fermiRaw (u : ℝ × ℝ) : ℝ × ℝ :=
  (Real.exp u.2 * Real.tanh u.1, Real.exp u.2 / Real.cosh u.1)

noncomputable def fermiInv (z : ℝ × ℝ) : ℝ × ℝ :=
  (Real.arsinh (z.1 / z.2), (1 / 2) * Real.log (z.1 ^ 2 + z.2 ^ 2))

lemma fermiRaw_snd_pos (u : ℝ × ℝ) : 0 < (fermiRaw u).2 :=
  div_pos (Real.exp_pos u.2) (Real.cosh_pos u.1)

noncomputable def fermi (u : ℝ × ℝ) : UHP := ⟨fermiRaw u, fermiRaw_snd_pos u⟩

lemma fermi_zero : fermi (0, 0) = iPt := by ext <;> simp [fermi, fermiRaw, iPt]

lemma fermiInv_fermiRaw (u : ℝ × ℝ) : fermiInv (fermiRaw u) = u := by
  have hc : Real.cosh u.1 ≠ 0 := ne_of_gt (Real.cosh_pos u.1)
  have he : Real.exp u.2 ≠ 0 := ne_of_gt (Real.exp_pos u.2)
  have hcs := Real.cosh_sq_sub_sinh_sq u.1
  ext
  · simp only [fermiInv, fermiRaw, Real.tanh_eq_sinh_div_cosh]
    rw [show Real.exp u.2 * (Real.sinh u.1 / Real.cosh u.1) / (Real.exp u.2 / Real.cosh u.1) =
        Real.sinh u.1 by field_simp]
    exact Real.arsinh_sinh u.1
  · simp only [fermiInv, fermiRaw, Real.tanh_eq_sinh_div_cosh]
    have hsq : (Real.exp u.2 * (Real.sinh u.1 / Real.cosh u.1)) ^ 2 +
        (Real.exp u.2 / Real.cosh u.1) ^ 2 = Real.exp (2 * u.2) := by
      rw [show (2 : ℝ) * u.2 = (2 : ℕ) * u.2 by norm_num, Real.exp_nat_mul]
      field_simp; nlinarith
    rw [hsq, Real.log_exp]; ring

lemma fermiRaw_fermiInv {z : ℝ × ℝ} (hz : 0 < z.2) : fermiRaw (fermiInv z) = z := by
  have hr : 0 < z.1 ^ 2 + z.2 ^ 2 := by positivity
  have hs : 0 < Real.sqrt (z.1 ^ 2 + z.2 ^ 2) := Real.sqrt_pos.mpr hr
  have hexp : Real.exp ((1 / 2) * Real.log (z.1 ^ 2 + z.2 ^ 2)) =
      Real.sqrt (z.1 ^ 2 + z.2 ^ 2) := by
    rw [Real.sqrt_eq_rpow, Real.rpow_def_of_pos hr]; ring_nf
  have hcosh : Real.cosh (Real.arsinh (z.1 / z.2)) = Real.sqrt (z.1 ^ 2 + z.2 ^ 2) / z.2 := by
    rw [Real.cosh_arsinh, show 1 + (z.1 / z.2) ^ 2 = (z.1 ^ 2 + z.2 ^ 2) / z.2 ^ 2 by
      have : z.2 ≠ 0 := ne_of_gt hz; field_simp; ring,
      Real.sqrt_div (le_of_lt hr), Real.sqrt_sq (le_of_lt hz)]
  have hy : z.2 ≠ 0 := ne_of_gt hz
  have hsne : Real.sqrt (z.1 ^ 2 + z.2 ^ 2) ≠ 0 := ne_of_gt hs
  ext
  · simp only [fermiRaw, fermiInv, Real.tanh_eq_sinh_div_cosh, Real.sinh_arsinh, hexp, hcosh]
    field_simp
  · simp only [fermiRaw, fermiInv, hexp, hcosh]
    field_simp

lemma contDiff_fermiRaw : ContDiff ℝ (⊤ : ℕ∞) fermiRaw := by
  have hsinh : ContDiff ℝ (⊤ : ℕ∞) (fun u : ℝ × ℝ => Real.sinh u.1) :=
    Real.contDiff_sinh.comp contDiff_fst
  have hcosh : ContDiff ℝ (⊤ : ℕ∞) (fun u : ℝ × ℝ => Real.cosh u.1) :=
    Real.contDiff_cosh.comp contDiff_fst
  have hexp : ContDiff ℝ (⊤ : ℕ∞) (fun u : ℝ × ℝ => Real.exp u.2) :=
    Real.contDiff_exp.comp contDiff_snd
  have hc0 : ∀ u : ℝ × ℝ, Real.cosh u.1 ≠ 0 := fun u => ne_of_gt (Real.cosh_pos u.1)
  have heq : fermiRaw = fun u => (Real.exp u.2 * (Real.sinh u.1 / Real.cosh u.1),
      Real.exp u.2 / Real.cosh u.1) := by
    ext u <;> simp [fermiRaw, Real.tanh_eq_sinh_div_cosh]
  rw [heq]
  exact (hexp.mul (hsinh.div hcosh hc0)).prodMk (hexp.div hcosh hc0)

lemma contDiffOn_fermiInv : ContDiffOn ℝ (⊤ : ℕ∞) fermiInv uhpOpen := by
  intro z hz
  have hy : z.2 ≠ 0 := ne_of_gt hz
  have hr : z.1 ^ 2 + z.2 ^ 2 ≠ 0 := ne_of_gt (by positivity)
  refine (ContDiffAt.prodMk ?_ ?_).contDiffWithinAt
  · exact Real.contDiff_arsinh.contDiffAt.comp z
      (contDiffAt_fst.div contDiffAt_snd hy)
  · exact contDiffAt_const.mul
      (ContDiffAt.log ((contDiffAt_fst.pow 2).add (contDiffAt_snd.pow 2)) hr)

noncomputable def fermiDerivCLM (u : ℝ × ℝ) : (ℝ × ℝ) →L[ℝ] (ℝ × ℝ) :=
  let e := Real.exp u.2
  let c := Real.cosh u.1
  let s := Real.sinh u.1
  ((e / c ^ 2) • ContinuousLinearMap.fst ℝ ℝ ℝ +
    (e * s / c) • ContinuousLinearMap.snd ℝ ℝ ℝ).prod
  ((-e * s / c ^ 2) • ContinuousLinearMap.fst ℝ ℝ ℝ +
    (e / c) • ContinuousLinearMap.snd ℝ ℝ ℝ)

lemma hasFDerivAt_fermiRaw (u : ℝ × ℝ) : HasFDerivAt fermiRaw (fermiDerivCLM u) u := by
  have hc : Real.cosh u.1 ≠ 0 := ne_of_gt (Real.cosh_pos u.1)
  have h1 : HasFDerivAt (fun v : ℝ × ℝ => v.1) (ContinuousLinearMap.fst ℝ ℝ ℝ) u :=
    hasFDerivAt_fst
  have h2 : HasFDerivAt (fun v : ℝ × ℝ => v.2) (ContinuousLinearMap.snd ℝ ℝ ℝ) u :=
    hasFDerivAt_snd
  have hs : HasFDerivAt (fun v : ℝ × ℝ => Real.sinh v.1)
      (Real.cosh u.1 • ContinuousLinearMap.fst ℝ ℝ ℝ) u :=
    (Real.hasDerivAt_sinh u.1).comp_hasFDerivAt u h1
  have hco : HasFDerivAt (fun v : ℝ × ℝ => Real.cosh v.1)
      (Real.sinh u.1 • ContinuousLinearMap.fst ℝ ℝ ℝ) u :=
    (Real.hasDerivAt_cosh u.1).comp_hasFDerivAt u h1
  have he : HasFDerivAt (fun v : ℝ × ℝ => Real.exp v.2)
      (Real.exp u.2 • ContinuousLinearMap.snd ℝ ℝ ℝ) u :=
    (Real.hasDerivAt_exp u.2).comp_hasFDerivAt u h2
  have heq : fermiRaw = fun v => (Real.exp v.2 * (Real.sinh v.1 / Real.cosh v.1),
      Real.exp v.2 / Real.cosh v.1) := by
    ext v <;> simp [fermiRaw, Real.tanh_eq_sinh_div_cosh]
  rw [heq]
  have hcinv : HasFDerivAt (fun v : ℝ × ℝ => (Real.cosh v.1)⁻¹)
      ((-(Real.cosh u.1 ^ 2)⁻¹) • (Real.sinh u.1 • ContinuousLinearMap.fst ℝ ℝ ℝ)) u :=
    (hasDerivAt_inv hc).comp_hasFDerivAt u hco
  have hsc := hs.mul hcinv
  have hec := he.mul hcinv
  change HasFDerivAt (fun v : ℝ × ℝ => Real.sinh v.1 * (Real.cosh v.1)⁻¹) _ u at hsc
  change HasFDerivAt (fun v : ℝ × ℝ => Real.exp v.2 * (Real.cosh v.1)⁻¹) _ u at hec
  simp only [← div_eq_mul_inv] at hsc hec
  refine ((he.mul hsc).prodMk hec).congr_fderiv (ContinuousLinearMap.ext fun v => ?_)
  have hcs := Real.cosh_sq_sub_sinh_sq u.1
  have hsc2 : Real.sinh u.1 ^ 2 = Real.cosh u.1 ^ 2 - 1 := by linarith
  apply Prod.ext
  · simp [fermiDerivCLM]; field_simp [hc]; rw [hsc2]; ring
  · simp [fermiDerivCLM]; field_simp [hc]

lemma fermiDerivCLM_det (u : ℝ × ℝ) :
    LinearMap.det (fermiDerivCLM u).toLinearMap = Real.exp (2 * u.2) / Real.cosh u.1 := by
  have hc : Real.cosh u.1 ≠ 0 := ne_of_gt (Real.cosh_pos u.1)
  have hcs := Real.cosh_sq_sub_sinh_sq u.1
  rw [det_linearMap_prod
    (Real.exp u.2 / Real.cosh u.1 ^ 2)
    (Real.exp u.2 * Real.sinh u.1 / Real.cosh u.1)
    (-Real.exp u.2 * Real.sinh u.1 / Real.cosh u.1 ^ 2)
    (Real.exp u.2 / Real.cosh u.1)
    (fermiDerivCLM u) (by simp [fermiDerivCLM]) (by simp [fermiDerivCLM])]
  rw [show (2 : ℝ) * u.2 = (2 : ℕ) * u.2 by norm_num, Real.exp_nat_mul]
  field_simp [hc]
  have hsc : Real.sinh u.1 ^ 2 = Real.cosh u.1 ^ 2 - 1 := by linarith
  rw [hsc]; ring

lemma fermiDerivCLM_pullback (u ξ : ℝ × ℝ) :
    ((fermiDerivCLM u ξ).1 ^ 2 + (fermiDerivCLM u ξ).2 ^ 2) / (fermiRaw u).2 ^ 2 =
      ξ.1 ^ 2 + Real.cosh u.1 ^ 2 * ξ.2 ^ 2 := by
  have hc : Real.cosh u.1 ≠ 0 := ne_of_gt (Real.cosh_pos u.1)
  have he : Real.exp u.2 ≠ 0 := ne_of_gt (Real.exp_pos u.2)
  have hcs := Real.cosh_sq_sub_sinh_sq u.1
  simp only [fermiDerivCLM, fermiRaw, ContinuousLinearMap.prod_apply,
    add_apply, smul_apply,
    ContinuousLinearMap.coe_fst', ContinuousLinearMap.coe_snd', smul_eq_mul]
  field_simp [hc, he]
  linear_combination -(ξ.1 ^ 2 + Real.cosh u.1 ^ 2 * ξ.2 ^ 2) * hcs

lemma hypDist_fermi_axis (r s : ℝ) : hypDist (fermi (r, s)) (fermi (0, s)) = |r| := by
  have hc : Real.cosh r ≠ 0 := ne_of_gt (Real.cosh_pos r)
  have he : Real.exp s ≠ 0 := ne_of_gt (Real.exp_pos s)
  have hcs := Real.cosh_sq_sub_sinh_sq r
  have hcosh : hypCosh (fermi (r, s)) (fermi (0, s)) = Real.cosh |r| := by
    rw [Real.cosh_abs]
    unfold hypCosh fermi fermiRaw
    simp only [Real.tanh_eq_sinh_div_cosh, Real.cosh_zero, div_one]
    have hsc2 : Real.sinh r ^ 2 = Real.cosh r ^ 2 - 1 := by linarith
    simp only [Real.sinh_zero, mul_zero, sub_zero]
    field_simp [hc, he]; rw [hsc2]; ring
  rw [hypDist, hcosh, Real.arcosh_cosh (abs_nonneg r)]

lemma fermi_shift_zpow (k : ℤ) (u : ℝ × ℝ) :
    fermi (u.1, u.2 + k * L0) = gAct (gamma0 ^ k) (fermi u) := by
  rw [gAct_gamma0_zpow]
  ext <;> simp [fermi, fermiRaw, Real.exp_add] <;> ring

lemma fermiInv_shift_zpow (k : ℤ) (z : UHP) :
    fermiInv (gAct (gamma0 ^ k) z).1 = ((fermiInv z.1).1, (fermiInv z.1).2 + k * L0) := by
  have hz : z = fermi (fermiInv z.1) := Subtype.ext (fermiRaw_fermiInv z.2).symm
  conv_lhs => rw [hz, ← fermi_shift_zpow, fermi, fermiInv_fermiRaw]

/-- Fundamental collar separation lemma: if `|r_1| < 2`, `|r_2| < 2`, and
`gAct q (fermi (r_1, s_1)) = fermi (r_2, s_2)`, then `q = gamma0 ^ k`, `r_1 = r_2`, and
`s_2 = s_1 + k * L0`. -/
lemma collar_orbit_eq {q : Gamma} {u₁ u₂ : ℝ × ℝ} (h1 : |u₁.1| < 2) (h2 : |u₂.1| < 2)
    (heq : gAct q (fermi u₁) = fermi u₂) :
    ∃ k : ℤ, q = gamma0 ^ k ∧ u₂.1 = u₁.1 ∧ u₂.2 = u₁.2 + k * L0 := by
  have hk : ∃ k : ℤ, q = gamma0 ^ k := by
    by_contra hnd; push Not at hnd
    have h4 : 4 < hypDist (gAct q (fermi (0, u₁.2))) (fermi (0, u₂.2)) := by
      have hf0 : ∀ s : ℝ, fermi (0, s) = ⟨(0, Real.exp s), Real.exp_pos s⟩ := fun s => by
        ext <;> simp [fermi, fermiRaw]
      rw [hf0 u₁.2, hf0 u₂.2]
      exact gamma_offdiag_dist_gt_four q hnd (Real.exp_pos u₁.2) (Real.exp_pos u₂.2)
    have htri : hypDist (gAct q (fermi (0, u₁.2))) (fermi (0, u₂.2)) ≤ |u₁.1| + |u₂.1| := by
      calc hypDist (gAct q (fermi (0, u₁.2))) (fermi (0, u₂.2))
          ≤ hypDist (gAct q (fermi (0, u₁.2))) (gAct q (fermi u₁)) +
              hypDist (gAct q (fermi u₁)) (fermi (0, u₂.2)) := hypDist_triangle _ _ _
        _ = hypDist (fermi u₁) (fermi (0, u₁.2)) + hypDist (fermi u₂) (fermi (0, u₂.2)) := by
            rw [hypDist_gAct, hypDist_comm (fermi (0, u₁.2)), heq]
        _ = |u₁.1| + |u₂.1| := by rw [hypDist_fermi_axis, hypDist_fermi_axis]
    linarith
  obtain ⟨k, rfl⟩ := hk
  rw [← fermi_shift_zpow] at heq
  have hinj : (u₁.1, u₁.2 + k * L0) = u₂ := by
    have := congrArg (fun w : UHP => fermiInv w.1) heq
    simpa [fermi, fermiInv_fermiRaw] using this
  exact ⟨k, rfl, (Prod.mk.inj hinj).1.symm, (Prod.mk.inj hinj).2.symm⟩

/-! #### Section 4: Quotient surface `Surf`, universal cover, and smooth oriented atlases -/

def gammaSetoid : Setoid UHP where
  r z w := ∃ q : Gamma, gAct q z = w
  iseqv :=
    ⟨fun z => ⟨1, gAct_one z⟩,
     fun ⟨q, hq⟩ => ⟨q⁻¹, by rw [← hq, gAct_inv_left]⟩,
     fun ⟨q₁, h₁⟩ ⟨q₂, h₂⟩ => ⟨q₂ * q₁, by rw [gAct_mul, h₁, h₂]⟩⟩

abbrev Surf : Type := Quotient gammaSetoid

def surfPi : UHP → Surf := Quotient.mk gammaSetoid

lemma continuous_surfPi : Continuous surfPi := continuous_quotient_mk'

lemma surjective_surfPi : Function.Surjective surfPi := Quotient.mk_surjective

lemma surfPi_eq_iff {z w : UHP} : surfPi z = surfPi w ↔ ∃ q : Gamma, gAct q z = w :=
  Quotient.eq

lemma surfPi_gAct (q : Gamma) (z : UHP) : surfPi (gAct q z) = surfPi z :=
  surfPi_eq_iff.mpr ⟨q⁻¹, gAct_inv_left q z⟩

lemma preimage_image_surfPi (U : Set UHP) : surfPi ⁻¹' (surfPi '' U) = ⋃ q : Gamma, gAct q '' U := by
  ext z; simp only [mem_preimage, mem_image, surfPi_eq_iff, mem_iUnion]
  refine ⟨?_, ?_⟩
  · rintro ⟨w, hw, q, rfl⟩; exact ⟨q, w, hw, rfl⟩
  · rintro ⟨q, w, hw, rfl⟩; exact ⟨w, hw, q, rfl⟩

lemma isOpenMap_surfPi : IsOpenMap surfPi := by
  intro U hU
  change IsOpen (surfPi ⁻¹' (surfPi '' U)); rw [preimage_image_surfPi]
  refine isOpen_iUnion fun q => ?_
  have heq : gAct q '' U = gAct q⁻¹ ⁻¹' U := by
    ext z; simp only [mem_image, mem_preimage]
    exact ⟨by rintro ⟨w, hw, rfl⟩; rw [gAct_inv_left]; exact hw,
           fun hz => ⟨gAct q⁻¹ z, hz, gAct_inv_right q z⟩⟩
  rw [heq]; exact hU.preimage (continuous_mob (gammaSL2 q⁻¹))

instance instConnectedSurf : ConnectedSpace Surf where
  isPreconnected_univ := by
    rw [← surjective_surfPi.range_eq]
    exact isPreconnected_range continuous_surfPi
  toNonempty := ⟨surfPi iPt⟩

instance instCompactSurf : CompactSpace Surf := by
  refine ⟨?_⟩
  have hcov : surfPi '' fundCompact = univ := by
    ext p; simp only [mem_image, mem_univ, iff_true]
    obtain ⟨z, rfl⟩ := surjective_surfPi p
    obtain ⟨u, hu⟩ := exists_gAct_mem_fundCompact z
    exact ⟨gAct u z, hu, surfPi_gAct u z⟩
  rw [← hcov]
  exact isCompact_fundCompact.image continuous_surfPi

instance instT2Surf : T2Space Surf := by
  refine ⟨fun p₁ p₂ hne => ?_⟩
  obtain ⟨z₁, rfl⟩ := surjective_surfPi p₁
  obtain ⟨z₂, rfl⟩ := surjective_surfPi p₂
  have horb : ∀ q : Gamma, gAct q z₁ ≠ z₂ := fun q hq => hne (surfPi_eq_iff.mpr ⟨q, hq⟩)
  obtain ⟨δ, hδ, hdisj⟩ := exists_sep_radius z₁ z₂ horb
  refine ⟨surfPi '' hypBall z₁ δ, surfPi '' hypBall z₂ δ,
    isOpenMap_surfPi _ (isOpen_hypBall z₁ δ), isOpenMap_surfPi _ (isOpen_hypBall z₂ δ),
    ⟨z₁, mem_hypBall_self z₁ hδ, rfl⟩, ⟨z₂, mem_hypBall_self z₂ hδ, rfl⟩,
    Set.disjoint_left.mpr ?_⟩
  rintro _ ⟨w₁, hw₁, rfl⟩ ⟨w₂, hw₂, heq⟩
  obtain ⟨q, rfl⟩ := surfPi_eq_iff.mp heq.symm
  have hqw : gAct q w₁ ∈ hypBall (gAct q z₁) δ := by
    change hypDist (gAct q z₁) (gAct q w₁) < δ; rwa [hypDist_gAct]
  exact Set.disjoint_left.mp (hdisj q) hw₂ hqw

instance instSecondCountableSurf : SecondCountableTopology Surf := by
  obtain ⟨B, hBcnt, _, hBbasis⟩ := TopologicalSpace.exists_countable_basis UHP
  refine ⟨⟨(fun U => surfPi '' U) '' B, hBcnt.image _,
    (TopologicalSpace.isTopologicalBasis_of_isOpen_of_nhds ?_ ?_).eq_generateFrom⟩⟩
  · rintro _ ⟨U, hU, rfl⟩; exact isOpenMap_surfPi U (hBbasis.isOpen hU)
  · intro p V hp hV
    obtain ⟨z, rfl⟩ := surjective_surfPi p
    obtain ⟨U, hUB, hzU, hUV⟩ := hBbasis.exists_subset_of_mem_open hp (hV.preimage continuous_surfPi)
    exact ⟨surfPi '' U, ⟨U, hUB, rfl⟩, ⟨z, hzU, rfl⟩, image_subset_iff.mpr hUV⟩

instance instMeasurableSurf : MeasurableSpace Surf := borel Surf
instance instBorelSurf : BorelSpace Surf := ⟨rfl⟩

lemma injOn_surfPi_hypBall (z : UHP) {r : ℝ} (hr : r ≤ injRad z) :
    InjOn surfPi (hypBall z r) := by
  intro w₁ hw₁ w₂ hw₂ heq
  obtain ⟨q, rfl⟩ := surfPi_eq_iff.mp heq
  by_cases hq : q = 1
  · subst hq; exact (gAct_one w₁).symm
  · exfalso
    have h1 : gAct q w₁ ∈ hypBall z (injRad z) := lt_of_lt_of_le hw₂ hr
    have h2 : gAct q w₁ ∈ hypBall (gAct q z) (injRad z) := by
      change hypDist (gAct q z) (gAct q w₁) < injRad z
      rw [hypDist_gAct]; exact lt_of_lt_of_le hw₁ hr
    exact Set.disjoint_left.mp (injRad_disjoint z hq) h1 h2

/-- Local inverse of `surfPi` on `surfPi '' hypBall z r` (`0 < r <= injRad z`). -/
noncomputable def surfPiLocInv (z : UHP) (r : ℝ) (p : Surf) : UHP :=
  if hp : p ∈ surfPi '' hypBall z r then Classical.choose hp else z

lemma surfPiLocInv_mem (z : UHP) {r : ℝ} {p : Surf} (hp : p ∈ surfPi '' hypBall z r) :
    surfPiLocInv z r p ∈ hypBall z r ∧ surfPi (surfPiLocInv z r p) = p := by
  simp only [surfPiLocInv, dif_pos hp]
  exact Classical.choose_spec hp

lemma surfPiLocInv_surfPi (z : UHP) {r : ℝ} (hr : r ≤ injRad z) {w : UHP} (hw : w ∈ hypBall z r) :
    surfPiLocInv z r (surfPi w) = w := by
  have hp : surfPi w ∈ surfPi '' hypBall z r := ⟨w, hw, rfl⟩
  obtain ⟨hm, heq⟩ := surfPiLocInv_mem z hp
  exact injOn_surfPi_hypBall z hr hm hw heq

lemma surfPiLocInv_gAct (z : UHP) {r : ℝ} (hr : r ≤ injRad z) (q : Gamma) {w : UHP}
    (hw : gAct q w ∈ hypBall z r) : surfPiLocInv z r (surfPi w) = gAct q w := by
  rw [← surfPi_gAct q w]; exact surfPiLocInv_surfPi z hr hw

lemma continuousOn_surfPiLocInv (z : UHP) {r : ℝ} (hr : r ≤ injRad z) :
    ContinuousOn (surfPiLocInv z r) (surfPi '' hypBall z r) := by
  rw [continuousOn_open_iff (isOpenMap_surfPi _ (isOpen_hypBall z r))]
  intro V hV
  have heq : surfPi '' hypBall z r ∩ surfPiLocInv z r ⁻¹' V = surfPi '' (hypBall z r ∩ V) := by
    ext p; simp only [mem_inter_iff, mem_preimage, mem_image]
    refine ⟨?_, ?_⟩
    · rintro ⟨hp, hV'⟩
      obtain ⟨hm, he⟩ := surfPiLocInv_mem z hp
      exact ⟨surfPiLocInv z r p, ⟨hm, hV'⟩, he⟩
    · rintro ⟨w, ⟨hw, hwV⟩, rfl⟩
      exact ⟨⟨w, hw, rfl⟩, by rwa [surfPiLocInv_surfPi z hr hw]⟩
  rw [heq]
  exact isOpenMap_surfPi _ ((isOpen_hypBall z r).inter hV)

lemma isCoveringMap_surfPi : IsCoveringMap surfPi := by
  intro p
  obtain ⟨z, rfl⟩ := surjective_surfPi p
  let r := injRad z
  have hr : 0 < r := injRad_pos z
  let _ : TopologicalSpace Gamma := ⊥
  have : DiscreteTopology Gamma := ⟨rfl⟩
  let base : Set Surf := surfPi '' hypBall z r
  have hbase_open : IsOpen base := isOpenMap_surfPi _ (isOpen_hypBall z r)
  let src : Set UHP := surfPi ⁻¹' base
  have hsrc_eq : src = ⋃ q : Gamma, hypBall (gAct q z) r := by
    dsimp [src, base]; rw [preimage_image_surfPi]
    ext w; simp only [mem_iUnion]
    exact exists_congr fun q => by
      change w ∈ mob (gammaSL2 q) '' hypBall z r ↔ w ∈ hypBall (mob (gammaSL2 q) z) r
      rw [mob_image_hypBall]
  have hq_uniq : ∀ {q₁ q₂ : Gamma} {w : UHP},
      w ∈ hypBall (gAct q₁ z) r → w ∈ hypBall (gAct q₂ z) r → q₁ = q₂ := by
    intro q₁ q₂ w h1 h2
    by_contra hne
    have hq : q₁⁻¹ * q₂ ≠ 1 := fun h => hne (inv_mul_eq_one.mp h)
    have h1' : gAct q₁⁻¹ w ∈ hypBall z r := by
      change hypDist z (gAct q₁⁻¹ w) < r
      rwa [← hypDist_gAct q₁, gAct_inv_right]
    have h2' : gAct q₁⁻¹ w ∈ hypBall (gAct (q₁⁻¹ * q₂) z) r := by
      change hypDist (gAct (q₁⁻¹ * q₂) z) (gAct q₁⁻¹ w) < r
      rwa [gAct_mul, hypDist_gAct]
    exact Set.disjoint_left.mp (injRad_disjoint z hq) h1' h2'
  let fibIdx : UHP → Gamma := fun w =>
    if hw : ∃ q : Gamma, w ∈ hypBall (gAct q z) r then Classical.choose hw else 1
  have hfib_eq : ∀ (q : Gamma) {w : UHP}, w ∈ hypBall (gAct q z) r → fibIdx w = q := by
    intro q w hw
    have hex : ∃ q' : Gamma, w ∈ hypBall (gAct q' z) r := ⟨q, hw⟩
    simp only [fibIdx, dif_pos hex]
    exact hq_uniq (Classical.choose_spec hex) hw
  let e : Bundle.Trivialization Gamma surfPi :=
    { toFun := fun w => (surfPi w, fibIdx w)
      invFun := fun qx => gAct qx.2 (surfPiLocInv z r qx.1)
      source := src
      target := base ×ˢ univ
      map_source' := fun w hw => ⟨hw, mem_univ _⟩
      map_target' := fun qx hqx => by
        change surfPi (gAct qx.2 (surfPiLocInv z r qx.1)) ∈ base
        rw [surfPi_gAct, (surfPiLocInv_mem z hqx.1).2]; exact hqx.1
      left_inv' := fun w hw => by
        rw [hsrc_eq, mem_iUnion] at hw
        obtain ⟨q, hq⟩ := hw
        dsimp only
        rw [hfib_eq q hq]
        have hinv : gAct q⁻¹ w ∈ hypBall z r := by
          change hypDist z (gAct q⁻¹ w) < r
          rwa [← hypDist_gAct q, gAct_inv_right]
        rw [surfPiLocInv_gAct z le_rfl q⁻¹ hinv, gAct_inv_right]
      right_inv' := fun ⟨x, q⟩ hxq => by
        obtain ⟨hm, he⟩ := surfPiLocInv_mem z hxq.1
        have hqm : gAct q (surfPiLocInv z r x) ∈ hypBall (gAct q z) r := by
          change hypDist (gAct q z) (gAct q (surfPiLocInv z r x)) < r
          rwa [hypDist_gAct]
        apply Prod.ext
        · dsimp; rw [surfPi_gAct, he]
        · dsimp; exact hfib_eq q hqm
      open_source := hbase_open.preimage continuous_surfPi
      open_target := hbase_open.prod isOpen_univ
      continuousOn_toFun := by
        refine ContinuousOn.prodMk continuous_surfPi.continuousOn ?_
        rw [continuousOn_open_iff (hbase_open.preimage continuous_surfPi)]
        intro S _
        have : src ∩ fibIdx ⁻¹' S = ⋃ q ∈ S, hypBall (gAct q z) r := by
          ext w; simp only [mem_inter_iff, mem_preimage, mem_iUnion]
          refine ⟨fun ⟨hw, hS⟩ => ?_, fun ⟨q, hqS, hqw⟩ => ?_⟩
          · rw [hsrc_eq, mem_iUnion] at hw
            obtain ⟨q, hq⟩ := hw
            rw [hfib_eq q hq] at hS
            exact ⟨q, hS, hq⟩
          · refine ⟨?_, by rwa [hfib_eq q hqw]⟩
            rw [hsrc_eq, mem_iUnion]; exact ⟨q, hqw⟩
        rw [this]
        exact isOpen_biUnion fun q _ => isOpen_hypBall _ r
      continuousOn_invFun := by
        rw [continuousOn_iff_continuous_domRestrict]
        refine continuous_iff_continuousAt.mpr fun ⟨⟨x, q⟩, hxq⟩ => ?_
        have hnhds : (Subtype.val ⁻¹' (base ×ˢ ({q} : Set Gamma))) ∈
            nhds (⟨(x, q), hxq⟩ : ↥(base ×ˢ (univ : Set Gamma))) :=
          ((hbase_open.prod (isOpen_discrete {q})).preimage continuous_subtype_val).mem_nhds
            ⟨hxq.1, rfl⟩
        have hfst : ContinuousAt
            (fun y : ↥(base ×ˢ (univ : Set Gamma)) => y.1.1) ⟨(x, q), hxq⟩ :=
          (continuous_fst.comp continuous_subtype_val).continuousAt
        have hloc : ContinuousAt (surfPiLocInv z r) x :=
          (continuousOn_surfPiLocInv z le_rfl).continuousAt (hbase_open.mem_nhds hxq.1)
        have hcont : ContinuousAt
            (fun y : ↥(base ×ˢ (univ : Set Gamma)) => gAct q (surfPiLocInv z r y.1.1))
            ⟨(x, q), hxq⟩ :=
          ContinuousAt.comp (g := gAct q) (continuous_mob (gammaSL2 q)).continuousAt
            (ContinuousAt.comp (g := surfPiLocInv z r) hloc hfst)
        exact hcont.congr_of_eventuallyEq (Filter.eventually_of_mem hnhds fun y hy => by
          obtain ⟨_, rfl⟩ : y.1.1 ∈ base ∧ y.1.2 = q := hy; rfl)
      open_baseSet := hbase_open
      baseSet := base
      source_eq := rfl
      target_eq := rfl
      proj_toFun := fun _ _ => rfl }
  have hfib_bij : Function.Bijective
      (fun q : Gamma => (⟨gAct q z, surfPi_gAct q z⟩ : surfPi ⁻¹' {surfPi z})) := by
    refine ⟨fun q₁ q₂ h => ?_, fun ⟨w, hw⟩ => ?_⟩
    · have hval : gAct q₁ z = gAct q₂ z := congrArg Subtype.val h
      have : gAct (q₁⁻¹ * q₂) z = z := by
        rw [gAct_mul, ← hval, gAct_inv_left]
      exact inv_mul_eq_one.mp (gAct_free this)
    · have hzw : surfPi w = surfPi z := hw
      obtain ⟨q, hq⟩ := surfPi_eq_iff.mp hzw.symm
      exact ⟨q, Subtype.ext hq⟩
  have hdisc : DiscreteTopology (surfPi ⁻¹' {surfPi z}) := by
    rw [discreteTopology_iff_isOpen_singleton]
    rintro ⟨w, hw⟩
    obtain ⟨q, rfl⟩ := surfPi_eq_iff.mp (show surfPi w = surfPi z from hw).symm
    refine ⟨hypBall (gAct q z) r, isOpen_hypBall _ r, ?_⟩
    ext ⟨u, hu⟩; simp only [mem_preimage, mem_singleton_iff, Subtype.mk.injEq]
    refine ⟨fun huq => ?_, fun h => by rw [h]; exact mem_hypBall_self _ hr⟩
    obtain ⟨q', rfl⟩ := surfPi_eq_iff.mp (show surfPi u = surfPi z from hu).symm
    rw [hq_uniq (mem_hypBall_self (gAct q' z) hr) huq]
  let feq : Gamma ≃ₜ (surfPi ⁻¹' {surfPi z}) :=
    { toEquiv := Equiv.ofBijective _ hfib_bij
      continuous_toFun := continuous_of_discreteTopology
      continuous_invFun := continuous_of_discreteTopology }
  exact IsEvenlyCovered.of_trivialization (t := e.transFiberHomeomorph feq)
    ⟨z, mem_hypBall_self z hr, rfl⟩

/-- Smooth oriented atlas `ATilde` on `UHP`: Fermi charts on `q`-translates of `{|r| < 2}` and the
identity UHP chart outside the `Gamma`-orbit of `{|r| <= 1}`. -/
noncomputable def fermiCoord (q : Gamma) (z : UHP) : ℝ × ℝ :=
  fermiInv (gAct q⁻¹ z).1

def collarOpen (q : Gamma) : Set UHP := {z : UHP | |(fermiCoord q z).1| < 2}

lemma continuous_fermiCoord (q : Gamma) : Continuous (fermiCoord q) :=
  contDiffOn_fermiInv.continuousOn.comp_continuous
    (continuous_subtype_val.comp (continuous_mob (gammaSL2 q⁻¹))) fun z => (gAct q⁻¹ z).2

lemma isOpen_collarOpen (q : Gamma) : IsOpen (collarOpen q) :=
  isOpen_lt (continuous_abs.comp (continuous_fst.comp (continuous_fermiCoord q))) continuous_const

lemma mem_collarOpen_iff (q : Gamma) (z : UHP) :
    z ∈ collarOpen q ↔ ∃ u : ℝ × ℝ, |u.1| < 2 ∧ z = gAct q (fermi u) := by
  refine ⟨fun hz => ⟨fermiCoord q z, hz, ?_⟩, ?_⟩
  · have : fermi (fermiCoord q z) = gAct q⁻¹ z :=
      Subtype.ext (fermiRaw_fermiInv (gAct q⁻¹ z).2)
    rw [this, gAct_inv_right]
  · rintro ⟨u, hu, rfl⟩
    change |(fermiInv (gAct q⁻¹ (gAct q (fermi u))).1).1| < 2
    rwa [gAct_inv_left, fermi, fermiInv_fermiRaw]

lemma collarOpen_overlap {q₁ q₂ : Gamma} {z : UHP}
    (h1 : z ∈ collarOpen q₁) (h2 : z ∈ collarOpen q₂) :
    ∃ k : ℤ, q₁ = q₂ * gamma0 ^ k ∧
      fermiCoord q₂ z = ((fermiCoord q₁ z).1, (fermiCoord q₁ z).2 + k * L0) := by
  obtain ⟨u₁, hu₁, hz1⟩ := (mem_collarOpen_iff q₁ z).mp h1
  obtain ⟨u₂, hu₂, hz2⟩ := (mem_collarOpen_iff q₂ z).mp h2
  have heq : gAct (q₂⁻¹ * q₁) (fermi u₁) = fermi u₂ := by
    rw [gAct_mul, ← hz1, hz2, gAct_inv_left]
  obtain ⟨k, hk, hr, hs⟩ := collar_orbit_eq hu₁ hu₂ heq
  have hq : q₁ = q₂ * gamma0 ^ k := by
    calc q₁ = q₂ * (q₂⁻¹ * q₁) := by group
      _ = q₂ * gamma0 ^ k := by rw [hk]
  have hc1 : fermiCoord q₁ z = u₁ := by
    simp [fermiCoord, hz1, gAct_inv_left, fermi, fermiInv_fermiRaw]
  have hc2 : fermiCoord q₂ z = u₂ := by
    simp [fermiCoord, hz2, gAct_inv_left, fermi, fermiInv_fermiRaw]
  rw [hc1, hc2]
  exact ⟨k, hq, Prod.ext hr hs⟩

def outerOpen : Set UHP := {z : UHP | ∀ q : Gamma, 1 < |(fermiCoord q z).1|}

lemma isOpen_outerOpen : IsOpen outerOpen := by
  rw [isOpen_iff_forall_mem_open]
  intro z₀ hz₀
  by_cases hcol : ∃ q₀ : Gamma, z₀ ∈ collarOpen q₀
  · obtain ⟨q₀, hq₀⟩ := hcol
    let V : Set UHP := collarOpen q₀ ∩ {z : UHP | 1 < |(fermiCoord q₀ z).1|}
    have hVopen : IsOpen V := (isOpen_collarOpen q₀).inter
      (isOpen_lt continuous_const
        (continuous_abs.comp (continuous_fst.comp (continuous_fermiCoord q₀))))
    refine ⟨V, fun z ⟨hz1, hz2⟩ q => ?_, hVopen, hq₀, hz₀ q₀⟩
    by_cases hzq : z ∈ collarOpen q
    · obtain ⟨_, _, hfc⟩ := collarOpen_overlap hz1 hzq
      rw [hfc]; exact hz2
    · change ¬ |(fermiCoord q z).1| < 2 at hzq; linarith
  · push Not at hcol
    refine ⟨hypBall z₀ (1 / 2), fun z hz q => ?_, isOpen_hypBall z₀ (1 / 2),
      mem_hypBall_self z₀ (by norm_num)⟩
    have hge2 : 2 ≤ |(fermiCoord q z₀).1| := not_lt.mp (hcol q)
    set u := fermiCoord q z
    have hzu : gAct q⁻¹ z = fermi u := Subtype.ext (fermiRaw_fermiInv (gAct q⁻¹ z).2).symm
    set u₀ := fermiCoord q z₀
    have hz₀u : gAct q⁻¹ z₀ = fermi u₀ := Subtype.ext (fermiRaw_fermiInv (gAct q⁻¹ z₀).2).symm
    have hdist0 : hypDist (gAct q⁻¹ z₀) (fermi (0, u.2)) ≥ 2 := by
      -- Minimum distance from fermi u₀ to the imaginary axis is |u₀.1| >= 2
      have hmin : |u₀.1| ≤ hypDist (fermi u₀) (fermi (0, u.2)) := by
        have hc_iff : |u₀.1| ≤ hypDist (fermi u₀) (fermi (0, u.2)) ↔
            Real.cosh |u₀.1| ≤ Real.cosh (hypDist (fermi u₀) (fermi (0, u.2))) := by
          rw [Real.cosh_le_cosh, abs_of_nonneg (abs_nonneg u₀.1), abs_of_nonneg (hypDist_nonneg _ _)]
        rw [hc_iff, Real.cosh_abs, cosh_hypDist]
        have hc : Real.cosh u₀.1 ≠ 0 := ne_of_gt (Real.cosh_pos u₀.1)
        have he1 : 0 < Real.exp u₀.2 := Real.exp_pos u₀.2
        have he2 : 0 < Real.exp u.2 := Real.exp_pos u.2
        have hcs := Real.cosh_sq_sub_sinh_sq u₀.1
        have hsc2 : Real.sinh u₀.1 ^ 2 = Real.cosh u₀.1 ^ 2 - 1 := by linarith
        have heq_f : hypCosh (fermi u₀) (fermi (0, u.2)) =
            Real.cosh u₀.1 * ((Real.exp u₀.2 ^ 2 + Real.exp u.2 ^ 2) /
              (2 * Real.exp u₀.2 * Real.exp u.2)) := by
          unfold hypCosh fermi fermiRaw
          simp only [Real.tanh_eq_sinh_div_cosh, Real.sinh_zero, Real.cosh_zero,
            mul_zero, sub_zero, div_one]
          field_simp [hc, ne_of_gt he1, ne_of_gt he2]; rw [hsc2]; ring
        rw [heq_f]
        have ham : 1 ≤ (Real.exp u₀.2 ^ 2 + Real.exp u.2 ^ 2) /
            (2 * Real.exp u₀.2 * Real.exp u.2) := by
          rw [le_div_iff₀ (by positivity)]
          nlinarith [sq_nonneg (Real.exp u₀.2 - Real.exp u.2)]
        exact le_mul_of_one_le_right (le_of_lt (Real.cosh_pos u₀.1)) ham
      have hge2' : 2 ≤ |u₀.1| := not_lt.mp (hcol q)
      change 2 ≤ hypDist (gAct q⁻¹ z₀) (fermi (0, u.2)); rw [hz₀u]; exact hge2'.trans hmin
    have htri : hypDist (gAct q⁻¹ z₀) (fermi (0, u.2)) ≤
        hypDist z₀ z + |u.1| := by
      calc hypDist (gAct q⁻¹ z₀) (fermi (0, u.2))
          ≤ hypDist (gAct q⁻¹ z₀) (gAct q⁻¹ z) + hypDist (gAct q⁻¹ z) (fermi (0, u.2)) :=
            hypDist_triangle _ _ _
        _ = hypDist z₀ z + |u.1| := by rw [hypDist_gAct, hzu, hypDist_fermi_axis]
    have hlt : hypDist z₀ z < 1 / 2 := hz
    linarith

def outerTarget : Set (ℝ × ℝ) := {p : ℝ × ℝ | ∃ h : 0 < p.2, (⟨p, h⟩ : UHP) ∈ outerOpen}

lemma isOpen_outerTarget : IsOpen outerTarget := by
  have heq : outerTarget = Subtype.val '' outerOpen := by
    ext p; simp only [outerTarget, mem_ofPred_eq, mem_image, Subtype.exists]
    exact ⟨fun ⟨h, hm⟩ => ⟨p, h, hm, rfl⟩, fun ⟨_, h, hm, rfl⟩ => ⟨h, hm⟩⟩
  rw [heq]
  exact isOpen_uhpOpen.isOpenMap_subtype_val outerOpen isOpen_outerOpen

noncomputable def collarChart (q : Gamma) : OpenPartialHomeomorph UHP (ℝ × ℝ) where
  toFun := fermiCoord q
  invFun u := gAct q (fermi u)
  source := collarOpen q
  target := {u : ℝ × ℝ | |u.1| < 2}
  map_source' _ hz := hz
  map_target' u hu := (mem_collarOpen_iff q _).mpr ⟨u, hu, rfl⟩
  left_inv' z _ := by
    dsimp [fermiCoord]
    have : fermi (fermiInv (gAct q⁻¹ z).1) = gAct q⁻¹ z :=
      Subtype.ext (fermiRaw_fermiInv (gAct q⁻¹ z).2)
    rw [this, gAct_inv_right]
  right_inv' u _ := by
    simp [fermiCoord, gAct_inv_left, fermi, fermiInv_fermiRaw]
  open_source := isOpen_collarOpen q
  open_target := isOpen_lt (continuous_abs.comp continuous_fst) continuous_const
  continuousOn_toFun := (continuous_fermiCoord q).continuousOn
  continuousOn_invFun :=
    ((continuous_mob (gammaSL2 q)).comp
      (Continuous.subtype_mk contDiff_fermiRaw.continuous fermiRaw_snd_pos)).continuousOn

noncomputable def outerChart : OpenPartialHomeomorph UHP (ℝ × ℝ) where
  toFun z := z.1
  invFun p := if hp : 0 < p.2 then ⟨p, hp⟩ else iPt
  source := outerOpen
  target := outerTarget
  map_source' z hz := ⟨z.2, hz⟩
  map_target' p hp := by
    obtain ⟨h, hm⟩ := hp; simp [dif_pos h, hm]
  left_inv' z _ := by simp [dif_pos z.2]
  right_inv' p hp := by obtain ⟨h, _⟩ := hp; simp [dif_pos h]
  open_source := isOpen_outerOpen
  open_target := isOpen_outerTarget
  continuousOn_toFun := continuous_subtype_val.continuousOn
  continuousOn_invFun := by
    intro p hp
    obtain ⟨h, _⟩ := hp
    have hnhds : uhpOpen ∈ nhds p := isOpen_uhpOpen.mem_nhds h
    have hcont : ContinuousOn (fun w : ℝ × ℝ => (if hw : 0 < w.2 then ⟨w, hw⟩ else iPt : UHP))
        uhpOpen := by
      rw [continuousOn_iff_continuous_domRestrict]
      have : (uhpOpen.domRestrict fun w : ℝ × ℝ => (if hw : 0 < w.2 then ⟨w, hw⟩ else iPt : UHP)) =
          fun w : uhpOpen => ⟨w.1, w.2⟩ := by funext w; exact dif_pos (show 0 < w.1.2 from w.2)
      rw [this]; exact Continuous.subtype_mk continuous_subtype_val _
    exact (hcont.continuousAt hnhds).continuousWithinAt

lemma det_fderiv_fermiInv_pos {z : ℝ × ℝ} (hz : 0 < z.2) :
    0 < LinearMap.det (fderiv ℝ fermiInv z).toLinearMap := by
  set u := fermiInv z
  have h1 : HasFDerivAt fermiInv (fderiv ℝ fermiInv z) z :=
    ((contDiffOn_fermiInv.contDiffAt (isOpen_uhpOpen.mem_nhds hz)).differentiableAt
      (by simp)).hasFDerivAt
  have h2 : HasFDerivAt fermiRaw (fermiDerivCLM u) u := hasFDerivAt_fermiRaw u
  have hcomp : HasFDerivAt (fermiRaw ∘ fermiInv)
      ((fermiDerivCLM u).comp (fderiv ℝ fermiInv z)) z :=
    HasFDerivAt.comp z h2 h1
  have hid : HasFDerivAt (fermiRaw ∘ fermiInv) (ContinuousLinearMap.id ℝ (ℝ × ℝ)) z :=
    (hasFDerivAt_id z).congr_of_eventuallyEq
      (Filter.eventually_of_mem (isOpen_uhpOpen.mem_nhds hz) fun w hw =>
        fermiRaw_fermiInv hw)
  have heq := hcomp.unique hid
  have hdet : LinearMap.det (fermiDerivCLM u).toLinearMap *
      LinearMap.det (fderiv ℝ fermiInv z).toLinearMap = 1 := by
    rw [← LinearMap.det_comp]
    have : (fermiDerivCLM u).toLinearMap.comp (fderiv ℝ fermiInv z).toLinearMap =
        LinearMap.id := congrArg ContinuousLinearMap.toLinearMap heq
    rw [this, LinearMap.det_id]
  have hpos : 0 < LinearMap.det (fermiDerivCLM u).toLinearMap := by
    rw [fermiDerivCLM_det]; exact div_pos (Real.exp_pos _) (Real.cosh_pos _)
  nlinarith

/-- Smoothness and positive Jacobian of transitions among `collarChart q` and `outerChart`, even
after inserting any `gAct g` between `(chart i).symm` and `chart j`. -/
noncomputable def tildeChart : Gamma ⊕ Unit → OpenPartialHomeomorph UHP (ℝ × ℝ)
  | Sum.inl q => collarChart q
  | Sum.inr () => outerChart

lemma tilde_trans_smooth_pos (g : Gamma) (i j : Gamma ⊕ Unit) :
    let dom := (tildeChart i).target ∩ (tildeChart i).symm ⁻¹' (gAct g ⁻¹' (tildeChart j).source)
    ContDiffOn ℝ (⊤ : ℕ∞) ((tildeChart j) ∘ gAct g ∘ (tildeChart i).symm) dom ∧
      ∀ u ∈ dom,
        0 < LinearMap.det (fderiv ℝ ((tildeChart j) ∘ gAct g ∘ (tildeChart i).symm) u).toLinearMap := by
  intro dom
  have hdom_open : IsOpen dom := by
    refine ((tildeChart i).continuousOn_invFun.isOpen_inter_preimage
      (tildeChart i).open_target ?_)
    exact (tildeChart j).open_source.preimage (continuous_mob (gammaSL2 g))
  let toRaw : Gamma ⊕ Unit → ℝ × ℝ → ℝ × ℝ
    | Sum.inl q => mobRaw (gammaSL2 (g * q)) ∘ fermiRaw
    | Sum.inr () => mobRaw (gammaSL2 g)
  let fromRaw : Gamma ⊕ Unit → ℝ × ℝ → ℝ × ℝ
    | Sum.inl q => fermiInv ∘ mobRaw (gammaSL2 q⁻¹)
    | Sum.inr () => id
  let rawDom : Gamma ⊕ Unit → Set (ℝ × ℝ)
    | Sum.inl _ => univ
    | Sum.inr () => uhpOpen
  have hdom_sub : dom ⊆ rawDom i := by
    intro u hu; cases i with
    | inl q => exact mem_univ u
    | inr _ => exact hu.1.1
  have hto_maps : MapsTo (toRaw i) (rawDom i) uhpOpen := by
    intro u hu; cases i with
    | inl q => exact mobRaw_snd_pos _ (fermiRaw_snd_pos u)
    | inr _ => exact mobRaw_snd_pos _ hu
  have hraw_eq : EqOn ((tildeChart j) ∘ gAct g ∘ (tildeChart i).symm)
      (fromRaw j ∘ toRaw i) dom := by
    intro u hu
    cases i with
    | inl qi =>
      have hmid : gAct g ((collarChart qi).symm u) = gAct (g * qi) (fermi u) := by
        change gAct g (gAct qi (fermi u)) = _; rw [gAct_mul]
      cases j with
      | inl qj =>
        change fermiCoord qj (gAct g ((collarChart qi).symm u)) = _
        rw [hmid]; rfl
      | inr _ =>
        change (gAct g ((collarChart qi).symm u)).1 = _
        rw [hmid]; rfl
    | inr _ =>
      have hu2 : 0 < u.2 := hu.1.1
      have hmid : gAct g (outerChart.symm u) = gAct g ⟨u, hu2⟩ := by
        change gAct g (if hp : 0 < u.2 then ⟨u, hp⟩ else iPt) = _; rw [dif_pos hu2]
      cases j with
      | inl qj =>
        change fermiCoord qj (gAct g (outerChart.symm u)) = _
        rw [hmid]; rfl
      | inr _ =>
        change (gAct g (outerChart.symm u)).1 = _
        rw [hmid]; rfl
  have hto_smooth : ContDiffOn ℝ (⊤ : ℕ∞) (toRaw i) (rawDom i) := by
    cases i with
    | inl qi =>
      exact (contDiffOn_mobRaw _).comp contDiff_fermiRaw.contDiffOn (fun u _ => fermiRaw_snd_pos u)
    | inr _ => exact contDiffOn_mobRaw _
  have hfrom_smooth : ContDiffOn ℝ (⊤ : ℕ∞) (fromRaw j) uhpOpen := by
    cases j with
    | inl qj =>
      exact contDiffOn_fermiInv.comp (contDiffOn_mobRaw _) (fun z hz => mobRaw_snd_pos _ hz)
    | inr _ => exact contDiffOn_id
  have hto_det : ∀ u ∈ rawDom i, 0 < LinearMap.det (fderiv ℝ (toRaw i) u).toLinearMap := by
    intro u hu; cases i with
    | inl qi =>
      have hf1 := hasFDerivAt_fermiRaw u
      have hf2 := hasFDerivAt_mobRaw (gammaSL2 (g * qi)) (fermiRaw_snd_pos u)
      rw [(hf2.comp u hf1).fderiv]
      change 0 < LinearMap.det ((mobDerivCLM _ _).toLinearMap.comp (fermiDerivCLM u).toLinearMap)
      rw [LinearMap.det_comp, mobDerivCLM_det _ (fermiRaw_snd_pos u), fermiDerivCLM_det]
      exact mul_pos (by have := mobDen_pos (gammaSL2 (g * qi)) (fermiRaw_snd_pos u); positivity)
        (div_pos (Real.exp_pos _) (Real.cosh_pos _))
    | inr _ =>
      rw [(hasFDerivAt_mobRaw (gammaSL2 g) hu).fderiv, mobDerivCLM_det _ hu]
      have := mobDen_pos (gammaSL2 g) hu; positivity
  have hfrom_det : ∀ z ∈ uhpOpen, 0 < LinearMap.det (fderiv ℝ (fromRaw j) z).toLinearMap := by
    intro z hz; cases j with
    | inl qj =>
      have hm := hasFDerivAt_mobRaw (gammaSL2 qj⁻¹) hz
      have hfi : HasFDerivAt fermiInv (fderiv ℝ fermiInv (mobRaw (gammaSL2 qj⁻¹) z))
          (mobRaw (gammaSL2 qj⁻¹) z) :=
        ((contDiffOn_fermiInv.contDiffAt
          (isOpen_uhpOpen.mem_nhds (mobRaw_snd_pos _ hz))).differentiableAt (by simp)).hasFDerivAt
      rw [(hfi.comp z hm).fderiv]
      change 0 < LinearMap.det
        ((fderiv ℝ fermiInv _).toLinearMap.comp (mobDerivCLM _ z).toLinearMap)
      rw [LinearMap.det_comp, mobDerivCLM_det _ hz]
      exact mul_pos (det_fderiv_fermiInv_pos (mobRaw_snd_pos _ hz))
        (by have := mobDen_pos (gammaSL2 qj⁻¹) hz; positivity)
    | inr _ => dsimp [fromRaw]; rw [fderiv_id]; simp
  have hsmooth : ContDiffOn ℝ (⊤ : ℕ∞) ((tildeChart j) ∘ gAct g ∘ (tildeChart i).symm) dom :=
    ((hfrom_smooth.comp (hto_smooth.mono hdom_sub) (hto_maps.mono_left hdom_sub)).congr hraw_eq)
  refine ⟨hsmooth, fun u hu => ?_⟩
  have hraw_open : IsOpen (rawDom i) := by
    cases i with | inl _ => exact isOpen_univ | inr _ => exact isOpen_uhpOpen
  have hd_to : DifferentiableAt ℝ (toRaw i) u :=
    (hto_smooth.contDiffAt (hraw_open.mem_nhds (hdom_sub hu))).differentiableAt (by simp)
  have hd_fr : DifferentiableAt ℝ (fromRaw j) (toRaw i u) :=
    (hfrom_smooth.contDiffAt
      (isOpen_uhpOpen.mem_nhds (hto_maps (hdom_sub hu)))).differentiableAt (by simp)
  have hfeq : fderiv ℝ ((tildeChart j) ∘ gAct g ∘ (tildeChart i).symm) u =
      (fderiv ℝ (fromRaw j) (toRaw i u)).comp (fderiv ℝ (toRaw i) u) := by
    rw [Filter.EventuallyEq.fderiv_eq (Filter.eventually_of_mem (hdom_open.mem_nhds hu) hraw_eq)]
    exact (hd_fr.hasFDerivAt.comp u hd_to.hasFDerivAt).fderiv
  rw [hfeq]
  change 0 < LinearMap.det ((fderiv ℝ (fromRaw j) _).toLinearMap.comp (fderiv ℝ (toRaw i) u).toLinearMap)
  rw [LinearMap.det_comp]
  exact mul_pos (hfrom_det _ (hto_maps (hdom_sub hu))) (hto_det u (hdom_sub hu))

noncomputable def tildeAtlas : SmoothOrientedAtlas UHP where
  Idx := Gamma ⊕ Unit
  chart := tildeChart
  covers z := by
    by_cases h : ∃ q : Gamma, z ∈ collarOpen q
    · obtain ⟨q, hq⟩ := h; exact ⟨Sum.inl q, hq⟩
    · push Not at h
      exact ⟨Sum.inr (), fun q => lt_of_lt_of_le one_lt_two (not_lt.mp (h q))⟩
  smooth_transition i j := by
    have h := (tilde_trans_smooth_pos 1 i j).1
    have heq : (tildeChart j) ∘ gAct 1 ∘ (tildeChart i).symm =
        (tildeChart j) ∘ (tildeChart i).symm := funext fun u => by simp [gAct_one]
    have hdeq : gAct 1 ⁻¹' (tildeChart j).source = (tildeChart j).source := by
      ext z; simp [gAct_one]
    rwa [heq, hdeq] at h
  pos_jacobian i j u hu := by
    have h := (tilde_trans_smooth_pos 1 i j).2 u
    have heq : (tildeChart j) ∘ gAct 1 ∘ (tildeChart i).symm =
        (tildeChart j) ∘ (tildeChart i).symm := funext fun v => by simp [gAct_one]
    have hdeq : gAct 1 ⁻¹' (tildeChart j).source = (tildeChart j).source := by
      ext z; simp [gAct_one]
    rw [heq, hdeq] at h
    exact h hu

/-- Smooth oriented atlas `surfAtlas` on the quotient surface `Surf`. -/
abbrev SurfIdx : Type :=
  {t : UHP × ℝ × (Gamma ⊕ Unit) //
    0 < t.2.1 ∧ t.2.1 ≤ injRad t.1 ∧ hypBall t.1 t.2.1 ⊆ (tildeChart t.2.2).source}

noncomputable def surfChart (i : SurfIdx) : OpenPartialHomeomorph Surf (ℝ × ℝ) :=
  let z := i.1.1; let r := i.1.2.1; let j := i.1.2.2
  have hr : r ≤ injRad z := i.2.2.1
  have hsub : hypBall z r ⊆ (tildeChart j).source := i.2.2.2
  have hBopen : IsOpen (hypBall z r) := isOpen_hypBall z r
  { toFun := fun p => tildeChart j (surfPiLocInv z r p)
    invFun := fun u => surfPi ((tildeChart j).symm u)
    source := surfPi '' hypBall z r
    target := tildeChart j '' hypBall z r
    map_source' := fun p hp => ⟨surfPiLocInv z r p, (surfPiLocInv_mem z hp).1, rfl⟩
    map_target' := by
      rintro _ ⟨w, hw, rfl⟩
      rw [(tildeChart j).left_inv (hsub hw)]
      exact ⟨w, hw, rfl⟩
    left_inv' := fun p hp => by
      obtain ⟨hm, he⟩ := surfPiLocInv_mem z hp
      exact ((congrArg surfPi ((tildeChart j).left_inv (hsub hm))).trans he)
    right_inv' := by
      rintro _ ⟨w, hw, rfl⟩
      rw [(tildeChart j).left_inv (hsub hw), surfPiLocInv_surfPi z hr hw]
    open_source := isOpenMap_surfPi _ hBopen
    open_target := (tildeChart j).isOpen_image_of_subset_source hBopen hsub
    continuousOn_toFun :=
      (tildeChart j).continuousOn_toFun.comp (continuousOn_surfPiLocInv z hr)
        fun p hp => hsub (surfPiLocInv_mem z hp).1
    continuousOn_invFun :=
      continuous_surfPi.comp_continuousOn ((tildeChart j).continuousOn_invFun.mono
        ((image_mono hsub).trans (tildeChart j).mapsTo.image_subset)) }

lemma surfChart_target_subset (i : SurfIdx) :
    (surfChart i).target ⊆ (tildeChart i.1.2.2).target :=
  (image_mono i.2.2.2).trans (tildeChart i.1.2.2).mapsTo.image_subset

/-- Local formula for `(surfChart i) ∘ surfPi ∘ (tildeChart j).symm`: on an open neighborhood of
any point `u` in the overlap domain, it equals `(tildeChart i.j) ∘ gAct g ∘ (tildeChart j).symm`
for some `g : Gamma`. -/
lemma local_lift_surfChart (j : Gamma ⊕ Unit) (i : SurfIdx) {u : ℝ × ℝ}
    (hu : u ∈ (tildeChart j).target ∧
      surfPi ((tildeChart j).symm u) ∈ (surfChart i).source) :
    ∃ (g : Gamma) (V : Set (ℝ × ℝ)), IsOpen V ∧ u ∈ V ∧
      V ⊆ (tildeChart j).target ∩
        (tildeChart j).symm ⁻¹' (gAct g ⁻¹' (tildeChart i.1.2.2).source) ∧
      EqOn ((surfChart i) ∘ surfPi ∘ (tildeChart j).symm)
        ((tildeChart i.1.2.2) ∘ gAct g ∘ (tildeChart j).symm) V := by
  obtain ⟨w, hw, heq⟩ := hu.2
  obtain ⟨g, hg⟩ := surfPi_eq_iff.mp heq.symm
  let V : Set (ℝ × ℝ) :=
    (tildeChart j).target ∩ (tildeChart j).symm ⁻¹' (gAct g ⁻¹' hypBall i.1.1 i.1.2.1)
  have hVopen : IsOpen V :=
    (tildeChart j).continuousOn_invFun.isOpen_inter_preimage (tildeChart j).open_target
      ((isOpen_hypBall i.1.1 i.1.2.1).preimage (continuous_mob (gammaSL2 g)))
  refine ⟨g, V, hVopen, ⟨hu.1, by change gAct g ((tildeChart j).symm u) ∈ hypBall i.1.1 i.1.2.1; rwa [hg]⟩,
    fun v hv => ⟨hv.1, i.2.2.2 hv.2⟩, fun v hv => ?_⟩
  change tildeChart i.1.2.2 (surfPiLocInv i.1.1 i.1.2.1 (surfPi ((tildeChart j).symm v))) =
    tildeChart i.1.2.2 (gAct g ((tildeChart j).symm v))
  rw [surfPiLocInv_gAct i.1.1 i.2.2.1 g hv.2]

noncomputable def surfAtlas : SmoothOrientedAtlas Surf where
  Idx := SurfIdx
  chart := surfChart
  covers p := by
    obtain ⟨z, rfl⟩ := surjective_surfPi p
    obtain ⟨j, hj⟩ := tildeAtlas.covers z
    obtain ⟨r₀, hr₀, hsub⟩ := exists_hypBall_subset (tildeChart j).open_source hj
    let r := min r₀ (injRad z)
    have hr : 0 < r := lt_min hr₀ (injRad_pos z)
    let idx : SurfIdx := ⟨(z, r, j), hr, min_le_right _ _,
      fun w hw => hsub (show hypDist z w < r₀ from lt_of_lt_of_le hw (min_le_left _ _))⟩
    exact ⟨idx, z, mem_hypBall_self z hr, rfl⟩
  smooth_transition i₁ i₂ := by
    intro u hu
    have hu_t : u ∈ (tildeChart i₁.1.2.2).target := surfChart_target_subset i₁ hu.1
    obtain ⟨g, V, hVo, huV, hVsub, hVeq⟩ := local_lift_surfChart i₁.1.2.2 i₂ ⟨hu_t, hu.2⟩
    have hsm := ((tilde_trans_smooth_pos g i₁.1.2.2 i₂.1.2.2).1.mono hVsub).congr hVeq
    exact (hsm.contDiffAt (hVo.mem_nhds huV)).contDiffWithinAt
  pos_jacobian i₁ i₂ u hu := by
    have hu_t : u ∈ (tildeChart i₁.1.2.2).target := surfChart_target_subset i₁ hu.1
    obtain ⟨g, V, hVo, huV, hVsub, hVeq⟩ := local_lift_surfChart i₁.1.2.2 i₂ ⟨hu_t, hu.2⟩
    have hfeq : fderiv ℝ ((surfChart i₂) ∘ (surfChart i₁).symm) u =
        fderiv ℝ ((tildeChart i₂.1.2.2) ∘ gAct g ∘ (tildeChart i₁.1.2.2).symm) u :=
      Filter.EventuallyEq.fderiv_eq (Filter.eventually_of_mem (hVo.mem_nhds huV) hVeq)
    rw [hfeq]
    exact (tilde_trans_smooth_pos g i₁.1.2.2 i₂.1.2.2).2 u (hVsub huV)

lemma isSmoothUniversalCover_surf :
    IsSmoothUniversalCover surfAtlas UHP tildeAtlas surfPi := by
  refine ⟨inferInstance, surjective_surfPi, isCoveringMap_surfPi, fun j i => ⟨?_, ?_⟩⟩
  · intro u hu
    obtain ⟨g, V, hVo, huV, hVsub, hVeq⟩ := local_lift_surfChart j i hu
    exact (((tilde_trans_smooth_pos g j i.1.2.2).1.mono hVsub).congr hVeq).contDiffAt
      (hVo.mem_nhds huV) |>.contDiffWithinAt
  · intro u hu
    obtain ⟨g, V, hVo, huV, hVsub, hVeq⟩ := local_lift_surfChart j i hu
    have hfeq : fderiv ℝ ((surfChart i) ∘ surfPi ∘ (tildeChart j).symm) u =
        fderiv ℝ ((tildeChart i.1.2.2) ∘ gAct g ∘ (tildeChart j).symm) u :=
      Filter.EventuallyEq.fderiv_eq (Filter.eventually_of_mem (hVo.mem_nhds huV) hVeq)
    change 0 < LinearMap.det (fderiv ℝ ((surfChart i) ∘ surfPi ∘ (tildeChart j).symm) u).toLinearMap
    rw [hfeq]
    exact (tilde_trans_smooth_pos g j i.1.2.2).2 u (hVsub huV)

/-! #### Section 5: Smooth flattened collar profile, weights, and warped Gaussian curvature -/

noncomputable abbrev sStep : ℝ → ℝ := Real.smoothTransition

lemma contDiff_sStep : ContDiff ℝ (⊤ : ℕ∞) sStep :=
  contDiff_infty.mpr fun k => Real.smoothTransition.contDiff (n := k)

lemma sStep_nonneg (x : ℝ) : 0 ≤ sStep x := Real.smoothTransition.nonneg x

lemma sStep_le_one (x : ℝ) : sStep x ≤ 1 := Real.smoothTransition.le_one x

lemma sStep_of_nonpos {x : ℝ} (hx : x ≤ 0) : sStep x = 0 :=
  Real.smoothTransition.zero_of_nonpos hx

lemma sStep_of_one_le {x : ℝ} (hx : 1 ≤ x) : sStep x = 1 :=
  Real.smoothTransition.one_of_one_le hx

lemma intCosh (a b : ℝ) : ∫ u in a..b, Real.cosh u = Real.sinh b - Real.sinh a :=
  intervalIntegral.integral_eq_sub_of_hasDerivAt (fun x _ => Real.hasDerivAt_sinh x)
    (Real.continuous_cosh.intervalIntegrable a b)

lemma intSinh (a b : ℝ) : ∫ u in a..b, Real.sinh u = Real.cosh b - Real.cosh a :=
  intervalIntegral.integral_eq_sub_of_hasDerivAt (fun x _ => Real.hasDerivAt_cosh x)
    (Real.continuous_sinh.intervalIntegrable a b)

noncomputable def chi (r : ℝ) : ℝ := sStep (2 - 8 * r) * sStep (2 + 8 * r)

lemma contDiff_chi : ContDiff ℝ (⊤ : ℕ∞) chi :=
  (contDiff_sStep.comp (by fun_prop)).mul (contDiff_sStep.comp (by fun_prop))

lemma chi_neg (r : ℝ) : chi (-r) = chi r := by
  unfold chi
  rw [show 2 - 8 * -r = 2 + 8 * r by ring, show 2 + 8 * -r = 2 - 8 * r by ring, mul_comm]

lemma chi_nonneg (r : ℝ) : 0 ≤ chi r := mul_nonneg (sStep_nonneg _) (sStep_nonneg _)

lemma chi_le_one (r : ℝ) : chi r ≤ 1 :=
  mul_le_one₀ (sStep_le_one _) (sStep_nonneg _) (sStep_le_one _)

lemma chi_eq_one {r : ℝ} (hr : |r| ≤ 1 / 8) : chi r = 1 := by
  have h := abs_le.mp hr
  rw [chi, sStep_of_one_le (by linarith), sStep_of_one_le (by linarith), mul_one]

lemma chi_eq_zero {r : ℝ} (hr : 1 / 4 ≤ |r|) : chi r = 0 := by
  rcases le_abs.mp hr with h | h
  · rw [chi, sStep_of_nonpos (by linarith), zero_mul]
  · rw [chi, sStep_of_nonpos (show 2 + 8 * r ≤ 0 by linarith), mul_zero]

noncomputable def wFn (n : ℕ) (r : ℝ) : ℝ :=
  1 + ((n : ℝ) + 1) ^ 4 * chi r / (1 + ((n : ℝ) + 1) ^ 4 * r ^ 2)

lemma contDiff_wFn (n : ℕ) : ContDiff ℝ (⊤ : ℕ∞) (wFn n) := by
  unfold wFn
  exact contDiff_const.add
    ((contDiff_const.mul contDiff_chi).div (by fun_prop) fun _ => by positivity)

lemma one_le_wFn (n : ℕ) (r : ℝ) : 1 ≤ wFn n r :=
  le_add_of_nonneg_right (div_nonneg (mul_nonneg (by positivity) (chi_nonneg r)) (by positivity))

lemma wFn_pos (n : ℕ) (r : ℝ) : 0 < wFn n r := lt_of_lt_of_le zero_lt_one (one_le_wFn n r)

lemma wFn_le (n : ℕ) (r : ℝ) : wFn n r ≤ 1 + ((n : ℝ) + 1) ^ 4 := by
  unfold wFn
  have h1 : ((n : ℝ) + 1) ^ 4 * chi r ≤ ((n : ℝ) + 1) ^ 4 :=
    mul_le_of_le_one_right (by positivity) (chi_le_one r)
  have h2 : ((n : ℝ) + 1) ^ 4 * chi r / (1 + ((n : ℝ) + 1) ^ 4 * r ^ 2) ≤
      ((n : ℝ) + 1) ^ 4 * chi r :=
    div_le_self (mul_nonneg (by positivity) (chi_nonneg r))
      (le_add_of_nonneg_right (by positivity))
  linarith

lemma wFn_eq_one {n : ℕ} {r : ℝ} (hr : 1 / 4 ≤ |r|) : wFn n r = 1 := by
  simp [wFn, chi_eq_zero hr]

noncomputable def etaFn (r : ℝ) : ℝ :=
  (sStep (2 * r - 1) + sStep (-2 * r - 1)) * Real.cosh r

noncomputable def betaFn (r : ℝ) : ℝ :=
  sStep (4 * r - 2) * sStep (4 - 4 * r) + sStep (-4 * r - 2) * sStep (4 + 4 * r)

noncomputable def betaInt : ℝ := ∫ u in (0 : ℝ)..1, betaFn u

lemma contDiff_etaFn : ContDiff ℝ (⊤ : ℕ∞) etaFn :=
  ((contDiff_sStep.comp (by fun_prop)).add (contDiff_sStep.comp (by fun_prop))).mul
    Real.contDiff_cosh

lemma contDiff_betaFn : ContDiff ℝ (⊤ : ℕ∞) betaFn :=
  ((contDiff_sStep.comp (by fun_prop)).mul (contDiff_sStep.comp (by fun_prop))).add
    ((contDiff_sStep.comp (by fun_prop)).mul (contDiff_sStep.comp (by fun_prop)))

lemma betaFn_nonneg (r : ℝ) : 0 ≤ betaFn r :=
  add_nonneg (mul_nonneg (sStep_nonneg _) (sStep_nonneg _))
    (mul_nonneg (sStep_nonneg _) (sStep_nonneg _))

lemma betaInt_pos : 0 < betaInt := by
  refine intervalIntegral.integral_pos zero_lt_one contDiff_betaFn.continuous.continuousOn
    (fun u _ => betaFn_nonneg u) ⟨3 / 4, by norm_num, ?_⟩
  unfold betaFn
  rw [sStep_of_one_le (show (1 : ℝ) ≤ 4 * (3 / 4) - 2 by norm_num),
      sStep_of_one_le (show (1 : ℝ) ≤ 4 - 4 * (3 / 4) by norm_num)]
  linarith [mul_nonneg (sStep_nonneg (-4 * (3 / 4 : ℝ) - 2))
    (sStep_nonneg (4 + 4 * (3 / 4 : ℝ)))]

lemma integral_etaFn_le : ∫ u in (0 : ℝ)..1, etaFn u ≤ Real.sinh 1 := by
  have hle : ∀ u ∈ Icc (0 : ℝ) 1, etaFn u ≤ Real.cosh u := fun u hu => by
    unfold etaFn
    rw [sStep_of_nonpos (show -2 * u - 1 ≤ 0 by linarith [hu.1]), add_zero]
    exact mul_le_of_le_one_left (le_of_lt (Real.cosh_pos u)) (sStep_le_one _)
  have hint : ∫ u in (0 : ℝ)..1, Real.cosh u = Real.sinh 1 := by
    rw [intCosh, Real.sinh_zero, sub_zero]
  rw [← hint]
  exact intervalIntegral.integral_mono_on zero_le_one
    (contDiff_etaFn.continuous.intervalIntegrable 0 1)
    (Real.continuous_cosh.intervalIntegrable 0 1) hle

noncomputable def psiFn (r : ℝ) : ℝ :=
  etaFn r + ((Real.sinh 1 - ∫ u in (0 : ℝ)..1, etaFn u) / betaInt) * betaFn r

lemma contDiff_psiFn : ContDiff ℝ (⊤ : ℕ∞) psiFn :=
  contDiff_etaFn.add (contDiff_const.mul contDiff_betaFn)

lemma psiFn_neg (r : ℝ) : psiFn (-r) = psiFn r := by
  have he : etaFn (-r) = etaFn r := by
    unfold etaFn; rw [Real.cosh_neg]; congr 1
    rw [show 2 * -r - 1 = -2 * r - 1 by ring, show -2 * -r - 1 = 2 * r - 1 by ring, add_comm]
  have hb : betaFn (-r) = betaFn r := by
    unfold betaFn
    rw [show 4 * -r - 2 = -4 * r - 2 by ring, show 4 - 4 * -r = 4 + 4 * r by ring,
        show -4 * -r - 2 = 4 * r - 2 by ring, show 4 + 4 * -r = 4 - 4 * r by ring, add_comm]
  simp [psiFn, he, hb]

lemma psiFn_nonneg (r : ℝ) : 0 ≤ psiFn r :=
  add_nonneg
    (mul_nonneg (add_nonneg (sStep_nonneg _) (sStep_nonneg _)) (le_of_lt (Real.cosh_pos r)))
    (mul_nonneg (div_nonneg (sub_nonneg.mpr integral_etaFn_le) (le_of_lt betaInt_pos))
      (betaFn_nonneg r))

lemma psiFn_eq_zero {r : ℝ} (hr : |r| ≤ 1 / 2) : psiFn r = 0 := by
  have h := abs_le.mp hr
  have he : etaFn r = 0 := by
    unfold etaFn
    rw [sStep_of_nonpos (by linarith), sStep_of_nonpos (by linarith)]; ring
  have hb : betaFn r = 0 := by
    unfold betaFn
    rw [sStep_of_nonpos (show 4 * r - 2 ≤ 0 by linarith),
        sStep_of_nonpos (show -4 * r - 2 ≤ 0 by linarith)]; ring
  simp [psiFn, he, hb]

lemma psiFn_eq_cosh {r : ℝ} (hr : 1 ≤ |r|) : psiFn r = Real.cosh r := by
  rcases le_abs.mp hr with h | h
  · have he : etaFn r = Real.cosh r := by
      unfold etaFn
      rw [sStep_of_one_le (by linarith), sStep_of_nonpos (by linarith)]; ring
    have hb : betaFn r = 0 := by
      unfold betaFn
      rw [sStep_of_nonpos (show 4 - 4 * r ≤ 0 by linarith),
          sStep_of_nonpos (show -4 * r - 2 ≤ 0 by linarith)]; ring
    simp [psiFn, he, hb]
  · have he : etaFn r = Real.cosh r := by
      unfold etaFn
      rw [sStep_of_nonpos (by linarith), sStep_of_one_le (by linarith)]; ring
    have hb : betaFn r = 0 := by
      unfold betaFn
      rw [sStep_of_nonpos (show 4 * r - 2 ≤ 0 by linarith),
          sStep_of_nonpos (show 4 + 4 * r ≤ 0 by linarith)]; ring
    simp [psiFn, he, hb]

lemma integral_psiFn_one : ∫ u in (0 : ℝ)..1, psiFn u = Real.sinh 1 := by
  unfold psiFn
  rw [intervalIntegral.integral_add (contDiff_etaFn.continuous.intervalIntegrable 0 1)
      ((contDiff_betaFn.continuous.intervalIntegrable 0 1).const_mul _),
    intervalIntegral.integral_const_mul]
  change (∫ u in (0 : ℝ)..1, etaFn u) + _ / betaInt * betaInt = Real.sinh 1
  rw [div_mul_cancel₀ _ (ne_of_gt betaInt_pos)]; ring

lemma hasDerivAt_prim {f : ℝ → ℝ} (hf : Continuous f) (x : ℝ) :
    HasDerivAt (fun t => ∫ u in (0 : ℝ)..t, f u) (f x) x :=
  intervalIntegral.integral_hasDerivAt_right (hf.intervalIntegrable 0 x)
    (hf.stronglyMeasurableAtFilter volume (nhds x)) hf.continuousAt

lemma contDiff_prim {f : ℝ → ℝ} (hf : ContDiff ℝ (⊤ : ℕ∞) f) :
    ContDiff ℝ (⊤ : ℕ∞) (fun t => ∫ u in (0 : ℝ)..t, f u) := by
  refine (contDiff_infty (𝕜 := ℝ) (f := fun t : ℝ => ∫ u in (0 : ℝ)..t, f u)).mpr fun k => ?_
  cases k with
  | zero =>
    exact contDiff_zero.mpr
      (intervalIntegral.continuous_primitive (fun a b => hf.continuous.intervalIntegrable a b) 0)
  | succ m =>
    refine (contDiff_succ_iff_deriv (n := (m : ℕ∞))).mpr
      ⟨fun x => (hasDerivAt_prim hf.continuous x).differentiableAt, by simp, ?_⟩
    rw [show deriv (fun t => ∫ u in (0 : ℝ)..t, f u) = f from
      funext fun x => (hasDerivAt_prim hf.continuous x).deriv]
    exact hf.of_le (WithTop.coe_le_coe.mpr le_top)

noncomputable def psi1Fn (r : ℝ) : ℝ := ∫ u in (0 : ℝ)..r, psiFn u

lemma hasDerivAt_psi1Fn (r : ℝ) : HasDerivAt psi1Fn (psiFn r) r :=
  hasDerivAt_prim contDiff_psiFn.continuous r

lemma contDiff_psi1Fn : ContDiff ℝ (⊤ : ℕ∞) psi1Fn := contDiff_prim contDiff_psiFn

lemma psi1Fn_neg (r : ℝ) : psi1Fn (-r) = -psi1Fn r := by
  unfold psi1Fn
  have h : ∫ u in (0 : ℝ)..(-r), psiFn (-u) = ∫ u in r..(0 : ℝ), psiFn u := by
    simpa only [neg_zero, neg_neg] using
      intervalIntegral.integral_comp_neg (a := (0 : ℝ)) (b := -r) psiFn
  simp_rw [psiFn_neg] at h
  rw [h, intervalIntegral.integral_symm]

lemma psi1Fn_eq_zero {r : ℝ} (hr : |r| ≤ 1 / 2) : psi1Fn r = 0 := by
  unfold psi1Fn
  have h0 : ∀ u ∈ Set.uIcc 0 r, psiFn u = 0 := fun u hu => by
    rcases Set.mem_uIcc.mp hu with ⟨h1, h2⟩ | ⟨h1, h2⟩ <;>
      exact psiFn_eq_zero
        (abs_le.mpr ⟨by linarith [(abs_le.mp hr).1], by linarith [(abs_le.mp hr).2]⟩)
  rw [intervalIntegral.integral_congr h0, intervalIntegral.integral_zero]

lemma psi1Fn_nonneg {r : ℝ} (hr : 0 ≤ r) : 0 ≤ psi1Fn r :=
  intervalIntegral.integral_nonneg hr fun u _ => psiFn_nonneg u

lemma psi1Fn_le_sinh_one {r : ℝ} (hr1 : r ≤ 1) : psi1Fn r ≤ Real.sinh 1 := by
  rw [← integral_psiFn_one]; unfold psi1Fn
  have hsplit := (intervalIntegral.integral_add_adjacent_intervals
    (μ := volume) (contDiff_psiFn.continuous.intervalIntegrable 0 r)
    (contDiff_psiFn.continuous.intervalIntegrable r 1)).symm
  rw [hsplit]
  exact le_add_of_nonneg_right (intervalIntegral.integral_nonneg hr1 fun u _ => psiFn_nonneg u)

lemma psi1Fn_eq_sinh {r : ℝ} (hr : 1 ≤ r) : psi1Fn r = Real.sinh r := by
  unfold psi1Fn
  rw [← intervalIntegral.integral_add_adjacent_intervals
      (μ := volume) (contDiff_psiFn.continuous.intervalIntegrable 0 1)
      (contDiff_psiFn.continuous.intervalIntegrable 1 r),
    integral_psiFn_one]
  have hcongr : ∫ u in (1 : ℝ)..r, psiFn u = ∫ u in (1 : ℝ)..r, Real.cosh u :=
    intervalIntegral.integral_congr fun u hu => by
      rw [Set.uIcc_of_le hr] at hu
      exact psiFn_eq_cosh (le_trans hu.1 (le_abs_self u))
  rw [hcongr, intCosh]; ring

noncomputable def c0Val : ℝ := Real.cosh 1 - ∫ u in (0 : ℝ)..1, psi1Fn u

lemma half_lt_c0Val : 1 / 2 < c0Val := by
  have hsplit := (intervalIntegral.integral_add_adjacent_intervals
    (μ := volume) (contDiff_psi1Fn.continuous.intervalIntegrable 0 (1 / 2))
    (contDiff_psi1Fn.continuous.intervalIntegrable (1 / 2) 1)).symm
  have hfirst : ∫ u in (0 : ℝ)..(1 / 2), psi1Fn u = 0 := by
    have : ∀ u ∈ Set.uIcc (0 : ℝ) (1 / 2), psi1Fn u = 0 := fun u hu => by
      rw [Set.uIcc_of_le (by norm_num)] at hu
      exact psi1Fn_eq_zero (abs_le.mpr ⟨by linarith [hu.1], hu.2⟩)
    rw [intervalIntegral.integral_congr this, intervalIntegral.integral_zero]
  have hsecond : ∫ u in (1 / 2 : ℝ)..1, psi1Fn u ≤ (1 / 2) * Real.sinh 1 := by
    calc ∫ u in (1 / 2 : ℝ)..1, psi1Fn u
        ≤ ∫ _ in (1 / 2 : ℝ)..1, Real.sinh 1 :=
          intervalIntegral.integral_mono_on (by norm_num)
            (contDiff_psi1Fn.continuous.intervalIntegrable _ _)
            intervalIntegrable_const fun _ hu => psi1Fn_le_sinh_one hu.2
      _ = (1 / 2) * Real.sinh 1 := by simp; ring
  have hsub : 1 / 2 < Real.cosh 1 - (1 / 2) * Real.sinh 1 := by
    rw [Real.cosh_eq, Real.sinh_eq]
    have hmul : Real.exp 1 * Real.exp (-1) = 1 := by rw [← Real.exp_add]; simp
    nlinarith [Real.exp_pos 1, sq_nonneg (Real.exp 1 - 1)]
  unfold c0Val; linarith

noncomputable def phiTilde (r : ℝ) : ℝ := c0Val + ∫ u in (0 : ℝ)..r, psi1Fn u

lemma contDiff_phiTilde : ContDiff ℝ (⊤ : ℕ∞) phiTilde :=
  contDiff_const.add (contDiff_prim contDiff_psi1Fn)

lemma hasDerivAt_phiTilde (r : ℝ) : HasDerivAt phiTilde (psi1Fn r) r :=
  ((hasDerivAt_const r c0Val).add
    (hasDerivAt_prim contDiff_psi1Fn.continuous r)).congr_deriv (zero_add _)

lemma deriv_phiTilde : deriv phiTilde = psi1Fn :=
  funext fun r => (hasDerivAt_phiTilde r).deriv

lemma deriv_psi1Fn : deriv psi1Fn = psiFn :=
  funext fun r => (hasDerivAt_psi1Fn r).deriv

lemma phiTilde_neg (r : ℝ) : phiTilde (-r) = phiTilde r := by
  unfold phiTilde; congr 1
  have h : ∫ u in (0 : ℝ)..(-r), psi1Fn (-u) = ∫ u in r..(0 : ℝ), psi1Fn u := by
    simpa only [neg_zero, neg_neg] using
      intervalIntegral.integral_comp_neg (a := (0 : ℝ)) (b := -r) psi1Fn
  simp_rw [psi1Fn_neg] at h
  rw [intervalIntegral.integral_neg, intervalIntegral.integral_symm (0 : ℝ) r] at h
  linarith

lemma c0Val_le_phiTilde (r : ℝ) : c0Val ≤ phiTilde r := by
  have : phiTilde r = phiTilde |r| := by
    rcases le_total 0 r with h | h
    · rw [abs_of_nonneg h]
    · rw [abs_of_nonpos h, phiTilde_neg]
  rw [this]; unfold phiTilde
  exact le_add_of_nonneg_right (intervalIntegral.integral_nonneg (abs_nonneg r)
    fun _ hu => psi1Fn_nonneg hu.1)

lemma phiTilde_pos (r : ℝ) : 0 < phiTilde r := by
  linarith [half_lt_c0Val, c0Val_le_phiTilde r]

lemma phiTilde_eq_c0 {r : ℝ} (hr : |r| ≤ 1 / 2) : phiTilde r = c0Val := by
  unfold phiTilde
  have h0 : ∀ u ∈ Set.uIcc 0 r, psi1Fn u = 0 := fun u hu => by
    rcases Set.mem_uIcc.mp hu with ⟨h1, h2⟩ | ⟨h1, h2⟩ <;>
      exact psi1Fn_eq_zero
        (abs_le.mpr ⟨by linarith [(abs_le.mp hr).1], by linarith [(abs_le.mp hr).2]⟩)
  rw [intervalIntegral.integral_congr h0, intervalIntegral.integral_zero, add_zero]

lemma phiTilde_eq_cosh {r : ℝ} (hr : 1 ≤ |r|) : phiTilde r = Real.cosh r := by
  have hpos : ∀ t : ℝ, 1 ≤ t → phiTilde t = Real.cosh t := fun t ht => by
    unfold phiTilde c0Val
    rw [← intervalIntegral.integral_add_adjacent_intervals
      (μ := volume) (contDiff_psi1Fn.continuous.intervalIntegrable 0 1)
      (contDiff_psi1Fn.continuous.intervalIntegrable 1 t)]
    have hc : ∫ u in (1 : ℝ)..t, psi1Fn u = ∫ u in (1 : ℝ)..t, Real.sinh u :=
      intervalIntegral.integral_congr fun u hu => by
        rw [Set.uIcc_of_le ht] at hu; exact psi1Fn_eq_sinh hu.1
    rw [hc, intSinh]; ring
  rcases le_total 0 r with h | h
  · rw [abs_of_nonneg h] at hr; exact hpos r hr
  · rw [← phiTilde_neg, ← Real.cosh_neg]; exact hpos (-r) (by rwa [abs_of_nonpos h] at hr)

lemma quarter_cosh_le_phiTilde (r : ℝ) : (1 / 4) * Real.cosh r ≤ phiTilde r := by
  by_cases hr : 1 ≤ |r|
  · rw [phiTilde_eq_cosh hr]; linarith [Real.cosh_pos r]
  · push Not at hr
    have hc1 : Real.cosh r ≤ Real.cosh 1 :=
      Real.cosh_le_cosh.mpr (by rw [abs_of_pos (show (0 : ℝ) < 1 by norm_num)]; exact le_of_lt hr)
    have hc2 : Real.cosh 1 < 2 := by
      rw [Real.cosh_eq]
      have h6 : (5 / 6 : ℝ) ^ 6 ≤ Real.exp (-1) := by
        calc (5 / 6 : ℝ) ^ 6 ≤ Real.exp (-(1 / 6 : ℝ)) ^ 6 := by
              gcongr; linarith [Real.add_one_le_exp (-(1 / 6 : ℝ))]
          _ = Real.exp (-1) := by rw [← Real.exp_nat_mul]; norm_num
      have hmul : Real.exp 1 * Real.exp (-1) = 1 := by rw [← Real.exp_add]; simp
      have hn : Real.exp (-1) ≤ 1 := Real.exp_le_one_iff.mpr (by norm_num)
      nlinarith [Real.exp_pos 1]
    linarith [half_lt_c0Val, c0Val_le_phiTilde r]

lemma gaussCurvChart_warped {M : Type} [TopologicalSpace M] {A : SmoothOrientedAtlas M}
    (g : RiemannianMetric A) (i : A.Idx) {m : ℝ} (hm : 0 < m)
    {w φ : ℝ → ℝ} (hw : ContDiff ℝ (⊤ : ℕ∞) w) (hφ : ContDiff ℝ (⊤ : ℕ∞) φ)
    (hwp : ∀ r, 0 < w r) (hφp : ∀ r, 0 < φ r)
    (hE : ∀ v, g.E i v = m ^ 2 * w v.1 ^ 2)
    (hF : ∀ v, g.F i v = 0)
    (hG : ∀ v, g.G i v = m ^ 2 * φ v.1 ^ 2) (u : ℝ × ℝ) :
    gaussCurvChart g i u =
      (-deriv (deriv φ) u.1 * w u.1 + deriv φ u.1 * deriv w u.1) /
        (m ^ 2 * φ u.1 * w u.1 ^ 3) := by
  have hwd : ∀ r, DifferentiableAt ℝ w r := fun r => hw.differentiable (by simp) r
  have hφd : ∀ r, DifferentiableAt ℝ φ r := fun r => hφ.differentiable (by simp) r
  have hφ2 : ContDiff ℝ ((1 : ℕ∞) + 1) φ :=
    hφ.of_le (WithTop.coe_le_coe.mpr (le_top : ((1 : ℕ∞) + 1) ≤ ⊤))
  have hφ'd : DifferentiableAt ℝ (deriv φ) u.1 :=
    ((contDiff_succ_iff_deriv (n := (1 : ℕ∞))).mp hφ2).2.2.differentiable (by simp) u.1
  have hm00 : metricEntry g i 0 0 = g.E i := rfl
  have hm01 : metricEntry g i 0 1 = g.F i := rfl
  have hm10 : metricEntry g i 1 0 = g.F i := rfl
  have hm11 : metricEntry g i 1 1 = g.G i := rfl
  have pdE0 : ∀ v, pderiv2 0 (g.E i) v = 2 * m ^ 2 * w v.1 * deriv w v.1 := fun v => by
    simp only [pderiv2, ↓reduceIte, hE]
    have hd : HasDerivAt (fun t => m ^ 2 * w t ^ 2) (m ^ 2 * (2 * w v.1 ^ (2 - 1) * deriv w v.1)) v.1 :=
      ((hwd v.1).hasDerivAt.pow 2).const_mul (m ^ 2)
    rw [hd.deriv]; ring
  have pdE1 : ∀ v, pderiv2 1 (g.E i) v = 0 := fun v => by simp [pderiv2, hE]
  have pdF : ∀ a v, pderiv2 a (g.F i) v = 0 := fun a v => by fin_cases a <;> simp [pderiv2, hF]
  have pdG0 : ∀ v, pderiv2 0 (g.G i) v = 2 * m ^ 2 * φ v.1 * deriv φ v.1 := fun v => by
    simp only [pderiv2, ↓reduceIte, hG]
    have hd : HasDerivAt (fun t => m ^ 2 * φ t ^ 2) (m ^ 2 * (2 * φ v.1 ^ (2 - 1) * deriv φ v.1)) v.1 :=
      ((hφd v.1).hasDerivAt.pow 2).const_mul (m ^ 2)
    rw [hd.deriv]; ring
  have pdG1 : ∀ v, pderiv2 1 (g.G i) v = 0 := fun v => by simp [pderiv2, hG]
  have hmne : m ≠ 0 := ne_of_gt hm
  have c00 : ∀ v, christoffel g i 0 0 0 v = deriv w v.1 / w v.1 := fun v => by
    have hwv : w v.1 ≠ 0 := ne_of_gt (hwp v.1)
    have hφv : φ v.1 ≠ 0 := ne_of_gt (hφp v.1)
    simp only [christoffel, Fin.sum_univ_two, Fin.isValue, hm00, hm01, invMetricEntry,
      ↓reduceIte, hE, hF, hG, pdE0, pdE1, pdF]
    field_simp [hmne, hwv, hφv]; ring
  have c01 : ∀ v, christoffel g i 0 0 1 v = 0 := fun v => by
    simp [christoffel, Fin.sum_univ_two, hm00, hm01, hm10, hm11, invMetricEntry, hF, pdE1, pdF, pdG0]
  have c010 : ∀ v, christoffel g i 0 1 0 v = 0 := fun v => by
    simp [christoffel, Fin.sum_univ_two, hm00, hm01, hm10, hm11, invMetricEntry, hF, pdE1, pdF, pdG0]
  have c011 : ∀ v, christoffel g i 0 1 1 v = -(φ v.1 * deriv φ v.1) / w v.1 ^ 2 := fun v => by
    have hwv : w v.1 ≠ 0 := ne_of_gt (hwp v.1)
    have hφv : φ v.1 ≠ 0 := ne_of_gt (hφp v.1)
    simp only [christoffel, Fin.sum_univ_two, Fin.isValue, hm10, hm11, invMetricEntry,
      ↓reduceIte, hE, hF, hG, pdG0, pdG1, pdF]
    field_simp [hmne, hwv, hφv]; ring
  have c101 : ∀ v, christoffel g i 1 0 1 v = deriv φ v.1 / φ v.1 := fun v => by
    have hwv : w v.1 ≠ 0 := ne_of_gt (hwp v.1)
    have hφv : φ v.1 ≠ 0 := ne_of_gt (hφp v.1)
    simp only [christoffel, Fin.sum_univ_two, Fin.isValue, hm01, hm11, invMetricEntry,
      ↓reduceIte, one_ne_zero, hE, hF, hG, pdG0, pdF]
    field_simp [hmne, hwv, hφv]; ring
  have c111 : ∀ v, christoffel g i 1 1 1 v = 0 := fun v => by
    simp [christoffel, Fin.sum_univ_two, hm10, hm11, invMetricEntry, hF, pdG1, pdF]
  have hwu : w u.1 ≠ 0 := ne_of_gt (hwp u.1)
  have hφu : φ u.1 ≠ 0 := ne_of_gt (hφp u.1)
  have hpd_c011 : pderiv2 0 (christoffel g i 0 1 1) u =
      (-((deriv φ u.1 ^ 2 + φ u.1 * deriv (deriv φ) u.1) * w u.1 ^ 2) +
        2 * φ u.1 * deriv φ u.1 * w u.1 * deriv w u.1) / w u.1 ^ 4 := by
    simp only [pderiv2, ↓reduceIte, c011]
    have hnum : HasDerivAt (fun t => -(φ t * deriv φ t))
        (-(deriv φ u.1 * deriv φ u.1 + φ u.1 * deriv (deriv φ) u.1)) u.1 :=
      ((hφd u.1).hasDerivAt.mul hφ'd.hasDerivAt).neg
    have hden : HasDerivAt (fun t => w t ^ 2) (2 * w u.1 * deriv w u.1) u.1 :=
      ((hwd u.1).hasDerivAt.pow 2).congr_deriv (by ring)
    have hq : HasDerivAt (fun t => -(φ t * deriv φ t) * (w t ^ 2)⁻¹) _ u.1 :=
      hnum.mul ((hasDerivAt_inv (pow_ne_zero 2 hwu)).comp u.1 hden)
    simp only [div_eq_mul_inv]; rw [hq.deriv]; field_simp [hwu]
  have hpd_c001 : pderiv2 1 (christoffel g i 0 0 1) u = 0 := by simp [pderiv2, c01]
  unfold gaussCurvChart
  simp only [Fin.sum_univ_two, Fin.isValue, hE, hF, hG, zero_mul, add_zero,
    hpd_c011, hpd_c001, sub_zero, c00, c01, c010, c011, c101, c111, mul_zero]
  field_simp [hmne, hwu, hφu]; ring

lemma gaussCurvChart_uhp {M : Type} [TopologicalSpace M] {A : SmoothOrientedAtlas M}
    (g : RiemannianMetric A) (i : A.Idx) {m : ℝ} (hm : 0 < m)
    (hE : ∀ v, g.E i v = m ^ 2 / v.2 ^ 2)
    (hF : ∀ v, g.F i v = 0)
    (hG : ∀ v, g.G i v = m ^ 2 / v.2 ^ 2) {u : ℝ × ℝ} (hu : 0 < u.2) :
    gaussCurvChart g i u = -(1 / m ^ 2) := by
  have hmne : m ≠ 0 := ne_of_gt hm
  have pdEG0 : ∀ v, pderiv2 0 (fun x : ℝ × ℝ => m ^ 2 / x.2 ^ 2) v = 0 := fun v => by
    simp [pderiv2]
  have pdEG1 : ∀ v : ℝ × ℝ, v.2 ≠ 0 →
      pderiv2 1 (fun x : ℝ × ℝ => m ^ 2 / x.2 ^ 2) v = -2 * m ^ 2 / v.2 ^ 3 := fun v hv => by
    simp only [pderiv2, one_ne_zero, ↓reduceIte, div_eq_mul_inv]
    have hp : HasDerivAt (fun t : ℝ => t ^ 2) (2 * v.2) v.2 := by simpa using hasDerivAt_pow 2 v.2
    have hinv : HasDerivAt (fun t : ℝ => (t ^ 2)⁻¹) (-((v.2 ^ 2) ^ 2)⁻¹ * (2 * v.2)) v.2 :=
      HasDerivAt.comp v.2 (hasDerivAt_inv (pow_ne_zero 2 hv)) hp
    rw [(hinv.const_mul (m ^ 2)).deriv]; field_simp [hv]
  have hm00 : metricEntry g i 0 0 = g.E i := rfl
  have hm01 : metricEntry g i 0 1 = g.F i := rfl
  have hm10 : metricEntry g i 1 0 = g.F i := rfl
  have hm11 : metricEntry g i 1 1 = g.G i := rfl
  have hEi : g.E i = fun x : ℝ × ℝ => m ^ 2 / x.2 ^ 2 := funext hE
  have hGi : g.G i = fun x : ℝ × ℝ => m ^ 2 / x.2 ^ 2 := funext hG
  have hFi : g.F i = fun _ => 0 := funext hF
  have pd0 : ∀ v, pderiv2 0 (fun _ : ℝ × ℝ => (0 : ℝ)) v = 0 := fun _ => by simp [pderiv2]
  have pd1 : ∀ v, pderiv2 1 (fun _ : ℝ × ℝ => (0 : ℝ)) v = 0 := fun _ => by simp [pderiv2]
  have c011 : ∀ v : ℝ × ℝ, v.2 ≠ 0 → christoffel g i 0 1 1 v = 0 := fun v hv => by
    simp [christoffel, Fin.sum_univ_two, hm10, hm11, invMetricEntry, hEi, hGi, hFi,
      pdEG0, pd1]
  have c001 : ∀ v : ℝ × ℝ, v.2 ≠ 0 → christoffel g i 0 0 1 v = -(1 / v.2) := fun v hv => by
    simp only [christoffel, Fin.sum_univ_two, Fin.isValue, hm00, hm01, hm10, hm11, invMetricEntry,
      ↓reduceIte, hEi, hGi, hFi, pdEG0, pdEG1 v hv, pd0, pd1]
    field_simp [hmne, hv]; ring
  have c010 : ∀ v : ℝ × ℝ, v.2 ≠ 0 → christoffel g i 0 1 0 v = -(1 / v.2) := fun v hv => by
    simp only [christoffel, Fin.sum_univ_two, Fin.isValue, hm00, hm01, hm10, hm11, invMetricEntry,
      ↓reduceIte, hEi, hGi, hFi, pdEG0, pdEG1 v hv, pd0, pd1]
    field_simp [hmne, hv]; ring
  have c000 : ∀ v : ℝ × ℝ, v.2 ≠ 0 → christoffel g i 0 0 0 v = 0 := fun v hv => by
    simp [christoffel, Fin.sum_univ_two, hm00, hm01, invMetricEntry, hEi, hGi, hFi,
      pdEG0, pdEG1 v hv, pd0]
  have c111 : ∀ v : ℝ × ℝ, v.2 ≠ 0 → christoffel g i 1 1 1 v = -(1 / v.2) := fun v hv => by
    simp only [christoffel, Fin.sum_univ_two, Fin.isValue, hm10, hm11, invMetricEntry,
      ↓reduceIte, one_ne_zero, hEi, hGi, hFi, pdEG1 v hv, pd1]
    field_simp [hmne, hv]; ring
  have c101 : ∀ v : ℝ × ℝ, v.2 ≠ 0 → christoffel g i 1 0 1 v = 0 := fun v hv => by
    simp [christoffel, Fin.sum_univ_two, hm01, hm11, invMetricEntry, hEi, hGi, hFi,
      pdEG0, pd0, pd1]
  have huy : u.2 ≠ 0 := ne_of_gt hu
  have hpd1 : pderiv2 0 (christoffel g i 0 1 1) u = 0 := by
    simp only [pderiv2, ↓reduceIte]
    rw [show (fun t : ℝ => christoffel g i 0 1 1 (t, u.2)) = fun _ => 0 from
      funext fun t => c011 (t, u.2) huy, deriv_const]
  have hpd2 : pderiv2 1 (christoffel g i 0 0 1) u = 1 / u.2 ^ 2 := by
    simp only [pderiv2, one_ne_zero, ↓reduceIte]
    have hev : (fun t : ℝ => christoffel g i 0 0 1 (u.1, t)) =ᶠ[nhds u.2] fun t => -1 * t⁻¹ :=
      Filter.eventually_of_mem (isOpen_Ioi.mem_nhds hu) fun t (ht : 0 < t) => by
        dsimp only; rw [c001 (u.1, t) (ne_of_gt ht)]; ring
    have hni := (hasDerivAt_inv huy).const_mul (-1 : ℝ)
    rw [hev.deriv_eq, hni.deriv]; ring
  unfold gaussCurvChart
  simp only [Fin.sum_univ_two, Fin.isValue, hE, hF, hG, zero_mul, add_zero, hpd1, hpd2,
    zero_sub, c000 u huy, c001 u huy, c010 u huy, c011 u huy, c101 u huy, c111 u huy, mul_zero]
  field_simp [hmne, huy]; ring

/-! #### Section 6: Riemannian metrics and volume measures on `UHP` and `Surf` -/

structure CollarProfile where
  m : ℝ
  w : ℝ → ℝ
  φ : ℝ → ℝ
  hm : 0 < m
  hw : ContDiff ℝ (⊤ : ℕ∞) w
  hφ : ContDiff ℝ (⊤ : ℕ∞) φ
  hwp : ∀ r, 0 < w r
  hφp : ∀ r, 0 < φ r
  hout : ∀ r, 1 < |r| → w r = 1 ∧ φ r = Real.cosh r

noncomputable def profE (P : CollarProfile) : Gamma ⊕ Unit → ℝ × ℝ → ℝ
  | Sum.inl _, u => P.m ^ 2 * P.w u.1 ^ 2
  | Sum.inr (), u => P.m ^ 2 / u.2 ^ 2

def profF : Gamma ⊕ Unit → ℝ × ℝ → ℝ := fun _ _ => 0

noncomputable def profG (P : CollarProfile) : Gamma ⊕ Unit → ℝ × ℝ → ℝ
  | Sum.inl _, u => P.m ^ 2 * P.φ u.1 ^ 2
  | Sum.inr (), u => P.m ^ 2 / u.2 ^ 2

lemma prof_equivariant (P : CollarProfile) (g : Gamma) (i j : Gamma ⊕ Unit) {u : ℝ × ℝ}
    (hu : u ∈ (tildeChart i).target ∩
      (tildeChart i).symm ⁻¹' (gAct g ⁻¹' (tildeChart j).source))
    (ξ : ℝ × ℝ) :
    let w := fderiv ℝ ((tildeChart j) ∘ gAct g ∘ (tildeChart i).symm) u ξ
    let u' := tildeChart j (gAct g ((tildeChart i).symm u))
    profE P i u * ξ.1 ^ 2 + 2 * profF i u * ξ.1 * ξ.2 + profG P i u * ξ.2 ^ 2 =
      profE P j u' * w.1 ^ 2 + 2 * profF j u' * w.1 * w.2 + profG P j u' * w.2 ^ 2 := by
  have inl_inr : ∀ (gg q : Gamma) (v : ℝ × ℝ)
      (_ : v ∈ (collarChart q).target ∩
        (collarChart q).symm ⁻¹' (gAct gg ⁻¹' outerChart.source)) (η : ℝ × ℝ),
      let w := fderiv ℝ (outerChart ∘ gAct gg ∘ (collarChart q).symm) v η
      let v' := outerChart (gAct gg ((collarChart q).symm v))
      P.m ^ 2 * P.w v.1 ^ 2 * η.1 ^ 2 + P.m ^ 2 * P.φ v.1 ^ 2 * η.2 ^ 2 =
        P.m ^ 2 / v'.2 ^ 2 * w.1 ^ 2 + P.m ^ 2 / v'.2 ^ 2 * w.2 ^ 2 := by
    intro gg q v hv η
    have houter : gAct (gg * q) (fermi v) ∈ outerOpen := by
      have : gAct gg (gAct q (fermi v)) ∈ outerOpen := hv.2
      rwa [← gAct_mul] at this
    have hv1 : 1 < |v.1| := by
      have hh : 1 < |(fermiCoord (gg * q) (gAct (gg * q) (fermi v))).1| := houter (gg * q)
      rw [fermiCoord, gAct_inv_left, fermi, fermiInv_fermiRaw] at hh; exact hh
    obtain ⟨hw1, hφ1⟩ := P.hout v.1 hv1
    have hfun : (outerChart ∘ gAct gg ∘ (collarChart q).symm) =
        (mobRaw (gammaSL2 (gg * q)) ∘ fermiRaw) := by
      funext x; change (gAct gg (gAct q (fermi x))).1 = _; rw [← gAct_mul]; rfl
    have hfd : HasFDerivAt (mobRaw (gammaSL2 (gg * q)) ∘ fermiRaw)
        ((mobDerivCLM (gammaSL2 (gg * q)) (fermiRaw v)).comp (fermiDerivCLM v)) v :=
      (hasFDerivAt_mobRaw _ (fermiRaw_snd_pos v)).comp v (hasFDerivAt_fermiRaw v)
    dsimp only
    rw [hfun, hfd.fderiv, hw1, hφ1]
    have hv' : outerChart (gAct gg ((collarChart q).symm v)) =
        mobRaw (gammaSL2 (gg * q)) (fermiRaw v) := congrFun hfun v
    rw [hv', ContinuousLinearMap.comp_apply]
    have h1 := mobDerivCLM_norm_sq (gammaSL2 (gg * q)) (fermiRaw_snd_pos v) (fermiDerivCLM v η)
    have h2 := fermiDerivCLM_pullback v η
    calc P.m ^ 2 * 1 ^ 2 * η.1 ^ 2 + P.m ^ 2 * Real.cosh v.1 ^ 2 * η.2 ^ 2
        = P.m ^ 2 * (η.1 ^ 2 + Real.cosh v.1 ^ 2 * η.2 ^ 2) := by ring
      _ = P.m ^ 2 * (((mobDerivCLM (gammaSL2 (gg * q)) (fermiRaw v) (fermiDerivCLM v η)).1 ^ 2 +
            (mobDerivCLM (gammaSL2 (gg * q)) (fermiRaw v) (fermiDerivCLM v η)).2 ^ 2) /
            (mobRaw (gammaSL2 (gg * q)) (fermiRaw v)).2 ^ 2) := by rw [h1, h2]
      _ = _ := by ring
  cases i with
  | inl qi =>
    cases j with
    | inl qj =>
      have h1 : gAct (g * qi) (fermi u) ∈ collarOpen (g * qi) :=
        (mem_collarOpen_iff (g * qi) _).mpr ⟨u, hu.1, rfl⟩
      have h2 : gAct (g * qi) (fermi u) ∈ collarOpen qj := by
        have : gAct g (gAct qi (fermi u)) ∈ collarOpen qj := hu.2
        rwa [← gAct_mul] at this
      obtain ⟨k, hq, _⟩ := collarOpen_overlap h1 h2
      have hshift : EqOn ((collarChart qj) ∘ gAct g ∘ (collarChart qi).symm)
          (fun v : ℝ × ℝ => (v.1, v.2 + k * L0)) {v : ℝ × ℝ | |v.1| < 2} := fun v _ => by
        change fermiInv (gAct qj⁻¹ (gAct g (gAct qi (fermi v)))).1 = _
        rw [← gAct_mul g qi, ← gAct_mul qj⁻¹, hq,
          show qj⁻¹ * (qj * gamma0 ^ k) = gamma0 ^ k by group,
          fermiInv_shift_zpow, fermi, fermiInv_fermiRaw]
      dsimp only [tildeChart] at hu
      have hfd : HasFDerivAt (fun v : ℝ × ℝ => (v.1, v.2 + (k : ℝ) * L0))
          (ContinuousLinearMap.id ℝ (ℝ × ℝ)) u :=
        (hasFDerivAt_fst.prodMk (hasFDerivAt_snd.add_const ((k : ℝ) * L0))).congr_fderiv
          (ContinuousLinearMap.ext fun v => by simp)
      have hu1' : |u.1| < 2 := hu.1
      have hnhds' : {v : ℝ × ℝ | |v.1| < 2} ∈ nhds u :=
        (isOpen_lt (continuous_abs.comp continuous_fst) continuous_const).mem_nhds hu1'
      have hfeq : fderiv ℝ ((collarChart qj) ∘ gAct g ∘ (collarChart qi).symm) u =
          ContinuousLinearMap.id ℝ (ℝ × ℝ) :=
        (Filter.EventuallyEq.fderiv_eq (Filter.eventually_of_mem hnhds' hshift)).trans hfd.fderiv
      have hu' : (collarChart qj (gAct g ((collarChart qi).symm u))).1 = u.1 := by
        have hsh : collarChart qj (gAct g ((collarChart qi).symm u)) =
            (u.1, u.2 + (k : ℝ) * L0) := hshift hu1'
        rw [hsh]
      dsimp only [tildeChart, profE, profF, profG]; rw [hfeq, hu']; simp
    | inr _ =>
      dsimp only [tildeChart, profE, profF, profG]
      have := inl_inr g qi u hu ξ; dsimp only at this; linarith
  | inr _ =>
    cases j with
    | inl qj =>
      dsimp only [tildeChart] at hu
      set u' := collarChart qj (gAct g (outerChart.symm u))
      have hu2 : 0 < u.2 := hu.1.1
      have hsymm_u : outerChart.symm u = ⟨u, hu2⟩ := by
        change (if hp : 0 < u.2 then ⟨u, hp⟩ else iPt) = _; rw [dif_pos hu2]
      have hu'_mem : u' ∈ (collarChart qj).target ∩
          (collarChart qj).symm ⁻¹' (gAct g⁻¹ ⁻¹' outerChart.source) := by
        refine ⟨(collarChart qj).map_source hu.2, ?_⟩
        change gAct g⁻¹ ((collarChart qj).symm u') ∈ outerOpen
        rw [(collarChart qj).left_inv hu.2, gAct_inv_left, hsymm_u]; exact hu.1.2
      let F1 := (collarChart qj) ∘ gAct g ∘ outerChart.symm
      let F2 := outerChart ∘ gAct g⁻¹ ∘ (collarChart qj).symm
      have hdom1_open : IsOpen (outerChart.target ∩
          outerChart.symm ⁻¹' (gAct g ⁻¹' (collarChart qj).source)) :=
        outerChart.continuousOn_invFun.isOpen_inter_preimage outerChart.open_target
          ((collarChart qj).open_source.preimage (continuous_mob (gammaSL2 g)))
      have hdom2_open : IsOpen ((collarChart qj).target ∩
          (collarChart qj).symm ⁻¹' (gAct g⁻¹ ⁻¹' outerChart.source)) :=
        (collarChart qj).continuousOn_invFun.isOpen_inter_preimage (collarChart qj).open_target
          (outerChart.open_source.preimage (continuous_mob (gammaSL2 g⁻¹)))
      have hd1 : DifferentiableAt ℝ F1 u :=
        ((tilde_trans_smooth_pos g (Sum.inr ()) (Sum.inl qj)).1.contDiffAt
          (hdom1_open.mem_nhds hu)).differentiableAt (by simp)
      have hd2 : DifferentiableAt ℝ F2 u' :=
        ((tilde_trans_smooth_pos g⁻¹ (Sum.inl qj) (Sum.inr ())).1.contDiffAt
          (hdom2_open.mem_nhds hu'_mem)).differentiableAt (by simp)
      have hcomp_id : F2 ∘ F1 =ᶠ[nhds u] id :=
        Filter.eventually_of_mem (hdom1_open.mem_nhds hu) fun v hv => by
          dsimp only [Function.comp, F1, F2]
          rw [(collarChart qj).left_inv hv.2, gAct_inv_left, outerChart.right_inv hv.1]; rfl
      have hlin : fderiv ℝ F2 u' (fderiv ℝ F1 u ξ) = ξ := by
        have hc := (HasFDerivAt.comp u hd2.hasFDerivAt hd1.hasFDerivAt).unique
          ((hasFDerivAt_id u).congr_of_eventuallyEq hcomp_id)
        exact congrArg (fun L : (ℝ × ℝ) →L[ℝ] (ℝ × ℝ) => L ξ) hc
      have hu'' : outerChart (gAct g⁻¹ ((collarChart qj).symm u')) = u := by
        dsimp only [u']; rw [(collarChart qj).left_inv hu.2, gAct_inv_left, outerChart.right_inv hu.1]
      have hrev := inl_inr g⁻¹ qj u' hu'_mem (fderiv ℝ F1 u ξ)
      dsimp only at hrev
      rw [show fderiv ℝ (outerChart ∘ gAct g⁻¹ ∘ (collarChart qj).symm) u' (fderiv ℝ F1 u ξ) = ξ
        from hlin, hu''] at hrev
      dsimp only [tildeChart, profE, profF, profG]; linarith
    | inr _ =>
      dsimp only [tildeChart] at hu
      have hu2 : 0 < u.2 := hu.1.1
      have hnhds : uhpOpen ∈ nhds u := isOpen_uhpOpen.mem_nhds hu2
      have heq : EqOn (outerChart ∘ gAct g ∘ outerChart.symm) (mobRaw (gammaSL2 g)) uhpOpen :=
        fun v (hv : 0 < v.2) => by
          change (gAct g (if hp : 0 < v.2 then ⟨v, hp⟩ else iPt)).1 = _
          rw [dif_pos hv]; rfl
      have hfeq : fderiv ℝ (outerChart ∘ gAct g ∘ outerChart.symm) u =
          mobDerivCLM (gammaSL2 g) u :=
        (Filter.EventuallyEq.fderiv_eq (Filter.eventually_of_mem hnhds heq)).trans
          (hasFDerivAt_mobRaw (gammaSL2 g) hu2).fderiv
      have hu' : outerChart (gAct g (outerChart.symm u)) = mobRaw (gammaSL2 g) u := heq hu2
      dsimp only [tildeChart, profE, profF, profG]; rw [hfeq, hu']
      have h1 := mobDerivCLM_norm_sq (gammaSL2 g) hu2 ξ
      calc P.m ^ 2 / u.2 ^ 2 * ξ.1 ^ 2 + 2 * 0 * ξ.1 * ξ.2 + P.m ^ 2 / u.2 ^ 2 * ξ.2 ^ 2
          = P.m ^ 2 * ((ξ.1 ^ 2 + ξ.2 ^ 2) / u.2 ^ 2) := by ring
        _ = P.m ^ 2 * (((mobDerivCLM (gammaSL2 g) u ξ).1 ^ 2 +
              (mobDerivCLM (gammaSL2 g) u ξ).2 ^ 2) / (mobRaw (gammaSL2 g) u).2 ^ 2) := by
            rw [h1]
        _ = _ := by ring

noncomputable def mkTildeMetric (P : CollarProfile) : RiemannianMetric tildeAtlas where
  E := profE P
  F := profF
  G := profG P
  smooth_E i := by
    cases i with
    | inl _ => exact (contDiff_const.mul ((P.hw.comp contDiff_fst).pow 2)).contDiffOn
    | inr _ =>
      intro u hu
      exact (ContDiffAt.div (𝕜 := ℝ) contDiffAt_const (contDiffAt_snd.pow 2)
        (pow_ne_zero 2 (ne_of_gt hu.1))).contDiffWithinAt
  smooth_F _ := contDiffOn_const
  smooth_G i := by
    cases i with
    | inl _ => exact (contDiff_const.mul ((P.hφ.comp contDiff_fst).pow 2)).contDiffOn
    | inr _ =>
      intro u hu
      exact (ContDiffAt.div (𝕜 := ℝ) contDiffAt_const (contDiffAt_snd.pow 2)
        (pow_ne_zero 2 (ne_of_gt hu.1))).contDiffWithinAt
  pos_E i u hu := by
    cases i with
    | inl _ => exact mul_pos (sq_pos_of_pos P.hm) (sq_pos_of_pos (P.hwp u.1))
    | inr _ => exact div_pos (sq_pos_of_pos P.hm) (sq_pos_of_pos hu.1)
  pos_det i u hu := by
    cases i with
    | inl _ =>
      dsimp [profE, profF, profG]; rw [sq (0 : ℝ), mul_zero, sub_zero]
      exact mul_pos (mul_pos (sq_pos_of_pos P.hm) (sq_pos_of_pos (P.hwp u.1)))
        (mul_pos (sq_pos_of_pos P.hm) (sq_pos_of_pos (P.hφp u.1)))
    | inr _ =>
      dsimp [profE, profF, profG]; rw [sq (0 : ℝ), mul_zero, sub_zero]
      exact mul_self_pos.mpr (ne_of_gt (div_pos (sq_pos_of_pos P.hm) (sq_pos_of_pos hu.1)))
  compat i j u hu ξ := by
    have hu1 : u ∈ (tildeChart i).target ∩
        (tildeChart i).symm ⁻¹' (gAct 1 ⁻¹' (tildeChart j).source) := by
      refine ⟨hu.1, ?_⟩
      change gAct 1 ((tildeChart i).symm u) ∈ (tildeChart j).source
      rw [gAct_one]; exact hu.2
    have h := prof_equivariant P 1 i j hu1 ξ
    have heq : (tildeChart j) ∘ gAct 1 ∘ (tildeChart i).symm =
        (tildeChart j) ∘ (tildeChart i).symm := funext fun v => by simp [gAct_one]
    dsimp only at h ⊢
    rw [heq, gAct_one] at h; exact h

noncomputable def mkSurfMetric (P : CollarProfile) : RiemannianMetric surfAtlas where
  E i := profE P i.1.2.2
  F i := profF i.1.2.2
  G i := profG P i.1.2.2
  smooth_E i := ((mkTildeMetric P).smooth_E i.1.2.2).mono (surfChart_target_subset i)
  smooth_F _ := contDiffOn_const
  smooth_G i := ((mkTildeMetric P).smooth_G i.1.2.2).mono (surfChart_target_subset i)
  pos_E i u hu := (mkTildeMetric P).pos_E i.1.2.2 u (surfChart_target_subset i hu)
  pos_det i u hu := (mkTildeMetric P).pos_det i.1.2.2 u (surfChart_target_subset i hu)
  compat i₁ i₂ u hu ξ := by
    obtain ⟨g, V, hVo, huV, hVsub, hVeq⟩ :=
      local_lift_surfChart i₁.1.2.2 i₂ ⟨surfChart_target_subset i₁ hu.1, hu.2⟩
    have hfeq : fderiv ℝ ((surfChart i₂) ∘ (surfChart i₁).symm) u =
        fderiv ℝ ((tildeChart i₂.1.2.2) ∘ gAct g ∘ (tildeChart i₁.1.2.2).symm) u :=
      Filter.EventuallyEq.fderiv_eq (Filter.eventually_of_mem (hVo.mem_nhds huV) hVeq)
    have hueq : surfChart i₂ ((surfChart i₁).symm u) =
        tildeChart i₂.1.2.2 (gAct g ((tildeChart i₁.1.2.2).symm u)) := hVeq huV
    dsimp only; change _ =
      profE P i₂.1.2.2 (surfChart i₂ ((surfChart i₁).symm u)) *
        (fderiv ℝ ((surfChart i₂) ∘ (surfChart i₁).symm) u ξ).1 ^ 2 +
      2 * profF i₂.1.2.2 (surfChart i₂ ((surfChart i₁).symm u)) *
        (fderiv ℝ ((surfChart i₂) ∘ (surfChart i₁).symm) u ξ).1 *
        (fderiv ℝ ((surfChart i₂) ∘ (surfChart i₁).symm) u ξ).2 +
      profG P i₂.1.2.2 (surfChart i₂ ((surfChart i₁).symm u)) *
        (fderiv ℝ ((surfChart i₂) ∘ (surfChart i₁).symm) u ξ).2 ^ 2
    rw [hfeq, hueq]
    exact prof_equivariant P g i₁.1.2.2 i₂.1.2.2 (hVsub huV) ξ

lemma isPullbackMetric_mk (P : CollarProfile) :
    IsPullbackMetric surfAtlas tildeAtlas surfPi (mkSurfMetric P) (mkTildeMetric P) := by
  intro j i u hu ξ
  obtain ⟨g, V, hVo, huV, hVsub, hVeq⟩ := local_lift_surfChart j i hu
  have hfeq : fderiv ℝ ((surfChart i) ∘ surfPi ∘ (tildeChart j).symm) u =
      fderiv ℝ ((tildeChart i.1.2.2) ∘ gAct g ∘ (tildeChart j).symm) u :=
    Filter.EventuallyEq.fderiv_eq (Filter.eventually_of_mem (hVo.mem_nhds huV) hVeq)
  have hueq : surfChart i (surfPi ((tildeChart j).symm u)) =
      tildeChart i.1.2.2 (gAct g ((tildeChart j).symm u)) := hVeq huV
  change profE P j u * ξ.1 ^ 2 + 2 * profF j u * ξ.1 * ξ.2 + profG P j u * ξ.2 ^ 2 =
    profE P i.1.2.2 (surfChart i (surfPi ((tildeChart j).symm u))) *
      (fderiv ℝ ((surfChart i) ∘ surfPi ∘ (tildeChart j).symm) u ξ).1 ^ 2 +
    2 * profF i.1.2.2 (surfChart i (surfPi ((tildeChart j).symm u))) *
      (fderiv ℝ ((surfChart i) ∘ surfPi ∘ (tildeChart j).symm) u ξ).1 *
      (fderiv ℝ ((surfChart i) ∘ surfPi ∘ (tildeChart j).symm) u ξ).2 +
    profG P i.1.2.2 (surfChart i (surfPi ((tildeChart j).symm u))) *
      (fderiv ℝ ((surfChart i) ∘ surfPi ∘ (tildeChart j).symm) u ξ).2 ^ 2
  rw [hfeq, hueq]
  exact prof_equivariant P g j i.1.2.2 (hVsub huV) ξ

noncomputable def hypProfile : CollarProfile where
  m := 1
  w := fun _ => 1
  φ := Real.cosh
  hm := zero_lt_one
  hw := contDiff_const
  hφ := Real.contDiff_cosh
  hwp := fun _ => zero_lt_one
  hφp := Real.cosh_pos
  hout := fun _ _ => ⟨rfl, rfl⟩

noncomputable def seqProfile (n : ℕ) : CollarProfile where
  m := (n : ℝ) + 1
  w := wFn n
  φ := phiTilde
  hm := by positivity
  hw := contDiff_wFn n
  hφ := contDiff_phiTilde
  hwp := wFn_pos n
  hφp := phiTilde_pos
  hout := fun r hr => ⟨wFn_eq_one (by linarith), phiTilde_eq_cosh (le_of_lt hr)⟩

noncomputable def tildeHyp : RiemannianMetric tildeAtlas := mkTildeMetric hypProfile
noncomputable def surfHyp : RiemannianMetric surfAtlas := mkSurfMetric hypProfile
noncomputable def tildeMet (n : ℕ) : RiemannianMetric tildeAtlas := mkTildeMetric (seqProfile n)
noncomputable def surfMet (n : ℕ) : RiemannianMetric surfAtlas := mkSurfMetric (seqProfile n)

lemma gaussCurv_surfHyp (p : Surf) : gaussCurv surfAtlas surfHyp p = -1 := by
  unfold gaussCurv
  set i := Classical.choose (surfAtlas.covers p)
  have hmem : surfAtlas.chart i p ∈ (tildeChart i.1.2.2).target :=
    surfChart_target_subset i
      ((surfAtlas.chart i).map_source (Classical.choose_spec (surfAtlas.covers p)))
  rcases h : i.1.2.2 with q | ⟨⟩
  · rw [gaussCurvChart_warped surfHyp i zero_lt_one contDiff_const Real.contDiff_cosh
      (fun _ => zero_lt_one) Real.cosh_pos
      (fun v => by simp [surfHyp, mkSurfMetric, h, profE, hypProfile])
      (fun _ => rfl)
      (fun v => by simp [surfHyp, mkSurfMetric, h, profG, hypProfile]),
      Real.deriv_cosh, Real.deriv_sinh, deriv_const]
    have hc : Real.cosh (surfAtlas.chart i p).1 ≠ 0 := ne_of_gt (Real.cosh_pos _)
    field_simp [hc]; ring
  · rw [h] at hmem
    rw [gaussCurvChart_uhp surfHyp i zero_lt_one
      (fun v => by simp [surfHyp, mkSurfMetric, h, profE, hypProfile])
      (fun _ => rfl)
      (fun v => by simp [surfHyp, mkSurfMetric, h, profG, hypProfile])
      hmem.1]
    norm_num

lemma isNonposCurved_surfMet (n : ℕ) : IsNonposCurved surfAtlas (surfMet n) := by
  intro i u hu
  have hmem : u ∈ (tildeChart i.1.2.2).target := surfChart_target_subset i hu
  set m : ℝ := (n : ℝ) + 1
  have hm : 0 < m := by positivity
  rcases h : i.1.2.2 with q | ⟨⟩
  · rw [gaussCurvChart_warped (surfMet n) i hm (contDiff_wFn n) contDiff_phiTilde
      (wFn_pos n) phiTilde_pos
      (fun v => by simp [surfMet, mkSurfMetric, h, profE, seqProfile, m])
      (fun _ => rfl)
      (fun v => by simp [surfMet, mkSurfMetric, h, profG, seqProfile, m]),
      deriv_phiTilde, deriv_psi1Fn]
    have hden : 0 < m ^ 2 * phiTilde u.1 * wFn n u.1 ^ 3 := by
      have := phiTilde_pos u.1; have := wFn_pos n u.1; positivity
    refine div_nonpos_of_nonpos_of_nonneg ?_ (le_of_lt hden)
    by_cases hr : |u.1| ≤ 1 / 2
    · rw [psiFn_eq_zero hr, psi1Fn_eq_zero hr]; simp
    · push Not at hr
      have hw' : deriv (wFn n) u.1 = 0 := by
        have hev : wFn n =ᶠ[nhds u.1] fun _ => (1 : ℝ) :=
          Filter.eventually_of_mem
            ((isOpen_lt continuous_const continuous_abs).mem_nhds
              (show (1 / 4 : ℝ) < |u.1| by linarith))
            fun t (ht : 1 / 4 < |t|) => wFn_eq_one (le_of_lt ht)
        rw [hev.deriv_eq, deriv_const]
      rw [hw', mul_zero, add_zero]
      exact mul_nonpos_of_nonpos_of_nonneg (neg_nonpos.mpr (psiFn_nonneg u.1))
        (le_of_lt (wFn_pos n u.1))
  · rw [h] at hmem
    rw [gaussCurvChart_uhp (surfMet n) i hm
      (fun v => by simp [surfMet, mkSurfMetric, h, profE, seqProfile, m])
      (fun _ => rfl)
      (fun v => by simp [surfMet, mkSurfMetric, h, profG, seqProfile, m])
      hmem.1]
    exact neg_nonpos.mpr (by positivity)

noncomputable def tildeDens (P : CollarProfile) (z : UHP) : ℝ :=
  if hz : ∃ q : Gamma, z ∈ collarOpen q then
    let r := (fermiCoord (Classical.choose hz) z).1
    P.m ^ 2 * (P.w r * P.φ r / Real.cosh r) / z.1.2 ^ 2
  else P.m ^ 2 / z.1.2 ^ 2

lemma tildeDens_collar (P : CollarProfile) (q : Gamma) {z : UHP} (hz : z ∈ collarOpen q) :
    tildeDens P z =
      P.m ^ 2 * (P.w (fermiCoord q z).1 * P.φ (fermiCoord q z).1 /
        Real.cosh (fermiCoord q z).1) / z.1.2 ^ 2 := by
  have hex : ∃ q' : Gamma, z ∈ collarOpen q' := ⟨q, hz⟩
  simp only [tildeDens, dif_pos hex]
  obtain ⟨_, _, hfc⟩ := collarOpen_overlap (Classical.choose_spec hex) hz
  rw [congrArg Prod.fst hfc]

lemma tildeDens_outer (P : CollarProfile) {z : UHP} (hz : z ∈ outerOpen) :
    tildeDens P z = P.m ^ 2 / z.1.2 ^ 2 := by
  by_cases hex : ∃ q : Gamma, z ∈ collarOpen q
  · obtain ⟨q, hq⟩ := hex
    rw [tildeDens_collar P q hq]
    obtain ⟨hw1, hφ1⟩ := P.hout _ (hz q)
    rw [hw1, hφ1, one_mul, div_self (ne_of_gt (Real.cosh_pos _)), mul_one]
  · rw [tildeDens, dif_neg hex]

lemma tildeDens_pos (P : CollarProfile) (z : UHP) : 0 < tildeDens P z := by
  by_cases hex : ∃ q : Gamma, z ∈ collarOpen q
  · obtain ⟨q, hq⟩ := hex; rw [tildeDens_collar P q hq]
    have := P.hm; have := P.hwp (fermiCoord q z).1; have := P.hφp (fermiCoord q z).1
    have := Real.cosh_pos (fermiCoord q z).1; have := z.2; positivity
  · simp only [tildeDens, dif_neg hex]; have := P.hm; have := z.2; positivity

lemma continuous_tildeDens (P : CollarProfile) : Continuous (tildeDens P) := by
  refine continuous_iff_continuousAt.mpr fun z => ?_
  by_cases hex : ∃ q : Gamma, z ∈ collarOpen q
  · obtain ⟨q, hq⟩ := hex
    have hr : Continuous fun x : UHP => (fermiCoord q x).1 :=
      continuous_fst.comp (continuous_fermiCoord q)
    have hy : Continuous fun x : UHP => x.1.2 := continuous_snd.comp continuous_subtype_val
    have hcont : Continuous fun x : UHP =>
        P.m ^ 2 * (P.w (fermiCoord q x).1 * P.φ (fermiCoord q x).1 /
          Real.cosh (fermiCoord q x).1) / x.1.2 ^ 2 :=
      (continuous_const.mul
        (((P.hw.continuous.comp hr).mul (P.hφ.continuous.comp hr)).div
          (Real.continuous_cosh.comp hr) fun _ => ne_of_gt (Real.cosh_pos _))).div
        (hy.pow 2) fun x => pow_ne_zero 2 (ne_of_gt x.2)
    exact hcont.continuousAt.congr (Filter.eventually_of_mem ((isOpen_collarOpen q).mem_nhds hq)
      fun x hx => (tildeDens_collar P q hx).symm)
  · have hz : z ∈ outerOpen := fun q =>
      lt_of_lt_of_le one_lt_two (not_lt.mp fun h => hex ⟨q, h⟩)
    have hcont : Continuous fun x : UHP => P.m ^ 2 / x.1.2 ^ 2 :=
      continuous_const.div ((continuous_snd.comp continuous_subtype_val).pow 2)
        fun x => pow_ne_zero 2 (ne_of_gt x.2)
    exact hcont.continuousAt.congr (Filter.eventually_of_mem (isOpen_outerOpen.mem_nhds hz)
      fun x hx => (tildeDens_outer P hx).symm)

lemma tildeDens_gAct (P : CollarProfile) (g : Gamma) (z : UHP) :
    tildeDens P (gAct g z) = tildeDens P z * mobDen (gammaSL2 g) z.1 ^ 2 := by
  have hden : mobDen (gammaSL2 g) z.1 ≠ 0 := ne_of_gt (mobDen_pos (gammaSL2 g) z.2)
  have hy : z.1.2 ≠ 0 := ne_of_gt z.2
  have hsnd : (gAct g z).1.2 = z.1.2 / mobDen (gammaSL2 g) z.1 := rfl
  by_cases hex : ∃ q : Gamma, z ∈ collarOpen q
  · obtain ⟨q, hq⟩ := hex
    have hfc : fermiCoord (g * q) (gAct g z) = fermiCoord q z := by
      change fermiInv (gAct (g * q)⁻¹ (gAct g z)).1 = fermiInv (gAct q⁻¹ z).1
      rw [mul_inv_rev, gAct_mul, gAct_inv_left]
    have hgq : gAct g z ∈ collarOpen (g * q) := by
      change |(fermiCoord (g * q) (gAct g z)).1| < 2; rwa [hfc]
    rw [tildeDens_collar P (g * q) hgq, tildeDens_collar P q hq, hfc, hsnd]
    field_simp [hden, hy]
  · have hz : z ∈ outerOpen := fun q =>
      lt_of_lt_of_le one_lt_two (not_lt.mp fun h => hex ⟨q, h⟩)
    have hgz : gAct g z ∈ outerOpen := fun q => by
      have : fermiCoord q (gAct g z) = fermiCoord (g⁻¹ * q) z := by
        change fermiInv (gAct q⁻¹ (gAct g z)).1 = fermiInv (gAct (g⁻¹ * q)⁻¹ z).1
        rw [mul_inv_rev, inv_inv, gAct_mul]
      rw [this]; exact hz (g⁻¹ * q)
    rw [tildeDens_outer P hgz, tildeDens_outer P hz, hsnd]
    field_simp [hden, hy]

noncomputable def uhpLeb : Measure UHP := volume.comap Subtype.val

noncomputable def mkTildeVol (P : CollarProfile) : Measure UHP :=
  uhpLeb.withDensity (fun z => ENNReal.ofReal (tildeDens P z))

lemma mkTildeVol_apply (P : CollarProfile) {W : Set UHP} (hW : MeasurableSet W) :
    mkTildeVol P W =
      ∫⁻ p in Subtype.val '' W,
        ENNReal.ofReal (if hp : 0 < p.2 then tildeDens P ⟨p, hp⟩ else 0) ∂volume := by
  have hemb : MeasurableEmbedding (Subtype.val : UHP → ℝ × ℝ) :=
    MeasurableEmbedding.subtype_coe isOpen_uhpOpen.measurableSet
  let F : ℝ × ℝ → ℝ≥0∞ := fun p =>
    ENNReal.ofReal (if hp : 0 < p.2 then tildeDens P ⟨p, hp⟩ else 0)
  rw [mkTildeVol, withDensity_apply _ hW]
  have hmap : Measure.map (Subtype.val : UHP → ℝ × ℝ) (uhpLeb.restrict W) =
      volume.restrict (Subtype.val '' W) := by
    ext S hS
    rw [Measure.map_apply measurable_subtype_coe hS,
      Measure.restrict_apply (measurable_subtype_coe hS),
      uhpLeb, hemb.comap_apply, Measure.restrict_apply hS,
      image_inter Subtype.coe_injective, image_preimage_eq_inter_range]
    have hrc : range (Subtype.val : UHP → ℝ × ℝ) = uhpOpen := Subtype.range_coe
    rw [hrc]
    congr 1; ext p; simp only [mem_inter_iff]
    exact ⟨fun ⟨⟨h1, _⟩, h2⟩ => ⟨h1, h2⟩,
      fun ⟨h1, h2⟩ => ⟨⟨h1, by obtain ⟨z, _, rfl⟩ := h2; exact z.2⟩, h2⟩⟩
  change ∫⁻ z in W, ENNReal.ofReal (tildeDens P z) ∂uhpLeb =
    ∫⁻ p, F p ∂(volume.restrict (Subtype.val '' W))
  rw [← hmap, hemb.lintegral_map]
  exact lintegral_congr fun z => by simp [F, z.2]

lemma mkTildeVol_gAct (P : CollarProfile) (g : Gamma) {W : Set UHP} (hW : MeasurableSet W) :
    mkTildeVol P (gAct g '' W) = mkTildeVol P W := by
  have hemb : MeasurableEmbedding (Subtype.val : UHP → ℝ × ℝ) :=
    MeasurableEmbedding.subtype_coe isOpen_uhpOpen.measurableSet
  have hgW : MeasurableSet (gAct g '' W) := by
    have : gAct g '' W = gAct g⁻¹ ⁻¹' W := by
      ext z; exact ⟨by rintro ⟨w, hw, rfl⟩; show gAct g⁻¹ (gAct g w) ∈ W; rwa [gAct_inv_left],
                    fun hz => ⟨gAct g⁻¹ z, hz, gAct_inv_right g z⟩⟩
    exact this ▸ (continuous_mob (gammaSL2 g⁻¹)).measurable hW
  rw [mkTildeVol_apply P hgW, mkTildeVol_apply P hW]
  set S : Set (ℝ × ℝ) := Subtype.val '' W
  have hSm : MeasurableSet S := hemb.measurableSet_image.mpr hW
  have himg : Subtype.val '' (gAct g '' W) = mobRaw (gammaSL2 g) '' S := by
    ext p; simp only [S, mem_image]
    exact ⟨by rintro ⟨_, ⟨w, hw, rfl⟩, rfl⟩; exact ⟨w.1, ⟨w, hw, rfl⟩, rfl⟩,
           by rintro ⟨_, ⟨w, hw, rfl⟩, rfl⟩; exact ⟨gAct g w, ⟨w, hw, rfl⟩, rfl⟩⟩
  have hinj : InjOn (mobRaw (gammaSL2 g)) S := by
    rintro _ ⟨w₁, _, rfl⟩ _ ⟨w₂, _, rfl⟩ h
    have : gAct g w₁ = gAct g w₂ := Subtype.ext h
    have : w₁ = w₂ := by rw [← gAct_inv_left g w₁, this, gAct_inv_left]
    rw [this]
  have hfd : ∀ p ∈ S, HasFDerivWithinAt (mobRaw (gammaSL2 g))
      (mobDerivCLM (gammaSL2 g) p) S p := by
    rintro _ ⟨w, _, rfl⟩; exact (hasFDerivAt_mobRaw (gammaSL2 g) w.2).hasFDerivWithinAt
  rw [himg, (have : (volume : Measure (ℝ × ℝ)).IsAddHaarMeasure := by rw [Measure.volume_eq_prod]; infer_instance
    lintegral_image_eq_lintegral_abs_det_fderiv_mul volume) hSm hfd hinj]
  refine setLIntegral_congr_fun hSm fun p hp => ?_
  obtain ⟨w, _, rfl⟩ := hp
  have hw2 : 0 < w.1.2 := w.2
  have hmw2 : 0 < (mobRaw (gammaSL2 g) w.1).2 := mobRaw_snd_pos _ hw2
  simp only [dif_pos hw2, dif_pos hmw2]
  have hdet : |(mobDerivCLM (gammaSL2 g) w.1).det| = 1 / mobDen (gammaSL2 g) w.1 ^ 2 := by
    change |LinearMap.det (mobDerivCLM (gammaSL2 g) w.1).toLinearMap| = _
    rw [mobDerivCLM_det _ hw2, abs_of_pos (by have := mobDen_pos (gammaSL2 g) hw2; positivity)]
  rw [hdet, show (⟨mobRaw (gammaSL2 g) w.1, hmw2⟩ : UHP) = gAct g w from rfl,
    tildeDens_gAct P g w]
  have hdp : 0 < mobDen (gammaSL2 g) w.1 := mobDen_pos _ hw2
  rw [← ENNReal.ofReal_mul (by positivity)]
  congr 1; field_simp [ne_of_gt hdp]

lemma mkTildeVol_collar (P : CollarProfile) (q : Gamma) {V : Set (ℝ × ℝ)}
    (hVm : MeasurableSet V) (hVsub : V ⊆ {u : ℝ × ℝ | |u.1| < 2}) :
    mkTildeVol P ((fun u => gAct q (fermi u)) '' V) =
      ∫⁻ u in V, ENNReal.ofReal (P.m ^ 2 * P.w u.1 * P.φ u.1) ∂volume := by
  let ψ : ℝ × ℝ → ℝ × ℝ := mobRaw (gammaSL2 q) ∘ fermiRaw
  let ψ' : ℝ × ℝ → (ℝ × ℝ) →L[ℝ] (ℝ × ℝ) := fun u =>
    (mobDerivCLM (gammaSL2 q) (fermiRaw u)).comp (fermiDerivCLM u)
  have hfd : ∀ u ∈ V, HasFDerivWithinAt ψ (ψ' u) V u := fun u _ =>
    ((hasFDerivAt_mobRaw _ (fermiRaw_snd_pos u)).comp u (hasFDerivAt_fermiRaw u)).hasFDerivWithinAt
  have hinj : InjOn ψ V := fun u₁ _ u₂ _ h => by
    have h1 : gAct q (fermi u₁) = gAct q (fermi u₂) := Subtype.ext h
    have h2 : fermi u₁ = fermi u₂ := by rw [← gAct_inv_left q (fermi u₁), h1, gAct_inv_left]
    simpa [fermi, fermiInv_fermiRaw] using congrArg (fun w : UHP => fermiInv w.1) h2
  have hWm : MeasurableSet ((fun u => gAct q (fermi u)) '' V) := by
    have heq : (fun u => gAct q (fermi u)) '' V = collarOpen q ∩ fermiCoord q ⁻¹' V := by
      ext z; simp only [mem_image, mem_inter_iff, mem_preimage]
      refine ⟨?_, fun ⟨hzc, hzV⟩ => ⟨fermiCoord q z, hzV, (collarChart q).left_inv hzc⟩⟩
      rintro ⟨u, huV, rfl⟩
      have hfc : fermiCoord q (gAct q (fermi u)) = u := by
        simp [fermiCoord, gAct_inv_left, fermi, fermiInv_fermiRaw]
      exact ⟨(mem_collarOpen_iff q _).mpr ⟨u, hVsub huV, rfl⟩, by rwa [hfc]⟩
    rw [heq]
    exact (isOpen_collarOpen q).measurableSet.inter ((continuous_fermiCoord q).measurable hVm)
  have himg : Subtype.val '' ((fun u => gAct q (fermi u)) '' V) = ψ '' V := by
    ext p; simp [ψ, gAct, mob, fermi, image_image]
  rw [mkTildeVol_apply P hWm, himg,
    (have : (volume : Measure (ℝ × ℝ)).IsAddHaarMeasure := by rw [Measure.volume_eq_prod]; infer_instance
    lintegral_image_eq_lintegral_abs_det_fderiv_mul volume) hVm hfd hinj]
  refine setLIntegral_congr_fun hVm fun u hu => ?_
  have hpos : 0 < (ψ u).2 := mobRaw_snd_pos _ (fermiRaw_snd_pos u)
  simp only [dif_pos hpos]
  have hd : 0 < mobDen (gammaSL2 q) (fermiRaw u) := mobDen_pos _ (fermiRaw_snd_pos u)
  have hc : 0 < Real.cosh u.1 := Real.cosh_pos u.1
  have he : 0 < Real.exp u.2 := Real.exp_pos u.2
  have hdet : |(ψ' u).det| =
      (Real.exp (2 * u.2) / Real.cosh u.1) / mobDen (gammaSL2 q) (fermiRaw u) ^ 2 := by
    change |LinearMap.det ((mobDerivCLM _ _).toLinearMap.comp (fermiDerivCLM u).toLinearMap)| = _
    rw [LinearMap.det_comp, mobDerivCLM_det _ (fermiRaw_snd_pos u), fermiDerivCLM_det,
      abs_of_pos (by positivity)]
    ring
  have hcol : (⟨ψ u, hpos⟩ : UHP) ∈ collarOpen q :=
    (mem_collarOpen_iff q _).mpr ⟨u, hVsub hu, rfl⟩
  have hfc : fermiCoord q ⟨ψ u, hpos⟩ = u := by
    change fermiCoord q (gAct q (fermi u)) = u
    simp [fermiCoord, gAct_inv_left, fermi, fermiInv_fermiRaw]
  have he2 : Real.exp (2 * u.2) = Real.exp u.2 ^ 2 := by
    rw [show 2 * u.2 = u.2 + u.2 by ring, Real.exp_add, sq]
  have hsnd : (ψ u).2 = (Real.exp u.2 / Real.cosh u.1) / mobDen (gammaSL2 q) (fermiRaw u) := rfl
  rw [hdet, tildeDens_collar P q hcol, hfc]
  dsimp only; rw [hsnd, he2, ← ENNReal.ofReal_mul (by positivity)]
  congr 1; field_simp [ne_of_gt hd, ne_of_gt hc, ne_of_gt he]

lemma isRiemannianVolMeasure_mkTilde (P : CollarProfile) :
    IsRiemannianVolMeasure tildeAtlas (mkTildeMetric P) (mkTildeVol P) := by
  intro i U hUm hUsub
  cases i with
  | inl q =>
    let V : Set (ℝ × ℝ) := (collarChart q) '' U
    have hVsub : V ⊆ {u : ℝ × ℝ | |u.1| < 2} :=
      (image_mono hUsub).trans (collarChart q).mapsTo.image_subset
    have hVm : MeasurableSet V := by
      have : V = {u : ℝ × ℝ | |u.1| < 2} ∩ (fun u => gAct q (fermi u)) ⁻¹' U := by
        ext u; simp only [V, mem_image, mem_inter_iff, mem_preimage]
        refine ⟨?_, fun ⟨hu, hU'⟩ => ⟨gAct q (fermi u), hU', (collarChart q).right_inv hu⟩⟩
        rintro ⟨z, hzU, rfl⟩
        exact ⟨hUsub hzU, by convert hzU; exact (collarChart q).left_inv (hUsub hzU)⟩
      rw [this]
      exact (collarChart q).open_target.measurableSet.inter
        (((continuous_mob (gammaSL2 q)).comp
          (Continuous.subtype_mk contDiff_fermiRaw.continuous fermiRaw_snd_pos)).measurable hUm)
    have hUeq : U = (fun u => gAct q (fermi u)) '' V := by
      ext z; simp only [V, mem_image]
      refine ⟨fun hz => ⟨collarChart q z, ⟨z, hz, rfl⟩, (collarChart q).left_inv (hUsub hz)⟩, ?_⟩
      rintro ⟨_, ⟨w, hw, rfl⟩, rfl⟩
      convert hw; exact (collarChart q).left_inv (hUsub hw)
    conv_lhs => rw [hUeq]
    rw [mkTildeVol_collar P q hVm hVsub]
    refine setLIntegral_congr_fun hVm fun u _ => ?_
    congr 1; dsimp [mkTildeMetric, profE, profF, profG]
    have hpos : 0 ≤ P.m ^ 2 * P.w u.1 * P.φ u.1 := by
      have := P.hm; have := P.hwp u.1; have := P.hφp u.1; positivity
    rw [show P.m ^ 2 * P.w u.1 ^ 2 * (P.m ^ 2 * P.φ u.1 ^ 2) - 0 ^ 2 =
        (P.m ^ 2 * P.w u.1 * P.φ u.1) ^ 2 by ring, Real.sqrt_sq hpos]
  | inr _ =>
    have hemb : MeasurableEmbedding (Subtype.val : UHP → ℝ × ℝ) :=
      MeasurableEmbedding.subtype_coe isOpen_uhpOpen.measurableSet
    rw [mkTildeVol_apply P hUm]
    refine setLIntegral_congr_fun (hemb.measurableSet_image.mpr hUm) fun p hp => ?_
    obtain ⟨z, hzU, rfl⟩ := hp
    simp only [dif_pos z.2, tildeDens_outer P (hUsub hzU)]
    dsimp [mkTildeMetric, profE, profF, profG]; congr 1
    have hpos : 0 ≤ P.m ^ 2 / z.1.2 ^ 2 := by have := P.hm; have := z.2; positivity
    rw [show P.m ^ 2 / z.1.2 ^ 2 * (P.m ^ 2 / z.1.2 ^ 2) - 0 ^ 2 =
        (P.m ^ 2 / z.1.2 ^ 2) ^ 2 by ring, Real.sqrt_sq hpos]

lemma exists_countable_ball_cover :
    ∃ zSeq : ℕ → UHP, (⋃ k : ℕ, hypBall (zSeq k) (injRad (zSeq k))) = univ := by
  obtain ⟨S, hScnt, hSeq⟩ :=
    TopologicalSpace.isOpen_iUnion_countable (fun z : UHP => hypBall z (injRad z))
      (fun z => isOpen_hypBall z (injRad z))
  have hne : S.Nonempty := by
    by_contra h0
    rw [Set.not_nonempty_iff_eq_empty.mp h0] at hSeq
    have : iPt ∈ ⋃ z : UHP, hypBall z (injRad z) :=
      mem_iUnion.mpr ⟨iPt, mem_hypBall_self iPt (injRad_pos iPt)⟩
    rw [← hSeq] at this; simp at this
  obtain ⟨f, hf⟩ := hScnt.exists_eq_range hne
  refine ⟨f, ?_⟩
  ext w; simp only [mem_iUnion, mem_univ, iff_true]
  have hw : w ∈ ⋃ z ∈ S, hypBall z (injRad z) := by
    rw [hSeq]; exact mem_iUnion.mpr ⟨w, mem_hypBall_self w (injRad_pos w)⟩
  rw [hf] at hw; simpa using hw

noncomputable def coverCenter : ℕ → UHP := Classical.choose exists_countable_ball_cover

def coverBall (k : ℕ) : Set UHP := hypBall (coverCenter k) (injRad (coverCenter k))

def fundPiece (k : ℕ) : Set UHP :=
  coverBall k \ ⋃ m < k, ⋃ q : Gamma, gAct q '' coverBall m

def fundDom : Set UHP := ⋃ k : ℕ, fundPiece k

lemma measurableSet_fundDom : MeasurableSet fundDom := by
  refine MeasurableSet.iUnion fun k => (isOpen_hypBall _ _).measurableSet.diff ?_
  refine MeasurableSet.biUnion (Set.to_countable _) fun m _ => MeasurableSet.iUnion fun q => ?_
  change MeasurableSet (mob (gammaSL2 q) '' hypBall _ _)
  rw [mob_image_hypBall]; exact (isOpen_hypBall _ _).measurableSet

lemma fundDom_orbit_unique (z : UHP) : ∃! q : Gamma, gAct q z ∈ fundDom := by
  have hex_k : ∃ k : ℕ, ∃ q : Gamma, gAct q z ∈ coverBall k := by
    have : z ∈ ⋃ k : ℕ, coverBall k := by
      rw [show (⋃ k, coverBall k) = univ from Classical.choose_spec exists_countable_ball_cover]
      exact mem_univ z
    obtain ⟨k, hk⟩ := mem_iUnion.mp this
    exact ⟨k, 1, by rwa [gAct_one]⟩
  let k₀ := Nat.find hex_k
  obtain ⟨q₀, hq₀⟩ := Nat.find_spec hex_k
  have hmem : gAct q₀ z ∈ fundPiece k₀ := by
    refine ⟨hq₀, ?_⟩
    intro hbad; simp only [mem_iUnion, mem_image] at hbad
    obtain ⟨m, hm, p, w, hw, heq⟩ := hbad
    exact Nat.find_min hex_k hm ⟨p⁻¹ * q₀, by rw [gAct_mul, ← heq, gAct_inv_left]; exact hw⟩
  refine ⟨q₀, mem_iUnion.mpr ⟨k₀, hmem⟩, fun q₁ hq₁ => ?_⟩
  obtain ⟨k₁, hk₁⟩ := mem_iUnion.mp hq₁
  rcases lt_trichotomy k₀ k₁ with hlt | heq | hgt
  · exfalso; apply hk₁.2
    exact mem_iUnion.mpr ⟨k₀, mem_iUnion.mpr ⟨hlt, mem_iUnion.mpr ⟨q₁ * q₀⁻¹,
      gAct q₀ z, hmem.1, by rw [gAct_mul, gAct_inv_left]⟩⟩⟩
  · subst heq
    have hinj := injOn_surfPi_hypBall (coverCenter k₀) le_rfl hk₁.1 hmem.1
      (by rw [surfPi_gAct, surfPi_gAct])
    have hfix : gAct (q₀⁻¹ * q₁) z = z := by rw [gAct_mul, hinj, gAct_inv_left]
    exact (inv_mul_eq_one.mp (gAct_free hfix)).symm
  · exfalso; apply hmem.2
    exact mem_iUnion.mpr ⟨k₁, mem_iUnion.mpr ⟨hgt, mem_iUnion.mpr ⟨q₀ * q₁⁻¹,
      gAct q₁ z, hk₁.1, by rw [gAct_mul, gAct_inv_left]⟩⟩⟩

noncomputable def mkSurfVol (P : CollarProfile) : Measure Surf :=
  ((mkTildeVol P).restrict fundDom).map surfPi

lemma mkSurfVol_apply (P : CollarProfile) {U : Set Surf} (hU : MeasurableSet U) :
    mkSurfVol P U = mkTildeVol P (fundDom ∩ surfPi ⁻¹' U) := by
  rw [mkSurfVol, Measure.map_apply continuous_surfPi.measurable hU,
    Measure.restrict_apply (continuous_surfPi.measurable hU), inter_comm]

lemma mkSurfVol_image_of_injOn (P : CollarProfile) {W : Set UHP}
    (hWm : MeasurableSet W) (hinj : InjOn surfPi W) (himg : MeasurableSet (surfPi '' W)) :
    mkSurfVol P (surfPi '' W) = mkTildeVol P W := by
  rw [mkSurfVol_apply P himg, preimage_image_surfPi, inter_iUnion]
  have hm1 : ∀ q : Gamma, MeasurableSet (fundDom ∩ gAct q '' W) := fun q => by
    refine measurableSet_fundDom.inter ?_
    have : gAct q '' W = gAct q⁻¹ ⁻¹' W := by
      ext z; exact ⟨by rintro ⟨w, hw, rfl⟩; show gAct q⁻¹ (gAct q w) ∈ W; rwa [gAct_inv_left],
                    fun hz => ⟨gAct q⁻¹ z, hz, gAct_inv_right q z⟩⟩
    exact this ▸ (continuous_mob (gammaSL2 q⁻¹)).measurable hWm
  have hdisj1 : Pairwise fun q₁ q₂ : Gamma =>
      Disjoint (fundDom ∩ gAct q₁ '' W) (fundDom ∩ gAct q₂ '' W) := by
    intro q₁ q₂ hne; refine Set.disjoint_left.mpr ?_
    rintro _ ⟨_, w₁, hw₁, rfl⟩ ⟨_, w₂, hw₂, heq⟩
    have hw : w₁ = w₂ := hinj hw₁ hw₂ (by rw [← surfPi_gAct q₁ w₁, ← heq, surfPi_gAct])
    subst hw
    have : gAct (q₂⁻¹ * q₁) w₁ = w₁ := by rw [gAct_mul, ← heq, gAct_inv_left]
    exact hne (inv_mul_eq_one.mp (gAct_free this)).symm
  rw [measure_iUnion hdisj1 hm1]
  have hterm : ∀ q : Gamma,
      mkTildeVol P (fundDom ∩ gAct q '' W) = mkTildeVol P (W ∩ gAct q⁻¹ '' fundDom) := fun q => by
    rw [← mkTildeVol_gAct P q⁻¹ (hm1 q)]
    congr 1; ext z; simp only [mem_image, mem_inter_iff]
    refine ⟨?_, ?_⟩
    · rintro ⟨_, ⟨hfd, w, hw, rfl⟩, rfl⟩
      rw [gAct_inv_left]; exact ⟨hw, gAct q w, hfd, gAct_inv_left q w⟩
    · rintro ⟨hzW, u, hu, rfl⟩
      exact ⟨u, ⟨hu, gAct q⁻¹ u, hzW, gAct_inv_right q u⟩, rfl⟩
  simp_rw [hterm]
  have hm2 : ∀ q : Gamma, MeasurableSet (W ∩ gAct q⁻¹ '' fundDom) := fun q => by
    refine hWm.inter ?_
    have : gAct q⁻¹ '' fundDom = gAct q ⁻¹' fundDom := by
      ext z; exact ⟨by rintro ⟨w, hw, rfl⟩; show gAct q (gAct q⁻¹ w) ∈ fundDom; rwa [gAct_inv_right],
                    fun hz => ⟨gAct q z, hz, gAct_inv_left q z⟩⟩
    exact this ▸ (continuous_mob (gammaSL2 q)).measurable measurableSet_fundDom
  have hdisj2 : Pairwise fun q₁ q₂ : Gamma =>
      Disjoint (W ∩ gAct q₁⁻¹ '' fundDom) (W ∩ gAct q₂⁻¹ '' fundDom) := by
    intro q₁ q₂ hne
    refine Set.disjoint_left.mpr fun z ⟨_, u₁, hu₁, he₁⟩ ⟨_, u₂, hu₂, he₂⟩ => hne ?_
    have h1 : gAct q₁ z ∈ fundDom := by rw [← he₁, gAct_inv_right]; exact hu₁
    have h2 : gAct q₂ z ∈ fundDom := by rw [← he₂, gAct_inv_right]; exact hu₂
    obtain ⟨_, _, huniq⟩ := fundDom_orbit_unique z
    exact (huniq q₁ h1).trans (huniq q₂ h2).symm
  rw [← measure_iUnion hdisj2 hm2]
  have hpart : (⋃ q : Gamma, W ∩ gAct q⁻¹ '' fundDom) = W := by
    ext z; simp only [mem_iUnion, mem_inter_iff, mem_image]
    refine ⟨fun ⟨_, hz, _⟩ => hz, fun hz => ?_⟩
    obtain ⟨q, hq, _⟩ := fundDom_orbit_unique z
    exact ⟨q, hz, gAct q z, hq, gAct_inv_left q z⟩
  rw [hpart]

lemma isRiemannianVolMeasure_mkSurf (P : CollarProfile) :
    IsRiemannianVolMeasure surfAtlas (mkSurfMetric P) (mkSurfVol P) := by
  intro i U hUm hUsub
  let z := i.1.1; let r := i.1.2.1; let j := i.1.2.2
  have hr : r ≤ injRad z := i.2.2.1
  let W : Set UHP := hypBall z r ∩ surfPi ⁻¹' U
  have hWm : MeasurableSet W :=
    (isOpen_hypBall z r).measurableSet.inter (continuous_surfPi.measurable hUm)
  have hUW : surfPi '' W = U := by
    ext p; simp only [W, mem_image, mem_inter_iff, mem_preimage]
    refine ⟨by rintro ⟨_, ⟨_, hwU⟩, rfl⟩; exact hwU, fun hpU => ?_⟩
    obtain ⟨w, hw, rfl⟩ := hUsub hpU; exact ⟨w, ⟨hw, hpU⟩, rfl⟩
  have hinj : InjOn surfPi W := (injOn_surfPi_hypBall z hr).mono inter_subset_left
  conv_lhs => rw [← hUW]
  rw [mkSurfVol_image_of_injOn P hWm hinj (hUW.symm ▸ hUm),
    isRiemannianVolMeasure_mkTilde P j W hWm (inter_subset_left.trans i.2.2.2)]
  have himg : surfAtlas.chart i '' U = tildeChart j '' W := by
    rw [← hUW]; ext u; simp only [mem_image]
    refine ⟨?_, ?_⟩
    · rintro ⟨_, ⟨w, hw, rfl⟩, rfl⟩
      refine ⟨w, hw, ?_⟩
      change tildeChart j w = tildeChart j (surfPiLocInv z r (surfPi w))
      rw [surfPiLocInv_surfPi z hr hw.1]
    · rintro ⟨w, hw, rfl⟩
      refine ⟨surfPi w, ⟨w, hw, rfl⟩, ?_⟩
      change tildeChart j (surfPiLocInv z r (surfPi w)) = tildeChart j w
      rw [surfPiLocInv_surfPi z hr hw.1]
  rw [himg]; rfl

lemma mkTildeVol_fundCompact_lt_top (P : CollarProfile) : mkTildeVol P fundCompact < ⊤ := by
  have hemb : MeasurableEmbedding (Subtype.val : UHP → ℝ × ℝ) :=
    MeasurableEmbedding.subtype_coe isOpen_uhpOpen.measurableSet
  obtain ⟨M, hM⟩ := isCompact_fundCompact.exists_bound_of_continuousOn
    (continuous_tildeDens P).continuousOn
  have hclosed : IsClosed fundCompact := isCompact_fundCompact.isClosed
  rw [mkTildeVol_apply P hclosed.measurableSet]
  have hR : 2 ≤ cocompR := le_max_left 2 _
  let box : Set (ℝ × ℝ) :=
    Icc (-2 * cocompR) (2 * cocompR) ×ˢ Icc ((2 * cocompR)⁻¹) (2 * cocompR)
  have hsub : Subtype.val '' fundCompact ⊆ box := by
    rintro _ ⟨w, hw, rfl⟩
    have hc : (w.1.1 ^ 2 + w.1.2 ^ 2 + 1) / (2 * w.1.2) ≤ cocompR := by rwa [← hypCosh_iPt]
    have hmul : w.1.1 ^ 2 + w.1.2 ^ 2 + 1 ≤ 2 * cocompR * w.1.2 := by
      linarith [(div_le_iff₀ (mul_pos zero_lt_two w.2)).mp hc]
    have hy2 : w.1.2 ≤ 2 * cocompR := by nlinarith [sq_nonneg w.1.1, w.2]
    have hy1 : (2 * cocompR)⁻¹ ≤ w.1.2 := by
      rw [inv_le_iff_one_le_mul₀ (by positivity)]; nlinarith [sq_nonneg w.1.1, sq_nonneg w.1.2]
    have hab : |w.1.1| ≤ 2 * cocompR :=
      (sq_le_sq₀ (abs_nonneg _) (by positivity)).mp (by rw [sq_abs]; nlinarith)
    have hp := abs_le.mp hab
    have hlo : -2 * cocompR ≤ w.1.1 := by linarith [hp.1]
    exact ⟨⟨hlo, hp.2⟩, hy1, hy2⟩
  calc ∫⁻ p in Subtype.val '' fundCompact,
        ENNReal.ofReal (if hp : 0 < p.2 then tildeDens P ⟨p, hp⟩ else 0) ∂volume
      ≤ ∫⁻ _ in Subtype.val '' fundCompact, ENNReal.ofReal (max M 0) ∂volume := by
        refine setLIntegral_mono' (hemb.measurableSet_image.mpr hclosed.measurableSet) ?_
        rintro _ ⟨w, hw, rfl⟩; simp only [dif_pos w.2]
        refine ENNReal.ofReal_le_ofReal ?_
        have := hM w hw; rw [Real.norm_eq_abs, abs_of_pos (tildeDens_pos P w)] at this
        exact this.trans (le_max_left M 0)
    _ ≤ ENNReal.ofReal (max M 0) * volume box := by
        rw [setLIntegral_const]; exact by gcongr
    _ < ⊤ := by
        refine ENNReal.mul_lt_top ENNReal.ofReal_lt_top ?_
        dsimp [box]; rw [Measure.volume_eq_prod, Measure.prod_prod, Real.volume_Icc, Real.volume_Icc]
        exact ENNReal.mul_lt_top ENNReal.ofReal_lt_top ENNReal.ofReal_lt_top

lemma mkSurfVol_univ_lt_top (P : CollarProfile) : mkSurfVol P univ < ⊤ := by
  have : Nonempty Gamma := ⟨1⟩
  obtain ⟨enum, henum⟩ := exists_surjective_nat Gamma
  let piece : ℕ → Set UHP := fun k =>
    (fundDom ∩ gAct (enum k) ⁻¹' fundCompact) \ ⋃ m < k, gAct (enum m) ⁻¹' fundCompact
  have hpm : ∀ k, MeasurableSet (piece k) := fun k =>
    (measurableSet_fundDom.inter
      ((continuous_mob _).measurable isCompact_fundCompact.isClosed.measurableSet)).diff
      (MeasurableSet.biUnion (Set.to_countable _) fun _ _ =>
        (continuous_mob _).measurable isCompact_fundCompact.isClosed.measurableSet)
  have hcov : fundDom = ⋃ k, piece k := by
    ext z; simp only [mem_iUnion]
    refine ⟨fun hz => ?_, fun ⟨_, hk⟩ => hk.1.1⟩
    have hex : ∃ k, gAct (enum k) z ∈ fundCompact := by
      obtain ⟨u, hu⟩ := exists_gAct_mem_fundCompact z
      obtain ⟨k, rfl⟩ := henum u; exact ⟨k, hu⟩
    refine ⟨Nat.find hex, ⟨hz, Nat.find_spec hex⟩, ?_⟩
    simp only [mem_iUnion, mem_preimage, not_exists]
    exact fun m hm h => Nat.find_min hex hm h
  have hdisj_img : Pairwise fun k₁ k₂ : ℕ =>
      Disjoint (gAct (enum k₁) '' piece k₁) (gAct (enum k₂) '' piece k₂) := by
    intro k₁ k₂ hne; refine Set.disjoint_left.mpr ?_
    rintro _ ⟨z₁, hz₁, rfl⟩ ⟨z₂, hz₂, heq⟩
    have hz : z₁ = z₂ := by
      have htr : gAct ((enum k₂)⁻¹ * enum k₁) z₁ = z₂ := by
        rw [gAct_mul, ← heq, gAct_inv_left]
      obtain ⟨_, _, huniq⟩ := fundDom_orbit_unique z₁
      have h1 := huniq 1 (by dsimp only; rw [gAct_one]; exact hz₁.1.1)
      have h2 := huniq ((enum k₂)⁻¹ * enum k₁) (by dsimp only; rw [htr]; exact hz₂.1.1)
      rw [← htr, h2.trans h1.symm, gAct_one]
    subst hz
    rcases lt_trichotomy k₁ k₂ with hlt | rfl | hgt
    · exact hz₂.2 (mem_iUnion.mpr ⟨k₁, mem_iUnion.mpr ⟨hlt, hz₁.1.2⟩⟩)
    · exact hne rfl
    · exact hz₁.2 (mem_iUnion.mpr ⟨k₂, mem_iUnion.mpr ⟨hgt, hz₂.1.2⟩⟩)
  have himg_m : ∀ k, MeasurableSet (gAct (enum k) '' piece k) := fun k => by
    have : gAct (enum k) '' piece k = gAct (enum k)⁻¹ ⁻¹' piece k := by
      ext z; exact ⟨by rintro ⟨w, hw, rfl⟩; show gAct (enum k)⁻¹ (gAct (enum k) w) ∈ piece k; rwa [gAct_inv_left],
                    fun hz => ⟨gAct (enum k)⁻¹ z, hz, gAct_inv_right _ z⟩⟩
    exact this ▸ (continuous_mob _).measurable (hpm k)
  calc mkSurfVol P univ = mkTildeVol P fundDom := by
        rw [mkSurfVol_apply P MeasurableSet.univ, preimage_univ, inter_univ]
    _ ≤ ∑' k, mkTildeVol P (piece k) := by
        rw [hcov]; exact measure_iUnion_le piece
    _ = ∑' k, mkTildeVol P (gAct (enum k) '' piece k) :=
        tsum_congr fun k => (mkTildeVol_gAct P (enum k) (hpm k)).symm
    _ = mkTildeVol P (⋃ k, gAct (enum k) '' piece k) :=
        (measure_iUnion hdisj_img himg_m).symm
    _ ≤ mkTildeVol P fundCompact := by
        refine measure_mono ?_; rintro _ ⟨_, ⟨_, rfl⟩, _, hz, rfl⟩; exact hz.1.2
    _ < ⊤ := mkTildeVol_fundCompact_lt_top P

noncomputable def tildeHypVol : Measure UHP := mkTildeVol hypProfile
noncomputable def surfHypVol : Measure Surf := mkSurfVol hypProfile
noncomputable def tildeVol (n : ℕ) : Measure UHP := mkTildeVol (seqProfile n)
noncomputable def surfVol (n : ℕ) : Measure Surf := mkSurfVol (seqProfile n)

instance instFiniteSurfHypVol : IsFiniteMeasure surfHypVol :=
  ⟨mkSurfVol_univ_lt_top hypProfile⟩

instance instFiniteSurfVol (n : ℕ) : IsFiniteMeasure (surfVol n) :=
  ⟨mkSurfVol_univ_lt_top (seqProfile n)⟩

def collarBox : Set (ℝ × ℝ) := Ioo (-2 : ℝ) 2 ×ˢ Ico 0 L0

def collarSurf : Set Surf := surfPi '' (fermi '' collarBox)

lemma collarSurf_eq_open : collarSurf = surfPi '' collarOpen 1 := by
  ext p; simp only [collarSurf, collarBox, mem_image]
  refine ⟨?_, ?_⟩
  · rintro ⟨_, ⟨u, hu, rfl⟩, rfl⟩
    exact ⟨fermi u, (mem_collarOpen_iff 1 _).mpr ⟨u, abs_lt.mpr hu.1, by rw [gAct_one]⟩, rfl⟩
  · rintro ⟨z, hz, rfl⟩
    obtain ⟨u, hu, rfl⟩ := (mem_collarOpen_iff 1 z).mp hz
    rw [gAct_one]
    let k : ℤ := ⌊u.2 / L0⌋
    let s : ℝ := u.2 - k * L0
    have hL : 0 < L0 := L0_pos
    have hs0 : 0 ≤ s := by
      dsimp [s, k]; linarith [(le_div_iff₀ hL).mp (Int.floor_le (u.2 / L0))]
    have hs1 : s < L0 := by
      dsimp [s, k]; linarith [(div_lt_iff₀ hL).mp (Int.lt_floor_add_one (u.2 / L0))]
    refine ⟨fermi (u.1, s), ⟨(u.1, s), ⟨abs_lt.mp hu, hs0, hs1⟩, rfl⟩, ?_⟩
    have heq : fermi u = gAct (gamma0 ^ k) (fermi (u.1, s)) := by
      rw [← fermi_shift_zpow]; congr 1; refine Prod.ext rfl ?_; dsimp [s]; ring
    rw [heq, surfPi_gAct]

lemma isOpen_collarSurf : IsOpen collarSurf := by
  rw [collarSurf_eq_open]; exact isOpenMap_surfPi _ (isOpen_collarOpen 1)

lemma injOn_surfPi_fermi_collarBox : InjOn (surfPi ∘ fermi) collarBox := by
  intro u₁ hu₁ u₂ hu₂ heq
  obtain ⟨q, hq⟩ := surfPi_eq_iff.mp heq
  obtain ⟨k, _, hr, hs⟩ := collar_orbit_eq (abs_lt.mpr hu₁.1) (abs_lt.mpr hu₂.1) hq
  have hk0 : k = 0 := by
    have hL : 0 < L0 := L0_pos
    have hk1 : (-1 : ℝ) < (k : ℝ) :=
      lt_of_mul_lt_mul_right (a := L0) (by linarith [hu₁.2.1, hu₁.2.2, hu₂.2.1, hu₂.2.2])
        (le_of_lt hL)
    have hk2 : (k : ℝ) < 1 :=
      lt_of_mul_lt_mul_right (a := L0) (by linarith [hu₁.2.1, hu₁.2.2, hu₂.2.1, hu₂.2.2])
        (le_of_lt hL)
    have h1 : (-1 : ℤ) < k := by exact_mod_cast hk1
    have h2 : k < (1 : ℤ) := by exact_mod_cast hk2
    omega
  exact Prod.ext hr.symm (by rw [hs, hk0]; simp)

lemma injOn_surfPi_collarImg : InjOn surfPi (fermi '' collarBox) := by
  rintro _ ⟨u₁, hu₁, rfl⟩ _ ⟨u₂, hu₂, rfl⟩ heq
  rw [injOn_surfPi_fermi_collarBox hu₁ hu₂ heq]

lemma mkSurfVol_collar_sub (P : CollarProfile) {V : Set (ℝ × ℝ)}
    (hVm : MeasurableSet V) (hVsub : V ⊆ collarBox)
    (hSm : MeasurableSet (surfPi '' (fermi '' V))) :
    mkSurfVol P (surfPi '' (fermi '' V)) =
      ∫⁻ u in V, ENNReal.ofReal (P.m ^ 2 * P.w u.1 * P.φ u.1) ∂volume := by
  have hWm : MeasurableSet (fermi '' V) := by
    have : fermi '' V = (fun z : UHP => fermiInv z.1) ⁻¹' V := by
      ext z; simp only [mem_image, mem_preimage]
      exact ⟨by rintro ⟨u, hu, rfl⟩; simpa [fermi, fermiInv_fermiRaw] using hu,
             fun hz => ⟨fermiInv z.1, hz, Subtype.ext (fermiRaw_fermiInv z.2)⟩⟩
    rw [this]
    have hcf : Continuous fun z : UHP => fermiInv z.1 :=
      (continuous_fermiCoord 1).congr fun z => by simp [fermiCoord, gAct_one]
    exact hcf.measurable hVm
  rw [mkSurfVol_image_of_injOn P hWm (injOn_surfPi_collarImg.mono (image_mono hVsub)) hSm,
    show fermi '' V = (fun u => gAct 1 (fermi u)) '' V by ext z; simp [gAct_one]]
  exact mkTildeVol_collar P 1 hVm fun u hu => abs_lt.mpr (hVsub hu).1

lemma hasGenusAtLeastTwo_surf : HasGenusAtLeastTwo surfAtlas surfHyp surfHypVol := by
  unfold HasGenusAtLeastTwo
  simp_rw [gaussCurv_surfHyp]
  rw [integral_const, Measure.real, smul_eq_mul, mul_neg_one]
  have hcol : surfHypVol collarSurf = ENNReal.ofReal (L0 * (2 * Real.sinh 2)) := by
    unfold surfHypVol collarSurf collarBox
    rw [mkSurfVol_collar_sub hypProfile
      (measurableSet_Ioo.prod measurableSet_Ico) Subset.rfl isOpen_collarSurf.measurableSet]
    simp only [hypProfile, one_pow, one_mul]
    rw [Measure.volume_eq_prod, ← Measure.prod_restrict,
      lintegral_prod (fun p : ℝ × ℝ => ENNReal.ofReal (Real.cosh p.1))
        ((Real.continuous_cosh.comp continuous_fst).aemeasurable.ennreal_ofReal)]
    have hinner : ∀ r : ℝ, ∫⁻ _ in Ico (0 : ℝ) L0, ENNReal.ofReal (Real.cosh r) ∂volume =
        ENNReal.ofReal (L0 * Real.cosh r) := fun r => by
      rw [setLIntegral_const, Real.volume_Ico, sub_zero, mul_comm,
        ← ENNReal.ofReal_mul (le_of_lt L0_pos)]
    simp_rw [hinner]
    have houter : ∫⁻ r in Ioo (-2 : ℝ) 2, ENNReal.ofReal (L0 * Real.cosh r) ∂volume =
        ENNReal.ofReal (∫ r in (-2 : ℝ)..2, L0 * Real.cosh r) := by
      have hint : IntegrableOn (fun r => L0 * Real.cosh r) (Ioo (-2 : ℝ) 2) volume :=
        ((continuous_const.mul Real.continuous_cosh).continuousOn.integrableOn_Icc).mono_set
          Ioo_subset_Icc_self
      rw [← ofReal_integral_eq_lintegral_ofReal hint
          (Filter.Eventually.of_forall fun r =>
            mul_nonneg (le_of_lt L0_pos) (le_of_lt (Real.cosh_pos r))),
        intervalIntegral.integral_of_le (by norm_num),
        Measure.restrict_congr_set Ioo_ae_eq_Ioc]
    rw [houter, intervalIntegral.integral_const_mul, intCosh, Real.sinh_neg]
    congr 1; ring
  have hge : ENNReal.ofReal (L0 * (2 * Real.sinh 2)) ≤ surfHypVol univ :=
    hcol ▸ measure_mono (subset_univ _)
  have hpos : 0 ≤ L0 * (2 * Real.sinh 2) :=
    mul_nonneg (le_of_lt L0_pos)
      (mul_nonneg zero_le_two (Real.sinh_nonneg_iff.mpr (by norm_num)))
  have hreal : L0 * (2 * Real.sinh 2) ≤ (surfHypVol univ).toReal := by
    have := ENNReal.toReal_mono (measure_ne_top surfHypVol univ) hge
    rwa [ENNReal.toReal_ofReal hpos] at this
  have hsinh2 : 5 < 2 * Real.sinh 2 := by
    rw [Real.sinh_eq]
    have he2 : (6 : ℝ) ≤ Real.exp 2 := by
      have := Real.sum_le_exp_of_nonneg (show (0 : ℝ) ≤ 2 by norm_num) 4
      simp [Finset.sum_range_succ, Nat.factorial] at this; linarith
    have hne2 : Real.exp (-2) < 1 := Real.exp_lt_one_iff.mpr (by norm_num)
    linarith
  have harea : 35 < L0 * (2 * Real.sinh 2) := by nlinarith [L0_gt_seven]
  linarith [Real.pi_lt_four]

/-! #### Section 7: Manning volume entropy `E(g_n) -> 0` -/

lemma curveSpeed_eq_of_chart' {M : Type} [TopologicalSpace M] (A : SmoothOrientedAtlas M)
    (g : RiemannianMetric A) {γ : ℝ → M} {t : ℝ} (hγ : ContinuousAt γ t) (j : A.Idx)
    (hj : γ t ∈ (A.chart j).source)
    (hdiff : ∀ k : A.Idx, γ t ∈ (A.chart k).source → DifferentiableAt ℝ ((A.chart k) ∘ γ) t) :
    let u := A.chart j (γ t)
    let ξ := deriv ((A.chart j) ∘ γ) t
    curveSpeed A g γ t =
      Real.sqrt (g.E j u * ξ.1 ^ 2 + 2 * g.F j u * ξ.1 * ξ.2 + g.G j u * ξ.2 ^ 2) := by
  unfold curveSpeed
  set i := Classical.choose (A.covers (γ t))
  have hi : γ t ∈ (A.chart i).source := Classical.choose_spec (A.covers (γ t))
  have hu_mem : A.chart i (γ t) ∈ (A.chart i).target ∩
      (A.chart i).symm ⁻¹' (A.chart j).source :=
    ⟨(A.chart i).map_source hi, by
      change (A.chart i).symm (A.chart i (γ t)) ∈ (A.chart j).source
      rwa [(A.chart i).left_inv hi]⟩
  have hdom_open : IsOpen ((A.chart i).target ∩ (A.chart i).symm ⁻¹' (A.chart j).source) :=
    (A.chart i).continuousOn_invFun.isOpen_inter_preimage (A.chart i).open_target
      (A.chart j).open_source
  have htr : DifferentiableAt ℝ ((A.chart j) ∘ (A.chart i).symm) (A.chart i (γ t)) :=
    ((A.smooth_transition i j).contDiffAt (hdom_open.mem_nhds hu_mem)).differentiableAt (by simp)
  have hci : HasDerivAt ((A.chart i) ∘ γ) (deriv ((A.chart i) ∘ γ) t) t := (hdiff i hi).hasDerivAt
  have hev : ((A.chart j) ∘ γ) =ᶠ[nhds t]
      (((A.chart j) ∘ (A.chart i).symm) ∘ ((A.chart i) ∘ γ)) :=
    Filter.eventually_of_mem (hγ.preimage_mem_nhds ((A.chart i).open_source.mem_nhds hi))
      fun s (hs : γ s ∈ (A.chart i).source) => by
        dsimp only [Function.comp]; rw [(A.chart i).left_inv hs]
  have hcj : HasDerivAt ((A.chart j) ∘ γ)
      (fderiv ℝ ((A.chart j) ∘ (A.chart i).symm) (A.chart i (γ t))
        (deriv ((A.chart i) ∘ γ) t)) t :=
    (HasFDerivAt.comp_hasDerivAt (𝕜 := ℝ) t htr.hasFDerivAt hci).congr_of_eventuallyEq hev
  have hcompat := g.compat i j (A.chart i (γ t)) hu_mem (deriv ((A.chart i) ∘ γ) t)
  have hu' : A.chart j ((A.chart i).symm (A.chart i (γ t))) = A.chart j (γ t) := by
    rw [(A.chart i).left_inv hi]
  dsimp only at hcompat ⊢
  rw [hcj.deriv, hcompat, hu']

lemma curveSpeed_tildeHyp_raw {γ : ℝ → UHP} {t : ℝ} (hγ : ContinuousAt γ t)
    (hdiff : ∀ k : Gamma ⊕ Unit, γ t ∈ (tildeChart k).source →
      DifferentiableAt ℝ ((tildeChart k) ∘ γ) t) :
    HasDerivAt (Subtype.val ∘ γ) (deriv (Subtype.val ∘ γ) t) t ∧
      curveSpeed tildeAtlas tildeHyp γ t =
        Real.sqrt ((deriv (Subtype.val ∘ γ) t).1 ^ 2 + (deriv (Subtype.val ∘ γ) t).2 ^ 2) /
          (γ t).1.2 := by
  obtain ⟨j, hj⟩ := tildeAtlas.covers (γ t)
  have hsp := curveSpeed_eq_of_chart' tildeAtlas tildeHyp hγ j hj hdiff
  dsimp only at hsp
  cases j with
  | inl q =>
    have hci := (hdiff (Sum.inl q) hj).hasDerivAt
    have hev : (Subtype.val ∘ γ) =ᶠ[nhds t]
        ((mobRaw (gammaSL2 q) ∘ fermiRaw) ∘ ((collarChart q) ∘ γ)) :=
      Filter.eventually_of_mem (hγ.preimage_mem_nhds ((isOpen_collarOpen q).mem_nhds hj))
        fun s (hs : γ s ∈ collarOpen q) => by
          change (γ s).1 = ((collarChart q).symm (collarChart q (γ s))).1
          rw [(collarChart q).left_inv hs]
    set u := collarChart q (γ t)
    have hψ : HasFDerivAt (mobRaw (gammaSL2 q) ∘ fermiRaw)
        ((mobDerivCLM (gammaSL2 q) (fermiRaw u)).comp (fermiDerivCLM u)) u :=
      (hasFDerivAt_mobRaw _ (fermiRaw_snd_pos u)).comp u (hasFDerivAt_fermiRaw u)
    have hraw := (hψ.comp_hasDerivAt t hci).congr_of_eventuallyEq hev
    refine ⟨hraw.differentiableAt.hasDerivAt, ?_⟩
    rw [hsp, hraw.deriv, ContinuousLinearMap.comp_apply]
    have hγt : (γ t).1 = mobRaw (gammaSL2 q) (fermiRaw u) := by
      change (γ t).1 = ((collarChart q).symm u).1; rw [(collarChart q).left_inv hj]
    rw [hγt, ← Real.sqrt_sq (le_of_lt (mobRaw_snd_pos (gammaSL2 q) (fermiRaw_snd_pos u))),
      ← Real.sqrt_div (by positivity),
      mobDerivCLM_norm_sq _ (fermiRaw_snd_pos u), fermiDerivCLM_pullback]
    have hE0 : tildeHyp.E (Sum.inl q) u = 1 := by simp [tildeHyp, mkTildeMetric, profE, hypProfile]
    have hF0 : tildeHyp.F (Sum.inl q) u = 0 := rfl
    have hG0 : tildeHyp.G (Sum.inl q) u = Real.cosh u.1 ^ 2 := by
      simp [tildeHyp, mkTildeMetric, profG, hypProfile]
    dsimp only [tildeAtlas]
    change Real.sqrt (tildeHyp.E (Sum.inl q) u * _ + 2 * tildeHyp.F (Sum.inl q) u * _ * _ +
      tildeHyp.G (Sum.inl q) u * _) = _
    rw [hE0, hF0, hG0]; congr 1; ring
  | inr u0 =>
    cases u0
    have hci : HasDerivAt (Subtype.val ∘ γ) (deriv (Subtype.val ∘ γ) t) t :=
      (hdiff (Sum.inr ()) hj).hasDerivAt
    refine ⟨hci, ?_⟩
    rw [hsp, ← Real.sqrt_sq (le_of_lt (γ t).2), ← Real.sqrt_div (by positivity)]
    have hE0 : tildeHyp.E (Sum.inr ()) (γ t).1 = 1 / (γ t).1.2 ^ 2 := by
      simp [tildeHyp, mkTildeMetric, profE, hypProfile]
    have hF0 : tildeHyp.F (Sum.inr ()) (γ t).1 = 0 := rfl
    have hG0 : tildeHyp.G (Sum.inr ()) (γ t).1 = 1 / (γ t).1.2 ^ 2 := by
      simp [tildeHyp, mkTildeMetric, profG, hypProfile]
    have hcoe : (tildeAtlas.chart (Sum.inr PUnit.unit) : UHP → ℝ × ℝ) = Subtype.val := rfl
    rw [hcoe]
    change Real.sqrt (tildeHyp.E (Sum.inr ()) (γ t).1 * _ +
      2 * tildeHyp.F (Sum.inr ()) (γ t).1 * _ * _ +
      tildeHyp.G (Sum.inr ()) (γ t).1 * _) = _
    rw [hE0, hF0, hG0]; congr 1; ring

lemma hypDist_sub_le_lintegral {γ : ℝ → UHP} {a b : ℝ} (hab : a < b)
    (hcont : ContinuousOn γ (Icc a b))
    (hc1 : ∀ t ∈ Ioo a b, ∀ j : Gamma ⊕ Unit, γ t ∈ (tildeChart j).source →
      ContDiffAt ℝ 1 ((tildeChart j) ∘ γ) t) :
    ENNReal.ofReal (hypDist iPt (γ b) - hypDist iPt (γ a)) ≤
      ∫⁻ t in Ioc a b, ENNReal.ofReal (curveSpeed tildeAtlas tildeHyp γ t) ∂volume := by
  set s : ℝ → ℝ := curveSpeed tildeAtlas tildeHyp γ
  have hs_nonneg : ∀ t, 0 ≤ s t := fun _ => Real.sqrt_nonneg _
  have hs_cont : ContinuousOn s (Ioo a b) := by
    refine isOpen_Ioo.continuousOn_iff.mpr fun t ht => ?_
    have hγt : ContinuousAt γ t := hcont.continuousAt (Icc_mem_nhds ht.1 ht.2)
    obtain ⟨j, hj⟩ := tildeAtlas.covers (γ t)
    let gfun : ℝ → ℝ := fun τ =>
      let u := tildeChart j (γ τ)
      let ξ := deriv ((tildeChart j) ∘ γ) τ
      Real.sqrt (tildeHyp.E j u * ξ.1 ^ 2 + 2 * tildeHyp.F j u * ξ.1 * ξ.2 +
        tildeHyp.G j u * ξ.2 ^ 2)
    have hopen : Ioo a b ∩ γ ⁻¹' (tildeChart j).source ∈ nhds t :=
      Filter.inter_mem (isOpen_Ioo.mem_nhds ht)
        (hγt.preimage_mem_nhds ((tildeChart j).open_source.mem_nhds hj))
    have heq : s =ᶠ[nhds t] gfun := Filter.eventually_of_mem hopen fun τ ⟨hτ, hτj⟩ =>
      curveSpeed_eq_of_chart' tildeAtlas tildeHyp
        (hcont.continuousAt (Icc_mem_nhds hτ.1 hτ.2)) j hτj
        fun k hk => (hc1 τ hτ k hk).differentiableAt one_ne_zero
    have hu_cont : ContinuousAt (fun τ => tildeChart j (γ τ)) t :=
      ContinuousAt.comp
        ((tildeChart j).continuousOn_toFun.continuousAt
          ((tildeChart j).open_source.mem_nhds hj)) hγt
    have hξ_cont : ContinuousAt (deriv ((tildeChart j) ∘ γ)) t := by
      have h01 : ContDiffAt ℝ ((0 : ℕ) + 1) ((tildeChart j) ∘ γ) t := by
        simpa using hc1 t ht j hj
      obtain ⟨f', ⟨U, hUt, hfa⟩, hf'c⟩ := contDiffAt_succ_iff_hasFDerivAt.mp h01
      have hca : ContinuousAt (fun τ => f' τ 1) t :=
        hf'c.continuousAt.clm_apply continuousAt_const
      exact hca.congr (Filter.eventually_of_mem hUt fun τ hτ => (hfa τ hτ).hasDerivAt.deriv.symm)
    have htu : tildeChart j (γ t) ∈ (tildeChart j).target := (tildeChart j).map_source hj
    have hE : ContinuousAt (fun τ => tildeHyp.E j (tildeChart j (γ τ))) t :=
      ContinuousAt.comp ((tildeHyp.smooth_E j).continuousOn.continuousAt
        ((tildeChart j).open_target.mem_nhds htu)) hu_cont
    have hF : ContinuousAt (fun τ => tildeHyp.F j (tildeChart j (γ τ))) t :=
      ContinuousAt.comp ((tildeHyp.smooth_F j).continuousOn.continuousAt
        ((tildeChart j).open_target.mem_nhds htu)) hu_cont
    have hG : ContinuousAt (fun τ => tildeHyp.G j (tildeChart j (γ τ))) t :=
      ContinuousAt.comp ((tildeHyp.smooth_G j).continuousOn.continuousAt
        ((tildeChart j).open_target.mem_nhds htu)) hu_cont
    have h1 : ContinuousAt (fun τ => (deriv ((tildeChart j) ∘ γ) τ).1) t :=
      ContinuousAt.comp continuous_fst.continuousAt hξ_cont
    have h2 : ContinuousAt (fun τ => (deriv ((tildeChart j) ∘ γ) τ).2) t :=
      ContinuousAt.comp continuous_snd.continuousAt hξ_cont
    have hg_cont : ContinuousAt gfun t :=
      ContinuousAt.comp Real.continuous_sqrt.continuousAt
        (((hE.mul (h1.pow 2)).add (((continuousAt_const.mul hF).mul h1).mul h2)).add
          (hG.mul (h2.pow 2)))
    exact hg_cont.congr heq.symm
  have hinner : ∀ δ : ℝ, 0 < δ → a + δ < b - δ →
      ENNReal.ofReal (hypDist iPt (γ (b - δ)) - hypDist iPt (γ (a + δ))) ≤
        ∫⁻ t in Ioc a b, ENNReal.ofReal (s t) ∂volume := by
    intro δ _ hδlt
    set a' := a + δ; set b' := b - δ
    have hsub_oo : Icc a' b' ⊆ Ioo a b := fun t ht => ⟨by linarith [ht.1], by linarith [ht.2]⟩
    have hsub_oc : Ioc a' b' ⊆ Ioc a b := fun t ht => ⟨by linarith [ht.1], by linarith [ht.2]⟩
    have hf_le_eps : ∀ ε : ℝ, 0 < ε →
        hypDist iPt (γ b') - hypDist iPt (γ a') ≤ (∫ t in a'..b', s t) + ε * (b' - a') := by
      intro ε hε
      let f : ℝ → ℝ := fun t => hypDist iPt (γ t)
      let clamp : ℝ → ℝ := fun t => max a' (min b' t)
      have hclamp_mem : ∀ t, clamp t ∈ Ioo a b := fun t =>
        hsub_oo ⟨le_max_left _ _, max_le (le_of_lt hδlt) (min_le_left _ _)⟩
      let B' : ℝ → ℝ := fun t => s (clamp t) + ε
      have hB'_cont : Continuous B' :=
        (hs_cont.comp_continuous (continuous_const.max (continuous_const.min continuous_id))
          hclamp_mem).add continuous_const
      let B : ℝ → ℝ := fun t => f a' + ∫ u in a'..t, B' u
      have hB_deriv : ∀ t, HasDerivAt B (B' t) t := fun t => by
        simpa [B] using (intervalIntegral.integral_hasStrictDerivAt_right
          (hB'_cont.intervalIntegrable a' t) (hB'_cont.stronglyMeasurableAtFilter volume (nhds t))
          hB'_cont.continuousAt).hasDerivAt.const_add (f a')
      have hf_cont : ContinuousOn f (Icc a' b') :=
        ContinuousOn.comp (g := fun w => hypDist iPt w)
          (continuous_hypDist_right iPt).continuousOn
          (hcont.mono fun t ht => ⟨le_of_lt (hsub_oo ht).1, le_of_lt (hsub_oo ht).2⟩)
          (mapsTo_univ _ _)
      have hslope : ∀ t ∈ Ico a' b', ∀ r : ℝ, s t < r →
          ∃ᶠ τ in nhdsWithin t (Ioi t), slope f t τ < r := by
        intro t ht r hsr
        have htoo : t ∈ Ioo a b := hsub_oo ⟨ht.1, le_of_lt ht.2⟩
        have hγt : ContinuousAt γ t := hcont.continuousAt (Icc_mem_nhds htoo.1 htoo.2)
        obtain ⟨hraw, hsp⟩ := curveSpeed_tildeHyp_raw hγt
          (fun k hk => (hc1 t htoo k hk).differentiableAt one_ne_zero)
        set v := deriv (Subtype.val ∘ γ) t
        have hraw1 : HasDerivAt (fun τ => (γ τ).1.1) v.1 t :=
          HasFDerivAt.comp_hasDerivAt (𝕜 := ℝ) t
            (ContinuousLinearMap.fst ℝ ℝ ℝ).hasFDerivAt hraw
        have hraw2 : HasDerivAt (fun τ => (γ τ).1.2) v.2 t :=
          HasFDerivAt.comp_hasDerivAt (𝕜 := ℝ) t
            (ContinuousLinearMap.snd ℝ ℝ ℝ).hasFDerivAt hraw
        have hs1 : Tendsto (fun τ => ((γ τ).1.1 - (γ t).1.1) / (τ - t))
            (nhdsWithin t (Ioi t)) (nhds v.1) :=
          ((hasDerivAt_iff_tendsto_slope.mp hraw1).mono_left
            (nhdsWithin_mono t fun _ (h : t < _) => ne_of_gt h)).congr
            fun _ => by simp [slope_def_field]
        have hs2 : Tendsto (fun τ => ((γ τ).1.2 - (γ t).1.2) / (τ - t))
            (nhdsWithin t (Ioi t)) (nhds v.2) :=
          ((hasDerivAt_iff_tendsto_slope.mp hraw2).mono_left
            (nhdsWithin_mono t fun _ (h : t < _) => ne_of_gt h)).congr
            fun _ => by simp [slope_def_field]
        have hnum' : Tendsto (fun τ =>
            Real.sqrt (((γ τ).1.1 - (γ t).1.1) ^ 2 + ((γ τ).1.2 - (γ t).1.2) ^ 2) / (τ - t))
            (nhdsWithin t (Ioi t)) (nhds (Real.sqrt (v.1 ^ 2 + v.2 ^ 2))) :=
          (Real.continuous_sqrt.continuousAt.tendsto.comp ((hs1.pow 2).add (hs2.pow 2))).congr'
            (Filter.eventually_of_mem self_mem_nhdsWithin fun τ (hτ : t < τ) => by
              have hpos : 0 < τ - t := sub_pos.mpr hτ
              dsimp only [Function.comp_def]
              have hne : τ - t ≠ 0 := ne_of_gt hpos
              rw [show (((γ τ).1.1 - (γ t).1.1) / (τ - t)) ^ 2 +
                  (((γ τ).1.2 - (γ t).1.2) / (τ - t)) ^ 2 =
                  (((γ τ).1.1 - (γ t).1.1) ^ 2 + ((γ τ).1.2 - (γ t).1.2) ^ 2) / (τ - t) ^ 2
                  by field_simp [hne],
                Real.sqrt_div (by positivity), Real.sqrt_sq (le_of_lt hpos)])
        have hden : Tendsto (fun τ => Real.sqrt ((γ t).1.2 * (γ τ).1.2))
            (nhdsWithin t (Ioi t)) (nhds (γ t).1.2) := by
          have hyc : ContinuousAt (fun τ => (γ τ).1.2) t :=
            ((continuous_snd.comp continuous_subtype_val).continuousAt (x := γ t)).comp hγt
          have h1 : Tendsto (fun τ => (γ t).1.2 * (γ τ).1.2)
              (nhdsWithin t (Ioi t)) (nhds ((γ t).1.2 ^ 2)) := by
            rw [sq]; exact (hyc.tendsto.const_mul (γ t).1.2).mono_left nhdsWithin_le_nhds
          simpa only [Function.comp_def, Real.sqrt_sq (le_of_lt (γ t).2)] using
            Real.continuous_sqrt.continuousAt.tendsto.comp h1
        have hlim := hnum'.div hden (ne_of_gt (γ t).2)
        rw [← hsp] at hlim
        refine Filter.Eventually.frequently ?_
        filter_upwards [hlim.eventually (gt_mem_nhds hsr), self_mem_nhdsWithin] with τ hτ hgt
        have hpos : 0 < τ - t := sub_pos.mpr hgt
        have htri : f τ - f t ≤ hypDist (γ t) (γ τ) := by
          linarith [hypDist_triangle iPt (γ t) (γ τ)]
        have hle : slope f t τ ≤
            Real.sqrt (((γ τ).1.1 - (γ t).1.1) ^ 2 + ((γ τ).1.2 - (γ t).1.2) ^ 2) / (τ - t) /
              Real.sqrt ((γ t).1.2 * (γ τ).1.2) := by
          rw [slope_def_field]
          calc (f τ - f t) / (τ - t)
              ≤ hypDist (γ t) (γ τ) / (τ - t) := div_le_div_of_nonneg_right htri (le_of_lt hpos)
            _ ≤ (Real.sqrt (((γ t).1.1 - (γ τ).1.1) ^ 2 + ((γ t).1.2 - (γ τ).1.2) ^ 2) /
                  Real.sqrt ((γ t).1.2 * (γ τ).1.2)) / (τ - t) :=
                div_le_div_of_nonneg_right (hypDist_le_euclid _ _) (le_of_lt hpos)
            _ = _ := by rw [div_right_comm]; congr 2; ring
        exact lt_of_le_of_lt hle hτ
      have hbound := image_le_of_liminf_slope_right_lt_deriv_boundary hf_cont hslope
        (by simp [B]) hB_deriv
        (fun t ht _ => by
          dsimp [B']; rw [show clamp t = t by
            simp [clamp, min_eq_right (le_of_lt ht.2), max_eq_right ht.1]]; linarith)
        (right_mem_Icc.mpr (le_of_lt hδlt))
      have hint_eq : ∫ u in a'..b', B' u = (∫ u in a'..b', s u) + ε * (b' - a') := by
        have hcongr : ∫ u in a'..b', B' u = ∫ u in a'..b', (s u + ε) :=
          intervalIntegral.integral_congr fun u hu => by
            rw [Set.uIcc_of_le (le_of_lt hδlt)] at hu
            simp [B', clamp, min_eq_right hu.2, max_eq_right hu.1]
        rw [hcongr, intervalIntegral.integral_add
          ((hs_cont.mono hsub_oo).intervalIntegrable_of_Icc (le_of_lt hδlt))
          intervalIntegrable_const, intervalIntegral.integral_const, smul_eq_mul, mul_comm]
      dsimp [B, f] at hbound; linarith
    have hf_le : hypDist iPt (γ b') - hypDist iPt (γ a') ≤ ∫ t in a'..b', s t :=
      le_of_forall_pos_lt_add fun η hη => by
        have hba : 0 < b' - a' := sub_pos.mpr hδlt
        have := hf_le_eps (η / (2 * (b' - a'))) (by positivity)
        have hmul : η / (2 * (b' - a')) * (b' - a') = η / 2 := by field_simp [ne_of_gt hba]
        linarith
    calc ENNReal.ofReal (hypDist iPt (γ b') - hypDist iPt (γ a'))
        ≤ ENNReal.ofReal (∫ t in a'..b', s t) := ENNReal.ofReal_le_ofReal hf_le
      _ = ∫⁻ t in Ioc a' b', ENNReal.ofReal (s t) ∂volume := by
          have hint : IntegrableOn s (Ioc a' b') volume :=
            (hs_cont.mono hsub_oo).integrableOn_Icc.mono_set Ioc_subset_Icc_self
          rw [intervalIntegral.integral_of_le (le_of_lt hδlt),
            ofReal_integral_eq_lintegral_ofReal hint
              (Filter.Eventually.of_forall hs_nonneg)]
      _ ≤ ∫⁻ t in Ioc a b, ENNReal.ofReal (s t) ∂volume := lintegral_mono_set hsub_oc
  have hdf : Continuous (fun w : UHP => hypDist iPt w) :=
    continuous_hypDist_right iPt
  have hcb : Tendsto (fun δ : ℝ => hypDist iPt (γ (b - δ)))
      (nhdsWithin 0 (Ioi 0)) (nhds (hypDist iPt (γ b))) := by
    refine hdf.continuousAt.tendsto.comp
      ((hcont b (right_mem_Icc.mpr (le_of_lt hab))).tendsto.comp ?_)
    refine tendsto_nhdsWithin_of_tendsto_nhds_of_eventually_within _
      (by
        have hc : Continuous (fun δ : ℝ => b - δ) := continuous_const.sub continuous_id
        have ht := (hc.tendsto (0 : ℝ)).mono_left (nhdsWithin_le_nhds (s := Ioi (0 : ℝ)))
        rwa [sub_zero] at ht) ?_
    filter_upwards [Ioo_mem_nhdsGT (sub_pos.mpr hab)] with δ hδ
    exact ⟨by linarith [hδ.2], by linarith [hδ.1]⟩
  have hca : Tendsto (fun δ : ℝ => hypDist iPt (γ (a + δ)))
      (nhdsWithin 0 (Ioi 0)) (nhds (hypDist iPt (γ a))) := by
    refine hdf.continuousAt.tendsto.comp
      ((hcont a (left_mem_Icc.mpr (le_of_lt hab))).tendsto.comp ?_)
    refine tendsto_nhdsWithin_of_tendsto_nhds_of_eventually_within _
      (by
        have hc : Continuous (fun δ : ℝ => a + δ) := continuous_const.add continuous_id
        have ht := (hc.tendsto (0 : ℝ)).mono_left (nhdsWithin_le_nhds (s := Ioi (0 : ℝ)))
        rwa [add_zero] at ht) ?_
    filter_upwards [Ioo_mem_nhdsGT (sub_pos.mpr hab)] with δ hδ
    exact ⟨by linarith [hδ.1], by linarith [hδ.2]⟩
  refine le_of_tendsto (x := nhdsWithin (0 : ℝ) (Ioi 0))
    (ENNReal.continuous_ofReal.continuousAt.tendsto.comp (hcb.sub hca)) ?_
  filter_upwards [Ioo_mem_nhdsGT (show 0 < (b - a) / 2 by linarith)] with δ hδ
  exact hinner δ hδ.1 (by linarith [hδ.2])

lemma hypDist_le_path_length {y : UHP} {γ : ℝ → UHP}
    (hγ : IsPiecewiseC1Path tildeAtlas iPt y γ) :
    ENNReal.ofReal (hypDist iPt y) ≤
      ∫⁻ t in Icc (0 : ℝ) 1, ENNReal.ofReal (curveSpeed tildeAtlas tildeHyp γ t) ∂volume := by
  obtain ⟨hcont, h0, h1, k, p, hp0, hpk, hmono, hc1⟩ := hγ
  have hstep : ∀ r : Fin k,
      ENNReal.ofReal (hypDist iPt (γ (p r.succ)) - hypDist iPt (γ (p r.castSucc))) ≤
        ∫⁻ t in Ioc (p r.castSucc) (p r.succ),
          ENNReal.ofReal (curveSpeed tildeAtlas tildeHyp γ t) ∂volume := fun r => by
    have hab : p r.castSucc < p r.succ := hmono r.castSucc_lt_succ
    have hsub : Icc (p r.castSucc) (p r.succ) ⊆ Icc 0 1 := fun t ht =>
      ⟨le_trans (hp0 ▸ hmono.monotone (Fin.zero_le _)) ht.1,
       le_trans ht.2 (hpk ▸ hmono.monotone (Fin.le_last _))⟩
    exact hypDist_sub_le_lintegral hab (hcont.mono hsub) fun t ht j hj =>
      (hc1 r t ⟨le_of_lt ht.1, le_of_lt ht.2⟩ j hj).contDiffAt (Icc_mem_nhds ht.1 ht.2)
  let fn : ℕ → ℝ := fun m => if hm : m < k + 1 then hypDist iPt (γ (p ⟨m, hm⟩)) else 0
  have htel : hypDist iPt y =
      ∑ r : Fin k, (hypDist iPt (γ (p r.succ)) - hypDist iPt (γ (p r.castSucc))) := by
    have hsum : ∑ r : Fin k, (hypDist iPt (γ (p r.succ)) - hypDist iPt (γ (p r.castSucc))) =
        ∑ m ∈ Finset.range k, (fn (m + 1) - fn m) := by
      rw [← Fin.sum_univ_eq_sum_range]
      refine Finset.sum_congr rfl fun r _ => ?_
      have h1' : (r : ℕ) + 1 < k + 1 := Nat.succ_lt_succ r.isLt
      have h2' : (r : ℕ) < k + 1 := Nat.lt_succ_of_lt r.isLt
      simp only [fn, dif_pos h1', dif_pos h2']; rfl
    rw [hsum, Finset.sum_range_sub fn]
    simp only [fn, lt_add_iff_pos_right, zero_lt_one, Nat.succ_pos, ↓reduceDIte]
    have hkl : (⟨k, Nat.lt_succ_self k⟩ : Fin (k + 1)) = Fin.last k := rfl
    have h00 : (⟨0, Nat.zero_lt_succ k⟩ : Fin (k + 1)) = 0 := rfl
    rw [hkl, h00, hpk, hp0, h0, h1, hypDist_self, sub_zero]
  have hdisj : Pairwise fun r₁ r₂ : Fin k =>
      Disjoint (Ioc (p r₁.castSucc) (p r₁.succ)) (Ioc (p r₂.castSucc) (p r₂.succ)) := by
    intro r₁ r₂ hne; refine Set.disjoint_left.mpr fun t ht1 ht2 => ?_
    rcases lt_trichotomy r₁ r₂ with h | h | h
    · have : p r₁.succ ≤ p r₂.castSucc := hmono.monotone (Fin.succ_le_castSucc_iff.mpr h)
      linarith [ht1.2, ht2.1]
    · exact hne h
    · have : p r₂.succ ≤ p r₁.castSucc := hmono.monotone (Fin.succ_le_castSucc_iff.mpr h)
      linarith [ht2.2, ht1.1]
  have hunion : ∑ r : Fin k,
      ∫⁻ t in Ioc (p r.castSucc) (p r.succ),
        ENNReal.ofReal (curveSpeed tildeAtlas tildeHyp γ t) ∂volume ≤
      ∫⁻ t in Icc (0 : ℝ) 1,
        ENNReal.ofReal (curveSpeed tildeAtlas tildeHyp γ t) ∂volume := by
    rw [← lintegral_biUnion_finset (s := Finset.univ)
      (fun r _ r' _ h => hdisj h) (fun _ _ => measurableSet_Ioc)]
    refine lintegral_mono_set fun t ht => ?_
    simp only [mem_iUnion] at ht
    obtain ⟨r, _, htr⟩ := ht
    exact ⟨le_trans (hp0 ▸ hmono.monotone (Fin.zero_le _)) (le_of_lt htr.1),
           le_trans htr.2 (hpk ▸ hmono.monotone (Fin.le_last _))⟩
  calc ENNReal.ofReal (hypDist iPt y)
      ≤ ∑ r : Fin k,
          ENNReal.ofReal (hypDist iPt (γ (p r.succ)) - hypDist iPt (γ (p r.castSucc))) := by
        rw [htel]
        have hsum_ofReal : ∀ (s : Finset (Fin k)) (g : Fin k → ℝ),
            ENNReal.ofReal (∑ r ∈ s, g r) ≤ ∑ r ∈ s, ENNReal.ofReal (g r) := fun s g => by
          induction s using Finset.induction_on with
          | empty => simp
          | @insert a s ha ih =>
            rw [Finset.sum_insert ha, Finset.sum_insert ha]
            exact ENNReal.ofReal_add_le.trans (add_le_add_right ih _)
        exact hsum_ofReal Finset.univ _
    _ ≤ _ := (Finset.sum_le_sum fun r _ => hstep r).trans hunion

lemma curveSpeed_tildeMet_ge (n : ℕ) (γ : ℝ → UHP) (t : ℝ) :
    (((n : ℝ) + 1) / 4) * curveSpeed tildeAtlas tildeHyp γ t ≤
      curveSpeed tildeAtlas (tildeMet n) γ t := by
  unfold curveSpeed
  set i := Classical.choose (tildeAtlas.covers (γ t))
  have hi : γ t ∈ (tildeAtlas.chart i).source := Classical.choose_spec (tildeAtlas.covers (γ t))
  set u := tildeAtlas.chart i (γ t)
  set ξ := deriv ((tildeAtlas.chart i) ∘ γ) t
  set m : ℝ := (n : ℝ) + 1
  have hm : 0 ≤ m / 4 := by positivity
  rw [← Real.sqrt_sq hm, ← Real.sqrt_mul (sq_nonneg _)]
  refine Real.sqrt_le_sqrt ?_
  rcases hi_eq : i with q | ⟨⟩
  · simp only [tildeHyp, tildeMet, mkTildeMetric, profE, profF, profG, hypProfile,
      seqProfile, one_pow, one_mul, mul_zero, zero_mul, add_zero]
    set uq := tildeAtlas.chart (Sum.inl q) (γ t)
    set ξq := deriv ((tildeAtlas.chart (Sum.inl q)) ∘ γ) t
    have hw : (1 / 4 : ℝ) ^ 2 ≤ wFn n uq.1 ^ 2 := by have := one_le_wFn n uq.1; nlinarith
    have hφ : ((1 / 4) * Real.cosh uq.1) ^ 2 ≤ phiTilde uq.1 ^ 2 :=
      (sq_le_sq₀ (by have := Real.cosh_pos uq.1; positivity)
        (le_of_lt (phiTilde_pos uq.1))).mpr (quarter_cosh_le_phiTilde uq.1)
    have h1 : (m / 4) ^ 2 * ξq.1 ^ 2 ≤ m ^ 2 * wFn n uq.1 ^ 2 * ξq.1 ^ 2 := by
      rw [show (m / 4) ^ 2 = m ^ 2 * (1 / 4) ^ 2 by ring]
      exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hw (sq_nonneg m)) (sq_nonneg ξq.1)
    have h2 : (m / 4) ^ 2 * (Real.cosh uq.1 ^ 2 * ξq.2 ^ 2) ≤
        m ^ 2 * phiTilde uq.1 ^ 2 * ξq.2 ^ 2 := by
      rw [show (m / 4) ^ 2 * (Real.cosh uq.1 ^ 2 * ξq.2 ^ 2) =
        m ^ 2 * ((1 / 4) * Real.cosh uq.1) ^ 2 * ξq.2 ^ 2 by ring]
      exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hφ (sq_nonneg m)) (sq_nonneg ξq.2)
    change (m / 4) ^ 2 * (ξq.1 ^ 2 + Real.cosh uq.1 ^ 2 * ξq.2 ^ 2) ≤
      m ^ 2 * wFn n uq.1 ^ 2 * ξq.1 ^ 2 + m ^ 2 * phiTilde uq.1 ^ 2 * ξq.2 ^ 2
    linarith
  · simp only [tildeHyp, tildeMet, mkTildeMetric, profE, profF, profG, hypProfile,
      seqProfile, one_pow, mul_zero, zero_mul, add_zero]
    set ur := tildeAtlas.chart (Sum.inr ()) (γ t)
    set ξr := deriv ((tildeAtlas.chart (Sum.inr ())) ∘ γ) t
    have hu2 : 0 < ur.2 := (γ t).2
    have hdiff : m ^ 2 / ur.2 ^ 2 * ξr.1 ^ 2 + m ^ 2 / ur.2 ^ 2 * ξr.2 ^ 2 -
        (m / 4) ^ 2 * (1 / ur.2 ^ 2 * ξr.1 ^ 2 + 1 / ur.2 ^ 2 * ξr.2 ^ 2) =
        (15 / 16) * m ^ 2 * ((ξr.1 ^ 2 + ξr.2 ^ 2) / ur.2 ^ 2) := by ring
    have hpos : 0 ≤ (15 / 16) * m ^ 2 * ((ξr.1 ^ 2 + ξr.2 ^ 2) / ur.2 ^ 2) := by positivity
    change (m / 4) ^ 2 * (1 / ur.2 ^ 2 * ξr.1 ^ 2 + 1 / ur.2 ^ 2 * ξr.2 ^ 2) ≤
      m ^ 2 / ur.2 ^ 2 * ξr.1 ^ 2 + m ^ 2 / ur.2 ^ 2 * ξr.2 ^ 2
    linarith

lemma riemannianDist_tildeMet_ge (n : ℕ) (y : UHP) :
    ENNReal.ofReal ((((n : ℝ) + 1) / 4) * hypDist iPt y) ≤
      riemannianDist tildeAtlas (tildeMet n) iPt y := by
  refine le_iInf fun γ => le_iInf fun hγ => ?_
  have hc : 0 ≤ ((n : ℝ) + 1) / 4 := by positivity
  rw [ENNReal.ofReal_mul hc]
  calc ENNReal.ofReal (((n : ℝ) + 1) / 4) * ENNReal.ofReal (hypDist iPt y)
      ≤ ENNReal.ofReal (((n : ℝ) + 1) / 4) *
          ∫⁻ t in Icc (0 : ℝ) 1,
            ENNReal.ofReal (curveSpeed tildeAtlas tildeHyp γ t) ∂volume :=
        by gcongr; exact hypDist_le_path_length hγ
    _ = ∫⁻ t in Icc (0 : ℝ) 1,
          ENNReal.ofReal ((((n : ℝ) + 1) / 4) * curveSpeed tildeAtlas tildeHyp γ t) ∂volume := by
        rw [← lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]
        exact lintegral_congr fun _ => (ENNReal.ofReal_mul hc).symm
    _ ≤ ∫⁻ t in Icc (0 : ℝ) 1,
          ENNReal.ofReal (curveSpeed tildeAtlas (tildeMet n) γ t) ∂volume :=
        lintegral_mono fun t => ENNReal.ofReal_le_ofReal (curveSpeed_tildeMet_ge n γ t)

lemma tildeHypVol_hypBall_le {R : ℝ} (hR : 0 ≤ R) :
    tildeHypVol (hypBall iPt R) ≤ ENNReal.ofReal (8 * Real.exp (2 * R)) := by
  have hemb : MeasurableEmbedding (Subtype.val : UHP → ℝ × ℝ) :=
    MeasurableEmbedding.subtype_coe isOpen_uhpOpen.measurableSet
  rw [tildeHypVol, mkTildeVol_apply hypProfile (isOpen_hypBall iPt R).measurableSet]
  set E := Real.exp R
  have hE : 1 ≤ E := Real.one_le_exp hR
  let box : Set (ℝ × ℝ) := Icc (-2 * E) (2 * E) ×ˢ Icc ((2 * E)⁻¹) (2 * E)
  have hsub : Subtype.val '' hypBall iPt R ⊆ box := by
    rintro _ ⟨w, hw, rfl⟩
    have hc : hypCosh w iPt ≤ E := by
      have h1 : Real.cosh (hypDist iPt w) ≤ Real.cosh R :=
        Real.cosh_le_cosh.mpr (by
          rw [abs_of_nonneg (hypDist_nonneg _ _), abs_of_nonneg hR]; exact le_of_lt hw)
      have h2 : Real.cosh R ≤ E := by
        rw [Real.cosh_eq]
        have : Real.exp (-R) ≤ E := Real.exp_le_exp.mpr (by linarith)
        linarith
      rw [cosh_hypDist, hypCosh_comm] at h1; exact h1.trans h2
    rw [hypCosh_iPt] at hc
    have hmul : w.1.1 ^ 2 + w.1.2 ^ 2 + 1 ≤ 2 * E * w.1.2 := by
      linarith [(div_le_iff₀ (mul_pos zero_lt_two w.2)).mp hc]
    have hy2 : w.1.2 ≤ 2 * E := by nlinarith [sq_nonneg w.1.1, w.2]
    have hy1 : (2 * E)⁻¹ ≤ w.1.2 := by
      rw [inv_le_iff_one_le_mul₀ (by positivity)]; nlinarith [sq_nonneg w.1.1, sq_nonneg w.1.2]
    have hab : |w.1.1| ≤ 2 * E :=
      (sq_le_sq₀ (abs_nonneg _) (by positivity)).mp (by rw [sq_abs]; nlinarith)
    have hp := abs_le.mp hab
    have hlo : -2 * E ≤ w.1.1 := by linarith [hp.1]
    exact ⟨⟨hlo, hp.2⟩, hy1, hy2⟩
  have hdens : ∀ z : UHP, tildeDens hypProfile z = 1 / z.1.2 ^ 2 := fun z => by
    by_cases h : ∃ q, z ∈ collarOpen q
    · obtain ⟨q, hq⟩ := h; rw [tildeDens_collar hypProfile q hq]
      simp [hypProfile, ne_of_gt (Real.cosh_pos _)]
    · rw [tildeDens, dif_neg h]; simp [hypProfile]
  calc ∫⁻ p in Subtype.val '' hypBall iPt R,
        ENNReal.ofReal (if hp : 0 < p.2 then tildeDens hypProfile ⟨p, hp⟩ else 0) ∂volume
      ≤ ∫⁻ p in box, ENNReal.ofReal (1 / p.2 ^ 2) ∂volume := by
        refine (setLIntegral_mono' (hemb.measurableSet_image.mpr
          (isOpen_hypBall iPt R).measurableSet) ?_).trans (lintegral_mono_set hsub)
        rintro _ ⟨w, _, rfl⟩; simp [dif_pos w.2, hdens w]
    _ = volume (Icc (-2 * E) (2 * E)) *
          ∫⁻ y in Icc ((2 * E)⁻¹) (2 * E), ENNReal.ofReal (1 / y ^ 2) ∂volume := by
        dsimp [box]
        rw [Measure.volume_eq_prod, ← Measure.prod_restrict,
          lintegral_prod (fun p : ℝ × ℝ => ENNReal.ofReal (1 / p.2 ^ 2))
            ((measurable_const.div (measurable_snd.pow_const 2)).ennreal_ofReal.aemeasurable)]
        simp [mul_comm]
    _ ≤ ENNReal.ofReal (4 * E) * ENNReal.ofReal (2 * E) := by
        refine mul_le_mul' ?_ ?_
        · rw [Real.volume_Icc]; exact le_of_eq (by congr 1; ring)
        · have hab : (2 * E)⁻¹ ≤ 2 * E := by
            rw [inv_le_iff_one_le_mul₀ (by positivity)]; nlinarith
          have hco : ContinuousOn (fun y : ℝ => 1 / y ^ 2) (Icc ((2 * E)⁻¹) (2 * E)) :=
            ContinuousOn.div continuousOn_const (continuousOn_id.pow 2) fun y hy =>
              pow_ne_zero 2 (ne_of_gt (lt_of_lt_of_le (by positivity) hy.1))
          have hftc : ∫ y in ((2 * E)⁻¹)..(2 * E), (1 / y ^ 2 : ℝ) = 2 * E - (2 * E)⁻¹ := by
            have hd : ∀ y ∈ Set.uIcc ((2 * E)⁻¹) (2 * E),
                HasDerivAt (fun t : ℝ => -t⁻¹) (1 / y ^ 2) y := fun y hy => by
              rw [Set.uIcc_of_le hab] at hy
              have hy0 : y ≠ 0 := ne_of_gt (lt_of_lt_of_le (by positivity) hy.1)
              exact (hasDerivAt_inv hy0).neg.congr_deriv (by ring)
            rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hd
              (hco.intervalIntegrable_of_Icc hab), inv_inv]; ring
          rw [← ofReal_integral_eq_lintegral_ofReal hco.integrableOn_Icc
              (Filter.Eventually.of_forall fun y => by positivity),
            ← Measure.restrict_congr_set Ioc_ae_eq_Icc,
            ← intervalIntegral.integral_of_le hab, hftc]
          exact ENNReal.ofReal_le_ofReal (by linarith [show (0 : ℝ) ≤ (2 * E)⁻¹ by positivity])
    _ = ENNReal.ofReal (8 * Real.exp (2 * R)) := by
        rw [← ENNReal.ofReal_mul (by positivity)]
        congr 1; dsimp [E]; rw [show 2 * R = R + R by ring, Real.exp_add]; ring

lemma tildeHypVol_hypBall_pos {r : ℝ} (hr : 0 < r) :
    0 < (tildeHypVol (hypBall iPt r)).toReal := by
  have hlt_top : tildeHypVol (hypBall iPt r) < ⊤ :=
    lt_of_le_of_lt (tildeHypVol_hypBall_le (le_of_lt hr)) ENNReal.ofReal_lt_top
  refine ENNReal.toReal_pos (ne_of_gt ?_) (ne_of_lt hlt_top)
  have hopen : IsOpen (Subtype.val '' hypBall iPt r) :=
    isOpen_uhpOpen.isOpenMap_subtype_val _ (isOpen_hypBall iPt r)
  obtain ⟨ε, hε, hsub⟩ := Metric.isOpen_iff.mp hopen (0, 1) ⟨iPt, mem_hypBall_self iPt hr, rfl⟩
  let δ := min (ε / 2) (1 / 2)
  have hδ : 0 < δ := lt_min (half_pos hε) (by norm_num)
  let sqBox : Set (ℝ × ℝ) := Icc (-δ) δ ×ˢ Icc (1 : ℝ) (1 + δ)
  have hsq_sub : sqBox ⊆ Subtype.val '' hypBall iPt r := fun p hp => by
    refine hsub ?_
    change max (dist p.1 0) (dist p.2 1) < ε
    simp only [Real.dist_eq, sub_zero]
    have hdε : δ < ε := lt_of_le_of_lt (min_le_left _ _) (half_lt_self hε)
    exact max_lt (lt_of_le_of_lt (abs_le.mpr hp.1) hdε)
      (lt_of_le_of_lt (abs_le.mpr ⟨by linarith [hp.2.1], by linarith [hp.2.2]⟩) hdε)
  rw [tildeHypVol, mkTildeVol_apply hypProfile (isOpen_hypBall iPt r).measurableSet]
  calc (0 : ℝ≥0∞) < ENNReal.ofReal (1 / 4) * volume sqBox := by
        refine ENNReal.mul_pos (ne_of_gt (ENNReal.ofReal_pos.mpr (by norm_num))) (ne_of_gt ?_)
        dsimp [sqBox]
        rw [Measure.volume_eq_prod, Measure.prod_prod, Real.volume_Icc, Real.volume_Icc]
        exact ENNReal.mul_pos (ne_of_gt (ENNReal.ofReal_pos.mpr (by linarith)))
          (ne_of_gt (ENNReal.ofReal_pos.mpr (by linarith)))
    _ = ∫⁻ _ in sqBox, ENNReal.ofReal (1 / 4) ∂volume := (setLIntegral_const _ _).symm
    _ ≤ ∫⁻ p in sqBox,
          ENNReal.ofReal (if hp : 0 < p.2 then tildeDens hypProfile ⟨p, hp⟩ else 0) ∂volume := by
        refine setLIntegral_mono' (measurableSet_Icc.prod measurableSet_Icc) fun p hp => ?_
        have hp2 : 0 < p.2 := by linarith [hp.2.1]
        have hp2_hi : p.2 ≤ 2 := by linarith [hp.2.2, min_le_right (ε / 2) (1 / 2)]
        simp only [dif_pos hp2]
        have hdens : tildeDens hypProfile ⟨p, hp2⟩ = 1 / p.2 ^ 2 := by
          by_cases h : ∃ q, (⟨p, hp2⟩ : UHP) ∈ collarOpen q
          · obtain ⟨q, hq⟩ := h; rw [tildeDens_collar hypProfile q hq]
            simp [hypProfile, ne_of_gt (Real.cosh_pos _)]
          · rw [tildeDens, dif_neg h]; simp [hypProfile]
        rw [hdens]; refine ENNReal.ofReal_le_ofReal ?_
        rw [div_le_div_iff₀ (by norm_num) (by positivity)]; nlinarith
    _ ≤ _ := lintegral_mono_set hsq_sub

lemma tildeVol_hypBall_exp_bound (n : ℕ) :
    ∃ A : ℝ, 1 ≤ A ∧ ∀ ρ : ℝ, 0 ≤ ρ →
      tildeVol n (hypBall iPt ρ) ≤ ENNReal.ofReal (A * Real.exp (2 * ρ)) := by
  let η := injRad iPt
  have hη : 0 < η := injRad_pos iPt
  let v₀ := (tildeHypVol (hypBall iPt η)).toReal
  have hv₀ : 0 < v₀ := tildeHypVol_hypBall_pos hη
  let DK := Real.arcosh cocompR
  have hDK : 0 ≤ DK := Real.arcosh_nonneg (le_trans (by norm_num) (le_max_left 2 _))
  let VK := (tildeVol n fundCompact).toReal
  have hVK_fin : tildeVol n fundCompact < ⊤ := mkTildeVol_fundCompact_lt_top (seqProfile n)
  let A : ℝ := max 1 ((8 * Real.exp (2 * (DK + η)) / v₀) * (VK + 1))
  refine ⟨A, le_max_left _ _, fun ρ hρ => ?_⟩
  have hfin := finite_gamma_le (ρ + DK)
  have hcard : (hfin.toFinset.card : ℝ) ≤
      (8 * Real.exp (2 * (DK + η)) / v₀) * Real.exp (2 * ρ) := by
    have hdisj : (hfin.toFinset : Set Gamma).PairwiseDisjoint
        (fun q => hypBall (gAct q iPt) η) := fun q₁ _ q₂ _ hne => by
      have hq : q₁⁻¹ * q₂ ≠ 1 := fun h => hne (inv_mul_eq_one.mp h)
      refine Set.disjoint_left.mpr fun w h1 h2 => ?_
      have h1' : gAct q₁⁻¹ w ∈ hypBall iPt η := by
        change hypDist iPt (gAct q₁⁻¹ w) < η; rwa [← hypDist_gAct q₁, gAct_inv_right]
      have h2' : gAct q₁⁻¹ w ∈ hypBall (gAct (q₁⁻¹ * q₂) iPt) η := by
        change hypDist (gAct (q₁⁻¹ * q₂) iPt) (gAct q₁⁻¹ w) < η; rwa [gAct_mul, hypDist_gAct]
      exact Set.disjoint_left.mp (injRad_disjoint iPt hq) h1' h2'
    have hsub : (⋃ q ∈ hfin.toFinset, hypBall (gAct q iPt) η) ⊆ hypBall iPt (ρ + DK + η) := by
      rintro w hw; simp only [mem_iUnion] at hw
      obtain ⟨q, hq, hwq⟩ := hw
      have hqd : hypDist (gAct q iPt) iPt ≤ ρ + DK := hfin.mem_toFinset.mp hq
      have hlt : hypDist (gAct q iPt) w < η := hwq
      have htri := hypDist_triangle iPt (gAct q iPt) w
      rw [hypDist_comm iPt (gAct q iPt)] at htri
      change hypDist iPt w < ρ + DK + η; linarith
    have hmeas : (hfin.toFinset.card : ℝ≥0∞) * tildeHypVol (hypBall iPt η) ≤
        ENNReal.ofReal (8 * Real.exp (2 * (ρ + DK + η))) := by
      have heq : ∀ q : Gamma,
          tildeHypVol (hypBall (gAct q iPt) η) = tildeHypVol (hypBall iPt η) := fun q => by
        change tildeHypVol (hypBall (mob (gammaSL2 q) iPt) η) = _
        rw [← mob_image_hypBall (gammaSL2 q)]
        exact mkTildeVol_gAct hypProfile q (isOpen_hypBall iPt η).measurableSet
      have hsum : ∑ q ∈ hfin.toFinset, tildeHypVol (hypBall (gAct q iPt) η) =
          (hfin.toFinset.card : ℝ≥0∞) * tildeHypVol (hypBall iPt η) := by simp [heq]
      rw [← hsum, ← measure_biUnion_finset hdisj fun _ _ => (isOpen_hypBall _ η).measurableSet]
      exact (measure_mono hsub).trans (tildeHypVol_hypBall_le (by positivity))
    have hreal : (hfin.toFinset.card : ℝ) * v₀ ≤ 8 * Real.exp (2 * (ρ + DK + η)) := by
      have h1 := ENNReal.toReal_mono ENNReal.ofReal_ne_top hmeas
      rwa [ENNReal.toReal_mul, ENNReal.toReal_natCast,
        ENNReal.toReal_ofReal (by positivity)] at h1
    calc (hfin.toFinset.card : ℝ) ≤ 8 * Real.exp (2 * (ρ + DK + η)) / v₀ :=
          (le_div_iff₀ hv₀).mpr hreal
      _ = (8 * Real.exp (2 * (DK + η)) / v₀) * Real.exp (2 * ρ) := by
          rw [show 2 * (ρ + DK + η) = 2 * (DK + η) + 2 * ρ by ring, Real.exp_add]; ring
  have hcover : hypBall iPt ρ ⊆ ⋃ q ∈ hfin.toFinset, gAct q '' fundCompact := by
    intro y hy
    obtain ⟨u, hu⟩ := exists_gAct_mem_fundCompact y
    refine mem_iUnion.mpr ⟨u⁻¹, mem_iUnion.mpr ⟨hfin.mem_toFinset.mpr ?_,
      gAct u y, hu, gAct_inv_left u y⟩⟩
    have hdy : hypDist (gAct u y) iPt ≤ DK := by
      have hc : Real.cosh (hypDist (gAct u y) iPt) ≤ Real.cosh DK := by
        rw [cosh_hypDist, show Real.cosh DK = cocompR from Real.cosh_arcosh (le_trans (by norm_num) (le_max_left 2 _))]; exact hu
      have := Real.cosh_le_cosh.mp hc
      rwa [abs_of_nonneg (hypDist_nonneg _ _), abs_of_nonneg hDK] at this
    calc hypDist (gAct u⁻¹ iPt) iPt = hypDist iPt (gAct u iPt) := by
          rw [← hypDist_gAct u, gAct_inv_right]
      _ ≤ hypDist iPt (gAct u y) + hypDist (gAct u y) (gAct u iPt) := hypDist_triangle _ _ _
      _ = hypDist (gAct u y) iPt + hypDist iPt y := by
          rw [hypDist_comm iPt (gAct u y), hypDist_gAct, hypDist_comm y iPt]
      _ ≤ ρ + DK := by linarith [show hypDist iPt y < ρ from hy]
  calc tildeVol n (hypBall iPt ρ)
      ≤ ∑ q ∈ hfin.toFinset, tildeVol n (gAct q '' fundCompact) :=
        (measure_mono hcover).trans (measure_biUnion_finset_le _ _)
    _ = (hfin.toFinset.card : ℝ≥0∞) * tildeVol n fundCompact := by
        have heq : ∀ q, tildeVol n (gAct q '' fundCompact) = tildeVol n fundCompact := fun q =>
          mkTildeVol_gAct (seqProfile n) q isCompact_fundCompact.isClosed.measurableSet
        simp [heq]
    _ = ENNReal.ofReal ((hfin.toFinset.card : ℝ) * VK) := by
        rw [ENNReal.ofReal_mul (Nat.cast_nonneg _), ENNReal.ofReal_natCast,
          ENNReal.ofReal_toReal (ne_of_lt hVK_fin)]
    _ ≤ ENNReal.ofReal (A * Real.exp (2 * ρ)) := by
        refine ENNReal.ofReal_le_ofReal ?_
        have h1 : (hfin.toFinset.card : ℝ) * VK ≤
            ((8 * Real.exp (2 * (DK + η)) / v₀) * (VK + 1)) * Real.exp (2 * ρ) := by
          calc (hfin.toFinset.card : ℝ) * VK
              ≤ ((8 * Real.exp (2 * (DK + η)) / v₀) * Real.exp (2 * ρ)) * (VK + 1) :=
                mul_le_mul hcard (by linarith) ENNReal.toReal_nonneg (by positivity)
            _ = _ := by ring
        exact h1.trans (mul_le_mul_of_nonneg_right (le_max_right _ _) (le_of_lt (Real.exp_pos _)))

lemma tildeVol_ball_ge_one (n : ℕ) :
    ∃ R₁ : ℝ, 1 ≤ R₁ ∧ ∀ R : ℝ, R₁ ≤ R →
      1 ≤ tildeVol n
        {y : UHP | riemannianDist tildeAtlas (tildeMet n) iPt y < ENNReal.ofReal R} := by
  set m : ℝ := (n : ℝ) + 1
  let Bmax : ℝ := m * ((1 + m ^ 4) + Real.cosh 1)
  have hB0 : 0 ≤ Bmax := by have := Real.cosh_pos 1; positivity
  refine ⟨Bmax + 1, by linarith, fun R hR => ?_⟩
  let Q : Set (ℝ × ℝ) := Ioo (-1 : ℝ) 1 ×ˢ Ioo (-1 : ℝ) 1
  have hsub : (fun u => gAct 1 (fermi u)) '' Q ⊆
      {y : UHP | riemannianDist tildeAtlas (tildeMet n) iPt y < ENNReal.ofReal R} := by
    rintro _ ⟨u, hu, rfl⟩; dsimp only; rw [gAct_one]
    let γ : ℝ → UHP := fun t => fermi (t * u.1, t * u.2)
    have hγ_lin : ContDiff ℝ (⊤ : ℕ∞) (fun t : ℝ => (t * u.1, t * u.2)) := by fun_prop
    have hγ_cont : Continuous γ :=
      Continuous.subtype_mk (contDiff_fermiRaw.continuous.comp hγ_lin.continuous) _
    have hγ_mem : ∀ t ∈ Icc (0 : ℝ) 1, γ t ∈ collarOpen 1 := fun t ht => by
      rw [mem_collarOpen_iff 1]
      refine ⟨(t * u.1, t * u.2), ?_, by simp [γ, gAct_one]⟩
      rw [abs_mul, abs_of_nonneg ht.1]
      nlinarith [ht.2, abs_lt.mpr hu.1, abs_nonneg u.1]
    have hceq : (collarChart 1) ∘ γ = fun τ : ℝ => (τ * u.1, τ * u.2) := funext fun τ => by
      change fermiInv (gAct 1⁻¹ (fermi (τ * u.1, τ * u.2))).1 = _
      simp [gAct_one, fermi, fermiInv_fermiRaw]
    have hsmooth_chart : ∀ t ∈ Icc (0 : ℝ) 1, ∀ k : Gamma ⊕ Unit,
        γ t ∈ (tildeChart k).source → ContDiffAt ℝ (⊤ : ℕ∞) ((tildeChart k) ∘ γ) t := by
      intro t ht k hk
      have h1 : γ t ∈ collarOpen 1 := hγ_mem t ht
      have hu_mem : collarChart 1 (γ t) ∈ (collarChart 1).target ∩
          (collarChart 1).symm ⁻¹' (tildeChart k).source :=
        ⟨(collarChart 1).map_source h1, by
          change (collarChart 1).symm (collarChart 1 (γ t)) ∈ (tildeChart k).source
          rwa [(collarChart 1).left_inv h1]⟩
      have hdom_o : IsOpen ((collarChart 1).target ∩
          (collarChart 1).symm ⁻¹' (tildeChart k).source) :=
        (collarChart 1).continuousOn_invFun.isOpen_inter_preimage (collarChart 1).open_target
          (tildeChart k).open_source
      have htr : ContDiffAt ℝ (⊤ : ℕ∞) ((tildeChart k) ∘ (collarChart 1).symm) (collarChart 1 (γ t)) :=
        (tildeAtlas.smooth_transition (Sum.inl 1) k).contDiffAt (hdom_o.mem_nhds hu_mem)
      have hcd1 : ContDiffAt ℝ (⊤ : ℕ∞) ((collarChart 1) ∘ γ) t := hceq ▸ hγ_lin.contDiffAt
      have hev : ((tildeChart k) ∘ γ) =ᶠ[nhds t]
          (((tildeChart k) ∘ (collarChart 1).symm) ∘ ((collarChart 1) ∘ γ)) :=
        Filter.eventually_of_mem
          (hγ_cont.continuousAt.preimage_mem_nhds ((isOpen_collarOpen 1).mem_nhds h1))
          fun τ (hτ : γ τ ∈ collarOpen 1) => by
            dsimp only [Function.comp]; rw [(collarChart 1).left_inv hτ]
      exact (htr.comp t hcd1).congr_of_eventuallyEq hev
    have hpath : IsPiecewiseC1Path tildeAtlas iPt (fermi u) γ := by
      refine ⟨hγ_cont.continuousOn, by simp [γ, fermi_zero], by simp [γ],
        1, ![0, 1], rfl, rfl, ?_, fun r t ht j hj => ?_⟩
      · intro i j hij; fin_cases i <;> fin_cases j <;> simp at hij ⊢
      · fin_cases r
        exact ((hsmooth_chart t (by simpa using ht) j hj).of_le
          (WithTop.coe_le_coe.mpr (le_top : (1 : ℕ∞) ≤ ⊤))).contDiffWithinAt
    have hsp_le : ∀ t ∈ Icc (0 : ℝ) 1, curveSpeed tildeAtlas (tildeMet n) γ t ≤ Bmax := by
      intro t ht
      rw [curveSpeed_eq_of_chart' tildeAtlas (tildeMet n) hγ_cont.continuousAt
        (Sum.inl 1) (hγ_mem t ht)
        (fun k hk => (hsmooth_chart t ht k hk).differentiableAt (by simp))]
      have hder : deriv ((collarChart 1) ∘ γ) t = u := by
        rw [hceq]
        have h1 : HasDerivAt (fun τ : ℝ => τ * u.1) u.1 t := by
          simpa using (hasDerivAt_id t).mul_const u.1
        have h2 : HasDerivAt (fun τ : ℝ => τ * u.2) u.2 t := by
          simpa using (hasDerivAt_id t).mul_const u.2
        simpa using (h1.hasFDerivAt.prodMk h2.hasFDerivAt).hasDerivAt.deriv
      have hct : collarChart 1 (γ t) = (t * u.1, t * u.2) := congrFun hceq t
      change Real.sqrt (m ^ 2 * wFn n (collarChart 1 (γ t)).1 ^ 2 *
          (deriv ((collarChart 1) ∘ γ) t).1 ^ 2 + 2 * 0 * _ * _ +
          m ^ 2 * phiTilde (collarChart 1 (γ t)).1 ^ 2 *
          (deriv ((collarChart 1) ∘ γ) t).2 ^ 2) ≤ Bmax
      rw [hder, hct, ← Real.sqrt_sq hB0]
      refine Real.sqrt_le_sqrt ?_
      have hw : wFn n (t * u.1) ≤ 1 + m ^ 4 := wFn_le n (t * u.1)
      have htu : |t * u.1| ≤ 1 := by
        rw [abs_mul, abs_of_nonneg ht.1]; nlinarith [ht.2, abs_lt.mpr hu.1, abs_nonneg u.1]
      have hφ : phiTilde (t * u.1) ≤ Real.cosh 1 := by
        have h1eq : phiTilde 1 = Real.cosh 1 := phiTilde_eq_cosh (by norm_num)
        have hev : phiTilde (t * u.1) = phiTilde |t * u.1| := by
          rcases le_total 0 (t * u.1) with h | h
          · rw [abs_of_nonneg h]
          · rw [abs_of_nonpos h, phiTilde_neg]
        rw [hev, ← h1eq]; unfold phiTilde
        rw [← intervalIntegral.integral_add_adjacent_intervals (μ := volume)
          (contDiff_psi1Fn.continuous.intervalIntegrable 0 |t * u.1|)
          (contDiff_psi1Fn.continuous.intervalIntegrable |t * u.1| 1)]
        have hnn : 0 ≤ ∫ s in |t * u.1|..1, psi1Fn s :=
          intervalIntegral.integral_nonneg htu fun _ hs =>
            psi1Fn_nonneg (le_trans (abs_nonneg _) hs.1)
        linarith
      have h1 : wFn n (t * u.1) ^ 2 * u.1 ^ 2 ≤ (1 + m ^ 4) ^ 2 := by
        calc wFn n (t * u.1) ^ 2 * u.1 ^ 2 ≤ (1 + m ^ 4) ^ 2 * 1 :=
              mul_le_mul (pow_le_pow_left₀ (le_of_lt (wFn_pos n _)) hw 2)
                (by nlinarith [hu.1.1, hu.1.2]) (sq_nonneg _) (by positivity)
          _ = (1 + m ^ 4) ^ 2 := mul_one _
      have h2 : phiTilde (t * u.1) ^ 2 * u.2 ^ 2 ≤ Real.cosh 1 ^ 2 := by
        calc phiTilde (t * u.1) ^ 2 * u.2 ^ 2 ≤ Real.cosh 1 ^ 2 * 1 :=
              mul_le_mul (pow_le_pow_left₀ (le_of_lt (phiTilde_pos _)) hφ 2)
                (by nlinarith [hu.2.1, hu.2.2]) (sq_nonneg _) (by positivity)
          _ = Real.cosh 1 ^ 2 := mul_one _
      have hcross : 0 ≤ 2 * m ^ 2 * (1 + m ^ 4) * Real.cosh 1 := by
        have := Real.cosh_pos 1; positivity
      dsimp [Bmax]
      have hsum : m ^ 2 * (wFn n (t * u.1) ^ 2 * u.1 ^ 2 + phiTilde (t * u.1) ^ 2 * u.2 ^ 2) ≤
          m ^ 2 * ((1 + m ^ 4) ^ 2 + Real.cosh 1 ^ 2) :=
        mul_le_mul_of_nonneg_left (add_le_add h1 h2) (sq_nonneg m)
      have hexp : (m * (1 + m ^ 4 + Real.cosh 1)) ^ 2 =
          m ^ 2 * ((1 + m ^ 4) ^ 2 + Real.cosh 1 ^ 2) +
            2 * m ^ 2 * (1 + m ^ 4) * Real.cosh 1 := by ring
      linarith
    calc riemannianDist tildeAtlas (tildeMet n) iPt (fermi u)
        ≤ ∫⁻ t in Icc (0 : ℝ) 1,
            ENNReal.ofReal (curveSpeed tildeAtlas (tildeMet n) γ t) ∂volume :=
          iInf₂_le γ hpath
      _ ≤ ∫⁻ _ in Icc (0 : ℝ) 1, ENNReal.ofReal Bmax ∂volume :=
          setLIntegral_mono' measurableSet_Icc fun t ht => ENNReal.ofReal_le_ofReal (hsp_le t ht)
      _ = ENNReal.ofReal Bmax := by simp [Real.volume_Icc]
      _ < ENNReal.ofReal R := (ENNReal.ofReal_lt_ofReal_iff (show 0 < R by linarith)).mpr (show Bmax < R by linarith)
  calc (1 : ℝ≥0∞) ≤ ENNReal.ofReal (1 / 2) * volume Q := by
        dsimp [Q]; rw [Measure.volume_eq_prod, Measure.prod_prod, Real.volume_Ioo]
        rw [show (1 : ℝ) - -1 = 2 by norm_num, ← ENNReal.ofReal_mul (by norm_num),
          ← ENNReal.ofReal_mul (by norm_num)]
        norm_num
    _ = ∫⁻ _ in Q, ENNReal.ofReal (1 / 2) ∂volume := (setLIntegral_const _ _).symm
    _ ≤ ∫⁻ u in Q, ENNReal.ofReal (m ^ 2 * wFn n u.1 * phiTilde u.1) ∂volume := by
        refine setLIntegral_mono' (measurableSet_Ioo.prod measurableSet_Ioo) fun u _ =>
          ENNReal.ofReal_le_ofReal ?_
        have hm1 : 1 ≤ m ^ 2 := by
          have hn0 : (0 : ℝ) ≤ n := Nat.cast_nonneg n; dsimp [m]; nlinarith
        have hw1 : 1 ≤ wFn n u.1 := one_le_wFn n u.1
        have hmw : 1 ≤ m ^ 2 * wFn n u.1 := one_le_mul_of_one_le_of_one_le hm1 hw1
        have hφ1 : 1 / 2 ≤ phiTilde u.1 := by linarith [half_lt_c0Val, c0Val_le_phiTilde u.1]
        nlinarith
    _ = tildeVol n ((fun u => gAct 1 (fermi u)) '' Q) :=
        (mkTildeVol_collar (seqProfile n) 1 (measurableSet_Ioo.prod measurableSet_Ioo)
          fun u hu => lt_trans (abs_lt.mpr hu.1) one_lt_two).symm
    _ ≤ _ := measure_mono hsub

lemma volumeEntropy_bounds (n : ℕ) :
    0 ≤ volumeEntropy tildeAtlas (tildeMet n) (tildeVol n) iPt ∧
      volumeEntropy tildeAtlas (tildeMet n) (tildeVol n) iPt ≤ 8 / ((n : ℝ) + 1) := by
  obtain ⟨A, hA1, hA⟩ := tildeVol_hypBall_exp_bound n
  obtain ⟨R₁, hR₁, hlo⟩ := tildeVol_ball_ge_one n
  set m : ℝ := (n : ℝ) + 1
  have hm : 0 < m := by positivity
  let f : ℝ → ℝ := fun R =>
    Real.log ((tildeVol n
      {y : UHP | riemannianDist tildeAtlas (tildeMet n) iPt y < ENNReal.ofReal R}).toReal) / R
  have hsand : ∀ R : ℝ, R₁ ≤ R → 0 ≤ f R ∧ f R ≤ Real.log A / R + 8 / m := by
    intro R hR
    have hRpos : 0 < R := lt_of_lt_of_le zero_lt_one (hR₁.trans hR)
    have hball_sub :
        {y : UHP | riemannianDist tildeAtlas (tildeMet n) iPt y < ENNReal.ofReal R} ⊆
          hypBall iPt (4 * R / m) := fun y hy => by
      have hreal : (m / 4) * hypDist iPt y < R :=
        (ENNReal.ofReal_lt_ofReal_iff hRpos).mp (lt_of_le_of_lt (riemannianDist_tildeMet_ge n y) hy)
      change hypDist iPt y < 4 * R / m; rw [lt_div_iff₀ hm]; linarith
    have hup : tildeVol n
        {y : UHP | riemannianDist tildeAtlas (tildeMet n) iPt y < ENNReal.ofReal R} ≤
        ENNReal.ofReal (A * Real.exp (8 * R / m)) :=
      (measure_mono hball_sub).trans
        (by simpa [show 2 * (4 * R / m) = 8 * R / m by ring] using hA (4 * R / m) (by positivity))
    have hne_top : tildeVol n
        {y : UHP | riemannianDist tildeAtlas (tildeMet n) iPt y < ENNReal.ofReal R} ≠ ⊤ :=
      ne_of_lt (lt_of_le_of_lt hup ENNReal.ofReal_lt_top)
    set V := (tildeVol n
      {y : UHP | riemannianDist tildeAtlas (tildeMet n) iPt y < ENNReal.ofReal R}).toReal
    have hV1 : 1 ≤ V := by simpa using ENNReal.toReal_mono hne_top (hlo R hR)
    have hVup : V ≤ A * Real.exp (8 * R / m) := by
      have := ENNReal.toReal_mono ENNReal.ofReal_ne_top hup
      rwa [ENNReal.toReal_ofReal (by positivity)] at this
    refine ⟨div_nonneg (Real.log_nonneg hV1) (le_of_lt hRpos), ?_⟩
    have hlog : Real.log V ≤ Real.log A + 8 * R / m := by
      calc Real.log V ≤ Real.log (A * Real.exp (8 * R / m)) :=
            Real.log_le_log (by linarith) hVup
        _ = Real.log A + 8 * R / m := by
            rw [Real.log_mul (by linarith) (ne_of_gt (Real.exp_pos _)), Real.log_exp]
    calc Real.log V / R ≤ (Real.log A + 8 * R / m) / R :=
          div_le_div_of_nonneg_right hlog (le_of_lt hRpos)
      _ = Real.log A / R + 8 / m := by field_simp [ne_of_gt hRpos, ne_of_gt hm]
  have hlogA : 0 ≤ Real.log A := Real.log_nonneg hA1
  have hbdd : IsBoundedUnder (· ≤ ·) atTop f :=
    ⟨Real.log A + 8 / m, eventually_atTop.mpr ⟨R₁, fun R hR => by
      exact (hsand R hR).2.trans (add_le_add_left (div_le_self hlogA (hR₁.trans hR)) _)⟩⟩
  have hcobdd : IsCoboundedUnder (· ≤ ·) atTop f :=
    ⟨0, fun c hc => by
      obtain ⟨R₀, hR₀⟩ := eventually_atTop.mp hc
      exact le_trans (hsand (max R₁ R₀) (le_max_left _ _)).1
        (hR₀ (max R₁ R₀) (le_max_right _ _))⟩
  have hge0 : 0 ≤ Filter.limsup f atTop :=
    Filter.le_limsup_of_frequently_le
      ((eventually_atTop.mpr ⟨R₁, fun R hR => (hsand R hR).1⟩).frequently) hbdd
  have hle : Filter.limsup f atTop ≤ 8 / m :=
    le_of_forall_pos_lt_add fun ε hε => by
      have hev : ∀ᶠ R : ℝ in atTop, f R ≤ 8 / m + ε / 2 :=
        eventually_atTop.mpr ⟨max R₁ (2 * Real.log A / ε + 1), fun R hR => by
          have hR1 : R₁ ≤ R := le_trans (le_max_left _ _) hR
          have hR2 : 2 * Real.log A / ε < R :=
            lt_of_lt_of_le (lt_add_one _) (le_trans (le_max_right _ _) hR)
          have hRpos : 0 < R := lt_of_lt_of_le zero_lt_one (hR₁.trans hR1)
          have hdiv : Real.log A / R ≤ ε / 2 := by
            rw [div_le_div_iff₀ hRpos zero_lt_two]
            linarith [(div_lt_iff₀ hε).mp hR2]
          linarith [(hsand R hR1).2]⟩
      exact lt_of_le_of_lt (Filter.limsup_le_of_le hcobdd hev) (by linarith)
  exact ⟨hge0, hle⟩

lemma tendsto_volumeEntropy_zero :
    Tendsto (fun n : ℕ => volumeEntropy tildeAtlas (tildeMet n) (tildeVol n) iPt)
      atTop (nhds 0) :=
  tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds
    (tendsto_const_nhds.div_atTop (tendsto_natCast_atTop_atTop.atTop_add tendsto_const_nhds))
    (fun n => (volumeEntropy_bounds n).1) (fun n => (volumeEntropy_bounds n).2)

/-! #### Section 8: Weak convergence to singular continuous measure `mu0` and `OMA.disproof` -/

noncomputable def alpha0 (s : ℝ) : Surf := surfPi (fermi (0, s))

lemma continuous_alpha0 : Continuous alpha0 :=
  continuous_surfPi.comp (Continuous.subtype_mk
    (contDiff_fermiRaw.continuous.comp (continuous_const.prodMk continuous_id)) _)

lemma alpha0_period : alpha0 L0 = alpha0 0 := by
  unfold alpha0
  have := fermi_shift_zpow 1 (0, 0)
  simp only [Int.cast_one, one_mul, zero_add] at this
  rw [this, surfPi_gAct]

noncomputable def mu0 : Measure Surf :=
  ((ENNReal.ofReal L0)⁻¹ • (volume.restrict (Ico (0 : ℝ) L0))).map alpha0

lemma isProbabilityMeasure_mu0 : IsProbabilityMeasure mu0 := by
  refine ⟨?_⟩
  rw [mu0, Measure.map_apply continuous_alpha0.measurable MeasurableSet.univ,
    preimage_univ, Measure.smul_apply, Measure.restrict_apply_univ, Real.volume_Ico,
    sub_zero, smul_eq_mul,
    ENNReal.inv_mul_cancel (ne_of_gt (ENNReal.ofReal_pos.mpr L0_pos)) ENNReal.ofReal_ne_top]

lemma mu0_ne_zero : mu0 ≠ 0 := fun h => by
  have := isProbabilityMeasure_mu0.measure_univ
  rw [h, Measure.coe_zero, Pi.zero_apply] at this
  exact one_ne_zero this.symm

lemma integral_mu0 (f : C(Surf, ℝ)) :
    ∫ p, f p ∂mu0 = (∫ s in (0 : ℝ)..L0, f (alpha0 s)) / L0 := by
  rw [mu0, integral_map continuous_alpha0.aemeasurable f.continuous.aestronglyMeasurable,
    integral_smul_measure, ENNReal.toReal_inv, ENNReal.toReal_ofReal (le_of_lt L0_pos),
    smul_eq_mul, Measure.restrict_congr_set Ico_ae_eq_Ioc,
    ← intervalIntegral.integral_of_le (le_of_lt L0_pos), div_eq_inv_mul]

lemma isLebesgueTrio_mu0 : IsLebesgueTrio mu0 surfHypVol 0 mu0 0 := by
  refine ⟨by simp, Measure.AbsolutelyContinuous.zero _, ?_, ?_, ⟨∅, countable_empty, by simp⟩⟩
  · let C : Set Surf := alpha0 '' Ico (0 : ℝ) L0
    have hC_eq : C = alpha0 '' Icc (0 : ℝ) L0 := by
      ext p; simp only [C, mem_image]
      refine ⟨fun ⟨s, hs, h⟩ => ⟨s, ⟨hs.1, le_of_lt hs.2⟩, h⟩, ?_⟩
      rintro ⟨s, hs, rfl⟩
      rcases eq_or_lt_of_le hs.2 with rfl | hlt
      · exact ⟨0, ⟨le_rfl, L0_pos⟩, alpha0_period.symm⟩
      · exact ⟨s, ⟨hs.1, hlt⟩, rfl⟩
    have hCm : MeasurableSet C := by
      rw [hC_eq]; exact (isCompact_Icc.image continuous_alpha0).isClosed.measurableSet
    refine ⟨Cᶜ, hCm.compl, ?_, ?_⟩
    · rw [mu0, Measure.map_apply continuous_alpha0.measurable hCm.compl,
        Measure.smul_apply, smul_eq_mul,
        Measure.restrict_apply (continuous_alpha0.measurable hCm.compl)]
      have hempty : alpha0 ⁻¹' Cᶜ ∩ Ico (0 : ℝ) L0 = ∅ := by
        ext s; simp only [mem_inter_iff, mem_preimage, mem_compl_iff, mem_empty_iff_false,
          iff_false, not_and]
        exact fun hnc hs => hnc ⟨s, hs, rfl⟩
      rw [hempty, measure_empty, mul_zero]
    · rw [compl_compl]
      let V : Set (ℝ × ℝ) := ({0} : Set ℝ) ×ˢ Ico (0 : ℝ) L0
      have hCV : C = surfPi '' (fermi '' V) := by ext p; simp [C, V, alpha0]
      have hVm : MeasurableSet V := (measurableSet_singleton 0).prod measurableSet_Ico
      have hVsub : V ⊆ collarBox := fun u hu =>
        ⟨by rw [mem_singleton_iff.mp hu.1]; norm_num, hu.2⟩
      rw [hCV, surfHypVol, mkSurfVol_collar_sub hypProfile hVm hVsub (hCV ▸ hCm)]
      have hvol0 : volume V = 0 := by
        dsimp [V]
        rw [Measure.volume_eq_prod, Measure.prod_prod, Real.volume_singleton, zero_mul]
      rw [Measure.restrict_eq_zero.mpr hvol0, lintegral_zero_measure]
  · intro p
    rw [mu0, Measure.map_apply continuous_alpha0.measurable (measurableSet_singleton p),
      Measure.smul_apply, smul_eq_mul,
      Measure.restrict_apply (continuous_alpha0.measurable (measurableSet_singleton p))]
    have hsub : (alpha0 ⁻¹' {p} ∩ Ico (0 : ℝ) L0).Subsingleton := fun s₁ h₁ s₂ h₂ => by
      have heq : (surfPi ∘ fermi) (0, s₁) = (surfPi ∘ fermi) (0, s₂) :=
        (mem_singleton_iff.mp h₁.1).trans (mem_singleton_iff.mp h₂.1).symm
      exact (Prod.mk.inj
        (injOn_surfPi_fermi_collarBox ⟨by norm_num, h₁.2⟩ ⟨by norm_num, h₂.2⟩ heq)).2
    rw [hsub.measure_zero volume, mul_zero]

lemma surfVol_restrict_collar (n : ℕ) :
    (surfVol n).restrict collarSurf =
      ((volume.restrict collarBox).withDensity
        (fun u => ENNReal.ofReal (((n : ℝ) + 1) ^ 2 * wFn n u.1 * phiTilde u.1))).map
        (surfPi ∘ fermi) := by
  have hcf : Continuous (surfPi ∘ fermi) :=
    continuous_surfPi.comp (Continuous.subtype_mk contDiff_fermiRaw.continuous _)
  ext U hU
  rw [Measure.restrict_apply hU, Measure.map_apply hcf.measurable hU,
    withDensity_apply _ (hcf.measurable hU), Measure.restrict_restrict (hcf.measurable hU)]
  set V : Set (ℝ × ℝ) := (surfPi ∘ fermi) ⁻¹' U ∩ collarBox
  have hVm : MeasurableSet V :=
    (hcf.measurable hU).inter (measurableSet_Ioo.prod measurableSet_Ico)
  have hUC : U ∩ collarSurf = surfPi '' (fermi '' V) := by
    ext p; simp only [V, collarSurf, mem_inter_iff, mem_image, mem_preimage, Function.comp_apply]
    exact ⟨by rintro ⟨hpU, _, ⟨u, hu, rfl⟩, rfl⟩; exact ⟨fermi u, ⟨u, ⟨hpU, hu⟩, rfl⟩, rfl⟩,
           by rintro ⟨_, ⟨u, ⟨hpU, hu⟩, rfl⟩, rfl⟩; exact ⟨hpU, fermi u, ⟨u, hu, rfl⟩, rfl⟩⟩
  rw [hUC, surfVol, mkSurfVol_collar_sub (seqProfile n) hVm inter_subset_right
    (hUC ▸ hU.inter isOpen_collarSurf.measurableSet)]
  rfl

lemma surfVol_restrict_compl (n : ℕ) :
    (surfVol n).restrict collarSurfᶜ =
      ENNReal.ofReal (((n : ℝ) + 1) ^ 2) • surfHypVol.restrict collarSurfᶜ := by
  have hemb : MeasurableEmbedding (Subtype.val : UHP → ℝ × ℝ) :=
    MeasurableEmbedding.subtype_coe isOpen_uhpOpen.measurableSet
  have hcm : MeasurableSet collarSurfᶜ := isOpen_collarSurf.measurableSet.compl
  ext U hU
  rw [Measure.restrict_apply hU, Measure.smul_apply, Measure.restrict_apply hU, smul_eq_mul,
    surfVol, surfHypVol, mkSurfVol_apply (seqProfile n) (hU.inter hcm),
    mkSurfVol_apply hypProfile (hU.inter hcm)]
  set W : Set UHP := fundDom ∩ surfPi ⁻¹' (U ∩ collarSurfᶜ)
  have hWm : MeasurableSet W :=
    measurableSet_fundDom.inter (continuous_surfPi.measurable (hU.inter hcm))
  have hW_out : ∀ z ∈ W, z ∈ outerOpen := fun z hz q => by
    have hnc : z ∉ collarOpen q := fun hq => hz.2.2 (by
      rw [collarSurf_eq_open]
      refine ⟨gAct q⁻¹ z, ?_, surfPi_gAct q⁻¹ z⟩
      change |(fermiInv (gAct 1⁻¹ (gAct q⁻¹ z)).1).1| < 2
      rw [inv_one, gAct_one]; exact hq)
    exact lt_of_lt_of_le one_lt_two (not_lt.mp hnc)
  rw [mkTildeVol_apply (seqProfile n) hWm, mkTildeVol_apply hypProfile hWm,
    ← lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]
  refine setLIntegral_congr_fun (hemb.measurableSet_image.mpr hWm) fun p hp => ?_
  obtain ⟨z, hzW, rfl⟩ := hp
  simp only [dif_pos z.2]
  rw [tildeDens_outer (seqProfile n) (hW_out z hzW), tildeDens_outer hypProfile (hW_out z hzW)]
  dsimp [seqProfile, hypProfile]
  rw [← ENNReal.ofReal_mul (by positivity)]; congr 1; ring

lemma integral_surfVol_decomp (n : ℕ) (f : C(Surf, ℝ)) :
    ∫ p, f p ∂surfVol n =
      ((n : ℝ) + 1) ^ 2 *
        ((∫ p in collarSurfᶜ, f p ∂surfHypVol) +
          ∫ r in (-2 : ℝ)..2,
            wFn n r * phiTilde r * ∫ s in (0 : ℝ)..L0, f (surfPi (fermi (r, s)))) := by
  set m : ℝ := (n : ℝ) + 1
  have hf_int : Integrable f (surfVol n) :=
    f.continuous.integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace f)
  rw [← integral_add_compl isOpen_collarSurf.measurableSet hf_int]
  have hcompl : ∫ p in collarSurfᶜ, f p ∂surfVol n =
      m ^ 2 * ∫ p in collarSurfᶜ, f p ∂surfHypVol := by
    rw [surfVol_restrict_compl n, integral_smul_measure,
      ENNReal.toReal_ofReal (by positivity), smul_eq_mul]
  have hcol : ∫ p in collarSurf, f p ∂surfVol n =
      m ^ 2 * ∫ r in (-2 : ℝ)..2,
        wFn n r * phiTilde r * ∫ s in (0 : ℝ)..L0, f (surfPi (fermi (r, s))) := by
    have hcf : Continuous (surfPi ∘ fermi) :=
      continuous_surfPi.comp (Continuous.subtype_mk contDiff_fermiRaw.continuous _)
    let dens : ℝ × ℝ → ℝ := fun u => m ^ 2 * wFn n u.1 * phiTilde u.1
    have hdens_cont : Continuous dens :=
      (continuous_const.mul ((contDiff_wFn n).continuous.comp continuous_fst)).mul
        (contDiff_phiTilde.continuous.comp continuous_fst)
    have hdens_nn : ∀ u, 0 ≤ dens u := fun u => by
      dsimp [dens]; have := wFn_pos n u.1; have := phiTilde_pos u.1; positivity
    rw [surfVol_restrict_collar n,
      integral_map hcf.aemeasurable f.continuous.aestronglyMeasurable,
      integral_withDensity_eq_integral_toReal_smul
        hdens_cont.measurable.ennreal_ofReal
        (Filter.Eventually.of_forall fun _ => ENNReal.ofReal_lt_top)]
    have hcongr : ∫ u in collarBox,
        (ENNReal.ofReal (dens u)).toReal • f (surfPi (fermi u)) ∂volume =
        ∫ u in collarBox, m ^ 2 * (wFn n u.1 * phiTilde u.1 * f (surfPi (fermi u))) ∂volume :=
      integral_congr_ae (Filter.Eventually.of_forall fun u => by
        dsimp only; rw [ENNReal.toReal_ofReal (hdens_nn u), smul_eq_mul]; dsimp [dens]; ring)
    simp only [Function.comp_def]; rw [hcongr, integral_const_mul]; congr 1
    let g : ℝ × ℝ → ℝ := fun u => wFn n u.1 * phiTilde u.1 * f (surfPi (fermi u))
    have hg_cont : Continuous g :=
      (((contDiff_wFn n).continuous.comp continuous_fst).mul
        (contDiff_phiTilde.continuous.comp continuous_fst)).mul (f.continuous.comp hcf)
    have hg_int : IntegrableOn g collarBox volume :=
      (hg_cont.continuousOn.integrableOn_compact
        (isCompact_Icc.prod (isCompact_Icc (a := 0) (b := L0)))).mono_set
        (prod_mono Ioo_subset_Icc_self Ico_subset_Icc_self)
    rw [collarBox, Measure.volume_eq_prod, setIntegral_prod g hg_int,
      intervalIntegral.integral_of_le (by norm_num), Measure.restrict_congr_set Ioo_ae_eq_Ioc]
    refine integral_congr_ae (Filter.Eventually.of_forall fun r => ?_)
    dsimp only
    rw [intervalIntegral.integral_of_le (le_of_lt L0_pos),
      Measure.restrict_congr_set Ico_ae_eq_Ioc]
    dsimp [g]; rw [integral_const_mul]
  rw [hcol, hcompl]; ring

lemma excess_integral_lower (n : ℕ) :
    2 * c0Val * Real.arctan (1 / 8) * ((n : ℝ) + 1) ^ 2 ≤
      ∫ r in (-2 : ℝ)..2, (wFn n r - 1) * phiTilde r := by
  set m : ℝ := (n : ℝ) + 1
  have hm : 1 ≤ m := by dsimp [m]; linarith
  have hnn : ∀ r, 0 ≤ (wFn n r - 1) * phiTilde r := fun r =>
    mul_nonneg (sub_nonneg.mpr (one_le_wFn n r)) (le_of_lt (phiTilde_pos r))
  have hcont : Continuous fun r => (wFn n r - 1) * phiTilde r :=
    ((contDiff_wFn n).continuous.sub continuous_const).mul contDiff_phiTilde.continuous
  have hsub : ∫ r in (-(1 / 8) : ℝ)..(1 / 8), (wFn n r - 1) * phiTilde r ≤
      ∫ r in (-2 : ℝ)..2, (wFn n r - 1) * phiTilde r := by
    have h1 := (intervalIntegral.integral_add_adjacent_intervals (μ := volume)
      (hcont.intervalIntegrable (-2) (-(1 / 8)))
      (hcont.intervalIntegrable (-(1 / 8)) (1 / 8))).symm
    have h2 := (intervalIntegral.integral_add_adjacent_intervals (μ := volume)
      (hcont.intervalIntegrable (-2) (1 / 8))
      (hcont.intervalIntegrable (1 / 8) 2)).symm
    linarith [intervalIntegral.integral_nonneg (μ := volume)
        (show (-2 : ℝ) ≤ -(1 / 8) by norm_num) (fun r _ => hnn r),
      intervalIntegral.integral_nonneg (μ := volume)
        (show (1 / 8 : ℝ) ≤ 2 by norm_num) (fun r _ => hnn r)]
  have hexact : ∫ r in (-(1 / 8) : ℝ)..(1 / 8), (wFn n r - 1) * phiTilde r =
      2 * c0Val * m ^ 2 * Real.arctan (m ^ 2 / 8) := by
    have hcongr : ∫ r in (-(1 / 8) : ℝ)..(1 / 8), (wFn n r - 1) * phiTilde r =
        ∫ r in (-(1 / 8) : ℝ)..(1 / 8), c0Val * (m ^ 4 / (1 + m ^ 4 * r ^ 2)) :=
      intervalIntegral.integral_congr fun r hr => by
        rw [Set.uIcc_of_le (by norm_num)] at hr
        have hab : |r| ≤ 1 / 8 := abs_le.mpr hr
        rw [phiTilde_eq_c0 (by linarith)]; simp only [wFn, m, chi_eq_one hab, mul_one]; ring
    have hftc : ∫ r in (-(1 / 8) : ℝ)..(1 / 8), (m ^ 4 / (1 + m ^ 4 * r ^ 2)) =
        2 * m ^ 2 * Real.arctan (m ^ 2 / 8) := by
      have hd : ∀ r ∈ Set.uIcc (-(1 / 8) : ℝ) (1 / 8),
          HasDerivAt (fun t : ℝ => m ^ 2 * Real.arctan (m ^ 2 * t))
            (m ^ 4 / (1 + m ^ 4 * r ^ 2)) r := fun r _ => by
        have h1 : HasDerivAt (fun t : ℝ => m ^ 2 * t) (m ^ 2) r := by
          simpa using (hasDerivAt_id r).const_mul (m ^ 2)
        refine (((Real.hasDerivAt_arctan (m ^ 2 * r)).comp r h1).const_mul (m ^ 2)).congr_deriv ?_
        rw [show 1 + (m ^ 2 * r) ^ 2 = 1 + m ^ 4 * r ^ 2 by ring]
        simp only [one_div]; field_simp [show 1 + m ^ 4 * r ^ 2 ≠ 0 by positivity]
      have hint : IntervalIntegrable (fun r : ℝ => m ^ 4 / (1 + m ^ 4 * r ^ 2))
          volume (-(1 / 8)) (1 / 8) :=
        (Continuous.div continuous_const (by fun_prop) fun _ => by positivity).intervalIntegrable _ _
      rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hd hint,
        show m ^ 2 * -(1 / 8 : ℝ) = -(m ^ 2 / 8) by ring,
        show m ^ 2 * (1 / 8 : ℝ) = m ^ 2 / 8 by ring, Real.arctan_neg]; ring
    rw [hcongr, intervalIntegral.integral_const_mul, hftc]; ring
  have hc0 : 0 < c0Val := by linarith [half_lt_c0Val]
  have harc : Real.arctan (1 / 8) ≤ Real.arctan (m ^ 2 / 8) :=
    Real.arctan_strictMono.monotone (by nlinarith)
  have hmul : 2 * c0Val * m ^ 2 * Real.arctan (1 / 8) ≤
      2 * c0Val * m ^ 2 * Real.arctan (m ^ 2 / 8) :=
    mul_le_mul_of_nonneg_left harc (by positivity)
  linarith

lemma excess_pointwise_tail (n : ℕ) {δ r : ℝ} (hδ : 0 < δ) (hr : δ ≤ |r|) :
    (wFn n r - 1) * phiTilde r ≤ c0Val / δ ^ 2 := by
  have hc0 : 0 < c0Val := by linarith [half_lt_c0Val]
  by_cases hr4 : 1 / 4 ≤ |r|
  · rw [wFn_eq_one hr4, sub_self, zero_mul]; positivity
  · push Not at hr4
    rw [phiTilde_eq_c0 (by linarith)]
    set m : ℝ := (n : ℝ) + 1
    have hr2 : δ ^ 2 ≤ r ^ 2 := by
      have := pow_le_pow_left₀ (le_of_lt hδ) hr 2; rwa [sq_abs] at this
    have hfrac : wFn n r - 1 ≤ 1 / δ ^ 2 := by
      have hsub_w : wFn n r - 1 = m ^ 4 * chi r / (1 + m ^ 4 * r ^ 2) := by unfold wFn; dsimp [m]; ring
      rw [hsub_w]
      rw [div_le_div_iff₀ (by positivity) (by positivity)]
      calc m ^ 4 * chi r * δ ^ 2 ≤ m ^ 4 * 1 * r ^ 2 :=
            mul_le_mul (mul_le_mul_of_nonneg_left (chi_le_one r) (by positivity)) hr2
              (by positivity) (by positivity)
        _ ≤ 1 * (1 + m ^ 4 * r ^ 2) := by linarith
    calc (wFn n r - 1) * c0Val ≤ (1 / δ ^ 2) * c0Val :=
          mul_le_mul_of_nonneg_right hfrac (le_of_lt hc0)
      _ = c0Val / δ ^ 2 := by ring

lemma tendstoWeakly_surfVol :
    TendstoWeakly (fun j : ℕ => normalizedVolMeasure (surfVol j)) mu0 := by
  intro f
  rw [Metric.tendsto_atTop]
  intro ε hε
  rw [integral_mu0 f]
  let slice : ℝ → ℝ := fun r => ∫ s in (0 : ℝ)..L0, f (surfPi (fermi (r, s)))
  set μf : ℝ := slice 0 / L0
  have hL : 0 < L0 := L0_pos
  have hF : Continuous fun p : ℝ × ℝ => f (surfPi (fermi p)) :=
    f.continuous.comp (continuous_surfPi.comp
      (Continuous.subtype_mk contDiff_fermiRaw.continuous _))
  have hslice_cont : Continuous slice := by
    refine continuous_iff_continuousAt.mpr fun r₀ => Metric.continuousAt_iff.mpr fun η hη => ?_
    obtain ⟨δ, hδ, huc⟩ := Metric.uniformContinuousOn_iff.mp
      ((isCompact_Icc (a := r₀ - 1) (b := r₀ + 1)).prod (isCompact_Icc (a := 0) (b := L0))
        |>.uniformContinuousOn_of_continuous hF.continuousOn)
      (η / (2 * L0)) (by positivity)
    refine ⟨min δ 1, lt_min hδ zero_lt_one, fun r hr => ?_⟩
    rw [Real.dist_eq] at hr ⊢
    have hr1 : |r - r₀| < 1 := lt_of_lt_of_le hr (min_le_right _ _)
    have hrδ : |r - r₀| < δ := lt_of_lt_of_le hr (min_le_left _ _)
    have hdiff : slice r - slice r₀ =
        ∫ s in (0 : ℝ)..L0, (f (surfPi (fermi (r, s))) - f (surfPi (fermi (r₀, s)))) := by
      dsimp [slice]
      exact (intervalIntegral.integral_sub
        ((hF.comp (continuous_const.prodMk continuous_id)).intervalIntegrable 0 L0)
        ((hF.comp (continuous_const.prodMk continuous_id)).intervalIntegrable 0 L0)).symm
    rw [hdiff]
    calc |∫ s in (0 : ℝ)..L0, (f (surfPi (fermi (r, s))) - f (surfPi (fermi (r₀, s))))|
        ≤ ∫ s in (0 : ℝ)..L0, |f (surfPi (fermi (r, s))) - f (surfPi (fermi (r₀, s)))| :=
          intervalIntegral.abs_integral_le_integral_abs (le_of_lt hL)
      _ ≤ ∫ _ in (0 : ℝ)..L0, (η / (2 * L0)) :=
          intervalIntegral.integral_mono_on (le_of_lt hL)
            (((hF.comp (continuous_const.prodMk continuous_id)).sub
              (hF.comp (continuous_const.prodMk continuous_id))).abs.intervalIntegrable 0 L0)
            intervalIntegrable_const fun s hs => le_of_lt (by
              have := huc (r, s)
                ⟨⟨by linarith [(abs_lt.mp hr1).1], by linarith [(abs_lt.mp hr1).2]⟩, hs⟩
                (r₀, s) ⟨⟨by linarith, by linarith⟩, hs⟩
                (by change max (dist r r₀) (dist s s) < δ; simp [Real.dist_eq, hrδ])
              rwa [Real.dist_eq] at this)
      _ = η / 2 := by simp; field_simp [ne_of_gt hL]
      _ < η := half_lt_self hη
  obtain ⟨δ₀, hδ₀, hδ_close⟩ := Metric.continuousAt_iff.mp hslice_cont.continuousAt
    ((ε / 2) * L0) (by positivity)
  let δ : ℝ := min (δ₀ / 2) (1 / 8)
  have hδ : 0 < δ := lt_min (half_pos hδ₀) (by norm_num)
  have hδ_le : ∀ r : ℝ, |r| ≤ δ → |slice r - slice 0| ≤ (ε / 2) * L0 := fun r hr => by
    have hd : dist r 0 < δ₀ := by
      rw [Real.dist_eq, sub_zero]
      exact lt_of_le_of_lt hr (lt_of_le_of_lt (min_le_left _ _) (half_lt_self hδ₀))
    have h := hδ_close hd; rw [Real.dist_eq] at h; exact le_of_lt h
  let Mf : ℝ := 2 * L0 * (‖f‖ + 1)
  have hslice_bdd : ∀ r : ℝ, |slice r - slice 0| ≤ Mf := fun r => by
    have hb : ∀ t : ℝ, |slice t| ≤ L0 * ‖f‖ := fun t =>
      calc |slice t| ≤ ∫ s in (0 : ℝ)..L0, |f (surfPi (fermi (t, s)))| :=
            intervalIntegral.abs_integral_le_integral_abs (le_of_lt hL)
        _ ≤ ∫ _ in (0 : ℝ)..L0, ‖f‖ :=
            intervalIntegral.integral_mono_on (le_of_lt hL)
              ((hF.comp (continuous_const.prodMk continuous_id)).abs.intervalIntegrable 0 L0)
              intervalIntegrable_const fun s _ => by
                simpa [Real.norm_eq_abs] using f.norm_coe_le_norm (surfPi (fermi (t, s)))
        _ = L0 * ‖f‖ := by simp [smul_eq_mul]
    calc |slice r - slice 0| ≤ |slice r| + |slice 0| := abs_sub _ _
      _ ≤ L0 * ‖f‖ + L0 * ‖f‖ := add_le_add (hb r) (hb 0)
      _ ≤ Mf := by dsimp [Mf]; nlinarith [norm_nonneg f]
  let Irest : ℝ := ∫ p in collarSurfᶜ, f p ∂surfHypVol
  let Vrest : ℝ := (surfHypVol collarSurfᶜ).toReal
  let Ibase : ℝ := ∫ r in (-2 : ℝ)..2, phiTilde r * (slice r - slice 0)
  let Vbase : ℝ := ∫ r in (-2 : ℝ)..2, phiTilde r
  let Cconst : ℝ := |Irest - μf * Vrest| + |Ibase| + 4 * (c0Val / δ ^ 2) * Mf
  have hC0 : 0 ≤ Cconst := by have := half_lt_c0Val; have := norm_nonneg f; positivity
  have harc_pos : 0 < Real.arctan (1 / 8) := by
    rw [← Real.arctan_zero]; exact Real.arctan_strictMono (by norm_num)
  have hκ : 0 < L0 * (2 * c0Val * Real.arctan (1 / 8)) := by
    have := half_lt_c0Val; positivity
  obtain ⟨N, hN⟩ := exists_nat_gt
    (Real.sqrt (2 * Cconst / (ε * (L0 * (2 * c0Val * Real.arctan (1 / 8))))))
  refine ⟨N, fun n hn => ?_⟩
  set m : ℝ := (n : ℝ) + 1
  have hm : 0 < m := by positivity
  let oneC : C(Surf, ℝ) := ⟨fun _ => 1, continuous_const⟩
  have hvol_eq : (surfVol n univ).toReal =
      m ^ 2 * (Vrest + L0 * ∫ r in (-2 : ℝ)..2, wFn n r * phiTilde r) := by
    have h1 := integral_surfVol_decomp n oneC
    simp only [oneC, ContinuousMap.coe_mk, integral_const, Measure.real, smul_eq_mul, mul_one,
      intervalIntegral.integral_const, sub_zero] at h1
    rw [h1]; congr 2
    · simp [Vrest]
    · rw [← intervalIntegral.integral_const_mul]
      exact intervalIntegral.integral_congr fun _ _ => by ring
  set Jn : ℝ := ∫ r in (-2 : ℝ)..2, (wFn n r - 1) * phiTilde r
  have hJn_lo : 2 * c0Val * Real.arctan (1 / 8) * m ^ 2 ≤ Jn := excess_integral_lower n
  have hVbase0 : 0 ≤ Vbase :=
    intervalIntegral.integral_nonneg (by norm_num) fun r _ => le_of_lt (phiTilde_pos r)
  have hw_split : ∫ r in (-2 : ℝ)..2, wFn n r * phiTilde r = Vbase + Jn := by
    have hadd := intervalIntegral.integral_add (a := (-2 : ℝ)) (b := 2) (μ := volume)
      (f := phiTilde) (g := fun r => (wFn n r - 1) * phiTilde r)
      (contDiff_phiTilde.continuous.intervalIntegrable _ _)
      ((((contDiff_wFn n).continuous.sub continuous_const).mul
        contDiff_phiTilde.continuous).intervalIntegrable _ _)
    dsimp [Vbase, Jn]; rw [← hadd]
    exact intervalIntegral.integral_congr fun _ _ => by ring
  set Dn : ℝ := Vrest + L0 * (Vbase + Jn)
  have hDn_ge : L0 * Jn ≤ Dn := by
    have : 0 ≤ Vrest := ENNReal.toReal_nonneg; dsimp [Dn]; nlinarith
  have hDn_lo : L0 * (2 * c0Val * Real.arctan (1 / 8)) * m ^ 2 ≤ Dn := by
    calc L0 * (2 * c0Val * Real.arctan (1 / 8)) * m ^ 2
        = L0 * (2 * c0Val * Real.arctan (1 / 8) * m ^ 2) := by ring
      _ ≤ L0 * Jn := mul_le_mul_of_nonneg_left hJn_lo (le_of_lt hL)
      _ ≤ Dn := hDn_ge
  have hDn_pos : 0 < Dn := lt_of_lt_of_le (by positivity) hDn_lo
  have hint_norm : ∫ p, f p ∂normalizedVolMeasure (surfVol n) =
      (Irest + ∫ r in (-2 : ℝ)..2, wFn n r * phiTilde r * slice r) / Dn := by
    rw [normalizedVolMeasure, integral_smul_measure, ENNReal.toReal_inv, smul_eq_mul,
      integral_surfVol_decomp n f, hvol_eq, hw_split]
    change (m ^ 2 * Dn)⁻¹ *
      (m ^ 2 * (Irest + ∫ r in (-2 : ℝ)..2, wFn n r * phiTilde r * slice r)) = _
    field_simp [ne_of_gt hm, ne_of_gt hDn_pos]
  have hdiff_eq : (∫ p, f p ∂normalizedVolMeasure (surfVol n)) - μf =
      ((Irest - μf * Vrest) + Ibase +
        ∫ r in (-2 : ℝ)..2, (wFn n r - 1) * phiTilde r * (slice r - slice 0)) / Dn := by
    rw [hint_norm, div_sub' (ne_of_gt hDn_pos)]; congr 1
    have hμL : μf * L0 = slice 0 := div_mul_cancel₀ _ (ne_of_gt hL)
    have h1 : slice 0 * (Vbase + Jn) = ∫ r in (-2 : ℝ)..2, wFn n r * phiTilde r * slice 0 := by
      rw [← hw_split, mul_comm, ← intervalIntegral.integral_mul_const]
    have h2 : Ibase + ∫ r in (-2 : ℝ)..2, (wFn n r - 1) * phiTilde r * (slice r - slice 0) =
        ∫ r in (-2 : ℝ)..2, wFn n r * phiTilde r * (slice r - slice 0) := by
      have hadd := intervalIntegral.integral_add (a := (-2 : ℝ)) (b := 2) (μ := volume)
        (f := fun r => phiTilde r * (slice r - slice 0))
        (g := fun r => (wFn n r - 1) * phiTilde r * (slice r - slice 0))
        ((contDiff_phiTilde.continuous.mul
          (hslice_cont.sub continuous_const)).intervalIntegrable _ _)
        (((((contDiff_wFn n).continuous.sub continuous_const).mul
          contDiff_phiTilde.continuous).mul
          (hslice_cont.sub continuous_const)).intervalIntegrable _ _)
      dsimp [Ibase]; rw [← hadd]
      exact intervalIntegral.integral_congr fun _ _ => by ring
    have hsp : ∫ r in (-2 : ℝ)..2, wFn n r * phiTilde r * slice r =
        slice 0 * (Vbase + Jn) + Ibase +
          ∫ r in (-2 : ℝ)..2, (wFn n r - 1) * phiTilde r * (slice r - slice 0) := by
      have hadd := intervalIntegral.integral_add (a := (-2 : ℝ)) (b := 2) (μ := volume)
        (f := fun r => wFn n r * phiTilde r * slice 0)
        (g := fun r => wFn n r * phiTilde r * (slice r - slice 0))
        ((((contDiff_wFn n).continuous.mul contDiff_phiTilde.continuous).mul
          continuous_const).intervalIntegrable _ _)
        ((((contDiff_wFn n).continuous.mul contDiff_phiTilde.continuous).mul
          (hslice_cont.sub continuous_const)).intervalIntegrable _ _)
      rw [add_assoc, h1, h2, ← hadd]
      exact intervalIntegral.integral_congr fun _ _ => by ring
    rw [hsp]; dsimp [Dn]
    calc Irest + (slice 0 * (Vbase + Jn) + Ibase +
            ∫ r in (-2 : ℝ)..2, (wFn n r - 1) * phiTilde r * (slice r - slice 0)) -
          (Vrest + L0 * (Vbase + Jn)) * μf
        = (Irest - μf * Vrest) + Ibase +
            (∫ r in (-2 : ℝ)..2, (wFn n r - 1) * phiTilde r * (slice r - slice 0)) +
            (slice 0 - μf * L0) * (Vbase + Jn) := by ring
      _ = _ := by rw [hμL]; ring
  have hexcess_abs :
      |∫ r in (-2 : ℝ)..2, (wFn n r - 1) * phiTilde r * (slice r - slice 0)| ≤
        (ε / 2) * L0 * Jn + 4 * (c0Val / δ ^ 2) * Mf := by
    have hwφ_cont : Continuous fun r => (wFn n r - 1) * phiTilde r :=
      ((contDiff_wFn n).continuous.sub continuous_const).mul contDiff_phiTilde.continuous
    have hpt : ∀ r ∈ Icc (-2 : ℝ) 2,
        |(wFn n r - 1) * phiTilde r * (slice r - slice 0)| ≤
          (ε / 2) * L0 * ((wFn n r - 1) * phiTilde r) + (c0Val / δ ^ 2) * Mf := fun r _ => by
      have hnn : 0 ≤ (wFn n r - 1) * phiTilde r :=
        mul_nonneg (sub_nonneg.mpr (one_le_wFn n r)) (le_of_lt (phiTilde_pos r))
      rw [abs_mul, abs_of_nonneg hnn]
      by_cases hr : |r| ≤ δ
      · have h1 := mul_le_mul_of_nonneg_left (hδ_le r hr) hnn
        have h2 : 0 ≤ (c0Val / δ ^ 2) * Mf := by
          have := half_lt_c0Val; have := norm_nonneg f; positivity
        linarith
      · push Not at hr
        have h1 := mul_le_mul (excess_pointwise_tail n hδ (le_of_lt hr)) (hslice_bdd r)
          (abs_nonneg _) (by have := half_lt_c0Val; positivity)
        have h2 : 0 ≤ (ε / 2) * L0 * ((wFn n r - 1) * phiTilde r) := by positivity
        linarith
    calc |∫ r in (-2 : ℝ)..2, (wFn n r - 1) * phiTilde r * (slice r - slice 0)|
        ≤ ∫ r in (-2 : ℝ)..2, |(wFn n r - 1) * phiTilde r * (slice r - slice 0)| :=
          intervalIntegral.abs_integral_le_integral_abs (by norm_num)
      _ ≤ ∫ r in (-2 : ℝ)..2,
            ((ε / 2) * L0 * ((wFn n r - 1) * phiTilde r) + (c0Val / δ ^ 2) * Mf) :=
          intervalIntegral.integral_mono_on (by norm_num)
            ((hwφ_cont.mul (hslice_cont.sub continuous_const)).abs.intervalIntegrable _ _)
            (((hwφ_cont.const_mul _).add continuous_const).intervalIntegrable _ _) hpt
      _ = (ε / 2) * L0 * Jn + 4 * (c0Val / δ ^ 2) * Mf := by
          rw [intervalIntegral.integral_add
              (f := fun r => (ε / 2) * L0 * ((wFn n r - 1) * phiTilde r))
              (g := fun _ => (c0Val / δ ^ 2) * Mf)
              ((hwφ_cont.const_mul _).intervalIntegrable _ _) intervalIntegrable_const,
            intervalIntegral.integral_const_mul, intervalIntegral.integral_const, smul_eq_mul]
          dsimp [Jn]; ring
  rw [Real.dist_eq]
  change |(∫ p, f p ∂normalizedVolMeasure (surfVol n)) - μf| < ε
  rw [hdiff_eq, abs_div, abs_of_pos hDn_pos]
  have hnum_le : |(Irest - μf * Vrest) + Ibase +
      ∫ r in (-2 : ℝ)..2, (wFn n r - 1) * phiTilde r * (slice r - slice 0)| ≤
      (ε / 2) * L0 * Jn + Cconst := by
    have h1 := abs_add_le ((Irest - μf * Vrest) + Ibase)
      (∫ r in (-2 : ℝ)..2, (wFn n r - 1) * phiTilde r * (slice r - slice 0))
    have h2 := abs_add_le (Irest - μf * Vrest) Ibase
    dsimp [Cconst]; linarith
  have htail_lt : Cconst / Dn < ε / 2 := by
    rw [div_lt_iff₀ hDn_pos]
    have hm_gt :
        Real.sqrt (2 * Cconst / (ε * (L0 * (2 * c0Val * Real.arctan (1 / 8))))) < m := by
      have : (N : ℝ) ≤ (n : ℝ) := Nat.cast_le.mpr hn
      dsimp [m]; linarith
    have hm2_gt : 2 * Cconst / (ε * (L0 * (2 * c0Val * Real.arctan (1 / 8)))) < m ^ 2 := by
      have hsq := (sq_lt_sq₀ (Real.sqrt_nonneg _) (le_of_lt hm)).mpr hm_gt
      rwa [Real.sq_sqrt (by positivity)] at hsq
    have hmul := (div_lt_iff₀ (mul_pos hε hκ)).mp hm2_gt
    nlinarith
  have hmain_le : ((ε / 2) * L0 * Jn) / Dn ≤ ε / 2 := by
    rw [div_le_iff₀ hDn_pos]; nlinarith
  calc |(Irest - μf * Vrest) + Ibase +
        ∫ r in (-2 : ℝ)..2, (wFn n r - 1) * phiTilde r * (slice r - slice 0)| / Dn
      ≤ ((ε / 2) * L0 * Jn + Cconst) / Dn :=
        div_le_div_of_nonneg_right hnum_le (le_of_lt hDn_pos)
    _ = ((ε / 2) * L0 * Jn) / Dn + Cconst / Dn := add_div _ _ _
    _ < ε / 2 + ε / 2 := add_lt_add_of_le_of_lt hmain_le htail_lt
    _ = ε := add_halves ε

theorem disproof_main :
    ¬ (∀ (S : Type) [TopologicalSpace S] [CompactSpace S] [T2Space S] [ConnectedSpace S]
        [SecondCountableTopology S] [MeasurableSpace S] [BorelSpace S]
        (A : SmoothOrientedAtlas S)
        (STilde : Type) [TopologicalSpace STilde] [T2Space STilde] [SecondCountableTopology STilde]
        [MeasurableSpace STilde] [BorelSpace STilde]
        (ATilde : SmoothOrientedAtlas STilde) (π : STilde → S) (x : STilde)
        (g : ℕ → RiemannianMetric A) (ν : ℕ → Measure S)
        (gTilde : ℕ → RiemannianMetric ATilde) (nuTilde : ℕ → Measure STilde)
        (h : RiemannianMetric A) (νh : Measure S)
        (subseq : ℕ → ℕ) (μ μ_cont μ_sing μ_pp : Measure S),
        IsSmoothUniversalCover A STilde ATilde π →
        IsRiemannianVolMeasure A h νh →
        HasGenusAtLeastTwo A h νh →
        (∀ n : ℕ, IsNonposCurved A (g n)) →
        (∀ n : ℕ, IsRiemannianVolMeasure A (g n) (ν n)) →
        (∀ n : ℕ, IsPullbackMetric A ATilde π (g n) (gTilde n)) →
        (∀ n : ℕ, IsRiemannianVolMeasure ATilde (gTilde n) (nuTilde n)) →
        Filter.Tendsto
          (fun n : ℕ => volumeEntropy ATilde (gTilde n) (nuTilde n) x) Filter.atTop (nhds 0) →
        StrictMono subseq →
        TendstoWeakly (fun j : ℕ => normalizedVolMeasure (ν (subseq j))) μ →
        IsProbabilityMeasure μ →
        IsLebesgueTrio μ νh μ_cont μ_sing μ_pp →
        μ_sing = 0 ∧ (∃ F : Set S, F.Finite ∧ μ_pp Fᶜ = 0)) := by
  intro H
  have hres := H Surf surfAtlas UHP tildeAtlas surfPi iPt
    surfMet surfVol tildeMet tildeVol surfHyp surfHypVol
    id mu0 0 mu0 0
    isSmoothUniversalCover_surf
    (isRiemannianVolMeasure_mkSurf hypProfile)
    hasGenusAtLeastTwo_surf
    isNonposCurved_surfMet
    (fun n => isRiemannianVolMeasure_mkSurf (seqProfile n))
    (fun n => isPullbackMetric_mk (seqProfile n))
    (fun n => isRiemannianVolMeasure_mkTilde (seqProfile n))
    tendsto_volumeEntropy_zero
    strictMono_id
    tendstoWeakly_surfVol
    isProbabilityMeasure_mu0
    isLebesgueTrio_mu0
  exact mu0_ne_zero hres.1

end MO256642

theorem OMA.disproof : ¬ (type_of% @OMA.S_mo_256642.main) := MO256642.disproof_main
