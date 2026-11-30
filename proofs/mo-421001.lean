import OMAStatements.S_mo_421001
import Mathlib

-- `A' = a`, `F' = -exp(C A)`, `F > 0` on `t < T`, quotient rule; `F t → F T = 0⁺`.

namespace OMA.P421001

open MeasureTheory Filter Topology OMA.S_mo_421001

theorem hA (a : ℝ → ℝ) (ha : Continuous a) (t : ℝ) : HasDerivAt (A a) (a t) t :=
  (ha.integral_hasStrictDerivAt 0 t).hasDerivAt

theorem cA (a : ℝ → ℝ) (ha : Continuous a) : Continuous (A a) :=
  continuous_iff_continuousAt.2 fun t => (hA a ha t).continuousAt

theorem cg (C : ℝ) (a : ℝ → ℝ) (ha : Continuous a) :
    Continuous fun s => Real.exp (C * A a s) := by
  have := cA a ha
  fun_prop

theorem hF (C T : ℝ) (a : ℝ → ℝ) (ha : Continuous a) (t : ℝ) :
    HasDerivAt (F C T a) (-Real.exp (C * A a t)) t := by
  have e : F C T a = fun t => -∫ s in T..t, Real.exp (C * A a s) := by
    funext t; unfold F; rw [intervalIntegral.integral_symm]
  rw [e]
  exact ((cg C a ha).integral_hasStrictDerivAt T t).hasDerivAt.neg

theorem Fpos (C T : ℝ) (a : ℝ → ℝ) (ha : Continuous a) (t : ℝ) (ht : t < T) : 0 < F C T a t :=
  intervalIntegral.intervalIntegral_pos_of_pos_on ((cg C a ha).intervalIntegrable _ _)
    (fun _ _ => Real.exp_pos _) ht

end OMA.P421001

open OMA.P421001 MeasureTheory Filter Topology OMA.S_mo_421001 in
theorem OMA.solution : type_of% @OMA.S_mo_421001.main := by
  intro C T a hC ha
  refine ⟨fun t ht => ?_, ?_⟩
  · have hg : HasDerivAt (fun s => Real.exp (C * A a s)) (Real.exp (C * A a t) * (C * a t)) t :=
      ((hA a ha t).const_mul C).exp
    have hCF : HasDerivAt (fun s => C * F C T a s) (C * -Real.exp (C * A a t)) t :=
      (hF C T a ha t).const_mul C
    have hpos := Fpos C T a ha t ht
    have hne : C * F C T a t ≠ 0 := by positivity
    have hd := hg.div hCF hne
    refine hd.congr_deriv ?_
    unfold X
    field_simp
    ring
  · have hcF : Continuous (F C T a) :=
      continuous_iff_continuousAt.2 fun t => (hF C T a ha t).continuousAt
    have h0 : Tendsto (fun t => C * F C T a t) (𝓝[<] T) (𝓝[>] 0) := by
      rw [tendsto_nhdsWithin_iff]
      constructor
      · have : C * F C T a T = 0 := by simp [F]
        rw [← this]
        exact ((hcF.const_mul C).tendsto T).mono_left nhdsWithin_le_nhds
      · filter_upwards [self_mem_nhdsWithin] with t ht
        exact mul_pos hC (Fpos C T a ha t ht)
    have hinv := tendsto_inv_nhdsGT_zero.comp h0
    have hnum : Tendsto (fun t => Real.exp (C * A a t)) (𝓝[<] T)
        (𝓝 (Real.exp (C * A a T))) :=
      ((cg C a ha).tendsto T).mono_left nhdsWithin_le_nhds
    have := hnum.pos_mul_atTop (Real.exp_pos _) hinv
    refine this.congr fun t => ?_
    simp [X, div_eq_mul_inv]
