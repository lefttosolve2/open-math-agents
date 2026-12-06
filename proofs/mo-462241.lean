import OMAStatements.S_mo_462241
import Mathlib
open OMA.S_mo_462241 MeasureTheory ProbabilityTheory Set
noncomputable section
private def b (x : V) : V := (0,4*x.1)
private def F (x : V) (w : Path) (t : ℝ) : V :=
  (x.1 + ((w t).1 - (w 0).1), x.2 + ((w t).2 - (w 0).2) +
   ∫ s in (0:ℝ)..t, 4 * (x.1 + ((w s).1 - (w 0).1)))
private lemma flow : StrongFlow b F := by
  refine ⟨?_, ?_, ?_⟩
  · intro x w hw
    have hc : Continuous (fun s => 4 * (x.1 + ((w s).1 - (w 0).1))) := by fun_prop
    refine ⟨?_, ?_⟩
    · unfold F
      have hI := intervalIntegral.continuous_primitive (μ := volume) (a := (0:ℝ)) (fun a b => hc.intervalIntegrable a b)
      fun_prop
    · intro t ht
      simp [F,b]
  · intro x w u hw hu t ht
    change 0 ≤ t at ht
    have fst_eq : ∀ s, 0 ≤ s → (u s).1 = x.1 + ((w s).1 - (w 0).1) := by
      intro s hs
      simpa [b] using congrArg Prod.fst (hu.2 s hs)
    rw [hu.2 t ht]
    simp only [b,F,intervalIntegral.integral_zero,add_zero]
    congr 2
    apply intervalIntegral.integral_congr
    intro s hs
    dsimp only
    rw [fst_eq s ((uIcc_of_le ht ▸ hs).1)]
  · intro x w v t ht he
    have h0 := he (left_mem_Icc.mpr ht)
    have ht' := he (right_mem_Icc.mpr ht)
    simp only [F,h0,ht']
    congr 2
    apply intervalIntegral.integral_congr
    intro s hs
    dsimp only
    rw [he (uIcc_of_le ht ▸ hs)]
private lemma delta (w : ℝ → V) (hw : Continuous w) (t : ℝ) :
    F (1,0) w t - F (0,0) w t = (1,4*t) := by
  have hc : Continuous (fun s => 4 * ((w s).1 - (w 0).1)) := by fun_prop
  have hi : (∫ s in (0:ℝ)..t, 4 * (1 + ((w s).1 - (w 0).1))) =
      4*t + ∫ s in (0:ℝ)..t, 4 * ((w s).1 - (w 0).1) := by
    simp_rw [mul_add,mul_one]
    rw [intervalIntegral.integral_add (continuous_const.intervalIntegrable ..) (hc.intervalIntegrable ..)]
    simp [mul_comm]
  ext <;> simp [F,hi]

theorem OMA.solution : type_of% @OMA.S_mo_462241.main := by
  intro Ω m P _ W _ _ _ hcont
  refine ⟨b,4,id,F,(1,0),(0,0),by unfold b; fun_prop,?_,by norm_num,fun _ h => h,?_,flow,by norm_num,?_⟩
  · refine ⟨4, lipschitzWith_iff_norm_sub_le.mpr ?_⟩
    intro x y
    simp [b,Prod.norm_def,Real.norm_eq_abs, ← mul_sub] <;> nlinarith [le_max_left |x.1-y.1| |x.2-y.2|,abs_nonneg (x.1-y.1)]
  · intro x y
    simp [dot,b,radius]
    have h := Real.sq_sqrt (show 0 ≤ (x.1-y.1)^2 + (x.2-y.2)^2 by positivity)
    nlinarith [sq_nonneg ((x.1-y.1)-(x.2-y.2))]
  · filter_upwards [hcont] with ω hw
    refine ⟨1/2,by norm_num,?_,?_⟩
    · intro s hs he
      have hd := delta (W ω) hw s
      rw [he,sub_self] at hd
      simpa using congrArg Prod.fst hd
    · simp_rw [delta (W ω) hw]
      norm_num [radius]
      have hc : Continuous (fun s : ℝ => Real.sqrt (1 + (4*s)^2)) := by fun_prop
      have hle := intervalIntegral.integral_mono_on (μ := volume) (a := (0:ℝ)) (b := 1/2) (by norm_num)
        (hc.intervalIntegrable ..) ((continuous_const : Continuous (fun _ : ℝ => Real.sqrt 5)).intervalIntegrable ..)
        (fun s hs => Real.sqrt_le_sqrt (by nlinarith [mul_nonneg hs.1 (sub_nonneg.mpr hs.2)]))
      rw [intervalIntegral.integral_const] at hle
      simp only [sub_zero,smul_eq_mul] at hle
      nlinarith [Real.sq_sqrt (by norm_num : (0:ℝ) ≤ 5),Real.sqrt_nonneg 5]
