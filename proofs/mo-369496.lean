import OMAStatements.S_mo_369496
import Mathlib

open OMA.S_mo_369496 Set Filter Topology Complex InnerProductSpace
open scoped ContDiff

theorem OMA.disproof : ¬ (type_of% @OMA.S_mo_369496.main) := by
  intro claim
  let Q : ℂ → ℂ := fun z => (↑(z.re * z.im) : ℂ) + ↑z.im * I
  let R : ℂ → ℂ := fun z => (↑(z.re / z.im) : ℂ) + ↑z.im * I
  have Qi (z : ℂ) : (Q z).im = z.im := by simp [Q]
  have Ri (z : ℂ) : (R z).im = z.im := by simp [R]
  have sm : ContDiff ℝ ∞ ((↑) : ℝ → ℂ) := Complex.ofRealCLM.contDiff
  have sre : ContDiff ℝ ∞ re := reCLM.contDiff
  have sim : ContDiff ℝ ∞ im := imCLM.contDiff
  have qsm : ContDiff ℝ ∞ Q := (sm.comp (sre.mul sim)).add ((sm.comp sim).mul contDiff_const)
  have rsm : ContDiffOn ℝ ∞ R H := by
    exact (sm.comp_contDiffOn (sre.contDiffOn.div sim.contDiffOn (fun _ h => ne_of_gt h))).add ((sm.comp sim).contDiffOn.mul contDiffOn_const)
  have l : LeftInvOn R Q H := by
    intro z hz
    have hn : z.im ≠ 0 := ne_of_gt hz
    apply Complex.ext <;> simp [R,Q,hn]
  have r : LeftInvOn Q R H := by
    intro z hz
    have hn : z.im ≠ 0 := ne_of_gt hz
    apply Complex.ext <;> simp [R,Q,hn]
  have hm : HarmonicOnNhd (Complex.im ∘ R) H := by
    have ee : Complex.im ∘ R = Complex.im := funext Ri
    rw [ee]
    intro z _
    exact (analyticAt_id (𝕜 := ℂ) (z := z)).harmonicAt_im
  obtain ⟨F,a,b,c,d,k,det,eqn⟩ := claim Q R Complex.im qsm.contDiffOn rsm
    (fun z hz => show 0 < (Q z).im by rwa [Qi]) (fun z hz => show 0 < (R z).im by rwa [Ri]) l r sim hm (fun _ h => h) (fun _ h => h)
  let p (x : ℝ) : B := ⟨(x : ℂ), by simp⟩
  have bd (x : ℝ) : (F (p x)).1 * d = b := by
    let s (t : ℝ) : B := ⟨⟨x,t^2⟩, sq_nonneg t⟩
    have hs : Continuous s := by
      apply Continuous.subtype_mk
      simp only [Complex.mk_eq_add_mul_I]
      fun_prop
    let w (t : ℝ) := if k then Q (s t) else (starRingEnd ℂ) (Q (s t))
    have hw : Continuous w := by
      cases k <;> simp only [w, Bool.false_eq_true, if_false, if_true] <;> fun_prop
    have he : EqOn (fun t => (F (s t)).1 * (c*w t+d)) (fun t => a*w t+b) (Ioi 0) := by
      intro t ht
      apply eqn
      exact sq_pos_of_pos ht
    have he0 := he.closure (by fun_prop) (by fun_prop) (x := 0) (by simp [closure_Ioi])
    have hs0 : s 0 = p x := Subtype.ext (by apply Complex.ext <;> simp [s,p])
    have hw0 : w 0 = 0 := by simp [w,hs0,p,Q]
    simpa only [hs0,hw0,mul_zero,zero_add] using he0
  have hd : d ≠ 0 := by
    intro h
    have hb := bd 0
    simp [h] at hb
    apply det
    simp [h,hb.symm]
  have h01 := mul_right_cancel₀ hd ((bd 0).trans (bd 1).symm)
  have hh := F.injective (Subtype.ext h01)
  simpa [p] using congrArg Subtype.val hh
