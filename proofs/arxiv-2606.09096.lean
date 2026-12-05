import OMAStatements.S_arxiv_2606_09096
import Mathlib

open Complex

private lemma calcInt (a : ℝ) (w : ℂ) (hw : w ≠ 0) :
    (∫ x in -a..a, exp (I * w * (x : ℂ))) = 2 * sin ((a : ℂ) * w) / w := by
  let F : ℝ → ℂ := fun x => exp (I * w * (x : ℂ))
  have hd (x : ℝ) : HasDerivAt F (I * w * F x) x := by
    have h : HasDerivAt (fun t : ℝ => (t : ℂ)) 1 x := Complex.ofRealCLM.hasDerivAt
    simpa [F, mul_comm (exp _) _, mul_one] using (h.const_mul (I * w)).cexp
  have hc : Continuous (fun x => I * w * F x) := by fun_prop
  have he := intervalIntegral.integral_eq_sub_of_hasDerivAt (fun x _ => hd x) (hc.intervalIntegrable (-a) a)
  rw [intervalIntegral.integral_const_mul] at he
  change (∫ x in -a..a, F x) = _
  apply mul_left_cancel₀ (mul_ne_zero I_ne_zero hw)
  change I * w * (∫ x in -a..a, F x) = _
  rw [he]
  dsimp [F, Complex.sin]
  push_cast
  field_simp
  norm_num

theorem OMA.solution : type_of% @OMA.S_arxiv_2606_09096.main := by
  intro a n z ha
  let w := z + (Real.pi : ℂ) * n / a
  have hf (x : ℝ) : OMA.S_arxiv_2606_09096.intervalMode a n x * exp (I * z * x) = exp (I * w * x) := by
    unfold OMA.S_arxiv_2606_09096.intervalMode w
    rw [← exp_add]
    congr 1
    ring
  simp_rw [hf]
  change _ = if w = 0 then _ else _
  split_ifs with h
  · simp [h, intervalIntegral.integral_const, Complex.real_smul]; ring
  · rw [calcInt a w h]
    have ha' : (a : ℂ) ≠ 0 := by exact_mod_cast ha.ne'
    have hs : (a : ℂ) * w = a * z + n * (Real.pi : ℂ) := by grind
    rw [hs]
