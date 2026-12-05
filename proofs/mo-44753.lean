import OMAStatements.S_mo_44753
import Mathlib

open Filter Topology OMA.S_mo_44753

private theorem quotient_limit {f g : ℂ → ℂ} {b d : ℂ}
    (hf0 : f 0 = 0) (hg0 : g 0 = 0)
    (hf : HasDerivAt f b 0) (hg : HasDerivAt g d 0) (hd : d ≠ 0) :
    Tendsto (fun z => f z / g z) (𝓝[≠] (0 : ℂ)) (𝓝 (b / d)) := by
  have ht := hf.tendsto_slope_zero.div hg.tendsto_slope_zero hd
  simp only [zero_add, hf0, hg0, sub_zero, smul_eq_mul] at ht
  apply ht.congr'
  filter_upwards [self_mem_nhdsWithin] with z hz
  have hz0 : z ≠ 0 := hz
  exact mul_div_mul_left (f z) (g z) (inv_ne_zero hz0)

private theorem sound {f : Expr} {a b : ℂ} {r : Bool} (h : DualEval f a b r) :
    Tendsto f.eval (𝓝[≠] (0 : ℂ)) (𝓝 a) ∧
      (r = true → f.eval 0 = a ∧ HasDerivAt f.eval b 0) := by
  induction h with
  | var =>
      exact ⟨nhdsWithin_le_nhds, fun _ => ⟨rfl, hasDerivAt_id 0⟩⟩
  | const c =>
      exact ⟨tendsto_const_nhds, fun _ => ⟨rfl, hasDerivAt_const 0 c⟩⟩
  | neg _ ih =>
      refine ⟨ih.1.neg, fun hr => ?_⟩
      obtain ⟨h0, hd⟩ := ih.2 hr
      exact ⟨congrArg Neg.neg h0, hd.neg⟩
  | add _ _ ihf ihg =>
      refine ⟨ihf.1.add ihg.1, fun hr => ?_⟩
      obtain ⟨hr, hs⟩ := (Bool.and_eq_true_eq_eq_true_and_eq_true _ _).mp hr
      obtain ⟨hf0, hf⟩ := ihf.2 hr
      obtain ⟨hg0, hg⟩ := ihg.2 hs
      exact ⟨congrArg₂ HAdd.hAdd hf0 hg0, hf.add hg⟩
  | mul _ _ ihf ihg =>
      refine ⟨ihf.1.mul ihg.1, fun hr => ?_⟩
      obtain ⟨hr, hs⟩ := (Bool.and_eq_true_eq_eq_true_and_eq_true _ _).mp hr
      obtain ⟨hf0, hf⟩ := ihf.2 hr
      obtain ⟨hg0, hg⟩ := ihg.2 hs
      refine ⟨congrArg₂ HMul.hMul hf0 hg0, ?_⟩
      have hmul := hf.mul hg
      rw [hf0, hg0] at hmul
      exact hmul
  | div _ _ hc ihf ihg =>
      refine ⟨ihf.1.div ihg.1 hc, fun hr => ?_⟩
      obtain ⟨hr, hs⟩ := (Bool.and_eq_true_eq_eq_true_and_eq_true _ _).mp hr
      obtain ⟨hf0, hf⟩ := ihf.2 hr
      obtain ⟨hg0, hg⟩ := ihg.2 hs
      refine ⟨congrArg₂ HDiv.hDiv hf0 hg0, ?_⟩
      have hdiv := hf.div hg (hg0 ▸ hc)
      rw [hf0, hg0] at hdiv
      exact hdiv
  | divInf _ _ hd ihf ihg =>
      obtain ⟨hf0, hf⟩ := ihf.2 rfl
      obtain ⟨hg0, hg⟩ := ihg.2 rfl
      exact ⟨quotient_limit hf0 hg0 hf hg hd, fun hr => by contradiction⟩
  | @exp f a b r _ ih =>
      refine ⟨(Complex.continuous_exp.continuousAt : ContinuousAt Complex.exp a).tendsto.comp ih.1,
        fun hr => ?_⟩
      obtain ⟨h0, hd⟩ := ih.2 hr
      exact ⟨congrArg Complex.exp h0,
        by simpa only [h0, Expr.eval, Function.comp_def] using (Complex.hasDerivAt_exp (f.eval 0)).comp 0 hd⟩
  | @log f a b r _ ha ih =>
      refine ⟨(continuousAt_clog ha).tendsto.comp ih.1, fun hr => ?_⟩
      obtain ⟨h0, hd⟩ := ih.2 hr
      have hlog := (Complex.hasDerivAt_log (show f.eval 0 ∈ Complex.slitPlane by rwa [h0])).comp 0 hd
      exact ⟨congrArg Complex.log h0, by simpa only [h0, Expr.eval, Function.comp_def] using hlog⟩

theorem OMA.solution : type_of% @OMA.S_mo_44753.main := by
  intro _ _ _ _ h
  exact (sound h).1
