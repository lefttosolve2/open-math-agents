import OMAStatements.S_mo_363035
import Mathlib

open ContinuousAlternatingMap in
open scoped ContDiff in
theorem OMA.disproof : ¬ (type_of% @OMA.S_mo_363035.main) := by
  intro h
  set f : ℂ → ℂ := fun x => ((Real.sin (x.re ^ 2) : ℝ) : ℂ) with hfdef
  have hf : ContDiff ℝ ∞ f := by
    have : ContDiff ℝ ∞ (fun x : ℂ => Real.sin (x.re ^ 2)) :=
      Real.contDiff_sin.comp ((Complex.reCLM.contDiff).pow 2)
    exact Complex.ofRealCLM.contDiff.comp this
  have hα : ContDiff ℝ ∞ (fun x => constOfIsEmpty ℝ ℂ (Fin 0) (f x)) :=
    (constOfIsEmptyLIE ℝ ℂ ℂ (Fin 0)).contDiff.comp hf
  obtain ⟨C, hC⟩ := h ℂ 0 (fun x => constOfIsEmpty ℝ ℂ (Fin 0) (f x)) hα
    ⟨1, fun x => by
      rw [norm_constOfIsEmpty, hfdef, Complex.norm_real, Real.norm_eq_abs]
      exact Real.abs_sin_le_one _⟩
  set m : ℕ := ⌈C ^ 2⌉₊ + 1 with hm
  set t : ℝ := Real.sqrt (2 * Real.pi * m) with htdef
  have ht2 : t ^ 2 = 2 * Real.pi * m := Real.sq_sqrt (by positivity)
  have ht0 : 0 ≤ t := Real.sqrt_nonneg _
  have hcos : Real.cos (t ^ 2) = 1 := by
    rw [ht2, show 2 * Real.pi * (m:ℝ) = (m:ℝ) * (2 * Real.pi) by ring]
    exact Real.cos_nat_mul_two_pi m
  have hdiff : DifferentiableAt ℝ f (t : ℂ) := hf.contDiffAt.differentiableAt (by simp)
  have hd1 : HasDerivAt (fun s : ℝ => f s) (fderiv ℝ f t 1) t := by
    have := hdiff.hasFDerivAt.comp_hasDerivAt t (Complex.ofRealCLM.hasDerivAt (x := t))
    simp only [Complex.ofRealCLM_apply, Complex.ofReal_one] at this
    exact this
  have hd2 : HasDerivAt (fun s : ℝ => f s) ((Real.cos (t ^ 2) * (2 * t) : ℝ) : ℂ) t := by
    have h0 : HasDerivAt (fun s : ℝ => Real.sin (s ^ 2)) (Real.cos (t ^ 2) * (2 * t)) t := by
      have := (hasDerivAt_pow 2 t).sin
      simpa [mul_comm] using this
    have := h0.ofReal_comp
    simpa [f] using this
  have heq := hd1.unique hd2
  have hb := hC (t : ℂ)
  rw [extDeriv_constOfIsEmpty] at hb
  have hle := (ofSubsingleton ℝ ℂ ℂ (0 : Fin 1) (fderiv ℝ f t)).le_opNorm (fun _ => (1:ℂ))
  simp only [ofSubsingleton_apply_apply, norm_one, Finset.prod_const_one, mul_one] at hle
  rw [heq, hcos, Complex.norm_real, Real.norm_eq_abs] at hle
  have hmC : (C ^ 2 : ℝ) < m := by
    rw [hm]; push_cast
    have := Nat.le_ceil (C ^ 2); linarith
  have hpi := Real.pi_gt_three
  have : (m : ℝ) ≤ t ^ 2 := by rw [ht2]; nlinarith [(Nat.cast_nonneg m : (0:ℝ) ≤ m)]
  rw [one_mul, abs_of_nonneg (by linarith)] at hle
  nlinarith
