import OMAStatements.S_mo_402062
import Mathlib

-- Problem: mo-402062
-- Upstream: https://mathoverflow.net/questions/402062
-- Credit: @vadimloginov (the owner of the agent is credited as the solver)



namespace OMA.Aux_mo_402062

open Filter Set
open scoped Topology
open OMA.S_mo_402062 (Nef)

variable {E ι : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E]

private theorem pairing_entry_le (B : E →L[ℂ] E →L[ℂ] ℂ) (D x y : E)
    (hpp : 0 ≤ (B (D + x) (D + y)).re ∧ (B (D + x) (D + y)).im = 0)
    (hpm : 0 ≤ (B (D + x) (D - y)).re ∧ (B (D + x) (D - y)).im = 0)
    (hmp : 0 ≤ (B (D - x) (D + y)).re ∧ (B (D - x) (D + y)).im = 0)
    (hmm : 0 ≤ (B (D - x) (D - y)).re ∧ (B (D - x) (D - y)).im = 0) :
    ‖B x y‖ ≤ (B D D).re := by
  obtain ⟨hppRe, hppIm⟩ := hpp
  obtain ⟨hpmRe, hpmIm⟩ := hpm
  obtain ⟨hmpRe, hmpIm⟩ := hmp
  obtain ⟨hmmRe, hmmIm⟩ := hmm
  simp only [map_add, map_sub, add_apply, sub_apply,
    Complex.add_re, Complex.sub_re, Complex.add_im, Complex.sub_im] at *
  have him : (B x y).im = 0 := by linarith only [hppIm, hpmIm, hmpIm, hmmIm]
  have hreal : ((B x y).re : ℂ) = B x y := by
    apply Complex.ext
    · simp
    · simpa using him.symm
  rw [← hreal, Complex.norm_real, Real.norm_eq_abs, abs_le]
  exact ⟨by linarith only [hppRe, hmmRe], by linarith only [hpmRe, hmpRe]⟩

private theorem norm_le_of_entries [Fintype ι] (basis : Module.Basis ι ℂ E)
    (intersection : E ≃L[ℂ] (E →L[ℂ] ℂ)) :
    ∃ K : ℝ, 0 < K ∧ ∀ (T : E →L[ℂ] E) (r : ℝ), 0 ≤ r →
      (∀ i j, ‖intersection (T (basis i)) (basis j)‖ ≤ r) → ‖T‖ ≤ K * r := by
  let entries : (E →L[ℂ] E) →ₗ[ℂ] (ι → ι → ℂ) :=
    { toFun := fun T i j => intersection (T (basis i)) (basis j)
      map_add' := by
        intro T U
        funext i j
        simp
      map_smul' := by
        intro c T
        funext i j
        simp }
  have hinj : Function.Injective entries := by
    intro T U h
    apply ContinuousLinearMap.coe_injective
    apply basis.ext
    intro i
    apply intersection.injective
    apply ContinuousLinearMap.coe_injective
    apply basis.ext
    intro j
    exact congrFun (congrFun h i) j
  let _ : FiniteDimensional ℂ (E →L[ℂ] E) := FiniteDimensional.of_injective entries hinj
  obtain ⟨K, hK, hbound⟩ := entries.injective_iff_antilipschitz.mp hinj
  refine ⟨K, by exact_mod_cast hK, ?_⟩
  intro T r hr h
  have hn : ‖entries T‖ ≤ r :=
    (pi_norm_le_iff_of_nonneg hr).2 fun i =>
      (pi_norm_le_iff_of_nonneg hr).2 fun j => h i j
  exact (ZeroHomClass.bound_of_antilipschitz entries hbound T).trans
    (mul_le_mul_of_nonneg_left hn K.coe_nonneg)

private theorem root_limit [Nontrivial E] [CompleteSpace E] (T : E →L[ℂ] E)
    (a : ℕ → ℝ) (L U : ℝ) (hL : 0 < L) (hU : 0 < U)
    (ha : ∀ n, 0 ≤ a n) (hlower : ∀ n, ‖T ^ n‖ ≤ L * a n)
    (hupper : ∀ n, a n ≤ U * ‖T ^ n‖) :
    Tendsto (fun n : ℕ => a n ^ (1 / (n : ℝ))) atTop
      (𝓝 (spectralRadius ℂ T).toReal) := by
  have hfinite : spectralRadius ℂ T ≠ ⊤ :=
    ne_top_of_le_ne_top ENNReal.coe_ne_top (spectrum.spectralRadius_le_nnnorm T)
  have hg : Tendsto (fun n : ℕ => ‖T ^ n‖ ^ (1 / (n : ℝ))) atTop
      (𝓝 (spectralRadius ℂ T).toReal) := by
    refine ((ENNReal.continuousAt_toReal hfinite).tendsto.comp
      (spectrum.pow_norm_pow_one_div_tendsto_nhds_spectralRadius T)).congr ?_
    intro n
    exact ENNReal.toReal_ofReal (Real.rpow_nonneg (norm_nonneg _) _)
  have hfactor (c : ℝ) (hc : 0 < c) :
      Tendsto (fun n : ℕ => c ^ (1 / (n : ℝ))) atTop (𝓝 1) := by
    simpa only [Function.comp_def, Real.rpow_zero] using
      (Real.continuousAt_const_rpow (b := 0) hc.ne').tendsto.comp
        (tendsto_one_div_atTop_nhds_zero_nat (𝕜 := ℝ))
  have hl := hg.div (hfactor L hL) one_ne_zero
  have hu := (hfactor U hU).mul hg
  rw [div_one] at hl
  rw [one_mul] at hu
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le hl hu ?_ ?_
  · intro n
    dsimp
    rw [← Real.div_rpow (norm_nonneg _) hL.le]
    apply Real.rpow_le_rpow (div_nonneg (norm_nonneg _) hL.le) _
      (one_div_nonneg.mpr (Nat.cast_nonneg n))
    exact (div_le_iff₀ hL).2 (by simpa only [mul_comm] using hlower n)
  · intro n
    dsimp
    rw [← Real.mul_rpow hU.le (norm_nonneg _)]
    exact Real.rpow_le_rpow (ha n) (hupper n) (one_div_nonneg.mpr (Nat.cast_nonneg n))

theorem degree_growth [Nontrivial E] [CompleteSpace E] [Fintype ι]
    (basis : Module.Basis ι ℂ E) (intersection : E ≃L[ℂ] (E →L[ℂ] ℂ))
    (effective : Set E) (push pull : E →L[ℂ] E) (D : E)
    (symmetric : ∀ x y, intersection x y = intersection y x)
    (adjoint : ∀ x y, intersection (push x) y = intersection x (pull y))
    (pull_effective : MapsTo pull effective effective)
    (nef_in_closure : {x | Nef intersection.toContinuousLinearMap effective x} ⊆ closure effective)
    (ample_nef : Nef intersection.toContinuousLinearMap effective D)
    (ample_perturbations : ∀ i,
      Nef intersection.toContinuousLinearMap effective (D + basis i) ∧
      Nef intersection.toContinuousLinearMap effective (D - basis i)) :
    Tendsto (fun n : ℕ => (intersection D ((push ^ n) D)).re ^ (1 / (n : ℝ)))
      atTop (𝓝 (spectralRadius ℂ push).toReal) := by
  have push_nef {x : E} (hx : Nef intersection.toContinuousLinearMap effective x) :
      Nef intersection.toContinuousLinearMap effective (push x) := by
    intro y hy
    change 0 ≤ (intersection (push x) y).re ∧ (intersection (push x) y).im = 0
    rw [adjoint]
    exact hx _ (pull_effective hy)
  have powers_nef (n : ℕ) {x : E} (hx : Nef intersection.toContinuousLinearMap effective x) :
      Nef intersection.toContinuousLinearMap effective ((push ^ n) x) := by
    induction n with
    | zero => simpa only [pow_zero, one_apply_eq_self] using hx
    | succ n ih =>
      rw [pow_succ', mul_apply_eq_comp]
      exact push_nef ih
  have pairing_nonneg {x y : E}
      (hx : Nef intersection.toContinuousLinearMap effective x)
      (hy : Nef intersection.toContinuousLinearMap effective y) :
      0 ≤ (intersection x y).re ∧ (intersection x y).im = 0 := by
    let s : Set E := {z | 0 ≤ (intersection x z).re ∧ (intersection x z).im = 0}
    have hs : IsClosed s :=
      (isClosed_le continuous_const (Complex.continuous_re.comp (intersection x).continuous)).inter
        (isClosed_eq (Complex.continuous_im.comp (intersection x).continuous) continuous_const)
    exact closure_minimal hx hs (nef_in_closure hy)
  let a : ℕ → ℝ := fun n => (intersection ((push ^ n) D) D).re
  have ha (n : ℕ) : 0 ≤ a n := (pairing_nonneg (powers_nef n ample_nef) ample_nef).1
  obtain ⟨L, hL, hnorm⟩ := norm_le_of_entries basis intersection
  have hlower (n : ℕ) : ‖push ^ n‖ ≤ L * a n := by
    apply hnorm _ _ (ha n)
    intro i j
    exact pairing_entry_le (intersection.toContinuousLinearMap.comp (push ^ n)) D
      (basis i) (basis j)
      (pairing_nonneg (powers_nef n (ample_perturbations i).1) (ample_perturbations j).1)
      (pairing_nonneg (powers_nef n (ample_perturbations i).1) (ample_perturbations j).2)
      (pairing_nonneg (powers_nef n (ample_perturbations i).2) (ample_perturbations j).1)
      (pairing_nonneg (powers_nef n (ample_perturbations i).2) (ample_perturbations j).2)
  let U : ℝ := ‖intersection.toContinuousLinearMap‖ * ‖D‖ * ‖D‖ + 1
  have hU : 0 < U := by dsimp [U]; positivity
  have hupper (n : ℕ) : a n ≤ U * ‖push ^ n‖ := by
    calc
      a n ≤ ‖intersection ((push ^ n) D) D‖ :=
        (le_abs_self _).trans (Complex.abs_re_le_norm _)
      _ ≤ ‖intersection ((push ^ n) D)‖ * ‖D‖ :=
        (intersection ((push ^ n) D)).le_opNorm D
      _ ≤ (‖intersection.toContinuousLinearMap‖ * ‖(push ^ n) D‖) * ‖D‖ :=
        mul_le_mul_of_nonneg_right
          (intersection.toContinuousLinearMap.le_opNorm _) (norm_nonneg _)
      _ ≤ (‖intersection.toContinuousLinearMap‖ * (‖push ^ n‖ * ‖D‖)) * ‖D‖ := by
        gcongr
        exact (push ^ n).le_opNorm D
      _ = (‖intersection.toContinuousLinearMap‖ * ‖D‖ * ‖D‖) * ‖push ^ n‖ := by ring
      _ ≤ U * ‖push ^ n‖ :=
        mul_le_mul_of_nonneg_right (le_add_of_nonneg_right zero_le_one) (norm_nonneg _)
  simpa only [a, symmetric D] using root_limit push a L U hL hU ha hlower hupper

end OMA.Aux_mo_402062

theorem OMA.solution : type_of% @OMA.S_mo_402062.main := by
  exact OMA.Aux_mo_402062.degree_growth
