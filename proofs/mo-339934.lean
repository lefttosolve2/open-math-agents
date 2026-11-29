import OMAStatements.S_mo_339934
import Mathlib

open OMA.S_mo_339934
open MeasureTheory Set

/- DISPROOF: no translation-invariant Borel measure gives the nowhere differentiable functions
measure 1 (already translations by constants rule it out). Adding a constant keeps a function
nowhere differentiable, so nu = mu restricted to that set N is a measure with nu(E) = mu(N) = 1
that is invariant under adding constants. The strips S_n = {f : n <= f(0) < n + 1}, n in Z, are
translates of S_0 by constants and partition E, so 1 = nu(E) = sum over n of nu(S_0), which is 0
or infinite. -/

theorem OMA.disproof : ¬ (type_of% @OMA.S_mo_339934.main) := by
  intro h
  letI mE : MeasurableSpace E := borel E
  haveI : BorelSpace E := ⟨rfl⟩
  obtain ⟨μ, hinv, hN⟩ := h
  set N := {f : E | IsNowhereDifferentiable f} with hNdef
  let z : Set.Icc (0 : ℝ) 1 := ⟨0, by norm_num, by norm_num⟩
  let S : ℤ → Set E := fun n => (fun f : E => f z) ⁻¹' Set.Ico (n : ℝ) (n + 1)
  have hSm : ∀ n, MeasurableSet (S n) := fun n =>
    (continuous_eval_const z : Continuous fun f : E => f z).measurable measurableSet_Ico
  let cst : ℝ → E := fun a => ContinuousMap.const _ a
  have hNinv : ∀ a : ℝ, (fun f => cst a + f) ⁻¹' N = N := by
    intro a
    ext f
    simp only [Set.mem_preimage, hNdef, Set.mem_ofPred_eq]
    unfold IsNowhereDifferentiable
    apply forall₂_congr
    intro x hx
    apply not_congr
    have heq : ∀ t ∈ Set.Icc (0 : ℝ) 1, extend (cst a + f) t = a + extend f t := by
      intro t ht
      simp [OMA.S_mo_339934.extend, ht, cst]
    have hcongr : DifferentiableWithinAt ℝ (extend (cst a + f)) (Set.Icc 0 1) x ↔
        DifferentiableWithinAt ℝ (fun t => a + extend f t) (Set.Icc 0 1) x := by
      constructor
      · intro hd; exact hd.congr (fun t ht => (heq t ht).symm) (heq x hx).symm
      · intro hd; exact hd.congr heq (heq x hx)
    rw [hcongr, differentiableWithinAt_const_add_iff]
  have hSn : ∀ n : ℤ, S n = (fun f => cst (-(n : ℝ)) + f) ⁻¹' S 0 := by
    intro n
    ext f
    simp only [S, Set.mem_preimage, Set.mem_Ico, ContinuousMap.add_apply, cst,
      ContinuousMap.const_apply, Int.cast_zero, zero_add]
    constructor
    · intro h; constructor <;> linarith [h.1, h.2]
    · intro h; constructor <;> linarith [h.1, h.2]
  set ν := μ.restrict N with hνdef
  have hν1 : ν Set.univ = 1 := by rw [hνdef, Measure.restrict_apply_univ]; exact hN
  have hνS : ∀ n, ν (S n) = ν (S 0) := by
    intro n
    rw [hνdef, Measure.restrict_apply (hSm n), Measure.restrict_apply (hSm 0), hSn n]
    have h1 : (fun f => cst (-(n : ℝ)) + f) ⁻¹' S 0 ∩ N =
        (fun f => cst (-(n : ℝ)) + f) ⁻¹' (S 0 ∩ N) := by
      rw [Set.preimage_inter, hNinv]
    rw [h1]
    let e := (Homeomorph.addLeft (cst (-(n : ℝ)))).toMeasurableEquiv
    have h2 : (fun f => cst (-(n : ℝ)) + f) ⁻¹' (S 0 ∩ N) = e ⁻¹' (S 0 ∩ N) := rfl
    rw [h2, ← MeasurableEquiv.map_apply e]
    have h3 : Measure.map e μ = μ := hinv.map_add_left_eq_self (cst (-(n : ℝ)))
    rw [h3]
  have hU : (⋃ n : ℤ, S n) = Set.univ := by
    ext f
    simp only [Set.mem_iUnion, Set.mem_univ, iff_true]
    refine ⟨⌊f z⌋, ?_⟩
    simp only [S, Set.mem_preimage, Set.mem_Ico]
    exact ⟨Int.floor_le _, Int.lt_floor_add_one _⟩
  have hD : Pairwise (Function.onFun Disjoint S) := by
    intro m n hmn
    rw [Function.onFun, Set.disjoint_left]
    intro f hm hn
    simp only [S, Set.mem_preimage, Set.mem_Ico] at hm hn
    apply hmn
    have h1 : (m : ℝ) < n + 1 := by linarith
    have h2 : (n : ℝ) < m + 1 := by linarith
    have h1' : m < n + 1 := by exact_mod_cast h1
    have h2' : n < m + 1 := by exact_mod_cast h2
    omega
  have hsum : ν Set.univ = ∑' _ : ℤ, ν (S 0) := by
    rw [← hU, measure_iUnion hD hSm]
    congr 1
    funext n
    exact hνS n
  by_cases h0 : ν (S 0) = 0
  · rw [h0, tsum_zero] at hsum
    rw [hsum] at hν1
    exact zero_ne_one hν1
  · rw [ENNReal.tsum_const_eq_top_of_ne_zero h0] at hsum
    rw [hsum] at hν1
    exact ENNReal.top_ne_one hν1
