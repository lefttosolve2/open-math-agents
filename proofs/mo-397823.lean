import OMAStatements.S_mo_397823

/-! Exponential tilt with a prescribed martingale mean. The scalar reduction is described in
the original MathOverflow discussion. The proposed statement is due to marcusbuffett in
lefttosolve2/open-math-agents#158006. Proof credit: thomasharvey94. -/

open Finset Real OMA.S_mo_397823

private noncomputable def equation {I : Type*} [Fintype I] (d e : I → ℝ) (t : ℝ) :=
  ∑ i, d i * exp (e i + t * d i)

private theorem term_mono (a b : ℝ) : Monotone (fun t : ℝ ↦ a * exp (b + t*a)) := by
  intro t u h
  by_cases ha : 0 ≤ a
  · exact mul_le_mul_of_nonneg_left (exp_le_exp.mpr (by nlinarith)) ha
  · exact mul_le_mul_of_nonpos_left (exp_le_exp.mpr (by nlinarith)) (le_of_not_ge ha)

private theorem positive_end {I : Type*} [Fintype I] (d e : I → ℝ) (j : I) (hj : 0 < d j) :
    ∃ b : ℝ, 0 ≤ b ∧ 0 ≤ equation d e b := by
  classical
  let c := (d j)^2 * exp (e j)
  have hc : 0 < c := by dsimp [c]; positivity
  let t := |equation d e 0| / c
  have ht : 0 ≤ t := by dsimp [t]; positivity
  refine ⟨t, ht, ?_⟩
  have hterm (i : I) : 0 ≤ d i * exp (e i + t * d i) - d i * exp (e i + 0 * d i) :=
    sub_nonneg.mpr (term_mono (d i) (e i) ht)
  have hsum := Finset.single_le_sum (f := fun i ↦ d i * exp (e i + t*d i) -
    d i * exp (e i + 0*d i)) (fun i _ ↦ hterm i) (Finset.mem_univ j)
  rw [Finset.sum_sub_distrib] at hsum
  change _ ≤ equation d e t - equation d e 0 at hsum
  rw [exp_add, zero_mul, add_zero] at hsum
  have hlinear := mul_le_mul_of_nonneg_left (Real.add_one_le_exp (t*d j))
    (show 0 ≤ d j * exp (e j) by positivity)
  have ht' : t * c = |equation d e 0| := div_mul_cancel₀ _ hc.ne'
  dsimp [c] at ht'
  nlinarith only [hsum, hlinear, ht', neg_le_abs (equation d e 0)]

private theorem root {I : Type*} [Fintype I] (d e : I → ℝ) (i j : I)
    (hi : d i < 0) (hj : 0 < d j) : ∃ t : ℝ, equation d e t = 0 := by
  obtain ⟨b, hb, hpos⟩ := positive_end d e j hj
  obtain ⟨a, ha, hneg⟩ := positive_end (fun k ↦ -(d k)) e i (neg_pos.mpr hi)
  have flip : equation (fun k ↦ -(d k)) e a = -(equation d e (-a)) := by
    simp [equation, Finset.sum_neg_distrib]
  rw [flip] at hneg
  have hc : Continuous (equation d e) := by unfold equation; fun_prop
  obtain ⟨t, _, ht⟩ := intermediate_value_Icc (show -a ≤ b by linarith) hc.continuousOn
    (show (0 : ℝ) ∈ Set.Icc (equation d e (-a)) (equation d e b) from ⟨by linarith, hpos⟩)
  exact ⟨t, ht⟩

private theorem entropy_bound (a p q : ℝ) (hp : 0 < p) (hq : 0 ≤ q) :
    (a - log q) * q ≤ (a - log p) * q + p - q := by
  rcases hq.eq_or_lt with hq | hq
  · subst q
    simpa using hp.le
  have hlog := Real.log_le_sub_one_of_pos (div_pos hp hq)
  rw [Real.log_div hp.ne' hq.ne'] at hlog
  have h := mul_le_mul_of_nonneg_right hlog hq.le
  have hcancel := div_mul_cancel₀ p hq.ne'
  nlinarith

theorem OMA.solution : type_of% @OMA.S_mo_397823.main := by
  classical
  intro N hN e x hx hx'
  let d i := coordinate N i - x
  let lo : Fin (2*N+1) := ⟨0, by omega⟩
  let hi : Fin (2*N+1) := ⟨2*N, by omega⟩
  have hNr : (N : ℝ) ≠ 0 := by positivity
  have hlo : d lo < 0 := by
    have hcoord : coordinate N lo = -1 := by simp [coordinate, lo, hNr]
    dsimp [d]
    linarith
  have hhi : 0 < d hi := by
    have hcoord : coordinate N hi = 1 := by
      unfold coordinate
      dsimp [hi]
      push_cast
      field_simp
      ring
    dsimp [d]
    linarith
  obtain ⟨t, ht⟩ := root d e lo hi hlo hhi
  let w i := exp (e i + t*d i)
  let Z := ∑ i, w i
  let p i := w i / Z
  have hZ : 0 < Z := by dsimp [Z,w]; positivity
  have hp (i) : 0 < p i := div_pos (exp_pos _) hZ
  have hmass : ∑ i, p i = 1 := by
    dsimp [p]
    rw [← Finset.sum_div]
    exact div_self hZ.ne'
  have hcenter : ∑ i, d i * p i = 0 := by
    simp only [p, ← mul_div_assoc, ← Finset.sum_div, show ∑ i, d i * w i = 0 from ht,
      zero_div]
  have mean_identity (q : Fin (2*N+1) → ℝ) (hm : ∑ i, q i = 1) :
      ∑ i, d i * q i = ∑ i, coordinate N i * q i - x := by
    simp only [d, sub_mul, Finset.sum_sub_distrib, ← Finset.mul_sum, hm, mul_one]
  have hmean : ∑ i, coordinate N i * p i = x := by linarith [mean_identity p hmass]
  refine ⟨t, ht, hp, hmass, hmean, ?_⟩
  intro q hq hm hqm
  have hqcenter : ∑ i, d i * q i = 0 := by rw [mean_identity q hm, hqm, sub_self]
  have hlog (i) : log (p i) = e i + t*d i - log Z := by
    simp only [p, w, Real.log_div (exp_pos _).ne' hZ.ne', Real.log_exp]
  have evaluates (v : Fin (2*N+1) → ℝ) (hmv : ∑ i, v i = 1) (hcv : ∑ i, d i * v i = 0) :
      ∑ i, (e i - log (p i)) * v i = log Z := by
    calc
      _ = ∑ i, (log Z * v i - t * (d i * v i)) := by
        apply Finset.sum_congr rfl
        intro i _
        rw [hlog]
        ring
      _ = _ := by rw [Finset.sum_sub_distrib, ← Finset.mul_sum, ← Finset.mul_sum, hmv, hcv]; ring
  have opt := Finset.sum_le_sum (s := (Finset.univ : Finset (Fin (2*N+1))))
    (fun i _ ↦ entropy_bound (e i) (p i) (q i) (hp i) (hq i))
  rw [Finset.sum_sub_distrib, Finset.sum_add_distrib, evaluates q hm hqcenter, hmass, hm] at opt
  change objective e q ≤ objective e p
  unfold objective
  rw [evaluates p hmass hcenter]
  linarith
