import OMAStatements.S_mo_239319

open OMA.S_mo_239319 in
lemma OMA.hg1 (t : ℝ) : HasDerivAt g (-t * g t) t := by
  have h : HasDerivAt (fun s : ℝ => -(s^2/2)) (-t) t := by
    have := ((hasDerivAt_id' t).mul (hasDerivAt_id' t)).const_mul (-1/2 : ℝ)
    refine (this.congr_deriv (by ring)).congr_of_eventuallyEq
      (Filter.Eventually.of_forall fun s => ?_)
    simp only [Pi.mul_apply]; ring
  have := h.exp
  refine (this.congr_deriv (by unfold g; ring)).congr_of_eventuallyEq
    (Filter.Eventually.of_forall fun s => ?_)
  rfl

open OMA.S_mo_239319 in
lemma OMA.hg2 (t : ℝ) : HasDerivAt (fun s => -s * g s) ((t^2 - 1) * g t) t := by
  have h0 : HasDerivAt (fun s : ℝ => -s) (-1) t := (hasDerivAt_id' t).neg
  have := h0.mul (OMA.hg1 t)
  refine (this.congr_deriv (by ring)).congr_of_eventuallyEq
    (Filter.Eventually.of_forall fun s => ?_)
  rfl

open OMA.S_mo_239319 in
lemma OMA.dd (c : ℝ) (t : ℝ) : deriv (deriv (fun s => g s * c)) t = (t^2 - 1) * g t * c := by
  have h1 : deriv (fun s => g s * c) = fun s => -s * g s * c := by
    funext s; exact ((OMA.hg1 s).mul_const c).deriv
  rw [h1]
  exact ((OMA.hg2 t).mul_const c).deriv

theorem OMA.solution : type_of% @OMA.S_mo_239319.main := by
  intro x y z
  have e1 : (fun t => OMA.S_mo_239319.F t y z) = fun t => OMA.S_mo_239319.g t * (OMA.S_mo_239319.g y * OMA.S_mo_239319.g z) := by
    funext t; simp only [OMA.S_mo_239319.F]; ring
  have e2 : (fun t => OMA.S_mo_239319.F x t z) = fun t => OMA.S_mo_239319.g t * (OMA.S_mo_239319.g x * OMA.S_mo_239319.g z) := by
    funext t; simp only [OMA.S_mo_239319.F]; ring
  have e3 : (fun t => OMA.S_mo_239319.F x y t) = fun t => OMA.S_mo_239319.g t * (OMA.S_mo_239319.g x * OMA.S_mo_239319.g y) := by
    funext t; simp only [OMA.S_mo_239319.F]; ring
  rw [e1, e2, e3, OMA.dd, OMA.dd, OMA.dd]
  unfold OMA.S_mo_239319.F; ring
