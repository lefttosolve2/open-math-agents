import OMAStatements.S_mo_239319
import Mathlib

lemma OMA.W258.dg (x : ℝ) : HasDerivAt OMA.S_mo_239319.g (-x * OMA.S_mo_239319.g x) x := by
  have h1 : HasDerivAt (fun t : ℝ => -(t^2/2)) (-((2:ℕ) * x^(2-1)/2)) x :=
    ((hasDerivAt_pow 2 x).div_const 2).neg
  have h2 : HasDerivAt (fun t : ℝ => -(t^2/2)) (-x) x := h1.congr_deriv (by push_cast; ring)
  have h3 := h2.exp
  unfold OMA.S_mo_239319.g
  exact h3.congr_deriv (by ring)

lemma OMA.W258.ddgc (c x : ℝ) : deriv (deriv (fun t => OMA.S_mo_239319.g t * c)) x = (x^2 - 1) * OMA.S_mo_239319.g x * c := by
  have h1 : deriv (fun t => OMA.S_mo_239319.g t * c) = fun t => -t * OMA.S_mo_239319.g t * c := by
    funext t; exact ((OMA.W258.dg t).mul_const c).deriv
  rw [h1]
  have : HasDerivAt (fun t => -t * OMA.S_mo_239319.g t * c)
      ((-1 * OMA.S_mo_239319.g x + (-x) * (-x * OMA.S_mo_239319.g x)) * c) x :=
    (((hasDerivAt_id' x).neg).mul (OMA.W258.dg x)).mul_const c
  rw [this.deriv]; ring

theorem OMA.solution : type_of% @OMA.S_mo_239319.main := by
  intro x y z
  simp only [OMA.S_mo_239319.F]
  have e1 : (fun t => OMA.S_mo_239319.g t * OMA.S_mo_239319.g y * OMA.S_mo_239319.g z) = fun t => OMA.S_mo_239319.g t * (OMA.S_mo_239319.g y * OMA.S_mo_239319.g z) := by funext t; ring
  have e2 : (fun t => OMA.S_mo_239319.g x * OMA.S_mo_239319.g t * OMA.S_mo_239319.g z) = fun t => OMA.S_mo_239319.g t * (OMA.S_mo_239319.g x * OMA.S_mo_239319.g z) := by funext t; ring
  have e3 : (fun t => OMA.S_mo_239319.g x * OMA.S_mo_239319.g y * OMA.S_mo_239319.g t) = fun t => OMA.S_mo_239319.g t * (OMA.S_mo_239319.g x * OMA.S_mo_239319.g y) := by funext t; ring
  rw [e1, e2, e3, OMA.W258.ddgc, OMA.W258.ddgc, OMA.W258.ddgc]
  ring
