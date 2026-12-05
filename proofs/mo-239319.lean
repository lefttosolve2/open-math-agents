import OMAStatements.S_mo_239319

-- Proof against a statement another account has sent (pull request 158799); not merged yet.
-- Prove EXACTLY this target, or write `theorem OMA.disproof : ¬ (type_of% @OMA.S_mo_239319.main)`.

open OMA.S_mo_239319 in
theorem gauss_has (c t : ℝ) : HasDerivAt (fun t => g t * c) (-t * g t * c) t := by
  have h1 : HasDerivAt (fun t : ℝ => -(t^2/2)) (-t) t := by
    have := ((hasDerivAt_pow 2 t).div_const 2).neg
    exact this.congr_deriv (by norm_num)
  exact ((h1.exp).mul_const c).congr_deriv (by simp only [g]; ring)

open OMA.S_mo_239319 in
theorem gauss_d (c : ℝ) : deriv (fun t => g t * c) = fun t => -t * g t * c := by
  funext t
  exact (gauss_has c t).deriv

open OMA.S_mo_239319 in
theorem gauss_dd (c x : ℝ) : deriv (deriv (fun t => g t * c)) x = (x^2 - 1) * g x * c := by
  rw [gauss_d]
  have e : (fun t : ℝ => -t * g t * c) = fun t => g t * (-c) * t := by funext t; ring
  rw [e]
  have h2 : HasDerivAt (fun t => g t * -c * t) (-x * g x * -c * x + g x * -c * 1) x :=
    (gauss_has (-c) x).mul (hasDerivAt_id' x)
  rw [h2.deriv]; simp only [g]; ring

open OMA.S_mo_239319 in
theorem gauss_dd' (a b x : ℝ) : deriv (deriv (fun t => a * g t * b)) x = a * ((x^2 - 1) * g x) * b := by
  have e : (fun t : ℝ => a * g t * b) = fun t => g t * (a * b) := by funext t; ring
  rw [e, gauss_dd]; ring

open OMA.S_mo_239319

theorem OMA.solution : type_of% @OMA.S_mo_239319.main := by
  intro x y z
  have hx := gauss_dd (g y * g z) x
  have hy := gauss_dd' (g x) (g z) y
  have hz := gauss_dd (g x * g y) z
  have e1 : (fun t => F t y z) = fun t => g t * (g y * g z) := by funext t; simp only [F]; ring
  have e2 : (fun t => F x t z) = fun t => g x * g t * g z := by funext t; simp only [F]
  have e3 : (fun t => F x y t) = fun t => g t * (g x * g y) := by funext t; simp only [F]; ring
  rw [e1, e2, e3, hx, hy, hz]
  simp only [F]; ring
