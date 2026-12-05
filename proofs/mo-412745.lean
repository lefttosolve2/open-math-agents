import OMAStatements.S_mo_412745

namespace OMA.S_mo_412745.Aux

noncomputable def S (r : ℝ) : ℝ := √(1 + r ^ 2)
noncomputable def f (r : ℝ) : ℝ := -3 / (1 + r ^ 2) ^ 2
noncomputable def u (r : ℝ) : ℝ := (S r)⁻¹
noncomputable def u1 (r : ℝ) : ℝ := -r / S r ^ 3
noncomputable def u2 (r : ℝ) : ℝ := -1 / S r ^ 3 + 3 * r ^ 2 / S r ^ 5
noncomputable def g (r : ℝ) : ℝ := √5 / (1 + r ^ 2)
noncomputable def g1 (r : ℝ) : ℝ := -2 * √5 * r / (1 + r ^ 2) ^ 2
noncomputable def g2 (r : ℝ) : ℝ := -2 * √5 / (1 + r ^ 2) ^ 2 + 8 * √5 * r ^ 2 / (1 + r ^ 2) ^ 3

lemma S_pos (r : ℝ) : 0 < S r := Real.sqrt_pos.2 (by positivity)
lemma S_sq (r : ℝ) : S r ^ 2 = 1 + r ^ 2 := Real.sq_sqrt (by positivity)

lemma hasDerivAt_S (r : ℝ) : HasDerivAt S (r / S r) r := by
  have h : HasDerivAt (fun y : ℝ => 1 + y ^ 2) (2 * r) r := by
    simpa using (hasDerivAt_pow 2 r).const_add 1
  refine (h.sqrt (by positivity)).congr_deriv ?_
  have := S_pos r
  simp only [S] at *
  field_simp

lemma hasDerivAt_u (r : ℝ) : HasDerivAt u (u1 r) r := by
  refine ((hasDerivAt_S r).inv (S_pos r).ne').congr_deriv ?_
  have := S_pos r
  simp only [u1]
  field_simp

lemma hasDerivAt_u1 (r : ℝ) : HasDerivAt u1 (u2 r) r := by
  have h1 : HasDerivAt (fun y : ℝ => -y) (-1) r := hasDerivAt_neg r
  have h2 := (hasDerivAt_S r).pow 3
  refine (h1.div h2 (pow_ne_zero _ (S_pos r).ne')).congr_deriv ?_
  have := S_pos r
  simp only [u2, Pi.pow_apply]
  field_simp
  ring

lemma deriv_u : deriv u = u1 := funext fun r => (hasDerivAt_u r).deriv
lemma deriv_u1 : deriv u1 = u2 := funext fun r => (hasDerivAt_u1 r).deriv

lemma hasDerivAt_g (r : ℝ) : HasDerivAt g (g1 r) r := by
  have h : HasDerivAt (fun y : ℝ => 1 + y ^ 2) (2 * r) r := by
    simpa using (hasDerivAt_pow 2 r).const_add 1
  refine ((hasDerivAt_const r (√5)).div h (by positivity)).congr_deriv ?_
  simp only [g1]
  field_simp
  ring

lemma hasDerivAt_g1 (r : ℝ) : HasDerivAt g1 (g2 r) r := by
  have h : HasDerivAt (fun y : ℝ => 1 + y ^ 2) (2 * r) r := by
    simpa using (hasDerivAt_pow 2 r).const_add 1
  have h1 : HasDerivAt (fun y : ℝ => -2 * √5 * y) (-2 * √5) r := by
    simpa using (hasDerivAt_id r).const_mul (-2 * √5)
  refine (h1.div (h.pow 2) (pow_ne_zero _ (by positivity))).congr_deriv ?_
  simp only [g2, Pi.pow_apply]
  field_simp
  ring

lemma deriv_g : deriv g = g1 := funext fun r => (hasDerivAt_g r).deriv
lemma deriv_g1 : deriv g1 = g2 := funext fun r => (hasDerivAt_g1 r).deriv

lemma ode_u (r : ℝ) (hr : 0 < r) :
    -deriv (deriv u) r - 3 / r * deriv u r + f r * u r = u r ^ 3 := by
  rw [deriv_u, deriv_u1]
  have hS := S_pos r
  have h2 := S_sq r
  simp only [u1, u2, u, f]
  rw [← h2]
  field_simp
  ring_nf
  linear_combination 3 * h2

lemma ode_g (r : ℝ) (hr : 0 < r) :
    -deriv (deriv g) r - 3 / r * deriv g r + f r * g r = g r ^ 3 := by
  rw [deriv_g, deriv_g1]
  have h5 : √5 ^ 2 = 5 := Real.sq_sqrt (by norm_num)
  simp only [g1, g2, g, f]
  field_simp
  ring_nf
  linear_combination -h5

lemma ode_u0 : -4 * deriv (deriv u) 0 + f 0 * u 0 = u 0 ^ 3 := by
  rw [deriv_u, deriv_u1]
  simp [u2, f, u, S]
  norm_num

lemma ode_g0 : -4 * deriv (deriv g) 0 + f 0 * g 0 = g 0 ^ 3 := by
  rw [deriv_g, deriv_g1]
  have h5 : √5 ^ 2 = 5 := Real.sq_sqrt (by norm_num)
  simp [g2, f, g]
  have : √5 ^ 3 = 5 * √5 := by rw [pow_succ, h5]
  rw [this]; ring

lemma key {a b t : ℝ} (H : ∀ r : ℝ, u r = a * g (b * r + t)) (r : ℝ) :
    (1 + (b * r + t) ^ 2) ^ 2 = 5 * a ^ 2 * (1 + r ^ 2) := by
  have h5 : √5 ^ 2 = 5 := Real.sq_sqrt (by norm_num)
  have h := H r
  simp only [u, g] at h
  have h' : (S r)⁻¹ ^ 2 = (a * (√5 / (1 + (b * r + t) ^ 2))) ^ 2 := by rw [h]
  rw [inv_pow, S_sq, mul_pow, div_pow, h5] at h'
  have p1 : (0:ℝ) < 1 + r ^ 2 := by positivity
  have p2 : (0:ℝ) < 1 + (b * r + t) ^ 2 := by positivity
  field_simp at h'
  linarith

lemma not_affine : ¬ ∃ a b t : ℝ, ∀ r : ℝ, u r = a * g (b * r + t) := by
  rintro ⟨a, b, t, H⟩
  have k0 := key H 0
  have k1 := key H 1
  have k2 := key H 2
  have km1 := key H (-1)
  have km2 := key H (-2)
  have hb : b ^ 4 = 0 := by linear_combination (km2 - 4 * km1 + 6 * k0 - 4 * k1 + k2) / 24
  have hb0 : b = 0 := pow_eq_zero_iff (by norm_num) |>.1 hb
  subst hb0
  nlinarith [sq_nonneg t, sq_nonneg a]

end OMA.S_mo_412745.Aux

open OMA.S_mo_412745 OMA.S_mo_412745.Aux in
theorem OMA.solution : type_of% @OMA.S_mo_412745.main := by
  have h5 : (0:ℝ) < √5 := by positivity
  have cS : ContDiff ℝ 2 S :=
    (contDiff_const.add (contDiff_id.pow 2)).sqrt (fun x => by positivity)
  refine ⟨f, u, g, ?_, ?_, ⟨?_, ?_, ?_, ode_u, ode_u0⟩, ⟨?_, ?_, ?_, ode_g, ode_g0⟩, not_affine⟩
  · exact contDiff_const.div ((contDiff_const.add (contDiff_id.pow 2)).pow 2)
      (fun x => by positivity)
  · intro r; simp [f]
  · exact cS.inv (fun x => (S_pos x).ne')
  · intro r; simp [u, S]
  · intro r; exact inv_pos.2 (S_pos r)
  · exact contDiff_const.div (contDiff_const.add (contDiff_id.pow 2)) (fun x => by positivity)
  · intro r; simp [g]
  · intro r; simp only [g]; positivity
