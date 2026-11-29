import OMAStatements.S_mo_243869

namespace OMA.P_mo_243869

private noncomputable def counterPoly : Polynomial ℝ :=
  Polynomial.X ^ 6 + Polynomial.X ^ 5 - Polynomial.C 13 * Polynomial.X ^ 4 +
    Polynomial.C 100 * Polynomial.X ^ 3 - Polynomial.C 13 * Polynomial.X ^ 2 +
    Polynomial.X + 1

private def p (t : ℝ) : ℝ :=
  t ^ 6 + t ^ 5 - 13 * t ^ 4 + 100 * t ^ 3 - 13 * t ^ 2 + t + 1

private def p' (t : ℝ) : ℝ :=
  6 * t ^ 5 + 5 * t ^ 4 - 52 * t ^ 3 + 300 * t ^ 2 - 26 * t + 1

private def p'' (t : ℝ) : ℝ :=
  30 * t ^ 4 + 20 * t ^ 3 - 156 * t ^ 2 + 600 * t - 26

private lemma counterPoly_eval (t : ℝ) : counterPoly.eval t = p t := by
  simp [counterPoly, p]

private lemma counterPoly_monic : counterPoly.Monic := by
  have hsplit : counterPoly =
      Polynomial.X ^ 6 + (Polynomial.X ^ 5 - Polynomial.C 13 * Polynomial.X ^ 4 +
        Polynomial.C 100 * Polynomial.X ^ 3 - Polynomial.C 13 * Polynomial.X ^ 2 +
        Polynomial.X + 1) := by
    unfold counterPoly
    ring
  rw [hsplit]
  exact (Polynomial.monic_X_pow 6).add_of_left (by compute_degree!)

private lemma p_pos (t : ℝ) (ht : 0 ≤ t) : 0 < p t := by
  have hsos : p t = (t - 1) ^ 6 + 7 * t * (t - 1) ^ 4 + 78 * t ^ 3 := by
    unfold p
    ring
  rw [hsos]
  rcases ht.eq_or_lt with rfl | ht'
  · norm_num
  · positivity

private lemma hasDerivAt_p (t : ℝ) : HasDerivAt p (p' t) t := by
  have h1 : HasDerivAt (fun x : ℝ => x ^ 6) (6 * t ^ 5) t := by
    simpa using (hasDerivAt_pow 6 t)
  have h2 : HasDerivAt (fun x : ℝ => x ^ 5) (5 * t ^ 4) t := by
    simpa using (hasDerivAt_pow 5 t)
  have h3 : HasDerivAt (fun x : ℝ => 13 * x ^ 4) (13 * (4 * t ^ 3)) t := by
    simpa using (hasDerivAt_pow 4 t).const_mul (13 : ℝ)
  have h4 : HasDerivAt (fun x : ℝ => 100 * x ^ 3) (100 * (3 * t ^ 2)) t := by
    simpa using (hasDerivAt_pow 3 t).const_mul (100 : ℝ)
  have h5 : HasDerivAt (fun x : ℝ => 13 * x ^ 2) (13 * (2 * t)) t := by
    simpa using (hasDerivAt_pow 2 t).const_mul (13 : ℝ)
  have h6 : HasDerivAt (fun x : ℝ => x) 1 t := hasDerivAt_id t
  have h7 : HasDerivAt (fun _ : ℝ => (1 : ℝ)) 0 t := hasDerivAt_const t (1 : ℝ)
  have htot := (((((h1.add h2).sub h3).add h4).sub h5).add h6).add h7
  have heq : p' t = 6 * t ^ 5 + 5 * t ^ 4 - 13 * (4 * t ^ 3) + 100 * (3 * t ^ 2) - 13 * (2 * t) + 1 + 0 := by
    unfold p'
    ring
  rw [heq]
  exact htot

private lemma hasDerivAt_p' (t : ℝ) : HasDerivAt p' (p'' t) t := by
  have h1 : HasDerivAt (fun x : ℝ => 6 * x ^ 5) (6 * (5 * t ^ 4)) t := by
    simpa using (hasDerivAt_pow 5 t).const_mul (6 : ℝ)
  have h2 : HasDerivAt (fun x : ℝ => 5 * x ^ 4) (5 * (4 * t ^ 3)) t := by
    simpa using (hasDerivAt_pow 4 t).const_mul (5 : ℝ)
  have h3 : HasDerivAt (fun x : ℝ => 52 * x ^ 3) (52 * (3 * t ^ 2)) t := by
    simpa using (hasDerivAt_pow 3 t).const_mul (52 : ℝ)
  have h4 : HasDerivAt (fun x : ℝ => 300 * x ^ 2) (300 * (2 * t)) t := by
    simpa using (hasDerivAt_pow 2 t).const_mul (300 : ℝ)
  have h5 : HasDerivAt (fun x : ℝ => 26 * x) (26 * 1) t := by
    simpa using (hasDerivAt_id t).const_mul (26 : ℝ)
  have h6 : HasDerivAt (fun _ : ℝ => (1 : ℝ)) 0 t := hasDerivAt_const t (1 : ℝ)
  have htot := ((((h1.add h2).sub h3).add h4).sub h5).add h6
  have heq : p'' t = 6 * (5 * t ^ 4) + 5 * (4 * t ^ 3) - 52 * (3 * t ^ 2) + 300 * (2 * t) - 26 * 1 + 0 := by
    unfold p''
    ring
  rw [heq]
  exact htot

private noncomputable def g1 (x : ℝ) : ℝ :=
  Real.exp x * p' (Real.exp x) / p (Real.exp x)

private noncomputable def g2 (x : ℝ) : ℝ :=
  Real.exp x *
      (p (Real.exp x) * (p' (Real.exp x) + Real.exp x * p'' (Real.exp x)) -
        Real.exp x * p' (Real.exp x) ^ 2) /
    p (Real.exp x) ^ 2

private lemma profile_eq :
    OMA.S_mo_243869.profile counterPoly = fun x => Real.log (p (Real.exp x)) := by
  funext x
  simp [OMA.S_mo_243869.profile, counterPoly_eval]

private lemma hasDerivAt_profile (x : ℝ) :
    HasDerivAt (OMA.S_mo_243869.profile counterPoly) (g1 x) x := by
  rw [profile_eq]
  have hp_ne : p (Real.exp x) ≠ 0 := ne_of_gt (p_pos _ (le_of_lt (Real.exp_pos x)))
  have hcomp : HasDerivAt (fun y => p (Real.exp y)) (p' (Real.exp x) * Real.exp x) x :=
    (hasDerivAt_p (Real.exp x)).comp x (Real.hasDerivAt_exp x)
  convert hcomp.log hp_ne using 1
  unfold g1
  ring

private lemma deriv_profile_eq : deriv (OMA.S_mo_243869.profile counterPoly) = g1 :=
  funext fun x => (hasDerivAt_profile x).deriv

private lemma hasDerivAt_g1 (x : ℝ) : HasDerivAt g1 (g2 x) x := by
  have hp_ne : p (Real.exp x) ≠ 0 := ne_of_gt (p_pos _ (le_of_lt (Real.exp_pos x)))
  have hexp : HasDerivAt Real.exp (Real.exp x) x := Real.hasDerivAt_exp x
  have hp' : HasDerivAt (fun y => p' (Real.exp y)) (p'' (Real.exp x) * Real.exp x) x :=
    (hasDerivAt_p' (Real.exp x)).comp x hexp
  have hnum : HasDerivAt (fun y => Real.exp y * p' (Real.exp y))
      (Real.exp x * p' (Real.exp x) + Real.exp x * (p'' (Real.exp x) * Real.exp x)) x :=
    hexp.mul hp'
  have hden : HasDerivAt (fun y => p (Real.exp y)) (p' (Real.exp x) * Real.exp x) x :=
    (hasDerivAt_p (Real.exp x)).comp x hexp
  have hdiv := hnum.div hden hp_ne
  have heq : g2 x =
      ((Real.exp x * p' (Real.exp x) + Real.exp x * (p'' (Real.exp x) * Real.exp x)) *
          p (Real.exp x) -
        Real.exp x * p' (Real.exp x) * (p' (Real.exp x) * Real.exp x)) /
      p (Real.exp x) ^ 2 := by
    unfold g2
    ring
  rw [heq]
  exact hdiv

private lemma deriv_g1_eq : deriv g1 = g2 :=
  funext fun x => (hasDerivAt_g1 x).deriv

private lemma g2_zero : g2 0 = 0 := by
  simp [g2, p, p', p'']
  norm_num

private lemma g2_pos_of_ne_zero (x : ℝ) (hx : x ≠ 0) : 0 < g2 x := by
  unfold g2
  set t := Real.exp x
  have ht : 0 < t := Real.exp_pos x
  have ht1 : t ≠ 1 := fun h => hx (Real.exp_injective (h.trans Real.exp_zero.symm))
  have hsq : 0 < (t - 1) ^ 2 := sq_pos_of_ne_zero (sub_ne_zero.mpr ht1)
  have hp : 0 < p t := p_pos t (le_of_lt ht)
  have hnum : t * (p t * (p' t + t * p'' t) - t * p' t ^ 2) =
      t * (t - 1) ^ 2 *
        (((t - 1) ^ 4 - 21 * t * (t - 1) ^ 2) ^ 2 +
          65 * t ^ 2 * (t - 1) ^ 4 + 4524 * t ^ 3 * (t - 1) ^ 2 + 6552 * t ^ 4) := by
    unfold p p' p''
    ring
  rw [hnum]
  positivity

private lemma strictMono_g1 : StrictMono g1 := by
  have hcont : Continuous g1 :=
    Differentiable.continuous fun x => (hasDerivAt_g1 x).differentiableAt
  have hIic : StrictMonoOn g1 (Set.Iic 0) :=
    strictMonoOn_of_deriv_pos (convex_Iic 0) hcont.continuousOn fun x hx => by
      rw [interior_Iic] at hx
      rw [deriv_g1_eq]
      exact g2_pos_of_ne_zero x (ne_of_lt hx)
  have hIci : StrictMonoOn g1 (Set.Ici 0) :=
    strictMonoOn_of_deriv_pos (convex_Ici 0) hcont.continuousOn fun x hx => by
      rw [interior_Ici] at hx
      rw [deriv_g1_eq]
      exact g2_pos_of_ne_zero x (ne_of_gt hx)
  intro a b hab
  by_cases hb : b ≤ 0
  · exact hIic (le_trans (le_of_lt hab) hb) hb hab
  · by_cases ha : 0 ≤ a
    · exact hIci ha (le_trans ha (le_of_lt hab)) hab
    · have ha' : a < 0 := lt_of_not_ge ha
      have hb' : 0 < b := lt_of_not_ge hb
      exact lt_trans (hIic (le_of_lt ha') (le_rfl : (0 : ℝ) ≤ 0) ha')
        (hIci (le_rfl : (0 : ℝ) ≤ 0) (le_of_lt hb') hb')

private lemma strictConvexOn_profile :
    StrictConvexOn ℝ Set.univ (OMA.S_mo_243869.profile counterPoly) := by
  have hcont : Continuous (OMA.S_mo_243869.profile counterPoly) :=
    Differentiable.continuous fun x => (hasDerivAt_profile x).differentiableAt
  exact StrictMonoOn.strictConvexOn_of_deriv convex_univ hcont.continuousOn (by
    rw [deriv_profile_eq]
    exact strictMono_g1.strictMonoOn _)

end OMA.P_mo_243869

theorem OMA.solution : type_of% @OMA.S_mo_243869.main := by
  intro h
  have hpos := h OMA.P_mo_243869.counterPoly OMA.P_mo_243869.counterPoly_monic
    (fun t ht => by
      rw [OMA.P_mo_243869.counterPoly_eval]
      exact OMA.P_mo_243869.p_pos t ht)
    OMA.P_mo_243869.strictConvexOn_profile 0
  rw [OMA.P_mo_243869.deriv_profile_eq, OMA.P_mo_243869.deriv_g1_eq,
    OMA.P_mo_243869.g2_zero] at hpos
  exact lt_irrefl 0 hpos
