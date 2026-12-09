import OMAStatements.S_mo_288391

-- Problem: How do I obtain the first fundamental form in terms of the arclength and unit normal
-- of an arbitrary ray in the real plane? (https://mathoverflow.net/questions/288391)
-- Credit: @SirMacke

namespace OMA.P_mo_288391

open OMA.S_mo_288391

lemma curve_deriv (V : ℝ → ℝ → ℝ) (hV : Differentiable ℝ (Function.uncurry V))
    (c : ℝ → ℝ × ℝ) (c' : ℝ × ℝ) (t : ℝ) (hc : HasDerivAt c c' t) :
    HasDerivAt (fun t => V (c t).1 (c t).2)
      (c'.1 * fderiv ℝ (Function.uncurry V) (c t) (1, 0) +
        c'.2 * fderiv ℝ (Function.uncurry V) (c t) (0, 1)) t := by
  have h := ((hV (c t)).hasFDerivAt).comp_hasDerivAt t hc
  have e : c' = c'.1 • ((1 : ℝ), (0 : ℝ)) + c'.2 • ((0 : ℝ), (1 : ℝ)) := by
    ext <;> simp
  have h2 : fderiv ℝ (Function.uncurry V) (c t) c' =
      c'.1 * fderiv ℝ (Function.uncurry V) (c t) (1, 0) +
        c'.2 * fderiv ℝ (Function.uncurry V) (c t) (0, 1) := by
    calc fderiv ℝ (Function.uncurry V) (c t) c'
        = fderiv ℝ (Function.uncurry V) (c t) (c'.1 • ((1 : ℝ), (0 : ℝ)) + c'.2 • ((0 : ℝ), (1 : ℝ))) := by
          rw [← e]
      _ = _ := by rw [map_add, map_smul, map_smul, smul_eq_mul, smul_eq_mul]
  rw [← h2]
  exact h


lemma diff_deriv (X : ℝ → ℝ) (hX : ContDiff ℝ 2 X) : Differentiable ℝ (deriv X) := by
  have h : ContDiff ℝ (1 + 1) X := by
    have e : ((1 : WithTop ℕ∞) + 1) = 2 := by norm_num
    rw [e]; exact hX
  rw [contDiff_succ_iff_deriv] at h
  exact h.2.2.differentiable one_ne_zero

end OMA.P_mo_288391

open OMA.S_mo_288391 OMA.P_mo_288391 in
theorem OMA.solution : type_of% @OMA.S_mo_288391.main := by
  intro V hV hVpos X Z hX hZ hunit hrayX hrayZ s n ds dn
  have hVd : Differentiable ℝ (Function.uncurry V) := hV.differentiable one_ne_zero
  have hXd : Differentiable ℝ X := hX.differentiable two_ne_zero
  have hZd : Differentiable ℝ Z := hZ.differentiable two_ne_zero
  have hX' := diff_deriv X hX
  have hZ' := diff_deriv Z hZ
  set L := fderiv ℝ (Function.uncurry V) (X s, Z s) with hL
  set Vx := L (1, 0)
  set Vz := L (0, 1)
  have hv : 0 < (V (X s) (Z s)) := hVpos _ _
  have hv0 : (V (X s) (Z s)) ≠ 0 := hv.ne'
  -- (V (X s) (Z s)) and vn
  have hvOn : vOnRay V X Z s = (V (X s) (Z s)) := by simp [vOnRay, rayMap]
  have hvn : vnOnRay V X Z s = -(deriv Z s) * Vx + (deriv X s) * Vz := by
    have hc : HasDerivAt (fun m : ℝ => rayMap X Z (s, m)) (-(deriv Z s), (deriv X s)) 0 := by
      unfold rayMap
      refine HasDerivAt.prodMk ?_ ?_
      · simpa using ((hasDerivAt_id (0:ℝ)).mul_const (deriv Z s)).const_sub (X s)
      · simpa using ((hasDerivAt_id (0:ℝ)).mul_const (deriv X s)).const_add (Z s)
    have := curve_deriv V hVd _ _ 0 hc
    simp only [rayMap, zero_mul, sub_zero, add_zero] at this
    simp only [vnOnRay, rayMap]
    rw [this.deriv]
  -- derivative of V along the ray
  have hW : HasDerivAt (fun t => V (X t) (Z t)) ((deriv X s) * Vx + (deriv Z s) * Vz) s := by
    have hc : HasDerivAt (fun t => (X t, Z t)) ((deriv X s), (deriv Z s)) s :=
      (hXd s).hasDerivAt.prodMk (hZd s).hasDerivAt
    exact curve_deriv V hVd _ _ s hc
  have hVxd : HasDerivAt (fun x => V x (Z s)) Vx (X s) := by
    have hc : HasDerivAt (fun x : ℝ => (x, Z s)) (1, 0) (X s) :=
      (hasDerivAt_id _).prodMk (hasDerivAt_const _ _)
    simpa using curve_deriv V hVd _ _ (X s) hc
  have hVzd : HasDerivAt (fun z => V (X s) z) Vz (Z s) := by
    have hc : HasDerivAt (fun z : ℝ => (X s, z)) (0, 1) (Z s) :=
      (hasDerivAt_const _ _).prodMk (hasDerivAt_id _)
    simpa using curve_deriv V hVd _ _ (Z s) hc
  -- ray equations, evaluated
  have eX := hrayX s
  have d1 : HasDerivAt (fun t => deriv X t / V (X t) (Z t)) _ s := (hX' s).hasDerivAt.div hW hv0
  have d2 : HasDerivAt (fun x => 1 / V x (Z s)) _ (X s) :=
    (hasDerivAt_const (X s) (1:ℝ)).div hVxd hv0
  rw [d1.deriv, d2.deriv] at eX
  have eZ := hrayZ s
  have d3 : HasDerivAt (fun t => deriv Z t / V (X t) (Z t)) _ s := (hZ' s).hasDerivAt.div hW hv0
  have d4 : HasDerivAt (fun z => 1 / V (X s) z) _ (Z s) :=
    (hasDerivAt_const (Z s) (1:ℝ)).div hVzd hv0
  rw [d3.deriv, d4.deriv] at eZ
  have hv2 : (V (X s) (Z s)) ^ 2 ≠ 0 := pow_ne_zero 2 hv0
  have eX' : (deriv (deriv X) s) * (V (X s) (Z s)) - (deriv X s) * ((deriv X s) * Vx + (deriv Z s) * Vz) = -Vx := by
    rw [div_left_inj' hv2] at eX
    linarith
  have eZ' : (deriv (deriv Z) s) * (V (X s) (Z s)) - (deriv Z s) * ((deriv X s) * Vx + (deriv Z s) * Vz) = -Vz := by
    rw [div_left_inj' hv2] at eZ
    linarith
  have hu := hunit s
  have ha' : (deriv (deriv X) s) = (deriv Z s) * (-(deriv Z s) * Vx + (deriv X s) * Vz) / (V (X s) (Z s)) := by
    field_simp
    linear_combination eX' + Vx * hu
  have hb' : (deriv (deriv Z) s) = -(deriv X s) * (-(deriv Z s) * Vx + (deriv X s) * Vz) / (V (X s) (Z s)) := by
    field_simp
    linear_combination eZ' + Vz * hu
  -- the differential of rayMap
  have hF : HasDerivAt (fun t : ℝ => rayMap X Z ((s, n) + t • (ds, dn)))
      ((deriv X s) * ds - (dn * (deriv Z s) + n * ((deriv (deriv Z) s) * ds)), (deriv Z s) * ds + (dn * (deriv X s) + n * ((deriv (deriv X) s) * ds))) 0 := by
    unfold rayMap
    have hs : HasDerivAt (fun t : ℝ => s + t * ds) ds 0 := by
      simpa using ((hasDerivAt_id (0:ℝ)).mul_const ds).const_add s
    have hn : HasDerivAt (fun t : ℝ => n + t * dn) dn 0 := by
      simpa using ((hasDerivAt_id (0:ℝ)).mul_const dn).const_add n
    have hXs : HasDerivAt (fun t : ℝ => X (s + t * ds)) ((deriv X s) * ds) 0 := by
      exact (hXd s).hasDerivAt.comp_of_eq (0:ℝ) hs (by simp)
    have hZs : HasDerivAt (fun t : ℝ => Z (s + t * ds)) ((deriv Z s) * ds) 0 := by
      exact (hZd s).hasDerivAt.comp_of_eq (0:ℝ) hs (by simp)
    have hX's : HasDerivAt (fun t : ℝ => deriv X (s + t * ds)) ((deriv (deriv X) s) * ds) 0 := by
      exact (hX' s).hasDerivAt.comp_of_eq (0:ℝ) hs (by simp)
    have hZ's : HasDerivAt (fun t : ℝ => deriv Z (s + t * ds)) ((deriv (deriv Z) s) * ds) 0 := by
      exact (hZ' s).hasDerivAt.comp_of_eq (0:ℝ) hs (by simp)
    have h1 := hXs.sub (hn.mul hZ's)
    have h2 := hZs.add (hn.mul hX's)
    simp only [zero_mul, add_zero] at h1 h2
    have := h1.prodMk h2
    simpa [Prod.smul_mk, smul_eq_mul, mul_comm] using this
  have hFd : DifferentiableAt ℝ (rayMap X Z) (s, n) := by
    unfold rayMap
    fun_prop
  have hline : HasDerivAt (fun t : ℝ => rayMap X Z ((s, n) + t • (ds, dn)))
      (fderiv ℝ (rayMap X Z) (s, n) (ds, dn)) 0 := by
    have hc : HasDerivAt (fun t : ℝ => (s, n) + t • (ds, dn)) (ds, dn) 0 := by
      simpa using ((hasDerivAt_id (0:ℝ)).smul_const (ds, dn)).const_add (s, n)
    exact hFd.hasFDerivAt.comp_hasDerivAt_of_eq (0:ℝ) hc (by simp)
  rw [hline.unique hF, hvOn, hvn, ha', hb']
  simp only
  field_simp
  linear_combination ((V (X s) (Z s)) ^ 2 * dn ^ 2 + ((V (X s) (Z s)) + n * (-(deriv Z s) * Vx + (deriv X s) * Vz)) ^ 2 * ds ^ 2) * hu
