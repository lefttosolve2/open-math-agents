import OMAStatements.S_mo_358431

namespace OMA.X_mo_358431

open Real OMA.S_mo_358431

/-- `P = s² S² + k C²` with `s = sinh(x/2)`, `S = sinh(y/2)`, `C = cosh(y/2)`. -/
noncomputable def Pf (k x y : ℝ) : ℝ := sinh (x / 2) ^ 2 * sinh (y / 2) ^ 2 + k * cosh (y / 2) ^ 2

noncomputable def Rf (k x y : ℝ) : ℝ := Pf k x y / (Pf k x y + k * sinh (x / 2) ^ 2)

theorem Pf_pos (k x y : ℝ) (hk : 0 < k) : 0 < Pf k x y := by
  unfold Pf
  have := cosh_pos (y / 2)
  positivity

theorem L_sq (k x y : ℝ) (hk : 0 < k) (hx : sinh (x / 2) ≠ 0) :
    lengthArgument k x y ^ 2 - 1 = Pf k x y / sinh (x / 2) ^ 2 := by
  unfold lengthArgument Pf
  rw [div_pow, mul_pow, sq_sqrt (by positivity)]
  field_simp
  rw [cosh_sq (y / 2)]
  ring

theorem TS_eq (k x y : ℝ) (hk : 0 < k) (hx : sinh (x / 2) ≠ 0) :
    twistScale k (lengthArgument k x y) = √(Rf k x y) := by
  unfold twistScale
  have hP := Pf_pos k x y hk
  have hs : 0 < sinh (x / 2) ^ 2 := by positivity
  rw [← sqrt_div' _ (by rw [L_sq k x y hk hx]; positivity), L_sq k x y hk hx]
  unfold Rf
  congr 1
  field_simp

theorem NT_eq (k x y : ℝ) (hk : 0 < k) (hx : sinh (x / 2) ≠ 0) :
    newTwist k x y = -2 * arcosh (cosh (x / 2) * √(Rf k x y)) := by
  unfold newTwist
  rw [TS_eq k x y hk hx]

theorem sqrt_L (k x y : ℝ) (hk : 0 < k) (hx : 0 < sinh (x / 2)) :
    √(lengthArgument k x y ^ 2 - 1) = √(Pf k x y) / sinh (x / 2) := by
  rw [L_sq k x y hk hx.ne', sqrt_div' _ (by positivity), sqrt_sq hx.le]

theorem L_gt (k x y : ℝ) (hk : 0 < k) (hx : 0 < sinh (x / 2)) : 1 < lengthArgument k x y := by
  have h1 := L_sq k x y hk hx.ne'
  have h2 : 0 < lengthArgument k x y := by
    unfold lengthArgument
    have := cosh_pos (y / 2)
    have : 0 < √(sinh (x / 2) ^ 2 + k) := sqrt_pos.2 (by positivity)
    positivity
  have h3 : 0 < Pf k x y / sinh (x / 2) ^ 2 := by have := Pf_pos k x y hk; positivity
  nlinarith

/-- τ-derivative of the new length. -/
theorem dNL_tau (k x y : ℝ) (hk : 0 < k) (hx : 0 < sinh (x / 2)) :
    deriv (fun y ↦ newLength k x y) y =
      sinh (y / 2) * √(sinh (x / 2) ^ 2 + k) / √(Pf k x y) := by
  have hg : HasDerivAt (fun y ↦ lengthArgument k x y)
      (sinh (y / 2) * (1 / 2) * √(sinh (x / 2) ^ 2 + k) / sinh (x / 2)) y := by
    unfold lengthArgument
    exact ((((hasDerivAt_id' y).div_const 2).cosh).mul_const _).div_const _
  have h := ((hasDerivAt_arcosh (L_gt k x y hk hx)).comp y hg).const_mul 2
  rw [show (fun y ↦ newLength k x y) = (fun y ↦ 2 * (arcosh ∘ lengthArgument k x) y) from rfl,
    h.deriv, sqrt_L k x y hk hx]
  have := Pf_pos k x y hk
  have : 0 < √(Pf k x y) := sqrt_pos.2 this
  field_simp

/-- ℓ-derivative of the new length. -/
theorem dNL_ell (k x y : ℝ) (hk : 0 < k) (hx : 0 < sinh (x / 2)) :
    deriv (fun x ↦ newLength k x y) x =
      -(k * cosh (y / 2) * cosh (x / 2)) /
        (sinh (x / 2) * √(sinh (x / 2) ^ 2 + k) * √(Pf k x y)) := by
  have hs : HasDerivAt (fun x ↦ sinh (x / 2)) (cosh (x / 2) * (1 / 2)) x :=
    ((hasDerivAt_id' x).div_const 2).sinh
  have hW : HasDerivAt (fun x ↦ √(sinh (x / 2) ^ 2 + k))
      ((↑2 * sinh (x / 2) ^ (2 - 1) * (cosh (x / 2) * (1 / 2))) /
        (2 * √(sinh (x / 2) ^ 2 + k))) x :=
    ((hs.pow 2).add_const k).sqrt (by positivity : (0:ℝ) < sinh (x / 2) ^ 2 + k).ne'
  have hg := (hW.const_mul (cosh (y / 2))).div hs hx.ne'
  have e : ((fun x ↦ cosh (y / 2) * √(sinh (x / 2) ^ 2 + k)) / fun x ↦ sinh (x / 2)) =
      (fun x ↦ lengthArgument k x y) := by
    funext x
    simp only [Pi.div_apply, lengthArgument]
  rw [e] at hg
  have h := ((hasDerivAt_arcosh (L_gt k x y hk hx)).comp x hg).const_mul 2
  rw [show (fun x ↦ newLength k x y) = (fun x ↦ 2 * (arcosh ∘ fun x ↦ lengthArgument k x y) x)
    from rfl, h.deriv, sqrt_L k x y hk hx]
  have hP := Pf_pos k x y hk
  have hp : 0 < √(Pf k x y) := sqrt_pos.2 hP
  have hW0 : 0 < √(sinh (x / 2) ^ 2 + k) := sqrt_pos.2 (by positivity)
  have hW2 : √(sinh (x / 2) ^ 2 + k) ^ 2 = sinh (x / 2) ^ 2 + k := sq_sqrt (by positivity)
  field_simp
  rw [hW2]
  ring

theorem Rf_nonneg (k x y : ℝ) (hk : 0 < k) : 0 ≤ Rf k x y := by
  unfold Rf
  have := Pf_pos k x y hk
  positivity

theorem M_sq (k x y : ℝ) (hk : 0 < k) :
    (cosh (x / 2) * √(Rf k x y)) ^ 2 - 1 =
      sinh (x / 2) ^ 2 * sinh (y / 2) ^ 2 * (sinh (x / 2) ^ 2 + k) /
        (Pf k x y + k * sinh (x / 2) ^ 2) := by
  have hP := Pf_pos k x y hk
  have hN : 0 < Pf k x y + k * sinh (x / 2) ^ 2 := by positivity
  rw [mul_pow, sq_sqrt (Rf_nonneg k x y hk)]
  unfold Rf
  field_simp
  unfold Pf
  rw [cosh_sq (x / 2), cosh_sq (y / 2)]
  ring

theorem sqrt_M (k x y : ℝ) (hk : 0 < k) (hx : 0 < sinh (x / 2)) (hy : 0 < sinh (y / 2)) :
    √((cosh (x / 2) * √(Rf k x y)) ^ 2 - 1) =
      sinh (x / 2) * sinh (y / 2) * √(sinh (x / 2) ^ 2 + k) /
        √(Pf k x y + k * sinh (x / 2) ^ 2) := by
  have hP := Pf_pos k x y hk
  have hN : 0 < Pf k x y + k * sinh (x / 2) ^ 2 := by positivity
  rw [M_sq k x y hk, sqrt_div' _ hN.le, sqrt_mul (by positivity), sqrt_mul (by positivity),
    sqrt_sq hx.le, sqrt_sq hy.le]

theorem M_gt (k x y : ℝ) (hk : 0 < k) (hx : 0 < sinh (x / 2)) (hy : 0 < sinh (y / 2)) :
    1 < cosh (x / 2) * √(Rf k x y) := by
  have hP := Pf_pos k x y hk
  have hN : 0 < Pf k x y + k * sinh (x / 2) ^ 2 := by positivity
  have h1 := M_sq k x y hk
  have h2 : 0 < cosh (x / 2) * √(Rf k x y) := by
    have := cosh_pos (x / 2)
    have : 0 < √(Rf k x y) := sqrt_pos.2 (by unfold Rf; positivity)
    positivity
  have h3 : 0 < sinh (x / 2) ^ 2 * sinh (y / 2) ^ 2 * (sinh (x / 2) ^ 2 + k) /
      (Pf k x y + k * sinh (x / 2) ^ 2) := by positivity
  nlinarith

theorem sqrt_R (k x y : ℝ) (hk : 0 < k) :
    √(Rf k x y) = √(Pf k x y) / √(Pf k x y + k * sinh (x / 2) ^ 2) := by
  have hP := Pf_pos k x y hk
  have hN : 0 < Pf k x y + k * sinh (x / 2) ^ 2 := by positivity
  rw [Rf, sqrt_div' _ hN.le]

/-- τ-derivative of the new twist. -/
theorem dNT_tau (k x y : ℝ) (hk : 0 < k) (hx : 0 < sinh (x / 2)) (hy : 0 < sinh (y / 2)) :
    deriv (fun y ↦ newTwist k x y) y =
      -(cosh (x / 2) * cosh (y / 2) * √(sinh (x / 2) ^ 2 + k) * k * sinh (x / 2)) /
        (√(Pf k x y) * (Pf k x y + k * sinh (x / 2) ^ 2)) := by
  have e : (fun y ↦ newTwist k x y) =
      (fun y ↦ -2 * (arcosh ∘ fun y ↦ cosh (x / 2) * √(Rf k x y)) y) := by
    funext y
    exact NT_eq k x y hk hx.ne'
  have hS : HasDerivAt (fun y ↦ sinh (y / 2)) (cosh (y / 2) * (1 / 2)) y :=
    ((hasDerivAt_id' y).div_const 2).sinh
  have hC : HasDerivAt (fun y ↦ cosh (y / 2)) (sinh (y / 2) * (1 / 2)) y :=
    ((hasDerivAt_id' y).div_const 2).cosh
  have hPd : HasDerivAt (fun y ↦ Pf k x y)
      (sinh (y / 2) * cosh (y / 2) * (sinh (x / 2) ^ 2 + k)) y := by
    refine (((hS.pow 2).const_mul (sinh (x / 2) ^ 2)).add ((hC.pow 2).const_mul k)).congr_deriv ?_
    norm_num
    ring
  have hNd := hPd.add_const (k * sinh (x / 2) ^ 2)
  have hP := Pf_pos k x y hk
  have hN : 0 < Pf k x y + k * sinh (x / 2) ^ 2 := by positivity
  have hRd : HasDerivAt (fun y ↦ Rf k x y)
      ((sinh (y / 2) * cosh (y / 2) * (sinh (x / 2) ^ 2 + k) * (Pf k x y + k * sinh (x / 2) ^ 2) -
        Pf k x y * (sinh (y / 2) * cosh (y / 2) * (sinh (x / 2) ^ 2 + k))) /
        (Pf k x y + k * sinh (x / 2) ^ 2) ^ 2) y := hPd.div hNd hN.ne'
  have hR0 : Rf k x y ≠ 0 := by unfold Rf; positivity
  have hM := (hRd.sqrt hR0).const_mul (cosh (x / 2))
  have h := ((hasDerivAt_arcosh (M_gt k x y hk hx hy)).comp y hM).const_mul (-2)
  rw [e, h.deriv, sqrt_M k x y hk hx hy, sqrt_R k x y hk]
  have hp : 0 < √(Pf k x y) := sqrt_pos.2 hP
  have hn : 0 < √(Pf k x y + k * sinh (x / 2) ^ 2) := sqrt_pos.2 hN
  have hW0 : 0 < √(sinh (x / 2) ^ 2 + k) := sqrt_pos.2 (by positivity)
  have hW2 : √(sinh (x / 2) ^ 2 + k) ^ 2 = sinh (x / 2) ^ 2 + k := sq_sqrt (by positivity)
  have hn2 : √(Pf k x y + k * sinh (x / 2) ^ 2) ^ 2 = Pf k x y + k * sinh (x / 2) ^ 2 :=
    sq_sqrt hN.le
  unfold Pf at *
  field_simp
  rw [hW2, sq_sqrt (by positivity)]
  ring

/-- ℓ-derivative of the new twist. -/
theorem dNT_ell (k x y : ℝ) (hk : 0 < k) (hx' : 0 < x) (hy : 0 < sinh (y / 2)) :
    deriv (fun x ↦ newTwist k x y) x =
      -(√(Pf k x y)) * (1 + cosh (x / 2) ^ 2 * (sinh (y / 2) ^ 2 / Pf k x y -
        (sinh (y / 2) ^ 2 + k) / (Pf k x y + k * sinh (x / 2) ^ 2))) /
        (sinh (y / 2) * √(sinh (x / 2) ^ 2 + k)) := by
  have hx : 0 < sinh (x / 2) := sinh_pos_iff.2 (by linarith)
  have e : (fun x ↦ newTwist k x y) =ᶠ[nhds x]
      (fun x ↦ -2 * (arcosh ∘ ((fun x ↦ cosh (x / 2)) * fun x ↦ √(Rf k x y))) x) := by
    filter_upwards [Ioi_mem_nhds hx'] with z hz
    exact NT_eq k z y hk (sinh_pos_iff.2 (by simp at hz; linarith)).ne'
  have hs : HasDerivAt (fun x ↦ sinh (x / 2)) (cosh (x / 2) * (1 / 2)) x :=
    ((hasDerivAt_id' x).div_const 2).sinh
  have hc : HasDerivAt (fun x ↦ cosh (x / 2)) (sinh (x / 2) * (1 / 2)) x :=
    ((hasDerivAt_id' x).div_const 2).cosh
  have hPd : HasDerivAt (fun x ↦ Pf k x y)
      (sinh (x / 2) * cosh (x / 2) * sinh (y / 2) ^ 2) x := by
    refine (((hs.pow 2).mul_const (sinh (y / 2) ^ 2)).add_const (k * cosh (y / 2) ^ 2)).congr_deriv ?_
    simp only [show (2:ℕ) - 1 = 1 from rfl, pow_one, Nat.cast_ofNat]
    ring
  have hNd : HasDerivAt (fun x ↦ Pf k x y + k * sinh (x / 2) ^ 2)
      (sinh (x / 2) * cosh (x / 2) * (sinh (y / 2) ^ 2 + k)) x := by
    refine (hPd.add ((hs.pow 2).const_mul k)).congr_deriv ?_
    simp only [show (2:ℕ) - 1 = 1 from rfl, pow_one, Nat.cast_ofNat]
    ring
  have hP := Pf_pos k x y hk
  have hN : 0 < Pf k x y + k * sinh (x / 2) ^ 2 := by positivity
  have hRd : HasDerivAt (fun x ↦ Rf k x y)
      ((sinh (x / 2) * cosh (x / 2) * sinh (y / 2) ^ 2 * (Pf k x y + k * sinh (x / 2) ^ 2) -
        Pf k x y * (sinh (x / 2) * cosh (x / 2) * (sinh (y / 2) ^ 2 + k))) /
        (Pf k x y + k * sinh (x / 2) ^ 2) ^ 2) x := hPd.div hNd hN.ne'
  have hR0 : Rf k x y ≠ 0 := by unfold Rf; positivity
  have hM := hc.mul (hRd.sqrt hR0)
  have h := ((hasDerivAt_arcosh (M_gt k x y hk hx hy)).comp x hM).const_mul (-2)
  rw [e.deriv_eq, h.deriv, sqrt_M k x y hk hx hy, sqrt_R k x y hk]
  have hp : 0 < √(Pf k x y) := sqrt_pos.2 hP
  have hn : 0 < √(Pf k x y + k * sinh (x / 2) ^ 2) := sqrt_pos.2 hN
  have hW0 : 0 < √(sinh (x / 2) ^ 2 + k) := sqrt_pos.2 (by positivity)
  have hW2 : √(sinh (x / 2) ^ 2 + k) ^ 2 = sinh (x / 2) ^ 2 + k := sq_sqrt (by positivity)
  have hp2 : √(Pf k x y) ^ 2 = Pf k x y := sq_sqrt hP.le
  unfold Pf at *
  field_simp
  rw [hp2, sq_sqrt (by positivity)]
  ring

theorem X_main : ∀ ell₀ ell tau : ℝ, 0 < ell₀ → 0 < ell → 0 < tau →
    let k := (1 + Real.cosh (ell₀ / 2)) / 2
    deriv (fun x ↦ newLength k x tau) ell * deriv (fun y ↦ newTwist k ell y) tau -
      deriv (fun y ↦ newLength k ell y) tau * deriv (fun x ↦ newTwist k x tau) ell = 1 := by
  intro ell₀ ell tau h0 hl ht k
  have hk : 0 < k := by
    show 0 < (1 + Real.cosh (ell₀ / 2)) / 2
    have := cosh_pos (ell₀ / 2)
    positivity
  have hx : 0 < sinh (ell / 2) := sinh_pos_iff.2 (by linarith)
  have hy : 0 < sinh (tau / 2) := sinh_pos_iff.2 (by linarith)
  rw [dNL_ell k ell tau hk hx, dNT_tau k ell tau hk hx hy, dNL_tau k ell tau hk hx,
    dNT_ell k ell tau hk hl hy]
  have hP := Pf_pos k ell tau hk
  have hN : 0 < Pf k ell tau + k * sinh (ell / 2) ^ 2 := by positivity
  have hp : 0 < √(Pf k ell tau) := sqrt_pos.2 hP
  have hW0 : 0 < √(sinh (ell / 2) ^ 2 + k) := sqrt_pos.2 (by positivity)
  have hW2 : √(sinh (ell / 2) ^ 2 + k) ^ 2 = sinh (ell / 2) ^ 2 + k := sq_sqrt (by positivity)
  have hp2 : √(Pf k ell tau) ^ 2 = Pf k ell tau := sq_sqrt hP.le
  have hc := cosh_sq (ell / 2)
  have hC := cosh_sq (tau / 2)
  field_simp
  rw [hp2]
  unfold Pf
  ring

end OMA.X_mo_358431

theorem OMA.solution : type_of% @OMA.S_mo_358431.main := OMA.X_mo_358431.X_main
