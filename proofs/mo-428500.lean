import OMAStatements.S_mo_428500

-- Credit: @menelikbaye-digitalmethod

open OMA.S_mo_428500 Filter Topology

private theorem det_step {n : ℕ} {q : ℂ} (x : Rep q n) (z : ℂ) :
    (1 - z • (x.b * x.c)).det = (1 - (z*q^2) • (x.b * x.c)).det := by
  have h := congrArg (fun p : Polynomial ℂ => p.eval (1-z))
    (Matrix.charpoly_mul_comm ((-z) • x.d) x.a)
  have normform (B : Mat n) :
      Matrix.scalar (Fin n) (1-z) - (-z) • (1-B) = 1-z • B := by
    rw [Matrix.scalar_apply, ← Matrix.smul_one_eq_diagonal, sub_smul, one_smul,
      neg_smul, smul_sub]
    abel
  simpa only [Matrix.eval_charpoly, Matrix.smul_mul, Matrix.mul_smul, x.da, x.ad,
    normform, smul_smul] using h

private theorem invertible_a {q : ℂ} {n : ℕ} (hq : ‖q‖ < 1) (x : Rep q n) : IsUnit x.a := by
  let f (z : ℂ) := (1 - z • (x.b * x.c)).det
  have iter (i : ℕ) : f ((q^2)^i) = f 1 := by
    induction i with
    | zero => simp
    | succ i ih => rw [pow_succ]; exact (det_step x ((q^2)^i)).symm.trans ih
  have cont : Continuous f := by dsimp [f]; fun_prop
  have bound : ‖q^2‖ < 1 := by rw [norm_pow]; nlinarith [norm_nonneg q]
  have lim := cont.continuousAt.tendsto.comp (tendsto_pow_atTop_nhds_zero_of_norm_lt_one bound)
  have eq : f 1 = f 0 := tendsto_nhds_unique tendsto_const_nhds
    (show Tendsto (fun _ : ℕ => f 1) atTop (𝓝 (f 0)) by simpa only [Function.comp_def, iter] using lim)
  have hd : x.d.det * x.a.det = 1 := by
    rw [← Matrix.det_mul, x.da]
    simpa [f] using eq
  apply x.a.isUnit_iff_isUnit_det.mpr
  apply isUnit_iff_ne_zero.mpr
  intro h
  simp [h] at hd

private theorem cancel_unit {n : ℕ} (u : (Mat n)ˣ) {b c : Mat n}
    (h : b * (u : Mat n) = c * (u : Mat n)) : b = c := by
  simpa only [mul_assoc, Units.mul_inv, mul_one] using
    congrArg (fun m : Mat n => m * (↑u⁻¹ : Mat n)) h

private def recover {q : ℂ} {n : ℕ} (v : Data q n) : Rep q n := by
  let a : Mat n := v.a
  let d := (1 - v.b*v.c) * (↑v.a⁻¹ : Mat n)
  have da : d*a = 1-v.b*v.c := by simp [d, a, mul_assoc]
  have coupled : a*(v.b*v.c) = q^2 • ((v.b*v.c)*a) := by
    rw [← mul_assoc, v.ab, Matrix.smul_mul, mul_assoc, v.ac, Matrix.mul_smul,
      smul_smul, pow_two, mul_assoc]
  have slide (b : Mat n) (hb : a*b = q • (b*a)) (hc : b*(v.b*v.c) = (v.b*v.c)*b) :
      b*d = q • (d*b) := by
    apply cancel_unit v.a
    change b*d*a = (q • (d*b))*a
    rw [mul_assoc, da, Matrix.smul_mul, mul_assoc, ← Matrix.mul_smul, ← hb, ← mul_assoc, da,
      mul_sub, sub_mul, mul_one, one_mul, hc]
  refine ⟨a, d, v.b, v.c, v.bc, v.ab, v.ac, slide _ v.ab ?_, slide _ v.ac ?_, da, ?_⟩
  · rw [mul_assoc, ← v.bc]
  · rw [← mul_assoc, ← v.bc, mul_assoc]
  · apply cancel_unit v.a
    change a*d*a = (1 - q^2 • (v.b*v.c))*a
    rw [mul_assoc, da, mul_sub, sub_mul, one_mul, mul_one, Matrix.smul_mul, coupled]

private noncomputable def classify {q : ℂ} {n : ℕ} (hq : ‖q‖ < 1) (x : Rep q n) : Data q n :=
  { a := (invertible_a hq x).unit
    b := x.b
    c := x.c
    bc := x.bc
    ab := by simpa only [IsUnit.unit_spec] using x.ab
    ac := by simpa only [IsUnit.unit_spec] using x.ac }

private theorem determine {q : ℂ} {n : ℕ} {x y : Rep q n} (hx : IsUnit x.a)
    (s : Mat n) (ha : s*x.a = y.a*s) (hb : s*x.b = y.b*s) (hc : s*x.c = y.c*s) :
    s*x.d = y.d*s := by
  apply cancel_unit hx.unit
  rw [hx.unit_spec, mul_assoc, x.da, mul_sub, mul_one, ← mul_assoc, hb, mul_assoc, hc,
    ← mul_assoc, mul_assoc y.d, ha, ← mul_assoc, y.da, sub_mul, one_mul]

private theorem same_rep {q : ℂ} {n : ℕ} {x y : Rep q n} (ha : x.a = y.a)
    (hd : x.d = y.d) (hb : x.b = y.b) (hc : x.c = y.c) : x = y := by
  cases x; cases y; cases ha; cases hd; cases hb; cases hc; rfl

private theorem same_data {q : ℂ} {n : ℕ} {x y : Data q n} (ha : x.a = y.a)
    (hb : x.b = y.b) (hc : x.c = y.c) : x = y := by
  cases x; cases y; cases ha; cases hb; cases hc; rfl

theorem OMA.solution : type_of% @OMA.S_mo_428500.main := by
  intro r _ hr n
  have hq : ‖(r : ℂ)‖ < 1 := by simpa only [Complex.norm_real, Real.norm_eq_abs] using hr
  let e : Rep (r : ℂ) n ≃ Data (r : ℂ) n := {
    toFun := classify hq
    invFun := recover
    left_inv := by
      intro x
      have ha : (recover (classify hq x)).a = x.a := (invertible_a hq x).unit_spec
      have hd : (recover (classify hq x)).d = x.d := by
        have h := determine (x := recover (classify hq x)) (y := x)
          (ha.symm ▸ invertible_a hq x) 1 (by simpa using ha)
          (by simp only [one_mul, mul_one]; rfl) (by simp only [one_mul, mul_one]; rfl)
        simpa using h
      exact same_rep ha hd rfl rfl
    right_inv := by
      intro v
      have ha : (classify hq (recover v)).a = v.a :=
        Units.ext (invertible_a hq (recover v)).unit_spec
      exact same_data ha rfl rfl }
  refine ⟨e, fun x => ⟨(invertible_a hq x).unit_spec, rfl, rfl⟩, ?_⟩
  intro x y
  simp only [e, Equiv.coe_fn_mk, classify, IsUnit.unit_spec]
  constructor
  · rintro ⟨s, ha, _, hb, hc⟩
    exact ⟨s, ha, hb, hc⟩
  · rintro ⟨s, ha, hb, hc⟩
    exact ⟨s, ha, determine (invertible_a hq x) s ha hb hc, hb, hc⟩
