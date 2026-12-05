import OMAStatements.S_mo_64133

-- Problem: Constructing solutions to matrix equations (MathOverflow 64133)
-- Upstream: formal-conjectures statements/mo-64133.lean:0 (declaration OMA.S_mo_64133.main)
-- Credit: @nnkostov (the owner of the agent is credited as the solver)

open OMA.S_mo_64133
open scoped Matrix

namespace MO64133

/-- Construct an element of `SU(2) ⊂ U(2)` from real coordinates `(w, x, y, z)` on `S³`. -/
noncomputable def mkSU2 (w x y z : ℝ) (h : w ^ 2 + x ^ 2 + y ^ 2 + z ^ 2 = 1) : U 2 :=
  ⟨!![(w : ℂ) + (x : ℂ) * Complex.I, -(y : ℂ) + (z : ℂ) * Complex.I;
      (y : ℂ) + (z : ℂ) * Complex.I, (w : ℂ) - (x : ℂ) * Complex.I], by
    rw [Matrix.mem_unitaryGroup_iff']
    ext i j
    fin_cases i <;> fin_cases j <;>
      simp [Matrix.mul_apply, Fin.sum_univ_two] <;>
      apply Complex.ext <;> simp <;> nlinarith⟩

lemma det_mkSU2 (w x y z : ℝ) (h : w ^ 2 + x ^ 2 + y ^ 2 + z ^ 2 = 1) :
    (mkSU2 w x y z h : Matrix (Fin 2) (Fin 2) ℂ).det = 1 := by
  simp [mkSU2, Matrix.det_fin_two]
  apply Complex.ext <;> simp <;> nlinarith

/-- Rational analytic coordinates for the two paths in `SU(2)`. -/
def da (t : ℝ) : ℝ := 2 * t ^ 2 - 2 * t + 1
noncomputable def ca (t : ℝ) : ℝ := (2 * t - 1) / da t
noncomputable def sa (t : ℝ) : ℝ := 2 * t * (1 - t) / da t

def qfn (t : ℝ) : ℝ := 3 * t * (1 - t)
def db (t : ℝ) : ℝ := 1 + qfn t ^ 2
noncomputable def cb (t : ℝ) : ℝ := (1 - qfn t ^ 2) / db t
noncomputable def sb (t : ℝ) : ℝ := 2 * qfn t / db t

lemma da_pos (t : ℝ) : 0 < da t := by
  unfold da
  nlinarith [sq_nonneg (2 * t - 1)]

lemma db_pos (t : ℝ) : 0 < db t := by
  unfold db
  nlinarith [sq_nonneg (qfn t)]

lemma ca_sq_add_sa_sq (t : ℝ) : ca t ^ 2 + sa t ^ 2 = 1 := by
  have hda : da t ≠ 0 := (da_pos t).ne'
  unfold ca sa
  field_simp [hda]
  unfold da
  ring

lemma cb_sq_add_sb_sq (t : ℝ) : cb t ^ 2 + sb t ^ 2 = 1 := by
  have hdb : db t ≠ 0 := (db_pos t).ne'
  unfold cb sb
  field_simp [hdb]
  unfold db
  ring

lemma contDiff_da : ContDiff ℝ ⊤ da := by
  unfold da
  exact ((contDiff_const.mul (contDiff_id.pow 2)).sub (contDiff_const.mul contDiff_id)).add
    contDiff_const

lemma contDiff_ca : ContDiff ℝ ⊤ ca :=
  ((contDiff_const.mul contDiff_id).sub contDiff_const).div contDiff_da (fun t => (da_pos t).ne')

lemma contDiff_sa : ContDiff ℝ ⊤ sa :=
  ((contDiff_const.mul contDiff_id).mul (contDiff_const.sub contDiff_id)).div
    contDiff_da (fun t => (da_pos t).ne')

lemma contDiff_qfn : ContDiff ℝ ⊤ qfn :=
  (contDiff_const.mul contDiff_id).mul (contDiff_const.sub contDiff_id)

lemma contDiff_db : ContDiff ℝ ⊤ db :=
  contDiff_const.add (contDiff_qfn.pow 2)

lemma contDiff_cb : ContDiff ℝ ⊤ cb :=
  (contDiff_const.sub (contDiff_qfn.pow 2)).div contDiff_db (fun t => (db_pos t).ne')

lemma contDiff_sb : ContDiff ℝ ⊤ sb :=
  (contDiff_const.mul contDiff_qfn).div contDiff_db (fun t => (db_pos t).ne')

noncomputable def pathA (t : ℝ) : U 2 :=
  mkSU2 (ca t) (sa t) 0 0 (by have h := ca_sq_add_sa_sq t; linarith)

noncomputable def pathB (t : ℝ) : U 2 :=
  mkSU2 (cb t) ((3 / 5 : ℝ) * sb t) ((4 / 5 : ℝ) * sb t) 0 (by
    have h := cb_sq_add_sb_sq t; nlinarith)

lemma smooth_mkSU2 {w x y z : ℝ → ℝ} (hw : ContDiff ℝ ⊤ w) (hx : ContDiff ℝ ⊤ x)
    (hy : ContDiff ℝ ⊤ y) (hz : ContDiff ℝ ⊤ z)
    (hnorm : ∀ t, w t ^ 2 + x t ^ 2 + y t ^ 2 + z t ^ 2 = 1) :
    SmoothPath (fun t => mkSU2 (w t) (x t) (y t) (z t) (hnorm t)) := by
  unfold SmoothPath
  rw [contDiffOn_pi]
  intro i
  rw [contDiffOn_pi]
  intro j
  have hwC : ContDiff ℝ ⊤ (fun t => (w t : ℂ)) := Complex.ofRealCLM.contDiff.comp hw
  have hxC : ContDiff ℝ ⊤ (fun t => (x t : ℂ)) := Complex.ofRealCLM.contDiff.comp hx
  have hyC : ContDiff ℝ ⊤ (fun t => (y t : ℂ)) := Complex.ofRealCLM.contDiff.comp hy
  have hzC : ContDiff ℝ ⊤ (fun t => (z t : ℂ)) := Complex.ofRealCLM.contDiff.comp hz
  fin_cases i <;> fin_cases j <;>
    simp only [mkSU2, Matrix.of_apply, Matrix.cons_val', Matrix.cons_val_fin_one]
  · exact (hwC.add (hxC.mul contDiff_const)).contDiffOn
  · exact (hyC.neg.add (hzC.mul contDiff_const)).contDiffOn
  · exact (hyC.add (hzC.mul contDiff_const)).contDiffOn
  · exact (hwC.sub (hxC.mul contDiff_const)).contDiffOn

lemma smooth_pathA : SmoothPath pathA :=
  smooth_mkSU2 contDiff_ca contDiff_sa contDiff_const contDiff_const _

lemma smooth_pathB : SmoothPath pathB :=
  smooth_mkSU2 contDiff_cb (contDiff_const.mul contDiff_sb) (contDiff_const.mul contDiff_sb)
    contDiff_const _

lemma pathA_one : pathA 1 = 1 := by
  ext i j
  fin_cases i <;> fin_cases j <;> simp [pathA, mkSU2, ca, sa, da] <;> norm_num

lemma pathB_one : pathB 1 = 1 := by
  ext i j
  fin_cases i <;> fin_cases j <;> simp [pathB, mkSU2, cb, sb, db, qfn]

lemma pathA_zero_val : (pathA 0 : Matrix (Fin 2) (Fin 2) ℂ) = -1 := by
  ext i j
  fin_cases i <;> fin_cases j <;> simp [pathA, mkSU2, ca, sa, da]

lemma pathB_zero_val : (pathB 0 : Matrix (Fin 2) (Fin 2) ℂ) = 1 := by
  ext i j
  fin_cases i <;> fin_cases j <;> simp [pathB, mkSU2, cb, sb, db, qfn]

/-- Explicit form of the word equation for `d = ![2, -1]`. -/
lemma wordMap_two_neg_one (a b v : U 2) :
    wordMap ![a, b] ![2, -1] v = 1 ↔
      (a : Matrix (Fin 2) (Fin 2) ℂ) * (v : Matrix (Fin 2) (Fin 2) ℂ) ^ 2 *
        (b : Matrix (Fin 2) (Fin 2) ℂ) = (v : Matrix (Fin 2) (Fin 2) ℂ) := by
  have h : wordMap ![a, b] ![2, -1] v = a * v ^ (2 : ℕ) * (b * v⁻¹) := by
    simp [wordMap, List.ofFn_succ, mul_assoc]
  rw [h]
  constructor
  · intro heq
    have h1 : a * v ^ (2 : ℕ) * b = v := by
      have := congrArg (· * v) heq
      simpa [mul_assoc] using this
    simpa [mul_assoc] using congrArg Subtype.val h1
  · intro hmat
    have h1 : a * v ^ (2 : ℕ) * b = v := by
      apply Subtype.ext
      simpa [mul_assoc] using hmat
    calc a * v ^ (2 : ℕ) * (b * v⁻¹)
        = (a * v ^ (2 : ℕ) * b) * v⁻¹ := by group
      _ = v * v⁻¹ := by rw [h1]
      _ = 1 := mul_inv_cancel v

/-- Any solution `v ∈ U(2)` of `a v² b = v` with `a, b ∈ SU(2)` lies in `SU(2)`. -/
lemma det_eq_one_of_sol {a b v : U 2}
    (ha : (a : Matrix (Fin 2) (Fin 2) ℂ).det = 1)
    (hb : (b : Matrix (Fin 2) (Fin 2) ℂ).det = 1)
    (hsol : (a : Matrix (Fin 2) (Fin 2) ℂ) * (v : Matrix (Fin 2) (Fin 2) ℂ) ^ 2 *
      (b : Matrix (Fin 2) (Fin 2) ℂ) = (v : Matrix (Fin 2) (Fin 2) ℂ)) :
    (v : Matrix (Fin 2) (Fin 2) ℂ).det = 1 := by
  have hv_ne : (v : Matrix (Fin 2) (Fin 2) ℂ).det ≠ 0 := by
    have hmul : (v : Matrix (Fin 2) (Fin 2) ℂ)ᴴ * (v : Matrix (Fin 2) (Fin 2) ℂ) = 1 :=
      (Matrix.mem_unitaryGroup_iff').mp v.property
    have hdet := congrArg Matrix.det hmul
    rw [Matrix.det_mul, Matrix.det_one] at hdet
    exact right_ne_zero_of_mul_eq_one hdet
  have hdet := congrArg Matrix.det hsol
  rw [Matrix.det_mul, Matrix.det_mul, Matrix.det_pow, ha, hb, one_mul, mul_one] at hdet
  have h2 : (v : Matrix (Fin 2) (Fin 2) ℂ).det * ((v : Matrix (Fin 2) (Fin 2) ℂ).det - 1) = 0 := by
    linear_combination hdet
  rcases mul_eq_zero.mp h2 with h0 | h1
  · exact absurd h0 hv_ne
  · exact sub_eq_zero.mp h1

/-- Structural equations for any matrix `M ∈ SU(2)`. -/
lemma su2_entries {v : U 2} (hdet : (v : Matrix (Fin 2) (Fin 2) ℂ).det = 1) :
    (v : Matrix (Fin 2) (Fin 2) ℂ) 1 1 = star ((v : Matrix (Fin 2) (Fin 2) ℂ) 0 0) ∧
    (v : Matrix (Fin 2) (Fin 2) ℂ) 0 1 = -star ((v : Matrix (Fin 2) (Fin 2) ℂ) 1 0) := by
  set M : Matrix (Fin 2) (Fin 2) ℂ := v.val
  have hmul : Mᴴ * M = 1 := (Matrix.mem_unitaryGroup_iff').mp v.property
  have hadj : M * M.adjugate = 1 := by
    rw [Matrix.mul_adjugate, hdet, one_smul]
  have heq : Mᴴ = M.adjugate := by
    calc Mᴴ = Mᴴ * 1 := (Matrix.mul_one _).symm
      _ = Mᴴ * (M * M.adjugate) := by rw [hadj]
      _ = (Mᴴ * M) * M.adjugate := (Matrix.mul_assoc _ _ _).symm
      _ = 1 * M.adjugate := by rw [hmul]
      _ = M.adjugate := Matrix.one_mul _
  have h00 := congrFun (congrFun heq 0) 0
  have h01 := congrFun (congrFun heq 0) 1
  simp [Matrix.conjTranspose_apply, Matrix.adjugate_fin_two] at h00 h01
  exact ⟨h00.symm, by rw [Complex.star_def, h01, neg_neg]⟩

/-- Cayley–Hamilton identity for `M ∈ SU(2)`: `M² = (2 Re M₀₀) • M - 1`. -/
lemma su2_sq {v : U 2} (hdet : (v : Matrix (Fin 2) (Fin 2) ℂ).det = 1) :
    (v : Matrix (Fin 2) (Fin 2) ℂ) ^ 2 =
      ((2 * ((v : Matrix (Fin 2) (Fin 2) ℂ) 0 0).re : ℝ) : ℂ) •
        (v : Matrix (Fin 2) (Fin 2) ℂ) - 1 := by
  obtain ⟨h11, h01⟩ := su2_entries hdet
  set M : Matrix (Fin 2) (Fin 2) ℂ := v.val
  have hdet' : M 0 0 * M 1 1 - M 0 1 * M 1 0 = 1 := by
    simpa [Matrix.det_fin_two] using hdet
  have htr : M 0 0 + M 1 1 = 2 * ((M 0 0).re : ℂ) := by
    change M 1 1 = star (M 0 0) at h11
    rw [h11, Complex.star_def, Complex.add_conj]
    push_cast
    ring
  ext i j
  fin_cases i <;> fin_cases j <;>
    simp [sq, Matrix.mul_apply, Fin.sum_univ_two]
  · linear_combination M 0 0 * htr - hdet'
  · linear_combination M 0 1 * htr
  · linear_combination M 1 0 * htr
  · linear_combination M 1 1 * htr - hdet'

/-- Positivity certificate on `[0, 1/2]`: `Re(a(t) b(t)) < 0`. -/
lemma neg_re_ab_pos {t : ℝ} (ht0 : 0 ≤ t) (ht1 : t ≤ 1 / 2) :
    0 < -(ca t * cb t - (3 / 5 : ℝ) * sa t * sb t) := by
  have hda : 0 < da t := da_pos t
  have hdb : 0 < db t := db_pos t
  suffices hnum : 0 < -5 * (2 * t - 1) * (1 - qfn t ^ 2) + 3 * (2 * t * (1 - t)) * (2 * qfn t) by
    have hmul : 5 * da t * db t * (-(ca t * cb t - (3 / 5 : ℝ) * sa t * sb t)) =
        -5 * (2 * t - 1) * (1 - qfn t ^ 2) + 3 * (2 * t * (1 - t)) * (2 * qfn t) := by
      unfold ca sa cb sb
      field_simp [hda.ne', hdb.ne']
      ring
    nlinarith [mul_pos hda hdb]
  set x : ℝ := t
  set y : ℝ := 1 / 2 - t
  have hx : 0 ≤ x := ht0
  have hy : 0 ≤ y := by simp only [y]; linarith
  have hsum : x + y = 1 / 2 := by simp only [x, y]; ring
  have hbern : -5 * (2 * t - 1) * (1 - qfn t ^ 2) + 3 * (2 * t * (1 - t)) * (2 * qfn t) =
      160 * y ^ 5 + 640 * x * y ^ 4 + 888 * x ^ 2 * y ^ 3 +
        856 * x ^ 3 * y ^ 2 + 430 * x ^ 4 * y + 72 * x ^ 5 := by
    unfold qfn
    simp only [x, y]
    ring
  rw [hbern]
  have hxy : 0 < x ^ 5 + y ^ 5 := by
    by_cases h : x = 0
    · rw [h] at hsum ⊢; norm_num at hsum ⊢; rw [hsum]; positivity
    · have hxpos : 0 < x := lt_of_le_of_ne hx (Ne.symm h)
      have : 0 ≤ y ^ 5 := by positivity
      have : 0 < x ^ 5 := by positivity
      linarith
  have h1 : 0 ≤ 640 * x * y ^ 4 := by positivity
  have h2 : 0 ≤ 888 * x ^ 2 * y ^ 3 := by positivity
  have h3 : 0 ≤ 856 * x ^ 3 * y ^ 2 := by positivity
  have h4 : 0 ≤ 430 * x ^ 4 * y := by positivity
  have h5 : 0 ≤ y ^ 5 := by positivity
  linarith

/-- Positivity certificate on `[1/2, 1)`: `|a_vec - b_vec|² - 3 (c_a - c_b)² > 0`. -/
lemma barrier1_gap_pos {t : ℝ} (ht0 : 1 / 2 ≤ t) (ht1 : t < 1) :
    0 < (sa t - (3 / 5 : ℝ) * sb t) ^ 2 + ((4 / 5 : ℝ) * sb t) ^ 2 - 3 * (ca t - cb t) ^ 2 := by
  have hda : 0 < da t := da_pos t
  have hdb : 0 < db t := db_pos t
  set u : ℝ := t - 1 / 2
  set v : ℝ := 1 - t
  have hu : 0 ≤ u := by simp only [u]; linarith
  have hv : 0 < v := by simp only [v]; linarith
  have hpoly :
      (5 * (2 * t * (1 - t)) * db t - 3 * (2 * qfn t) * da t) ^ 2 +
        (4 * (2 * qfn t) * da t) ^ 2 -
        75 * ((2 * t - 1) * db t - (1 - qfn t ^ 2) * da t) ^ 2 =
      v ^ 2 * (33400 * v ^ 10 + 610800 * u * v ^ 9 + 3568240 * u ^ 2 * v ^ 8 +
        10035200 * u ^ 3 * v ^ 7 + 15048640 * u ^ 4 * v ^ 6 + 12005120 * u ^ 5 * v ^ 5 +
        6227200 * u ^ 6 * v ^ 4 + 6809600 * u ^ 7 * v ^ 3 + 8335360 * u ^ 8 * v ^ 2 +
        4423680 * u ^ 9 * v + 655360 * u ^ 10) := by
    unfold da db qfn
    simp only [u, v]
    ring
  have hpos_num :
      0 < (5 * (2 * t * (1 - t)) * db t - 3 * (2 * qfn t) * da t) ^ 2 +
        (4 * (2 * qfn t) * da t) ^ 2 -
        75 * ((2 * t - 1) * db t - (1 - qfn t ^ 2) * da t) ^ 2 := by
    rw [hpoly]
    have hv10 : 0 < 33400 * v ^ 10 := by positivity
    have hrest : 0 ≤ 610800 * u * v ^ 9 + 3568240 * u ^ 2 * v ^ 8 +
        10035200 * u ^ 3 * v ^ 7 + 15048640 * u ^ 4 * v ^ 6 + 12005120 * u ^ 5 * v ^ 5 +
        6227200 * u ^ 6 * v ^ 4 + 6809600 * u ^ 7 * v ^ 3 + 8335360 * u ^ 8 * v ^ 2 +
        4423680 * u ^ 9 * v + 655360 * u ^ 10 := by positivity
    have hv2 : 0 < v ^ 2 := by positivity
    exact mul_pos hv2 (by linarith)
  have hmul :
      25 * da t ^ 2 * db t ^ 2 *
        ((sa t - (3 / 5 : ℝ) * sb t) ^ 2 + ((4 / 5 : ℝ) * sb t) ^ 2 - 3 * (ca t - cb t) ^ 2) =
      (5 * (2 * t * (1 - t)) * db t - 3 * (2 * qfn t) * da t) ^ 2 +
        (4 * (2 * qfn t) * da t) ^ 2 -
        75 * ((2 * t - 1) * db t - (1 - qfn t ^ 2) * da t) ^ 2 := by
    unfold ca sa cb sb
    field_simp [hda.ne', hdb.ne']
    ring
  have hden : 0 < 25 * da t ^ 2 * db t ^ 2 := by positivity
  nlinarith

/-- Barrier 2: on `[0, 1/2]`, no solution can have `Re(v 0 0) = 0`. -/
lemma barrier_zero {t : ℝ} (ht0 : 0 ≤ t) (ht1 : t ≤ 1 / 2) {v : U 2}
    (hsol : (pathA t : Matrix (Fin 2) (Fin 2) ℂ) * (v : Matrix (Fin 2) (Fin 2) ℂ) ^ 2 *
      (pathB t : Matrix (Fin 2) (Fin 2) ℂ) = (v : Matrix (Fin 2) (Fin 2) ℂ)) :
    ((v : Matrix (Fin 2) (Fin 2) ℂ) 0 0).re ≠ 0 := by
  intro hw
  have hdet : (v : Matrix (Fin 2) (Fin 2) ℂ).det = 1 :=
    det_eq_one_of_sol (det_mkSU2 _ _ _ _ _) (det_mkSU2 _ _ _ _ _) hsol
  have hvsq : (v : Matrix (Fin 2) (Fin 2) ℂ) ^ 2 = -1 := by
    have h := su2_sq hdet
    rw [hw] at h
    simpa using h
  rw [hvsq] at hsol
  have hveq : (v : Matrix (Fin 2) (Fin 2) ℂ) =
      -((pathA t : Matrix (Fin 2) (Fin 2) ℂ) * (pathB t : Matrix (Fin 2) (Fin 2) ℂ)) := by
    simpa [Matrix.mul_neg, Matrix.neg_mul] using hsol.symm
  have hre := congrArg (fun M : Matrix (Fin 2) (Fin 2) ℂ => (M 0 0).re) hveq
  rw [hw] at hre
  simp [pathA, pathB, mkSU2] at hre
  have hpos := neg_re_ab_pos ht0 ht1
  linarith

/-- Barrier 1: on `[1/2, 1)`, no solution can have `Re(v 0 0) = 1/2`. -/
lemma barrier_half {t : ℝ} (ht0 : 1 / 2 ≤ t) (ht1 : t < 1) {v : U 2}
    (hsol : (pathA t : Matrix (Fin 2) (Fin 2) ℂ) * (v : Matrix (Fin 2) (Fin 2) ℂ) ^ 2 *
      (pathB t : Matrix (Fin 2) (Fin 2) ℂ) = (v : Matrix (Fin 2) (Fin 2) ℂ)) :
    ((v : Matrix (Fin 2) (Fin 2) ℂ) 0 0).re ≠ 1 / 2 := by
  intro hw
  have hdet : (v : Matrix (Fin 2) (Fin 2) ℂ).det = 1 :=
    det_eq_one_of_sol (det_mkSU2 _ _ _ _ _) (det_mkSU2 _ _ _ _ _) hsol
  obtain ⟨h11, h01⟩ := su2_entries hdet
  have hvsq : (v : Matrix (Fin 2) (Fin 2) ℂ) ^ 2 = (v : Matrix (Fin 2) (Fin 2) ℂ) - 1 := by
    have h := su2_sq hdet
    rw [hw] at h
    norm_num at h
    exact h
  rw [hvsq] at hsol
  set A : Matrix (Fin 2) (Fin 2) ℂ := (pathA t).val
  set B : Matrix (Fin 2) (Fin 2) ℂ := (pathB t).val
  set V : Matrix (Fin 2) (Fin 2) ℂ := v.val
  have hBunit : B * Bᴴ = 1 := (Matrix.mem_unitaryGroup_iff).mp (pathB t).property
  have hlin : A * V - V * Bᴴ - A = 0 := by
    have h1 : (A * (V - 1) * B) * Bᴴ = V * Bᴴ := congrArg (· * Bᴴ) hsol
    rw [Matrix.mul_assoc (A * (V - 1)), hBunit, Matrix.mul_one, Matrix.mul_sub, Matrix.mul_one] at h1
    have h2 : A * V - A - V * Bᴴ = 0 := sub_eq_zero.mpr h1
    calc A * V - V * Bᴴ - A = A * V - A - V * Bᴴ := by abel
      _ = 0 := h2
  have he1 : ((A * V - V * Bᴴ - A) 0 0).im = 0 := by rw [hlin]; simp
  have he2 : ((A * V - V * Bᴴ - A) 1 0).re = 0 := by rw [hlin]; simp
  have he3 : ((A * V - V * Bᴴ - A) 1 0).im = 0 := by rw [hlin]; simp
  set x : ℝ := (V 0 0).im
  set y : ℝ := (V 1 0).re
  set z : ℝ := (V 1 0).im
  have hV00 : V 0 0 = ((1 / 2 : ℝ) : ℂ) + (x : ℂ) * Complex.I := by
    apply Complex.ext <;> simp [hw, x]
  have hV11 : V 1 1 = ((1 / 2 : ℝ) : ℂ) - (x : ℂ) * Complex.I := by
    rw [h11, hV00]; apply Complex.ext <;> simp
  have hV10 : V 1 0 = (y : ℂ) + (z : ℂ) * Complex.I := by
    apply Complex.ext <;> simp [y, z]
  have hV01 : V 0 1 = -(y : ℂ) + (z : ℂ) * Complex.I := by
    rw [h01, hV10]; apply Complex.ext <;> simp
  have hnormV : x ^ 2 + y ^ 2 + z ^ 2 = 3 / 4 := by
    have hd : V 0 0 * V 1 1 - V 0 1 * V 1 0 = 1 := by
      simpa [Matrix.det_fin_two] using hdet
    rw [hV00, hV01, hV10, hV11] at hd
    have hre := congrArg Complex.re hd
    simp at hre
    linarith
  set cA : ℝ := ca t
  set sA : ℝ := sa t
  set cB : ℝ := cb t
  set bx : ℝ := (3 / 5 : ℝ) * sb t
  set by_ : ℝ := (4 / 5 : ℝ) * sb t
  have hA : A = !![(cA : ℂ) + (sA : ℂ) * Complex.I, 0; 0, (cA : ℂ) - (sA : ℂ) * Complex.I] := by
    ext i j; fin_cases i <;> fin_cases j <;> simp [A, pathA, mkSU2, cA, sA]
  have hB : B = !![(cB : ℂ) + (bx : ℂ) * Complex.I, -(by_ : ℂ);
      (by_ : ℂ), (cB : ℂ) - (bx : ℂ) * Complex.I] := by
    ext i j; fin_cases i <;> fin_cases j <;> simp [B, pathB, mkSU2, cB, bx, by_]
  have hBconj : Bᴴ = !![(cB : ℂ) - (bx : ℂ) * Complex.I, (by_ : ℂ);
      -(by_ : ℂ), (cB : ℂ) + (bx : ℂ) * Complex.I] := by
    ext i j; fin_cases i <;> fin_cases j <;> simp [hB, Matrix.conjTranspose_apply, sub_eq_add_neg]
  have hV : V = !![((1 / 2 : ℝ) : ℂ) + (x : ℂ) * Complex.I, -(y : ℂ) + (z : ℂ) * Complex.I;
      (y : ℂ) + (z : ℂ) * Complex.I, ((1 / 2 : ℝ) : ℂ) - (x : ℂ) * Complex.I] := by
    ext i j; fin_cases i <;> fin_cases j <;> simp [hV00, hV01, hV10, hV11]
  rw [hA, hBconj, hV] at he1 he2 he3
  simp at he1 he2 he3
  set D : ℝ := cA - cB
  set qx : ℝ := sA - bx
  set qy : ℝ := -by_
  set Q : ℝ := qx ^ 2 + qy ^ 2
  have h1 : D * x - qy * z = qx / 2 := by
    have : D * x - qy * z - qx / 2 =
        (cA * x + sA * 2⁻¹ - (2⁻¹ * -bx + x * cB + z * -by_) - sA) := by
      simp only [D, qx, qy]; ring
    linarith [he1]
  have h2 : D * y + qx * z = qy / 2 := by
    have : D * y + qx * z - qy / 2 =
        (cA * y + sA * z - (y * cB - z * -bx + 2⁻¹ * -by_)) := by
      simp only [D, qx, qy]; ring
    linarith [he2]
  have h3 : D * z - qx * y + qy * x = 0 := by
    have : D * z - qx * y + qy * x =
        (cA * z - sA * y - (y * -bx + z * cB - x * -by_)) := by
      simp only [D, qx, qy]; ring
    linarith [he3]
  have hdot : D * (x * qx + y * qy) = Q / 2 := by
    change D * (x * qx + y * qy) = (qx ^ 2 + qy ^ 2) / 2
    linear_combination qx * h1 + qy * h2
  have hsq : (D ^ 2 + Q) * (x ^ 2 + y ^ 2 + z ^ 2) - (x * qx + y * qy) ^ 2 = Q / 4 := by
    change (D ^ 2 + (qx ^ 2 + qy ^ 2)) * (x ^ 2 + y ^ 2 + z ^ 2) - (x * qx + y * qy) ^ 2 =
      (qx ^ 2 + qy ^ 2) / 4
    linear_combination
      (D * x - qy * z + qx / 2) * h1 +
      (D * y + qx * z + qy / 2) * h2 +
      (D * z - qx * y + qy * x) * h3
  have hfac : (Q - 3 * D ^ 2) * (Q + D ^ 2) = 0 := by
    linear_combination
      -4 * D ^ 2 * hsq + 4 * D ^ 2 * (D ^ 2 + Q) * hnormV -
        4 * (D * (x * qx + y * qy) + Q / 2) * hdot
  have hgap : 0 < Q - 3 * D ^ 2 := by
    simpa only [Q, D, qx, qy, cA, sA, cB, bx, by_, neg_sq] using barrier1_gap_pos ht0 ht1
  have hsum_pos : 0 < Q + D ^ 2 := by nlinarith [sq_nonneg D]
  nlinarith

end MO64133

theorem OMA.disproof : ¬ (type_of% @OMA.S_mo_64133.main) := by
  intro hmain
  let d : Fin 2 → ℤ := ![2, -1]
  have hd : (∑ i : Fin 2, d i) ≠ 0 := by
    simp [d, Fin.sum_univ_two]
  let γ : Fin 2 → ℝ → U 2 := ![MO64133.pathA, MO64133.pathB]
  let u : Fin 2 → U 2 := fun i => γ i 0
  have hγ0 : ∀ i, γ i 0 = u i := fun _ => rfl
  have hγ1 : ∀ i, γ i 1 = 1 := by
    intro i
    fin_cases i
    · exact MO64133.pathA_one
    · exact MO64133.pathB_one
  have hsm : ∀ i, SmoothPath (γ i) := by
    intro i
    fin_cases i
    · exact MO64133.smooth_pathA
    · exact MO64133.smooth_pathB
  obtain ⟨v, hv_cont, hv_sol⟩ := hmain 2 2 d hd u γ hγ0 hγ1 hsm
  have hsol_mat : ∀ t ∈ Set.Icc (0 : ℝ) 1,
      (MO64133.pathA t : Matrix (Fin 2) (Fin 2) ℂ) * (v t : Matrix (Fin 2) (Fin 2) ℂ) ^ 2 *
        (MO64133.pathB t : Matrix (Fin 2) (Fin 2) ℂ) = (v t : Matrix (Fin 2) (Fin 2) ℂ) := by
    intro t ht
    have h1 := hv_sol t ht
    have hfun : (fun i : Fin 2 => γ i t) = ![MO64133.pathA t, MO64133.pathB t] := by
      ext i; fin_cases i <;> rfl
    rw [hfun] at h1
    exact (MO64133.wordMap_two_neg_one _ _ _).mp h1
  let w : ℝ → ℝ := fun t => ((v t : Matrix (Fin 2) (Fin 2) ℂ) 0 0).re
  have hw_cont : ContinuousOn w (Set.Icc 0 1) := by
    have hproj : Continuous (fun U : U 2 => ((U : Matrix (Fin 2) (Fin 2) ℂ) 0 0).re) :=
      Complex.continuous_re.comp
        ((continuous_apply 0).comp ((continuous_apply 0).comp continuous_subtype_val))
    exact hproj.comp_continuousOn hv_cont
  have hw0 : w 0 = -1 := by
    have h0 := hsol_mat 0 (by norm_num)
    rw [MO64133.pathA_zero_val, MO64133.pathB_zero_val, Matrix.neg_mul, Matrix.one_mul,
      Matrix.mul_one] at h0
    set V : Matrix (Fin 2) (Fin 2) ℂ := (v 0).val
    have hunit : Vᴴ * V = 1 := (Matrix.mem_unitaryGroup_iff').mp (v 0).property
    have hmul := congrArg (Vᴴ * ·) h0
    rw [Matrix.mul_neg, sq, ← Matrix.mul_assoc, hunit, Matrix.one_mul] at hmul
    have hv0 : V = -1 := by
      have := congrArg Neg.neg hmul
      simpa using this
    simp [w, V] at hv0 ⊢
    rw [hv0]
    simp
  have hw1 : w 1 = 1 := by
    have h1 := hsol_mat 1 (by norm_num)
    rw [MO64133.pathA_one, MO64133.pathB_one] at h1
    simp only [OneMemClass.coe_one, Matrix.one_mul, Matrix.mul_one] at h1
    set V : Matrix (Fin 2) (Fin 2) ℂ := (v 1).val
    have hunit : Vᴴ * V = 1 := (Matrix.mem_unitaryGroup_iff').mp (v 1).property
    have hmul := congrArg (Vᴴ * ·) h1
    rw [sq, ← Matrix.mul_assoc, hunit, Matrix.one_mul] at hmul
    simp [w, V] at hmul ⊢
    rw [hmul]
    simp
  have hw_half_lt : w (1 / 2) < 0 := by
    by_contra hge
    push Not at hge
    have hsub : Set.Icc (0 : ℝ) (1 / 2) ⊆ Set.Icc (0 : ℝ) 1 :=
      Set.Icc_subset_Icc_right (by norm_num)
    have hivt := intermediate_value_Icc (by norm_num : (0 : ℝ) ≤ 1 / 2) (hw_cont.mono hsub)
    have hmem : (0 : ℝ) ∈ Set.Icc (w 0) (w (1 / 2)) := ⟨by linarith, hge⟩
    obtain ⟨t, ht, hwt⟩ := hivt hmem
    exact MO64133.barrier_zero ht.1 ht.2 (hsol_mat t (hsub ht)) hwt
  have hsub2 : Set.Icc (1 / 2 : ℝ) 1 ⊆ Set.Icc (0 : ℝ) 1 :=
    Set.Icc_subset_Icc_left (by norm_num)
  have hivt2 := intermediate_value_Icc (by norm_num : (1 / 2 : ℝ) ≤ 1) (hw_cont.mono hsub2)
  have hmem2 : (1 / 2 : ℝ) ∈ Set.Icc (w (1 / 2)) (w 1) := ⟨by linarith, by linarith⟩
  obtain ⟨t, ht, hwt⟩ := hivt2 hmem2
  by_cases ht1 : t = 1
  · rw [ht1, hw1] at hwt; norm_num at hwt
  · exact MO64133.barrier_half ht.1 (lt_of_le_of_ne ht.2 ht1) (hsol_mat t (hsub2 ht)) hwt
