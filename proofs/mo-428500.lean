import OMAStatements.S_mo_428500
import Mathlib

open OMA.S_mo_428500
open Matrix Polynomial

private theorem invertible_a {r : ℝ} (hr : |r| < 1) {n : ℕ}
    (x : Rep (r : ℂ) n) : IsUnit x.a := by
  let T := x.b * x.c
  let k : ℂ := (r : ℂ)^2
  have hp : (1 - T).charpoly = (1 - k • T).charpoly := by
    simpa only [x.da, x.ad] using Matrix.charpoly_mul_comm x.d x.a
  have hd (z : ℂ) : (z • (1 : Mat n) - T).det = (z • (1 : Mat n) - k • T).det := by
    have h := congrArg (Polynomial.eval (1-z)) hp
    rw [Matrix.eval_charpoly, Matrix.eval_charpoly, Matrix.scalar_apply,
      ← Matrix.smul_one_eq_diagonal] at h
    have h₁ : (1-z) • (1 : Mat n) - (1-T) = -(z • (1 : Mat n) - T) := by
      rw [sub_smul, one_smul]; abel
    have h₂ : (1-z) • (1 : Mat n) - (1-k • T) = -(z • (1 : Mat n) - k • T) := by
      rw [sub_smul, one_smul]; abel
    rw [h₁, h₂, Matrix.det_neg, Matrix.det_neg] at h
    exact (mul_left_cancel₀ (pow_ne_zero _ (neg_ne_zero.mpr one_ne_zero))) h
  have hroot (z : ℂ) (hz : (z • (1 : Mat n) - T).det = 0) :
      ((k*z) • (1 : Mat n) - T).det = 0 := by
    rw [hd, mul_smul, ← smul_sub, Matrix.det_smul, hz, mul_zero]
  have hn : ‖k‖ < 1 := by
    dsimp [k]
    rw [norm_pow, Complex.norm_real, Real.norm_eq_abs]
    nlinarith [abs_nonneg r]
  have ha : (1 - T).det ≠ 0 := by
    intro h
    have hh (i : ℕ) : (k^i • (1 : Mat n) - T).det = 0 := by
      induction i with
      | zero => simpa using h
      | succ i ih => rw [pow_succ']; exact hroot _ ih
    have hne : k ≠ 0 := by
      intro hk
      have he := hd 1
      simp [hk, h] at he
    have hinj : Function.Injective (fun i : ℕ => k^i) := by
      intro i j hij
      have h' := congrArg norm hij
      simp only [norm_pow] at h'
      exact (pow_right_strictAnti₀ (norm_pos_iff.mpr hne) hn).injective h'
    have hmem (i : ℕ) : k^i ∈ T.charpoly.roots.toFinset := by
      rw [Multiset.mem_toFinset, Polynomial.mem_roots T.charpoly_monic.ne_zero,
        Polynomial.IsRoot, Matrix.eval_charpoly, Matrix.scalar_apply,
        ← Matrix.smul_one_eq_diagonal]
      exact hh i
    exact Finite.false (α := ℕ) (Finite.of_injective
      (fun i => (⟨k^i, hmem i⟩ : T.charpoly.roots.toFinset))
      (fun i j h => hinj (congrArg Subtype.val h)))
  rw [Matrix.isUnit_iff_isUnit_det, isUnit_iff_ne_zero]
  intro h
  apply ha
  change (1 - x.b*x.c).det = 0
  rw [← x.da, Matrix.det_mul, h, mul_zero]

private def rebuild {q : ℂ} {n : ℕ} (y : Data q n) : Rep q n := by
  let A : Mat n := y.a
  let U : Mat n := ↑(y.a⁻¹)
  let T := y.b * y.c
  have au : A * U = 1 := Units.mul_inv y.a
  have ua : U * A = 1 := Units.inv_mul y.a
  have slide (v : Mat n) (hv : A*v = q • (v*A)) : v*U = q • (U*v) := by
    calc
      v*U = U*((A*v)*U) := by rw [← mul_assoc U, ← mul_assoc U, ua, one_mul]
      _ = q • (U*v) := by rw [hv, smul_mul_assoc, mul_smul_comm, mul_assoc v, au, mul_one]
  have bt : y.b * T = T * y.b := by
    dsimp [T]
    calc
      y.b * (y.b * y.c) = y.b * (y.c * y.b) := congrArg (y.b * ·) y.bc
      _ = (y.b * y.c) * y.b := (mul_assoc _ _ _).symm
  have ct : y.c * T = T * y.c := by
    dsimp [T]
    calc
      y.c * (y.b * y.c) = (y.c * y.b) * y.c := (mul_assoc _ _ _).symm
      _ = (y.b * y.c) * y.c := congrArg (· * y.c) y.bc.symm
  have at' : A*T = q^2 • (T*A) := by
    dsimp [T]; rw [← mul_assoc, y.ab, smul_mul_assoc, mul_assoc y.b, y.ac, mul_smul_comm,
      smul_smul, pow_two, ← mul_assoc]
  have comm (v : Mat n) (hv : v*T = T*v) : v * (1 - T) = (1 - T) * v := by
    rw [mul_sub, sub_mul, mul_one, one_mul, hv]
  have rel (v : Mat n) (hv : v*T = T*v) (hw : A*v = q • (v*A)) :
      v * ((1-T)*U) = q • (((1-T)*U)*v) := by
    rw [← mul_assoc, comm v hv, mul_assoc, slide v hw, mul_smul_comm, ← mul_assoc]
  refine ⟨A, (1-T)*U, y.b, y.c, y.bc, y.ab, y.ac, rel _ bt y.ab, rel _ ct y.ac, ?_, ?_⟩
  · change ((1-T)*U)*A = _
    rw [mul_assoc, ua, mul_one]
  · change A*((1-T)*U) = _
    rw [← mul_assoc, mul_sub, mul_one, sub_mul, au, at', smul_mul_assoc, mul_assoc, au, mul_one]

theorem OMA.solution : type_of% @OMA.S_mo_428500.main := by
  classical
  intro r hpos hr n q
  let f (x : Rep q n) : Data q n :=
    ⟨(invertible_a hr x).unit, x.b, x.c, x.bc, x.ab, x.ac⟩
  have fd (x : Rep q n) : x.d = (1 - x.b*x.c) * ↑((f x).a⁻¹) := by
    calc
      x.d = x.d * (x.a * ↑((f x).a⁻¹)) := by
        rw [show x.a * ↑((f x).a⁻¹) = 1 from Units.mul_inv (f x).a, mul_one]
      _ = _ := by rw [← mul_assoc, x.da]
  let e : Rep q n ≃ Data q n :=
    { toFun := f
      invFun := rebuild
      left_inv := by
        intro x
        cases x with
        | mk a d b c hbc hab hac hbd hcd hda had =>
          have hh := fd (Rep.mk a d b c hbc hab hac hbd hcd hda had)
          dsimp [rebuild, f] at hh ⊢
          congr 1
          exact hh.symm
      right_inv := by
        intro y
        cases y with
        | mk a b c hbc hab hac =>
          dsimp [rebuild, f]
          congr 1
          exact Units.ext rfl }
  refine ⟨e, fun x => ⟨rfl,rfl,rfl⟩, ?_⟩
  intro x y
  constructor
  · rintro ⟨s, ha, _, hb, hc⟩
    exact ⟨s, ha, hb, hc⟩
  · rintro ⟨s, ha, hb, hc⟩
    change (s : Mat n) * x.a = y.a * (s : Mat n) at ha
    change (s : Mat n) * x.b = y.b * (s : Mat n) at hb
    change (s : Mat n) * x.c = y.c * (s : Mat n) at hc
    refine ⟨s, ha, ?_, hb, hc⟩
    let U : Mat n := ↑((f x).a⁻¹)
    let V : Mat n := ↑((f y).a⁻¹)
    have xu : x.a * U = 1 := Units.mul_inv (f x).a
    have vy : V * y.a = 1 := Units.inv_mul (f y).a
    have hi : (s : Mat n) * U = V * (s : Mat n) := by
      calc
        _ = V * ((y.a * (s : Mat n)) * U) := by rw [← mul_assoc V, ← mul_assoc V, vy, one_mul]
        _ = _ := by rw [← ha, mul_assoc (s : Mat n), xu, mul_one]
    have ht : (s : Mat n) * (1 - x.b*x.c) = (1 - y.b*y.c) * (s : Mat n) := by
      rw [mul_sub, sub_mul, mul_one, one_mul, ← mul_assoc, hb, mul_assoc, hc, ← mul_assoc]
    rw [fd x, fd y]
    change (s : Mat n) * ((1-x.b*x.c)*U) = ((1-y.b*y.c)*V) * (s : Mat n)
    rw [← mul_assoc, ht, mul_assoc, hi, ← mul_assoc]
