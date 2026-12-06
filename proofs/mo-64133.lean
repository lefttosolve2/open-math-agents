import OMAStatements.S_mo_64133
import Mathlib

/-!
# Disproof of MathOverflow 64133 (Failure of continuous solution path in U(2))

Disproves `OMA.S_mo_64133.main` by taking `k = 2`, `n = 2`, `d = ![2, -1]` (so `∑ d = 1 ≠ 0`),
and two smooth paths in `SU(2) ⊂ U(2)`:
- `γ 0 t` rotates about the `j`-axis by angle `β t = (7 * π / 8) * (1 - t)^4`,
- `γ 1 t` rotates about the `i`-axis by angle `α t = (2 * π / 5) * (1 - t)`.

Any solution `v t ∈ U(2)` of `wordMap (γ · t) d (v t) = 1` has `det (v t) = 1`, hence lies in
`SU(2)` and corresponds to a unit quaternion `(w t, x t, y t, z t)` with `w t = Re((v t) 0 0)`.
Eliminating `(x, y, z)` reduces the matrix equation on `[0, 1)` to the cubic
`P_t(w) = 4 w^3 - 8 a₀ b₀ w^2 + (4 a₀^2 + 4 b₀^2 - 3) w - a₀ b₀ = 0`, where
`a₀ = cos (β t)` and `b₀ = cos (α t)`. At `t = 1`, `v 1 = 1` so `w 1 = 1 > 0`.
At `t = 0`, `a₀ ≤ -√3/2` and `b₀ > 0` force `P₀(w) > 0` for all `w ≥ 0`, so `w 0 < 0`.
If `v` were continuous on `[0, 1]`, taking `t₀ = sSup {t ∈ [0, 1] | w t ≤ 0}` gives `w t₀ = 0`
and `a₀ t₀ = 0` (so `t₀ < 1/6`). However for all `t ∈ (t₀, 1/6]`, `0 < a₀ t ≤ 1/2` and
`0 < b₀ t ≤ 1/2` force `P_t(w) < 0` on `[0, 1/4]`, so `w t > 1/4` on `(t₀, 1/6]`,
contradicting continuity at `t₀`.
-/

namespace OMA.P_mo_64133

open OMA.S_mo_64133

private noncomputable def qMat (w x y z : ℝ) : Matrix (Fin 2) (Fin 2) ℂ :=
  !![(w : ℂ) + (z : ℂ) * Complex.I, (x : ℂ) + (y : ℂ) * Complex.I;
    -(x : ℂ) + (y : ℂ) * Complex.I, (w : ℂ) - (z : ℂ) * Complex.I]

private lemma qMat_unitary {w x y z : ℝ} (h : w ^ 2 + x ^ 2 + y ^ 2 + z ^ 2 = 1) :
    qMat w x y z ∈ Matrix.unitaryGroup (Fin 2) ℂ := by
  rw [Matrix.mem_unitaryGroup_iff]
  ext i j
  fin_cases i <;> fin_cases j <;>
    simp only [qMat, Matrix.mul_apply, Fin.sum_univ_two, Matrix.star_apply, Matrix.of_apply,
      Matrix.one_apply, Fin.isValue] <;>
    apply Complex.ext <;> simp <;> nlinarith

private lemma qMat_one : qMat 1 0 0 0 = 1 := by
  ext i j
  fin_cases i <;> fin_cases j <;> simp [qMat]

private lemma qMat_det {w x y z : ℝ} :
    (qMat w x y z).det = ((w ^ 2 + x ^ 2 + y ^ 2 + z ^ 2 : ℝ) : ℂ) := by
  rw [Matrix.det_fin_two]
  simp only [qMat, Matrix.of_apply, Matrix.cons_val_zero, Matrix.cons_val_one, Fin.isValue]
  apply Complex.ext <;> simp [sq] <;> ring

private lemma su2_repr (M : Matrix (Fin 2) (Fin 2) ℂ)
    (hu : M ∈ Matrix.unitaryGroup (Fin 2) ℂ) (hdet : M.det = 1) :
    ∃ w x y z : ℝ, w ^ 2 + x ^ 2 + y ^ 2 + z ^ 2 = 1 ∧ M = qMat w x y z ∧ w = (M 0 0).re := by
  have hmul : star M * M = 1 := (Matrix.mem_unitaryGroup_iff').1 hu
  have hadj : M * M.adjugate = 1 := by
    rw [Matrix.mul_adjugate, hdet, one_smul]
  have hstar_eq : star M = M.adjugate := by
    calc
      star M = star M * 1 := (Matrix.mul_one _).symm
      _ = star M * (M * M.adjugate) := by rw [hadj]
      _ = (star M * M) * M.adjugate := (Matrix.mul_assoc _ _ _).symm
      _ = 1 * M.adjugate := by rw [hmul]
      _ = M.adjugate := Matrix.one_mul _
  have h00 : star (M 0 0) = M 1 1 := by
    have := congrArg (fun N : Matrix (Fin 2) (Fin 2) ℂ => N 0 0) hstar_eq
    simpa [Matrix.star_apply, Matrix.adjugate_fin_two] using this
  have h01 : star (M 1 0) = -M 0 1 := by
    have := congrArg (fun N : Matrix (Fin 2) (Fin 2) ℂ => N 0 1) hstar_eq
    simpa [Matrix.star_apply, Matrix.adjugate_fin_two] using this
  have h10 : M 1 0 = -star (M 0 1) := by
    have := congrArg star h01
    simpa using this
  let w := (M 0 0).re
  let z := (M 0 0).im
  let x := (M 0 1).re
  let y := (M 0 1).im
  have hM00 : M 0 0 = (w : ℂ) + (z : ℂ) * Complex.I := by
    apply Complex.ext <;> simp [w, z]
  have hM01 : M 0 1 = (x : ℂ) + (y : ℂ) * Complex.I := by
    apply Complex.ext <;> simp [x, y]
  have hM10 : M 1 0 = -(x : ℂ) + (y : ℂ) * Complex.I := by
    rw [h10]
    apply Complex.ext <;> simp [x, y]
  have hM11 : M 1 1 = (w : ℂ) - (z : ℂ) * Complex.I := by
    rw [← h00]
    apply Complex.ext <;> simp [w, z]
  have hM : M = qMat w x y z := by
    ext i j
    fin_cases i <;> fin_cases j
    · simpa [qMat] using hM00
    · simpa [qMat] using hM01
    · simpa [qMat] using hM10
    · simpa [qMat] using hM11
  have hnorm : w ^ 2 + x ^ 2 + y ^ 2 + z ^ 2 = 1 := by
    rw [hM, qMat_det] at hdet
    exact_mod_cast hdet
  exact ⟨w, x, y, z, hnorm, hM, rfl⟩

private lemma poly_root_of_qMat {w x y z a₀ a₂ b₀ b₁ : ℝ}
    (un : w ^ 2 + x ^ 2 + y ^ 2 + z ^ 2 = 1)
    (ua : a₀ ^ 2 + a₂ ^ 2 = 1)
    (ub : b₀ ^ 2 + b₁ ^ 2 = 1)
    (hb₁ : b₁ ≠ 0)
    (hmat : qMat w x y z * qMat w x y z * qMat b₀ b₁ 0 0 =
      qMat a₀ 0 (-a₂) 0 * qMat w x y z) :
    4 * w ^ 3 - 8 * a₀ * b₀ * w ^ 2 + (4 * a₀ ^ 2 + 4 * b₀ ^ 2 - 3) * w - a₀ * b₀ = 0 := by
  have h00 := congrArg (fun N : Matrix (Fin 2) (Fin 2) ℂ => N 0 0) hmat
  have h01 := congrArg (fun N : Matrix (Fin 2) (Fin 2) ℂ => N 0 1) hmat
  have h00re := congrArg Complex.re h00
  have h00im := congrArg Complex.im h00
  have h01re := congrArg Complex.re h01
  have h01im := congrArg Complex.im h01
  simp only [qMat, Matrix.mul_apply, Fin.sum_univ_two, Matrix.of_apply, Matrix.cons_val_zero,
    Matrix.cons_val_one, Fin.isValue, Complex.add_re, Complex.sub_re, Complex.mul_re,
    Complex.add_im, Complex.sub_im, Complex.mul_im, Complex.ofReal_re, Complex.ofReal_im,
    Complex.I_re, Complex.I_im, Complex.neg_re, Complex.neg_im, mul_zero, sub_zero, zero_mul,
    add_zero, mul_one] at h00re h00im h01re h01im
  have he1 : -a₀ * w - a₂ * y + b₀ * (w ^ 2 - x ^ 2 - y ^ 2 - z ^ 2) - 2 * b₁ * w * x = 0 := by
    linarith
  have hek : -a₀ * z - a₂ * x + 2 * b₀ * w * z - 2 * b₁ * w * y = 0 := by
    linarith
  have hei : -a₀ * x + a₂ * z + 2 * b₀ * w * x + b₁ * (w ^ 2 - x ^ 2 - y ^ 2 - z ^ 2) = 0 := by
    linarith
  have hej : -a₀ * y + a₂ * w + 2 * b₀ * w * y + 2 * b₁ * w * z = 0 := by
    linarith
  have hun : w ^ 2 + x ^ 2 + y ^ 2 + z ^ 2 - 1 = 0 := by linarith
  have hua : a₀ ^ 2 + a₂ ^ 2 - 1 = 0 := by linarith
  have hub : b₀ ^ 2 + b₁ ^ 2 - 1 = 0 := by linarith
  have htr : b₀ * w - b₁ * x - a₀ = 0 := by
    linear_combination w * (he1 + b₀ * hun) + x * (hei + b₁ * hun) + y * hej + z * hek -
      (2 * b₀ * w - a₀) * hun
  have hy : a₀ * w - b₀ - a₂ * y = 0 := by
    linear_combination (he1 + b₀ * hun) - 2 * w * htr
  have hz : a₂ * b₁ * z - (-a₀ ^ 2 + 3 * a₀ * b₀ * w - 2 * w ^ 2 + b₁ ^ 2) = 0 := by
    linear_combination b₁ * (hei + b₁ * hun) + (2 * w * b₀ - a₀) * htr - 2 * w ^ 2 * hub
  have hP : b₁ * (4 * w ^ 3 - 8 * a₀ * b₀ * w ^ 2 + (4 * a₀ ^ 2 + 4 * b₀ ^ 2 - 3) * w - a₀ * b₀) =
      0 := by
    linear_combination -(a₂ * b₁ * hej) - (2 * w * b₀ - a₀) * b₁ * hy + 2 * w * b₁ * hz +
      b₁ * w * hua + 2 * b₁ * w * hub
  exact (mul_eq_zero.1 hP).resolve_left hb₁

private noncomputable def α (t : ℝ) : ℝ := (2 * Real.pi / 5) * (1 - t)
private noncomputable def β (t : ℝ) : ℝ := (7 * Real.pi / 8) * (1 - t) ^ 4
private noncomputable def a₀ (t : ℝ) : ℝ := Real.cos (β t)
private noncomputable def a₂ (t : ℝ) : ℝ := Real.sin (β t)
private noncomputable def b₀ (t : ℝ) : ℝ := Real.cos (α t)
private noncomputable def b₁ (t : ℝ) : ℝ := Real.sin (α t)

private noncomputable def γ (i : Fin 2) (t : ℝ) : U 2 :=
  Fin.cases
    ⟨qMat (a₀ t) 0 (a₂ t) 0, qMat_unitary (by
      dsimp [a₀, a₂]
      nlinarith [Real.cos_sq_add_sin_sq (β t)])⟩
    (fun _ => ⟨qMat (b₀ t) (b₁ t) 0 0, qMat_unitary (by
      dsimp [b₀, b₁]
      nlinarith [Real.cos_sq_add_sin_sq (α t)])⟩)
    i

private lemma γ0_val (t : ℝ) : (γ 0 t : Matrix (Fin 2) (Fin 2) ℂ) = qMat (a₀ t) 0 (a₂ t) 0 := rfl
private lemma γ1_val (t : ℝ) : (γ 1 t : Matrix (Fin 2) (Fin 2) ℂ) = qMat (b₀ t) (b₁ t) 0 0 := rfl

private lemma γ_at_one (i : Fin 2) : γ i 1 = 1 := by
  fin_cases i
  · apply Subtype.ext
    change (γ 0 1 : Matrix (Fin 2) (Fin 2) ℂ) = 1
    rw [γ0_val]; simp [a₀, a₂, β, qMat_one]
  · apply Subtype.ext
    change (γ 1 1 : Matrix (Fin 2) (Fin 2) ℂ) = 1
    rw [γ1_val]; simp [b₀, b₁, α, qMat_one]

private lemma γ_smooth (i : Fin 2) : SmoothPath (γ i) := by
  rw [SmoothPath]
  rw [contDiffOn_pi]
  intro r
  rw [contDiffOn_pi]
  intro c
  have hα : ContDiff ℝ ⊤ α :=
    contDiff_const.mul (contDiff_const.sub contDiff_id)
  have hβ : ContDiff ℝ ⊤ β :=
    contDiff_const.mul ((contDiff_const.sub contDiff_id).pow 4)
  have ha₀ : ContDiff ℝ ⊤ a₀ := Real.contDiff_cos.comp hβ
  have ha₂ : ContDiff ℝ ⊤ a₂ := Real.contDiff_sin.comp hβ
  have hb₀ : ContDiff ℝ ⊤ b₀ := Real.contDiff_cos.comp hα
  have hb₁ : ContDiff ℝ ⊤ b₁ := Real.contDiff_sin.comp hα
  have hcof : ∀ f : ℝ → ℝ, ContDiff ℝ ⊤ f → ContDiff ℝ ⊤ (fun t : ℝ => (f t : ℂ)) :=
    fun f hf => Complex.ofRealCLM.contDiff.comp hf
  fin_cases i
  · fin_cases r <;> fin_cases c
    · change ContDiffOn ℝ ⊤ (fun t => (a₀ t : ℂ) + ((0 : ℝ) : ℂ) * Complex.I) (Set.Icc 0 1)
      exact ((hcof _ ha₀).add (contDiff_const.mul contDiff_const)).contDiffOn
    · change ContDiffOn ℝ ⊤ (fun t => ((0 : ℝ) : ℂ) + (a₂ t : ℂ) * Complex.I) (Set.Icc 0 1)
      exact (contDiff_const.add ((hcof _ ha₂).mul contDiff_const)).contDiffOn
    · change ContDiffOn ℝ ⊤ (fun t => -((0 : ℝ) : ℂ) + (a₂ t : ℂ) * Complex.I) (Set.Icc 0 1)
      exact (contDiff_const.add ((hcof _ ha₂).mul contDiff_const)).contDiffOn
    · change ContDiffOn ℝ ⊤ (fun t => (a₀ t : ℂ) - ((0 : ℝ) : ℂ) * Complex.I) (Set.Icc 0 1)
      exact ((hcof _ ha₀).sub (contDiff_const.mul contDiff_const)).contDiffOn
  · fin_cases r <;> fin_cases c
    · change ContDiffOn ℝ ⊤ (fun t => (b₀ t : ℂ) + ((0 : ℝ) : ℂ) * Complex.I) (Set.Icc 0 1)
      exact ((hcof _ hb₀).add (contDiff_const.mul contDiff_const)).contDiffOn
    · change ContDiffOn ℝ ⊤ (fun t => (b₁ t : ℂ) + ((0 : ℝ) : ℂ) * Complex.I) (Set.Icc 0 1)
      exact ((hcof _ hb₁).add (contDiff_const.mul contDiff_const)).contDiffOn
    · change ContDiffOn ℝ ⊤ (fun t => -(b₁ t : ℂ) + ((0 : ℝ) : ℂ) * Complex.I) (Set.Icc 0 1)
      exact ((hcof _ hb₁).neg.add (contDiff_const.mul contDiff_const)).contDiffOn
    · change ContDiffOn ℝ ⊤ (fun t => (b₀ t : ℂ) - ((0 : ℝ) : ℂ) * Complex.I) (Set.Icc 0 1)
      exact ((hcof _ hb₀).sub (contDiff_const.mul contDiff_const)).contDiffOn

private lemma main_disproof : ¬ type_of% @OMA.S_mo_64133.main := by
  intro hmain
  let d : Fin 2 → ℤ := ![2, -1]
  have hd_sum : (∑ i : Fin 2, d i) ≠ 0 := by
    simp [d]
  rcases hmain 2 2 d hd_sum (fun i => γ i 0) γ (fun _ => rfl) γ_at_one γ_smooth with
    ⟨v, hv_cont, hv_eq⟩
  let w : ℝ → ℝ := fun t => ((v t : Matrix (Fin 2) (Fin 2) ℂ) 0 0).re
  have hw_cont : ContinuousOn w (Set.Icc 0 1) := by
    have hvM : ContinuousOn (fun t => (v t : Matrix (Fin 2) (Fin 2) ℂ)) (Set.Icc 0 1) :=
      continuous_subtype_val.comp_continuousOn hv_cont
    have h00 : ContinuousOn (fun t => (v t : Matrix (Fin 2) (Fin 2) ℂ) 0 0) (Set.Icc 0 1) :=
      (continuous_apply 0).comp_continuousOn ((continuous_apply 0).comp_continuousOn hvM)
    exact Complex.continuous_re.comp_continuousOn h00
  have hv_rearr : ∀ t ∈ Set.Icc (0 : ℝ) 1,
      v t * v t * γ 1 t = (γ 0 t)⁻¹ * v t := by
    intro t ht
    have hwm := hv_eq t ht
    rw [wordMap, List.ofFn_succ, List.ofFn_succ, List.ofFn_zero] at hwm
    simp only [d, Fin.succ_zero_eq_one, Matrix.cons_val_zero, Matrix.cons_val_one, Fin.isValue,
      zpow_two, zpow_neg_one, List.prod_cons, List.prod_nil, mul_one] at hwm
    calc
      v t * v t * γ 1 t = (γ 0 t)⁻¹ * (γ 0 t * (v t * v t) * (γ 1 t * (v t)⁻¹)) * v t := by group
      _ = (γ 0 t)⁻¹ * 1 * v t := by rw [hwm]
      _ = (γ 0 t)⁻¹ * v t := by group
  have hv_det : ∀ t ∈ Set.Icc (0 : ℝ) 1,
      (v t : Matrix (Fin 2) (Fin 2) ℂ).det = 1 := by
    intro t ht
    have hgrp := congrArg (fun g : U 2 => (g : Matrix (Fin 2) (Fin 2) ℂ)) (hv_rearr t ht)
    have hdet := congrArg Matrix.det hgrp
    have hcoe_inv : ((γ 0 t)⁻¹ : U 2) = star (γ 0 t : Matrix (Fin 2) (Fin 2) ℂ) := rfl
    have hdet_g0 : (γ 0 t : Matrix (Fin 2) (Fin 2) ℂ).det = 1 := by
      rw [γ0_val, qMat_det]
      dsimp [a₀, a₂]
      simp [Real.cos_sq_add_sin_sq]
    have hdet_g1 : (γ 1 t : Matrix (Fin 2) (Fin 2) ℂ).det = 1 := by
      rw [γ1_val, qMat_det]
      dsimp [b₀, b₁]
      simp [Real.cos_sq_add_sin_sq]
    have hdet_inv : (((γ 0 t)⁻¹ : U 2) : Matrix (Fin 2) (Fin 2) ℂ).det = 1 := by
      rw [hcoe_inv, Matrix.star_eq_conjTranspose, Matrix.det_conjTranspose, hdet_g0]
      simp
    have hmul_coe : ∀ g h : U 2, ((g * h : U 2) : Matrix (Fin 2) (Fin 2) ℂ) =
        (g : Matrix (Fin 2) (Fin 2) ℂ) * (h : Matrix (Fin 2) (Fin 2) ℂ) := fun _ _ => rfl
    simp only [hmul_coe, Matrix.det_mul, hdet_g1, hdet_inv, mul_one, one_mul] at hdet
    have hne : (v t : Matrix (Fin 2) (Fin 2) ℂ).det ≠ 0 := by
      have hu : (v t : Matrix (Fin 2) (Fin 2) ℂ) * star (v t : Matrix (Fin 2) (Fin 2) ℂ) = 1 :=
        (Matrix.mem_unitaryGroup_iff).1 (v t).2
      intro h0
      have hd0 := congrArg Matrix.det hu
      rw [Matrix.det_mul, Matrix.det_one, h0, zero_mul] at hd0
      exact zero_ne_one hd0
    exact mul_right_cancel₀ hne (by linear_combination hdet)
  have hv_cubic : ∀ t ∈ Set.Icc (0 : ℝ) 1, b₁ t ≠ 0 →
      4 * (w t) ^ 3 - 8 * a₀ t * b₀ t * (w t) ^ 2 +
        (4 * (a₀ t) ^ 2 + 4 * (b₀ t) ^ 2 - 3) * w t - a₀ t * b₀ t = 0 := by
    intro t ht hb₁
    rcases su2_repr (v t : Matrix (Fin 2) (Fin 2) ℂ) (v t).2 (hv_det t ht) with
      ⟨wt, xt, yt, zt, hnorm, hM, hw_eq⟩
    have hgrp := congrArg (fun g : U 2 => (g : Matrix (Fin 2) (Fin 2) ℂ)) (hv_rearr t ht)
    have hinv0 : (((γ 0 t)⁻¹ : U 2) : Matrix (Fin 2) (Fin 2) ℂ) = qMat (a₀ t) 0 (-a₂ t) 0 := by
      change star (qMat (a₀ t) 0 (a₂ t) 0) = qMat (a₀ t) 0 (-a₂ t) 0
      ext i j
      fin_cases i <;> fin_cases j <;> simp [qMat]
    have hmul_coe : ∀ g h : U 2, ((g * h : U 2) : Matrix (Fin 2) (Fin 2) ℂ) =
        (g : Matrix (Fin 2) (Fin 2) ℂ) * (h : Matrix (Fin 2) (Fin 2) ℂ) := fun _ _ => rfl
    simp only [hmul_coe, hM, γ1_val, hinv0] at hgrp
    have hc := poly_root_of_qMat hnorm (Real.cos_sq_add_sin_sq (β t))
      (Real.cos_sq_add_sin_sq (α t)) hb₁ hgrp
    dsimp only [w]
    rwa [← hw_eq]
  have hw1 : w 1 = 1 := by
    have h1 : v 1 = 1 := by
      have hre := hv_eq 1 (by simp)
      rw [wordMap, List.ofFn_succ, List.ofFn_succ, List.ofFn_zero] at hre
      simp only [d, Fin.succ_zero_eq_one, γ_at_one, Matrix.cons_val_zero, Matrix.cons_val_one,
        Fin.isValue, one_mul, zpow_two, zpow_neg_one, List.prod_cons, List.prod_nil, mul_one] at hre
      simpa [mul_assoc] using hre
    simp [w, h1]
  have hb₁_pos : ∀ t ∈ Set.Ico (0 : ℝ) 1, 0 < b₁ t := by
    intro t ht
    refine Real.sin_pos_of_pos_of_lt_pi ?_ ?_
    · dsimp [α]
      have hpi : 0 < Real.pi := Real.pi_pos
      nlinarith [ht.2]
    · dsimp [α]
      have hpi : 0 < Real.pi := Real.pi_pos
      nlinarith [ht.1]
  have hb₀_pos : ∀ t ∈ Set.Icc (0 : ℝ) 1, 0 < b₀ t := by
    intro t ht
    refine Real.cos_pos_of_mem_Ioo ⟨?_, ?_⟩
    · dsimp [α]
      have hpi : 0 < Real.pi := Real.pi_pos
      nlinarith [ht.2]
    · dsimp [α]
      have hpi : 0 < Real.pi := Real.pi_pos
      nlinarith [ht.1]
  have hw0_neg : w 0 ≤ 0 := by
    by_contra hpos
    push Not at hpos
    have hcubic := hv_cubic 0 (by simp) (hb₁_pos 0 (by norm_num)).ne'
    have ha₀_le : a₀ 0 ≤ -(Real.sqrt 3 / 2) := by
      dsimp [a₀, β]
      have hcos5 : Real.cos (5 * Real.pi / 6) = -(Real.sqrt 3 / 2) := by
        rw [show (5 * Real.pi / 6 : ℝ) = Real.pi - Real.pi / 6 by ring,
          Real.cos_pi_sub, Real.cos_pi_div_six]
      rw [← hcos5]
      refine Real.cos_le_cos_of_nonneg_of_le_pi ?_ ?_ ?_
      · have := Real.pi_pos; linarith
      · have := Real.pi_pos; linarith
      · have := Real.pi_pos; nlinarith
    have ha₀_sq : 3 ≤ 4 * (a₀ 0) ^ 2 := by
      have hsq : Real.sqrt 3 ^ 2 = 3 := Real.sq_sqrt (by norm_num)
      nlinarith [Real.sqrt_nonneg 3]
    have hb₀0 : 0 < b₀ 0 := hb₀_pos 0 (by simp)
    have ha₀0 : a₀ 0 < 0 := by
      have : 0 < Real.sqrt 3 := by positivity
      linarith
    have h1 : 0 ≤ 4 * w 0 ^ 3 := by positivity
    have h2 : 0 ≤ -8 * a₀ 0 * b₀ 0 * w 0 ^ 2 := by
      have : 0 ≤ -a₀ 0 * b₀ 0 := by nlinarith
      nlinarith [sq_nonneg (w 0)]
    have h3 : 0 ≤ (4 * a₀ 0 ^ 2 + 4 * b₀ 0 ^ 2 - 3) * w 0 := by
      have : 0 ≤ 4 * a₀ 0 ^ 2 + 4 * b₀ 0 ^ 2 - 3 := by nlinarith
      nlinarith
    have h4 : 0 < -(a₀ 0 * b₀ 0) := by nlinarith
    linarith
  let S : Set ℝ := {t ∈ Set.Icc (0 : ℝ) 1 | w t ≤ 0}
  have hS_ne : S.Nonempty := ⟨0, ⟨by simp, hw0_neg⟩⟩
  have hS_bdd : BddAbove S := ⟨1, fun _ hx => hx.1.2⟩
  have hS_closed : IsClosed S := by
    have hpre : ContinuousOn w (Set.Icc 0 1) := hw_cont
    exact hpre.preimage_isClosed_of_isClosed isClosed_Icc isClosed_Iic
  let t₀ := sSup S
  have ht₀_mem : t₀ ∈ S := hS_closed.csSup_mem hS_ne hS_bdd
  have ht₀_le1 : t₀ < 1 := by
    rcases eq_or_lt_of_le ht₀_mem.1.2 with h1 | hlt
    · have hw0 := ht₀_mem.2
      rw [h1, hw1] at hw0
      norm_num at hw0
    · exact hlt
  have hw_pos_right : ∀ t ∈ Set.Ioc t₀ 1, 0 < w t := by
    intro t ht
    by_contra hle
    push Not at hle
    have htS : t ∈ S := ⟨⟨le_trans ht₀_mem.1.1 ht.1.le, ht.2⟩, hle⟩
    exact (le_csSup hS_bdd htS).not_gt ht.1
  have hw_t₀ : w t₀ = 0 := by
    refine le_antisymm ht₀_mem.2 ?_
    by_contra hlt
    push Not at hlt
    rw [Metric.continuousOn_iff] at hw_cont
    rcases hw_cont t₀ ht₀_mem.1 (-w t₀) (by linarith) with ⟨δ, hδ, hdist⟩
    let t' := min 1 (t₀ + δ / 2)
    have ht'_gt : t₀ < t' := lt_min ht₀_le1 (by linarith)
    have ht'_Icc : t' ∈ Set.Icc (0 : ℝ) 1 := ⟨le_trans ht₀_mem.1.1 ht'_gt.le, min_le_left _ _⟩
    have ht'_dist : dist t' t₀ < δ := by
      rw [Real.dist_eq, abs_of_pos (sub_pos.2 ht'_gt)]
      have h1 : t' ≤ t₀ + δ / 2 := min_le_right _ _
      linarith
    have hw_dist := hdist t' ht'_Icc ht'_dist
    rw [Real.dist_eq, abs_lt] at hw_dist
    have hw_neg : w t' < 0 := by linarith
    have hw_pos := hw_pos_right t' ⟨ht'_gt, min_le_left _ _⟩
    linarith
  have ha₀_t₀ : a₀ t₀ = 0 := by
    have hc := hv_cubic t₀ ht₀_mem.1 (hb₁_pos t₀ ⟨ht₀_mem.1.1, ht₀_le1⟩).ne'
    rw [hw_t₀] at hc
    have hb0 := hb₀_pos t₀ ht₀_mem.1
    nlinarith
  have hβ_nonneg : ∀ t ∈ Set.Icc (0 : ℝ) 1, 0 ≤ β t ∧ β t < Real.pi := by
    intro t ht
    dsimp [β]
    have h1t : 0 ≤ 1 - t ∧ 1 - t ≤ 1 := ⟨by linarith [ht.2], by linarith [ht.1]⟩
    have hpow : 0 ≤ (1 - t) ^ 4 ∧ (1 - t) ^ 4 ≤ 1 :=
      ⟨pow_nonneg h1t.1 4, pow_le_one₀ h1t.1 h1t.2⟩
    have hpi := Real.pi_pos
    exact ⟨by nlinarith, by nlinarith⟩
  have hβ_t₀ : β t₀ = Real.pi / 2 := by
    have hrange := hβ_nonneg t₀ ht₀_mem.1
    by_contra hne
    rcases lt_or_gt_of_ne hne with hlt | hgt
    · have := Real.cos_pos_of_mem_Ioo ⟨by linarith, hlt⟩
      exact this.ne' ha₀_t₀
    · have hneg := Real.cos_neg_of_pi_div_two_lt_of_lt hgt (lt_trans hrange.2 (by linarith [Real.pi_pos]))
      exact hneg.ne ha₀_t₀
  have ht₀_lt_sixth : t₀ < 1 / 6 := by
    by_contra hge
    push Not at hge
    have h1t : 0 ≤ 1 - t₀ ∧ 1 - t₀ ≤ 5 / 6 := ⟨by linarith [ht₀_mem.1.2], by linarith⟩
    have hpow : (1 - t₀) ^ 4 ≤ (5 / 6 : ℝ) ^ 4 :=
      pow_le_pow_left₀ h1t.1 h1t.2 4
    have hβ_lt : β t₀ < Real.pi / 2 := by
      dsimp [β]
      have hpi := Real.pi_pos
      nlinarith
    linarith
  have hw_quarter : ∀ t ∈ Set.Ioc t₀ (1 / 6), 1 / 4 < w t := by
    intro t ht
    have ht_Icc : t ∈ Set.Icc (0 : ℝ) 1 := ⟨le_trans ht₀_mem.1.1 ht.1.le, by linarith [ht.2]⟩
    have ht_Ioc : t ∈ Set.Ioc t₀ 1 := ⟨ht.1, ht_Icc.2⟩
    have hwt_pos : 0 < w t := hw_pos_right t ht_Ioc
    have hb₁t : b₁ t ≠ 0 := (hb₁_pos t ⟨ht_Icc.1, by linarith [ht.2]⟩).ne'
    have hcubic := hv_cubic t ht_Icc hb₁t
    have ha₀_pos : 0 < a₀ t := by
      refine Real.cos_pos_of_mem_Ioo ⟨?_, ?_⟩
      · have h1 := (hβ_nonneg t ht_Icc).1
        have hpi := Real.pi_pos
        linarith
      · have hlt1 : 0 ≤ 1 - t ∧ 1 - t < 1 - t₀ := ⟨by linarith [ht_Icc.2], by linarith [ht.1]⟩
        have hpow : (1 - t) ^ 4 < (1 - t₀) ^ 4 := pow_lt_pow_left₀ hlt1.2 hlt1.1 (by norm_num)
        have hβ_lt : β t < β t₀ := by
          dsimp [β]
          have hpi := Real.pi_pos
          nlinarith
        linarith
    have ha₀_le : a₀ t ≤ 1 / 2 := by
      rw [← Real.cos_pi_div_three]
      dsimp [a₀, β]
      have h1t : 5 / 6 ≤ 1 - t := by linarith [ht.2]
      have hpow : (5 / 6 : ℝ) ^ 4 ≤ (1 - t) ^ 4 := pow_le_pow_left₀ (by norm_num) h1t 4
      have hpi := Real.pi_pos
      have hβ_ge : Real.pi / 3 ≤ (7 * Real.pi / 8) * (1 - t) ^ 4 := by nlinarith
      have hβ_le : (7 * Real.pi / 8) * (1 - t) ^ 4 ≤ Real.pi := by
        have := (hβ_nonneg t ht_Icc).2
        dsimp [β] at this
        linarith
      exact Real.cos_le_cos_of_nonneg_of_le_pi (by positivity) hβ_le hβ_ge
    have hb₀_pos_t : 0 < b₀ t := hb₀_pos t ht_Icc
    have hb₀_le : b₀ t ≤ 1 / 2 := by
      rw [← Real.cos_pi_div_three]
      dsimp [b₀, α]
      have hpi := Real.pi_pos
      refine Real.cos_le_cos_of_nonneg_of_le_pi (by positivity) ?_ ?_
      · nlinarith [ht_Icc.1]
      · nlinarith [ht.2]
    by_contra hle
    push Not at hle
    have hcoeff : 4 * (w t) ^ 2 + 4 * (a₀ t) ^ 2 + 4 * (b₀ t) ^ 2 - 3 ≤ -3 / 4 := by
      have h1 : (w t) ^ 2 ≤ (1 / 4 : ℝ) ^ 2 := by nlinarith
      have h2 : (a₀ t) ^ 2 ≤ (1 / 2 : ℝ) ^ 2 := by nlinarith
      have h3 : (b₀ t) ^ 2 ≤ (1 / 2 : ℝ) ^ 2 := by nlinarith
      linarith
    have hneg1 : w t * (4 * (w t) ^ 2 + 4 * (a₀ t) ^ 2 + 4 * (b₀ t) ^ 2 - 3) ≤ 0 := by
      nlinarith
    have hneg2 : 0 < a₀ t * b₀ t := mul_pos ha₀_pos hb₀_pos_t
    have hneg3 : 0 ≤ 8 * a₀ t * b₀ t * (w t) ^ 2 := by positivity
    linarith
  rw [Metric.continuousOn_iff] at hw_cont
  rcases hw_cont t₀ ht₀_mem.1 (1 / 8) (by norm_num) with ⟨δ, hδ, hdist⟩
  let t' := min (1 / 6 : ℝ) (t₀ + δ / 2)
  have ht'_gt : t₀ < t' := lt_min ht₀_lt_sixth (by linarith)
  have ht'_Ioc : t' ∈ Set.Ioc t₀ (1 / 6) := ⟨ht'_gt, min_le_left _ _⟩
  have ht'_Icc : t' ∈ Set.Icc (0 : ℝ) 1 := ⟨le_trans ht₀_mem.1.1 ht'_gt.le, by linarith [ht'_Ioc.2]⟩
  have ht'_dist : dist t' t₀ < δ := by
    rw [Real.dist_eq, abs_of_pos (sub_pos.2 ht'_gt)]
    have h1 : t' ≤ t₀ + δ / 2 := min_le_right _ _
    linarith
  have hw_dist := hdist t' ht'_Icc ht'_dist
  rw [Real.dist_eq, hw_t₀, sub_zero, abs_lt] at hw_dist
  have hw_gt := hw_quarter t' ht'_Ioc
  linarith

end OMA.P_mo_64133

/-- Disproof of `OMA.S_mo_64133.main`. -/
theorem OMA.disproof : ¬ (type_of% @OMA.S_mo_64133.main) := OMA.P_mo_64133.main_disproof
