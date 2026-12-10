import OMAStatements.S_mo_202933

open OMA.S_mo_202933

/-- the explicit joint distribution -/
noncomputable def Pm : Fin 2 → Fin 2 → ℝ := ![![12/25, 4/25], ![4/25, 5/25]]

/-- the normalising function -/
noncomputable def Nn (r : ℝ) : ℝ := ((16/25 : ℝ) * (9:ℝ) ^ r + (9/25 : ℝ) * (16:ℝ) ^ r) ^ (1 / r)

lemma A_pos (r : ℝ) : 0 < (16/25 : ℝ) * (9:ℝ) ^ r + (9/25 : ℝ) * (16:ℝ) ^ r := by positivity

lemma Nn_pos (r : ℝ) : 0 < Nn r := by
  unfold Nn
  exact Real.rpow_pos_of_pos (A_pos r) _

lemma sum_form (s p : ℝ) :
    (16/25 : ℝ) * |(-9 * s)| ^ p + (9/25 : ℝ) * |16 * s| ^ p
      = |s| ^ p * ((16/25 : ℝ) * (9:ℝ) ^ p + (9/25 : ℝ) * (16:ℝ) ^ p) := by
  have h1 : |(-9 * s)| = 9 * |s| := by
    rw [abs_mul, abs_neg, abs_of_pos (by norm_num : (0:ℝ) < 9)]
  have h2 : |16 * s| = 16 * |s| := by
    rw [abs_mul, abs_of_pos (by norm_num : (0:ℝ) < 16)]
  rw [h1, h2, Real.mul_rpow (by norm_num) (abs_nonneg s), Real.mul_rpow (by norm_num) (abs_nonneg s)]
  ring

lemma pn_form (s p : ℝ) (hp : 0 < p) :
    ((16/25 : ℝ) * |(-9 * s)| ^ p + (9/25 : ℝ) * |16 * s| ^ p) ^ (1 / p) = |s| * Nn p := by
  rw [sum_form s p, Real.mul_rpow (Real.rpow_nonneg (abs_nonneg s) _) (A_pos p).le,
    ← Real.rpow_mul (abs_nonneg s)]
  unfold Nn
  rw [mul_one_div_cancel hp.ne', Real.rpow_one]

lemma sx (F : Fin 2 → ℝ) : ∑ x, (∑ y, Pm x y) * F x = 16/25 * F 0 + 9/25 * F 1 := by
  simp only [Fin.sum_univ_two, Pm, Matrix.cons_val_zero, Matrix.cons_val_one]
  ring

lemma sy (F : Fin 2 → ℝ) : ∑ y, (∑ x, Pm x y) * F y = 16/25 * F 0 + 9/25 * F 1 := by
  simp only [Fin.sum_univ_two, Pm, Matrix.cons_val_zero, Matrix.cons_val_one]
  ring

lemma pnx (f : Fin 2 → ℝ) (p : ℝ) :
    pnorm (fun x => ∑ y, Pm x y) f p = (16/25 * |f 0| ^ p + 9/25 * |f 1| ^ p) ^ (1 / p) := by
  unfold pnorm
  congr 1
  exact sx (fun x => |f x| ^ p)

lemma pny (f : Fin 2 → ℝ) (p : ℝ) :
    pnorm (fun y => ∑ x, Pm x y) f p = (16/25 * |f 0| ^ p + 9/25 * |f 1| ^ p) ^ (1 / p) := by
  unfold pnorm
  congr 1
  exact sy (fun x => |f x| ^ p)

lemma vec_form (f : Fin 2 → ℝ) (h : (16/25 : ℝ) * f 0 + 9/25 * f 1 = 0) :
    f = ![-9 * (f 1 / 16), 16 * (f 1 / 16)] := by
  funext i
  fin_cases i
  · simp; linarith
  · simp; ring

lemma cross (f g : Fin 2 → ℝ) :
    ∑ x, ∑ y, Pm x y * f x * g y
      = 12/25 * f 0 * g 0 + 4/25 * f 0 * g 1 + 4/25 * f 1 * g 0 + 5/25 * f 1 * g 1 := by
  simp only [Fin.sum_univ_two, Pm, Matrix.cons_val_zero, Matrix.cons_val_one]
  ring

lemma mem_form (p : ℝ) (hp : 1 < p) (s t : ℝ) (hs : s ≠ 0) (ht : t ≠ 0) :
    (44 * s * t) / ((|s| * Nn p) * (|t| * Nn (p / (p - 1)))) ∈
    {r : ℝ | ∃ (f g : Fin 2 → ℝ),
    ∑ x, (∑ y, Pm x y) * f x = 0 ∧ ∑ y, (∑ x, Pm x y) * g y = 0 ∧
    pnorm (fun x => ∑ y, Pm x y) f p ≠ 0 ∧ pnorm (fun y => ∑ x, Pm x y) g (p / (p - 1)) ≠ 0 ∧
    r = (∑ x, ∑ y, Pm x y * f x * g y) /
      (pnorm (fun x => ∑ y, Pm x y) f p * pnorm (fun y => ∑ x, Pm x y) g (p / (p - 1)))} := by
  have hq : 0 < p / (p - 1) := div_pos (by linarith) (by linarith)
  have hp0 : 0 < p := by linarith
  refine ⟨![-9 * s, 16 * s], ![-9 * t, 16 * t], ?_, ?_, ?_, ?_, ?_⟩
  · rw [sx]; simp; ring
  · rw [sy]; simp; ring
  · rw [pnx]
    simp only [Matrix.cons_val_zero, Matrix.cons_val_one]
    rw [pn_form s p hp0]
    exact mul_ne_zero (abs_ne_zero.mpr hs) (Nn_pos p).ne'
  · rw [pny]
    simp only [Matrix.cons_val_zero, Matrix.cons_val_one]
    rw [pn_form t _ hq]
    exact mul_ne_zero (abs_ne_zero.mpr ht) (Nn_pos _).ne'
  · rw [pnx, pny, cross]
    simp only [Matrix.cons_val_zero, Matrix.cons_val_one]
    rw [pn_form s p hp0, pn_form t _ hq]
    congr 1
    ring

lemma rho_eq (p : ℝ) (hp : 1 < p) : rho Pm p = 44 / (Nn p * Nn (p / (p - 1))) := by
  have hq : 0 < p / (p - 1) := div_pos (by linarith) (by linarith)
  have hp0 : 0 < p := by linarith
  unfold rho
  apply IsGreatest.csSup_eq
  constructor
  · have := mem_form p hp 1 1 one_ne_zero one_ne_zero
    simpa using this
  · rintro r ⟨f, g, hf, hg, hnf, hng, rfl⟩
    rw [sx] at hf
    rw [sy] at hg
    have hf' := vec_form f hf
    have hg' := vec_form g hg
    set s := f 1 / 16 with hs
    set t := g 1 / 16 with ht
    have e1 : pnorm (fun x => ∑ y, Pm x y) f p = |s| * Nn p := by
      rw [pnx, hf']
      simp only [Matrix.cons_val_zero, Matrix.cons_val_one]
      exact pn_form s p hp0
    have e2 : pnorm (fun y => ∑ x, Pm x y) g (p / (p - 1)) = |t| * Nn (p / (p - 1)) := by
      rw [pny, hg']
      simp only [Matrix.cons_val_zero, Matrix.cons_val_one]
      exact pn_form t _ hq
    rw [e1] at hnf
    rw [e2] at hng
    rw [e1, e2]
    have hs0 : s ≠ 0 := by
      intro h0; apply hnf; rw [h0]; simp
    have ht0 : t ≠ 0 := by
      intro h0; apply hng; rw [h0]; simp
    rw [cross, hf', hg']
    simp only [Matrix.cons_val_zero, Matrix.cons_val_one]
    have hN1 := Nn_pos p
    have hN2 := Nn_pos (p / (p - 1))
    have ha : 0 < |s| := abs_pos.mpr hs0
    have hb : 0 < |t| := abs_pos.mpr ht0
    have key : 12/25 * (-9 * s) * (-9 * t) + 4/25 * (-9 * s) * (16 * t) + 4/25 * (16 * s) * (-9 * t)
        + 5/25 * (16 * s) * (16 * t) = 44 * (s * t) := by ring
    rw [key, div_le_div_iff₀ (by positivity) (by positivity)]
    have : s * t ≤ |s| * |t| := by rw [← abs_mul]; exact le_abs_self _
    nlinarith [mul_pos hN1 hN2, mul_pos ha hb]

lemma A3 : (16/25 : ℝ) * (9:ℝ) ^ (3:ℝ) + (9/25 : ℝ) * (16:ℝ) ^ (3:ℝ) = 48528/25 := by
  rw [show (3:ℝ) = ((3:ℕ):ℝ) by norm_num, Real.rpow_natCast, Real.rpow_natCast]
  norm_num

lemma A32 : (16/25 : ℝ) * (9:ℝ) ^ (3/2:ℝ) + (9/25 : ℝ) * (16:ℝ) ^ (3/2:ℝ) = 1008/25 := by
  have h9 : (9:ℝ) ^ (3/2:ℝ) = 27 := by
    rw [show (9:ℝ) = 3 ^ (2:ℝ) by rw [Real.rpow_two]; norm_num, ← Real.rpow_mul (by norm_num),
      show (2:ℝ) * (3/2) = ((3:ℕ):ℝ) by norm_num, Real.rpow_natCast]
    norm_num
  have h16 : (16:ℝ) ^ (3/2:ℝ) = 64 := by
    rw [show (16:ℝ) = 4 ^ (2:ℝ) by rw [Real.rpow_two]; norm_num, ← Real.rpow_mul (by norm_num),
      show (2:ℝ) * (3/2) = ((3:ℕ):ℝ) by norm_num, Real.rpow_natCast]
    norm_num
  rw [h9, h16]
  norm_num

lemma A2 : (16/25 : ℝ) * (9:ℝ) ^ (2:ℝ) + (9/25 : ℝ) * (16:ℝ) ^ (2:ℝ) = 12 ^ 2 := by
  rw [Real.rpow_two, Real.rpow_two]
  norm_num

lemma Nn_two : Nn 2 = 12 := by
  unfold Nn
  rw [A2, ← Real.rpow_natCast, ← Real.rpow_mul (by norm_num)]
  norm_num

lemma Nn_three_cube : Nn 3 ^ 3 = 48528 / 25 := by
  unfold Nn
  rw [A3]
  have := Real.rpow_inv_natCast_pow (x := (48528 / 25 : ℝ)) (n := 3) (by norm_num) (by norm_num)
  rw [show (1:ℝ) / 3 = ((3:ℕ):ℝ)⁻¹ by norm_num]
  exact this

lemma Nn_three_half_cube : Nn (3/2) ^ 3 = (1008 / 25) ^ 2 := by
  unfold Nn
  rw [A32, ← Real.rpow_natCast, ← Real.rpow_mul (by norm_num)]
  rw [show (1 / (3 / 2 : ℝ)) * ((3:ℕ):ℝ) = ((2:ℕ):ℝ) by norm_num, Real.rpow_natCast]

lemma prod_gt : (144 : ℝ) < Nn 3 * Nn (3/2) := by
  have h1 := Nn_pos 3
  have h2 := Nn_pos (3/2)
  by_contra h
  push Not at h
  have h3 : (Nn 3 * Nn (3/2)) ^ 3 ≤ 144 ^ 3 := pow_le_pow_left₀ (by positivity) h 3
  rw [mul_pow, Nn_three_cube, Nn_three_half_cube] at h3
  norm_num at h3

theorem OMA.solution : type_of% @OMA.S_mo_202933.main := by
  refine ⟨Pm, ?_, ?_, ?_, ?_⟩
  · intro x y
    fin_cases x <;> fin_cases y <;> simp [Pm] <;> norm_num
  · simp [Pm, Fin.sum_univ_two]; norm_num
  · intro hm
    have h := hm (show (2:ℝ) ∈ Set.Ioi 1 by norm_num) (show (3:ℝ) ∈ Set.Ioi 1 by norm_num)
      (by norm_num)
    rw [rho_eq 2 (by norm_num), rho_eq 3 (by norm_num)] at h
    rw [show (2:ℝ) / (2 - 1) = 2 by norm_num, show (3:ℝ) / (3 - 1) = 3/2 by norm_num,
      Nn_two] at h
    have h1 := prod_gt
    have h2 := Nn_pos 3
    have h3 := Nn_pos (3/2)
    rw [div_le_div_iff₀ (by positivity) (by positivity)] at h
    nlinarith
  · intro hm
    have h := hm (show (3/2:ℝ) ∈ Set.Ioi 1 by norm_num) (show (2:ℝ) ∈ Set.Ioi 1 by norm_num)
      (by norm_num)
    rw [rho_eq (3/2) (by norm_num), rho_eq 2 (by norm_num)] at h
    rw [show (2:ℝ) / (2 - 1) = 2 by norm_num, show (3/2:ℝ) / (3/2 - 1) = 3 by norm_num,
      Nn_two] at h
    have h1 := prod_gt
    have h2 := Nn_pos 3
    have h3 := Nn_pos (3/2)
    rw [div_le_div_iff₀ (by positivity) (by positivity)] at h
    nlinarith
