import OMAStatements.S_arxiv_2510_01696

open OMA.S_arxiv_2510_01696
open scoped Matrix.Norms.L2Operator

private theorem near_integer_quarter (m : ℕ) (δ : ℝ) (h₀ : 0 ≤ δ) (h₁ : δ < 1/2) :
    near ((m : ℝ) + δ) = m := by
  have hf : ⌊(m : ℝ) + δ⌋ = (m : ℤ) := by
    apply Int.floor_eq_iff.mpr
    push_cast
    constructor <;> linarith
  unfold near
  rw [hf, if_pos]
  left
  push_cast
  linarith

private theorem fl_at_power (p t : ℕ) : fl p ((2 : ℝ)^t) = (2 : ℝ)^t := by
  have pos : (0 : ℝ) < 2^t := by positivity
  have logeq : Int.log 2 ((2 : ℝ)^t) = t := by
    simpa using (Int.log_zpow (R := ℝ) (b := 2) (by decide) (t : ℤ))
  have posp : (0 : ℝ) < 2^p := by positivity
  have exactm := near_integer_quarter (2^p) 0 (by norm_num) (by norm_num)
  simp at exactm
  simp only [fl, if_neg pos.ne', abs_of_pos pos, logeq, zpow_natCast]
  rw [show (2 : ℝ)^t / (2^t / 2^p) = 2^p by field_simp, exactm]
  push_cast
  field_simp

private theorem fl_small_add (p : ℕ) : fl p (1 + (2 : ℝ)^(p+2)) = 2^(p+2) := by
  let q := (2 : ℝ)^(p+2)
  have hq : 1 < q := by dsimp [q]; exact one_lt_pow₀ (by norm_num) (by omega)
  have pos : 0 < 1 + q := by linarith
  have logeq : Int.log 2 (1 + q) = (p+2 : ℕ) := by
    apply le_antisymm
    · have := (Int.lt_zpow_iff_log_lt (b := 2) (x := ((p+2 : ℕ) : ℤ) + 1)
          (by decide) pos).mp (by
        change 1 + q < (2 : ℝ)^(((p+2 : ℕ) : ℤ)+1)
        rw [zpow_add₀ (by norm_num : (2 : ℝ) ≠ 0), zpow_one, zpow_natCast]
        change 1 + q < q * 2
        linarith)
      omega
    · apply (Int.zpow_le_iff_le_log (by decide : 1 < 2) pos).mp
      change (2 : ℝ) ^ ((p+2 : ℕ) : ℤ) ≤ 1+q
      rw [zpow_natCast]
      change q ≤ 1+q
      linarith
  change fl p (1+q) = q
  simp only [fl, if_neg pos.ne', abs_of_pos pos, logeq, zpow_natCast]
  have scale : (2 : ℝ)^(p+2) / 2^p = 4 := by rw [pow_add]; field_simp; ring
  rw [scale]
  have hm := near_integer_quarter (2^p) (1/4) (by norm_num) (by norm_num)
  push_cast at hm
  rw [show (1 + q)/4 = (2 : ℝ)^p + 1/4 by dsimp [q]; rw [pow_add]; ring, hm]
  dsimp [q]
  push_cast
  rw [pow_add]
  ring

theorem OMA.disproof : ¬ (type_of% @OMA.S_arxiv_2510_01696.main) := by
  intro h
  obtain ⟨C, d, _, h⟩ := h 1 le_rfl
  obtain ⟨γ, hγ, _, h⟩ := h 1 (by decide)
  obtain ⟨t, ht⟩ := exists_nat_gt γ⁻¹
  let p := t+1
  let q := (2 : ℝ)^(p+2)
  have hq : 0 < q := by dsimp [q]; positivity
  have ho : fl p 1 = 1 := by simpa using fl_at_power p 0
  have hz : fl p 0 = 0 := by simp [fl]
  have hpq : fl p q = q := fl_at_power p (p+2)
  have hsucc : fl p (1+q) = q := fl_small_add p
  have hsmall : unitRoundoff p ≤ γ := by
    have large : (t : ℝ) < (2 : ℝ)^(p+1) := by
      exact_mod_cast (lt_trans (show t < p+1 by dsimp [p]; omega) (Nat.lt_two_pow_self))
    exact (inv_le_comm₀ (by positivity) hγ).mpr (le_of_lt (lt_trans ht large))
  let A : Mat 1 := 1
  let e : Vec 1 := fun _ => 1
  let v : Vec 1 := fun _ => q
  have Aone (i j : Fin 1) : A i j = 1 := by rw [Subsingleton.elim j i]; simp [A]
  have Bdiag : updated A e v = Matrix.diagonal (fun _ : Fin 1 => 1+q) := by
    ext i j
    rw [Subsingleton.elim j i]
    simp [updated, e, v, A]
  have Bunit : IsUnit (updated A e v).det := by
    rw [Matrix.det_eq_elem_of_subsingleton _ (0 : Fin 1), Bdiag]
    simp [isUnit_iff_ne_zero, ne_of_gt (show 0 < 1+q by linarith)]
  have Bcond : spectralCond (updated A e v) = 1 := by
    rw [Bdiag, spectralCond, Matrix.inv_subsingleton]
    simp [Matrix.l2_opNorm_diagonal, Ring.inverse_eq_inv, Real.norm_eq_abs, abs_of_pos (show 0 < 1+q by linarith), ne_of_gt (show 0 < 1+q by linarith)]
  have hs (r : Vec 1) : backward (1 * unitRoundoff p) A r r := by
    refine ⟨0, ?_, by simp [A]⟩
    simp [A, unitRoundoff] <;> positivity
  obtain ⟨_, k, D, _, eq⟩ := h p A e v e id (by dsimp [p]; omega)
    (by intro i j; rw [Aone]; exact ho) (fun _ => ⟨ho, hpq, ho⟩)
    (by simp [A]) Bunit (by rw [Bcond]; simpa [A, spectralCond] using hsmall)
    (fun r hR => ⟨hR, hs r⟩)
  have dr (w x : Vec 1) : dot p w x = fl p (0 + fl p (w 0 * x 0)) := by rfl
  have corr : correction p v e e = 0 := by
    funext i
    simp [correction, beta, dr, v, e, ho, hpq, hsucc, hq.ne', hz]
  have frozen (k : ℕ) : iterateSM p A e v e id k = 0 := by
    induction k with
    | zero => exact corr
    | succ k ih =>
      simp only [iterateSM, ih, id_eq]
      have res : (fun i => fl p (fl p (e i - dot p (A i) 0) - fl p (dot p v 0 * e i))) = e := by
        funext i
        simp [dr, e, hz, ho]
      rw [res, corr]
      funext i
      simp [hz]
  rw [frozen] at eq
  have := congrFun eq 0
  simpa [e] using this
