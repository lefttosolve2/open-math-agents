import OMAStatements.S_mo_335027

open scoped Matrix.Norms.L2Operator

namespace OMA.S_mo_335027

private noncomputable def root (s : ℝ) (k : ℕ) : ℂ :=
  Complex.exp (Complex.I * ((k : ℝ) * s : ℝ))

private lemma root_succ (s : ℝ) (k : ℕ) :
    root s (k + 1) = root s k * Complex.exp (Complex.I * (s : ℂ)) := by
  rw [root, root, ← Complex.exp_add]
  congr 1
  push_cast
  ring

private lemma root_norm (s : ℝ) (k : ℕ) : ‖root s k‖ = 1 :=
  Complex.norm_exp_I_mul_ofReal _

private lemma diag_unitary {n : ℕ} (v : Fin n → ℂ) (h : ∀ i, ‖v i‖ = 1) :
    Matrix.diagonal v ∈ Matrix.unitaryGroup (Fin n) ℂ := by
  rw [Matrix.mem_unitaryGroup_iff, Matrix.star_eq_conjTranspose, Matrix.diagonal_conjTranspose,
    Matrix.diagonal_mul_diagonal, ← Matrix.diagonal_one]
  apply congrArg Matrix.diagonal
  funext i
  change v i * star (v i) = 1
  rw [show star (v i) = (starRingEnd ℂ) (v i) by rfl, Complex.mul_conj,
    Complex.normSq_eq_norm_sq, h]
  norm_num

private lemma step_of_small_logdiff {s : ℝ} (hs : 0 ≤ s) (hsπ : s ≤ Real.pi)
    {z : ℂ} (hz : Complex.exp z = Complex.exp (Complex.I * (s : ℂ)))
    (hnorm : ‖z‖ < Real.pi) : z.im = s := by
  obtain ⟨m, hm⟩ := Complex.exp_eq_exp_iff_exists_int.mp hz
  have him : z.im = s + (m : ℝ) * (2 * Real.pi) := by
    have h := congrArg Complex.im hm
    simpa [Complex.mul_im, Complex.mul_re] using h
  have hb := abs_lt.mp ((Complex.abs_im_le_norm z).trans_lt hnorm)
  rcases lt_trichotomy m 0 with hneg | rfl | hpos
  · have hm' : (m : ℝ) ≤ -1 := by exact_mod_cast (show m ≤ -1 by omega)
    have hbad := mul_le_mul_of_nonneg_right hm' (by positivity : 0 ≤ 2 * Real.pi)
    linarith [hb.1]
  · simpa using him
  · have hm' : (1 : ℝ) ≤ m := by exact_mod_cast (show 1 ≤ m by omega)
    have hbad := mul_le_mul_of_nonneg_right hm' (by positivity : 0 ≤ 2 * Real.pi)
    linarith [hb.2, Real.pi_pos]

end OMA.S_mo_335027

open OMA.S_mo_335027 in
theorem OMA.solution : type_of% @OMA.S_mo_335027.main := by
  intro C hC δ hδ
  let ε := min δ (Real.pi / C) / 2
  have hε : 0 < ε := half_pos (lt_min hδ (div_pos Real.pi_pos hC))
  have hεδ : ε < δ := by
    have hm := min_le_left δ (Real.pi / C)
    dsimp [ε]
    linarith
  have hCε : C * ε < Real.pi := by
    have hm := min_le_right δ (Real.pi / C)
    have h' : ε < Real.pi / C := by
      have := div_pos Real.pi_pos hC
      dsimp [ε]
      linarith
    simpa [mul_comm] using (lt_div_iff₀ hC).mp h'
  obtain ⟨n, hn⟩ := exists_nat_gt (2 * Real.pi / ε + 2)
  have hn' : (2 : ℝ) ≤ n := by linarith [div_pos (by positivity : 0 < 2 * Real.pi) hε]
  have hn2 : 2 ≤ n := by exact_mod_cast hn'
  have hn0 : 0 < (n : ℝ) := by linarith
  let s := 2 * Real.pi / n
  have hs : 0 < s := div_pos (by positivity) hn0
  have hsπ : s ≤ Real.pi := (div_le_iff₀ hn0).mpr <| by
    nlinarith [mul_le_mul_of_nonneg_left hn' Real.pi_pos.le]
  have hsε : s < ε := by
    apply (div_lt_iff₀ hn0).mpr
    have hlarge : 2 * Real.pi / ε < (n : ℝ) := by linarith only [hn]
    simpa [mul_comm] using (div_lt_iff₀ hε).mp hlarge
  have hperiod : root s n = root s 0 := by
    have hns : (n : ℝ) * s = 2 * Real.pi := by dsimp [s]; field_simp
    rw [root, root, hns]
    simp only [Nat.cast_zero, zero_mul, Complex.ofReal_zero, mul_zero, Complex.exp_zero]
    rw [mul_comm, Complex.ofReal_mul, Complex.ofReal_ofNat, Complex.exp_two_pi_mul_I]
  let u : Fin n → ℂ := fun i => root s i.val
  let v : Fin n → ℂ := fun i => root s (i.val + 1)
  have hrange : Set.range u = Set.range v := by
    apply Set.Subset.antisymm
    · rintro _ ⟨i, rfl⟩
      by_cases hi : i.val = 0
      · refine ⟨⟨n - 1, by omega⟩, ?_⟩
        change root s (n - 1 + 1) = root s i.val
        rw [hi, show n - 1 + 1 = n by omega, hperiod]
      · refine ⟨⟨i.val - 1, by omega⟩, ?_⟩
        change root s (i.val - 1 + 1) = root s i.val
        rw [show i.val - 1 + 1 = i.val by omega]
    · rintro _ ⟨i, rfl⟩
      by_cases hi : i.val + 1 < n
      · exact ⟨⟨i.val + 1, hi⟩, rfl⟩
      · refine ⟨⟨0, by omega⟩, ?_⟩
        change root s 0 = root s (i.val + 1)
        rw [show i.val + 1 = n by have := i.isLt; omega, hperiod]
  have hdist : ‖Matrix.diagonal u - Matrix.diagonal v‖ < ε := by
    rw [Matrix.diagonal_sub, Matrix.l2_opNorm_diagonal]
    apply lt_of_le_of_lt ((pi_norm_le_iff_of_nonneg hs.le).mpr ?_) hsε
    intro i
    change ‖root s i.val - root s (i.val + 1)‖ ≤ s
    rw [root_succ]
    nth_rw 1 [← mul_one (root s i.val)]
    rw [← mul_sub, norm_mul, root_norm, one_mul, norm_sub_rev]
    simpa [Real.norm_of_nonneg hs.le] using
      (Real.norm_exp_I_mul_ofReal_sub_one_le (x := s))
  refine ⟨ε, n, u, v, hε, hεδ, by omega, diag_unitary u (fun _ => root_norm _ _),
    diag_unitary v (fun _ => root_norm _ _), hrange, hdist, ?_⟩
  intro L hL
  apply hCε.le.trans
  rw [Matrix.diagonal_sub, Matrix.l2_opNorm_diagonal]
  by_contra! hsmall
  have hstep (k : ℕ) (hk : k < n) :
      (L (root s (k + 1))).im - (L (root s k)).im = s := by
    have hku : root s k ∈ Set.range u := ⟨⟨k, hk⟩, rfl⟩
    have hkv : root s (k + 1) ∈ Set.range u :=
      hrange.symm ▸ (show root s (k + 1) ∈ Set.range v from ⟨⟨k, hk⟩, rfl⟩)
    have hnorm : ‖L (root s (k + 1)) - L (root s k)‖ < Real.pi := by
      rw [norm_sub_rev]
      exact (norm_le_pi_norm _ (⟨k, hk⟩ : Fin n)).trans_lt hsmall
    have he : Complex.exp (L (root s (k + 1)) - L (root s k)) =
        Complex.exp (Complex.I * (s : ℂ)) := by
      rw [Complex.exp_sub, hL _ hku, hL _ hkv, div_eq_iff (show root s k ≠ 0 from Complex.exp_ne_zero _), root_succ,
        mul_comm]
    exact step_of_small_logdiff hs.le hsπ he hnorm
  have hsum (k : ℕ) (hk : k ≤ n) :
      (L (root s k)).im = (L (root s 0)).im + k * s := by
    induction k with
    | zero => simp
    | succ k ih =>
      have h := hstep k (by omega)
      rw [Nat.cast_succ]
      linarith only [h, ih (by omega)]
  have hfinal := hsum n le_rfl
  rw [hperiod] at hfinal
  exact (ne_of_gt (mul_pos hn0 hs)) (by linarith only [hfinal])
