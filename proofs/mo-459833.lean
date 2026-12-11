import OMAStatements.S_mo_459833

open Finset Matrix
open scoped Matrix

namespace OMA.S_mo_459833

/-- A nonzero combination of (n) real exponentials with distinct exponents
cannot vanish at (n) distinct points. -/
private theorem exp_sum_zeros (n : ℕ) (e a t : Fin n → ℝ)
    (he : Function.Injective e) (ht : StrictMono t)
    (hz : ∀ i, ∑ j, a j * Real.exp (e j * t i) = 0) : ∀ j, a j = 0 := by
  induction n with
  | zero => intro j; exact j.elim0
  | succ n ih =>
    let f (x : ℝ) := a 0 + ∑ j : Fin n, a j.succ * Real.exp ((e j.succ - e 0) * x)
    have hfz (i : Fin (n + 1)) : f (t i) = 0 := by
      have h : f (t i) = Real.exp (-(e 0 * t i)) * (∑ j, a j * Real.exp (e j * t i)) := by
        rw [Fin.sum_univ_succ, mul_add, Finset.mul_sum]
        unfold f
        congr 1
        · rw [mul_left_comm, ← Real.exp_add, neg_add_cancel, Real.exp_zero, mul_one]
        · apply Finset.sum_congr rfl
          intro j _
          rw [mul_left_comm, ← Real.exp_add]
          congr 2
          ring
      rw [h, hz, mul_zero]
    let d (x : ℝ) := ∑ j : Fin n,
      (a j.succ * (e j.succ - e 0)) * Real.exp ((e j.succ - e 0) * x)
    have hder (x : ℝ) : HasDerivAt f (d x) x := by
      have hterm (j : Fin n) : HasDerivAt
          (fun y => a j.succ * Real.exp ((e j.succ - e 0) * y))
          ((a j.succ * (e j.succ - e 0)) * Real.exp ((e j.succ - e 0) * x)) x := by
        have h := (((hasDerivAt_id' (x := x)).const_mul (e j.succ - e 0)).exp).const_mul (a j.succ)
        simpa only [one_mul, mul_one, mul_assoc, mul_comm, mul_left_comm] using h
      exact (HasDerivAt.fun_sum (u := Finset.univ) (fun j _ => hterm j)).const_add _
    have hc : Continuous f := continuous_iff_continuousAt.mpr fun x => (hder x).continuousAt
    have hroll (i : Fin n) : ∃ x ∈ Set.Ioo (t i.castSucc) (t i.succ), d x = 0 := by
      obtain ⟨x, hx, hdx⟩ := exists_deriv_eq_zero (ht (Fin.castSucc_lt_succ (i := i))) hc.continuousOn
        ((hfz _).trans (hfz _).symm)
      exact ⟨x, hx, (hder x).deriv.symm.trans hdx⟩
    choose u hu huz using hroll
    have huz' : ∀ j : Fin n, a j.succ * (e j.succ - e 0) = 0 :=
      ih (fun j => e j.succ - e 0) (fun j => a j.succ * (e j.succ - e 0)) u
        (fun i j hij => Fin.succ_injective _ (he (sub_left_inj.mp hij)))
        (fun i j hij => (hu i).2.trans_le
          ((ht.monotone (Fin.succ_le_castSucc_iff.mpr hij)).trans (hu j).1.le)) huz
    have ha (j : Fin n) : a j.succ = 0 :=
      (mul_eq_zero.mp (huz' j)).resolve_right (sub_ne_zero.mpr (he.ne (Fin.succ_ne_zero _)))
    intro j
    refine Fin.cases ?_ ha j
    simpa [f, ha] using hfz 0

private theorem exp_det_ne_zero {n : ℕ} (e t : Fin n → ℝ)
    (he : Function.Injective e) (ht : StrictMono t) :
    (Matrix.of fun i j => Real.exp (e j * t i)).det ≠ 0 := by
  intro h
  obtain ⟨a, ha, hAz⟩ := Matrix.exists_mulVec_eq_zero_iff.mpr h
  apply ha
  apply funext
  apply exp_sum_zeros n e a t he ht
  intro i
  have hi := congrFun hAz i
  simpa [Matrix.mulVec, dotProduct, mul_comm] using hi

private theorem exp_remainder (x : ℝ) (n : ℕ) :
    ‖Real.exp x - ∑ k : Fin n, x ^ (k : ℕ) / (k.val.factorial : ℝ)‖ ≤
      ‖x‖ ^ n * Real.exp ‖x‖ := by
  rw [Fin.sum_univ_eq_sum_range (fun k : ℕ => x ^ k / (k.factorial : ℝ))]
  exact_mod_cast Complex.norm_exp_sub_sum_le_norm_mul_exp (x : ℂ) n

private theorem matrix_det_bound {n : ℕ} (A : Matrix (Fin n) (Fin n) ℝ)
    (c : Fin n → ℝ) (hA : ∀ i j, ‖A i j‖ ≤ c j) :
    ‖A.det‖ ≤ (n.factorial : ℝ) * ∏ j, c j := by
  classical
  rw [Matrix.det_apply']
  refine (norm_sum_le _ _).trans ?_
  have hterm (σ : Equiv.Perm (Fin n)) :
      ‖((σ.sign : ℤ) : ℝ) * ∏ j, A (σ j) j‖ ≤ ∏ j, c j := by
    rw [norm_mul, norm_prod]
    have hsign : ‖((σ.sign : ℤ) : ℝ)‖ = 1 := by
      rcases Int.units_eq_one_or σ.sign with h | h <;> simp [h]
    rw [hsign, one_mul]
    exact Finset.prod_le_prod (fun _ _ => norm_nonneg _) (fun j _ => hA (σ j) j)
  have hcard : Fintype.card (Equiv.Perm (Fin n)) = n.factorial := by
    rw [← Nat.card_eq_fintype_card, Nat.card_perm, Nat.card_eq_fintype_card, Fintype.card_fin]
  simpa [hcard] using Finset.sum_le_sum
    (fun σ (_ : σ ∈ (Finset.univ : Finset (Equiv.Perm (Fin n)))) => hterm σ)

private theorem exp_det_upper {n : ℕ} (e : Fin n → ℝ) (he : Function.Injective e) :
    ∃ C : ℝ, 0 < C ∧ ∀ (t : Fin n → ℝ) (δ : ℝ), 0 ≤ δ → δ ≤ 1 →
      (∀ i, ‖t i‖ ≤ δ) →
      ‖(Matrix.of fun i j => Real.exp (e j * t i)).det‖ ≤
        C * δ ^ (∑ j : Fin n, j.val) := by
  classical
  -- Change columns so the first n Taylor coefficients form a diagonal matrix.
  let V := (Matrix.vandermonde e)ᵀ
  let W := V⁻¹
  have hV : V.det ≠ 0 := by
    dsimp [V]
    rw [Matrix.det_transpose]
    exact Matrix.det_vandermonde_ne_zero_iff.mpr he
  have hVW : V * W = 1 := V.mul_nonsing_inv (isUnit_iff_ne_zero.mpr hV)
  let D (j : Fin n) := ‖e j‖ ^ n * Real.exp ‖e j‖
  let B := 1 + ∑ i : Fin n, ∑ j : Fin n, D j * ‖W j i‖
  have hD (j : Fin n) : 0 ≤ D j := by dsimp [D]; positivity
  have hnon (i j : Fin n) : 0 ≤ D j * ‖W j i‖ := mul_nonneg (hD j) (norm_nonneg _)
  have hB : 0 < B := by
    exact add_pos_of_pos_of_nonneg zero_lt_one (sum_nonneg fun i _ => sum_nonneg fun j _ => hnon i j)
  refine ⟨(n.factorial : ℝ) * B ^ n * ‖V.det‖, by positivity, ?_⟩
  intro t δ hδ hδ1 ht
  let A : Matrix (Fin n) (Fin n) ℝ := Matrix.of fun i j => Real.exp (e j * t i)
  let T : Matrix (Fin n) (Fin n) ℝ := Matrix.of fun i k => t i ^ k.val / (k.val.factorial : ℝ)
  let R := A - T * V
  have herror (i j : Fin n) : ‖R i j‖ ≤ D j * δ ^ n := calc
    ‖R i j‖ = ‖Real.exp (e j * t i) -
        ∑ k : Fin n, (e j * t i) ^ k.val / (k.val.factorial : ℝ)‖ := by
      dsimp [R, A, T, V]
      rw [Matrix.mul_apply]
      congr 2
      apply Finset.sum_congr rfl
      intro k _
      rw [Matrix.of_apply, Matrix.transpose_apply, Matrix.vandermonde_apply, mul_pow]
      ring
    _ ≤ ‖e j * t i‖ ^ n * Real.exp ‖e j * t i‖ := exp_remainder _ _
    _ ≤ D j * δ ^ n := by
      rw [norm_mul, mul_pow]
      have hx : ‖e j‖ * ‖t i‖ ≤ ‖e j‖ := mul_le_of_le_one_right (norm_nonneg _) ((ht i).trans hδ1)
      calc
        ‖e j‖ ^ n * ‖t i‖ ^ n * Real.exp (‖e j‖ * ‖t i‖) ≤
            ‖e j‖ ^ n * δ ^ n * Real.exp ‖e j‖ := by
          gcongr
          exact ht i
        _ = _ := by dsimp [D]; ring
  have hAW : A * W = T + R * W := by
    dsimp [R]
    rw [Matrix.sub_mul, Matrix.mul_assoc, hVW, Matrix.mul_one]
    abel
  have hentry (i k : Fin n) : ‖(A * W) i k‖ ≤ B * δ ^ k.val := by
    have hT : ‖T i k‖ ≤ δ ^ k.val := by
      change ‖t i ^ k.val / (k.val.factorial : ℝ)‖ ≤ _
      rw [norm_div, norm_pow, Real.norm_natCast]
      exact (div_le_self (pow_nonneg (norm_nonneg _) _)
        (by exact_mod_cast Nat.factorial_pos k.val)).trans
        (pow_le_pow_left₀ (norm_nonneg _) (ht i) _)
    have hR : ‖(R * W) i k‖ ≤ (∑ j : Fin n, D j * ‖W j k‖) * δ ^ k.val := by
      rw [Matrix.mul_apply, Finset.sum_mul]
      refine (norm_sum_le _ _).trans (sum_le_sum fun j _ => ?_)
      rw [norm_mul, mul_right_comm (D j)]
      gcongr
      exact (herror i j).trans
        (mul_le_mul_of_nonneg_left (pow_le_pow_of_le_one hδ hδ1 k.isLt.le) (hD j))
    rw [hAW, Matrix.add_apply]
    refine (norm_add_le _ _).trans ((add_le_add hT hR).trans ?_)
    rw [← one_add_mul]
    have hb : (∑ j : Fin n, D j * ‖W j k‖) ≤ ∑ i : Fin n, ∑ j : Fin n, D j * ‖W j i‖ :=
      single_le_sum (f := fun i => ∑ j : Fin n, D j * ‖W j i‖)
        (fun i _ => sum_nonneg fun j _ => hnon i j) (mem_univ k)
    have hb' : 1 + (∑ j : Fin n, D j * ‖W j k‖) ≤ B := by
      dsimp only [B]
      gcongr
    exact mul_le_mul_of_nonneg_right hb' (pow_nonneg hδ _)
  have h := matrix_det_bound (A * W) (fun k => B * δ ^ k.val) hentry
  rw [Finset.prod_mul_distrib, Finset.prod_const, Finset.card_univ, Fintype.card_fin,
    Finset.prod_pow_eq_pow_sum] at h
  have hdet : (A * W).det * V.det = A.det := by
    rw [← Matrix.det_mul, Matrix.mul_assoc, V.nonsing_inv_mul (isUnit_iff_ne_zero.mpr hV), Matrix.mul_one]
  change ‖A.det‖ ≤ _
  rw [← hdet, norm_mul]
  calc
    _ ≤ ((n.factorial : ℝ) * (B ^ n * δ ^ (∑ j : Fin n, j.val))) * ‖V.det‖ :=
      mul_le_mul_of_nonneg_right h (norm_nonneg _)
    _ = _ := by ring

private theorem integer_det_ge_one {n : ℕ} (I : Matrix (Fin n) (Fin n) ℤ)
    (h : ((Int.castRingHom ℝ).mapMatrix I).det ≠ 0) :
    1 ≤ ‖((Int.castRingHom ℝ).mapMatrix I).det‖ := by
  rw [← RingHom.map_det] at h ⊢
  change ((I.det : ℤ) : ℝ) ≠ 0 at h
  change 1 ≤ |((I.det : ℤ) : ℝ)|
  have hI : I.det ≠ 0 := by exact_mod_cast h
  have hi : (1 : ℤ) ≤ |I.det| := by
    have := abs_pos.mpr hI
    omega
  exact_mod_cast hi

private theorem local_bound {n d : ℕ} (exps : Fin n → Fin (d + 1) × Fin (d + 1))
    (α : ℝ) (e : Fin n → ℝ) (he : ∀ j, e j = (exps j).1.val - α * (exps j).2.val)
    (he' : Function.Injective e) (C : ℝ) (hC : 0 < C)
    (hbound : ∀ (t : Fin n → ℝ) (δ : ℝ), 0 ≤ δ → δ ≤ 1 → (∀ i, ‖t i‖ ≤ δ) →
      ‖(Matrix.of fun i j => Real.exp (e j * t i)).det‖ ≤ C * δ ^ (∑ j : Fin n, j.val))
    (H M δ : ℝ) (hH : 1 ≤ H) (hM : 1 ≤ M) (hδ : 0 ≤ δ) (hδ1 : δ ≤ 1)
    (h m : Fin n → ℤ) (hbase mbase : ℤ)
    (hhb : 0 < (hbase : ℝ)) (hmb : 0 < (mbase : ℝ))
    (hhb' : (hbase : ℝ) ≤ 2 * H) (hmb' : (mbase : ℝ) ≤ 2 * M)
    (hh : ∀ i, 0 < (h i : ℝ)) (hm : ∀ i, 0 < (m i : ℝ))
    (hmon : StrictMono h)
    (heq : ∀ i, (m i : ℝ) * (h i : ℝ) ^ α = (mbase : ℝ) * (hbase : ℝ) ^ α)
    (hclose : ∀ i, ‖Real.log ((h i : ℝ) / (hbase : ℝ))‖ ≤ δ) :
    1 ≤ C * (4 * (H * M)) ^ (d * n) * δ ^ (∑ j : Fin n, j.val) := by
  let t (i : Fin n) := Real.log ((h i : ℝ) / (hbase : ℝ))
  let scale (j : Fin n) := (hbase : ℝ) ^ (exps j).1.val * (mbase : ℝ) ^ (exps j).2.val
  let A : Matrix (Fin n) (Fin n) ℝ := Matrix.of fun i j => Real.exp (e j * t i)
  -- The unscaled monomial matrix has integer entries.
  let I : Matrix (Fin n) (Fin n) ℤ := Matrix.of fun i j => h i ^ (exps j).1.val * m i ^ (exps j).2.val
  have ht : StrictMono t := by
    intro i j hij
    dsimp [t]
    exact Real.log_lt_log (div_pos (hh i) hhb)
      (div_lt_div_of_pos_right (by exact_mod_cast hmon hij) hhb)
  have hlog (i : Fin n) : Real.log ((m i : ℝ) / (mbase : ℝ)) = -α * t i := by
    have hq := congrArg Real.log (heq i)
    rw [Real.log_mul (hm i).ne' (Real.rpow_pos_of_pos (hh i) _).ne',
      Real.log_mul hmb.ne' (Real.rpow_pos_of_pos hhb _).ne', Real.log_rpow (hh i),
      Real.log_rpow hhb] at hq
    dsimp [t]
    rw [Real.log_div (hm i).ne' hmb.ne', Real.log_div (hh i).ne' hhb.ne']
    linarith only [hq]
  have hmat : (Int.castRingHom ℝ).mapMatrix I = A * Matrix.diagonal scale := by
    ext i j
    rw [Matrix.mul_diagonal]
    change ((h i ^ (exps j).1.val * m i ^ (exps j).2.val : ℤ) : ℝ) =
      Real.exp (e j * t i) * scale j
    have hex : e j * t i = (exps j).1.val * t i + (exps j).2.val *
        Real.log ((m i : ℝ) / (mbase : ℝ)) := by rw [he, hlog]; ring
    rw [hex, Real.exp_add, Real.exp_nat_mul, Real.exp_nat_mul,
      show Real.exp (t i) = (h i : ℝ) / hbase from Real.exp_log (div_pos (hh i) hhb),
      Real.exp_log (div_pos (hm i) hmb)]
    push_cast
    dsimp [scale]
    rw [mul_mul_mul_comm, ← mul_pow, ← mul_pow, div_mul_cancel₀ _ hhb.ne', div_mul_cancel₀ _ hmb.ne']
  have hscale_pos (j : Fin n) : 0 < scale j := by dsimp [scale]; positivity
  have hdet : ((Int.castRingHom ℝ).mapMatrix I).det ≠ 0 := by
    rw [hmat, Matrix.det_mul, Matrix.det_diagonal]
    exact mul_ne_zero (exp_det_ne_zero e t he' ht) (Finset.prod_ne_zero_iff.mpr fun j _ =>
      (hscale_pos j).ne')
  have hscale (j : Fin n) : ‖scale j‖ ≤ (4 * (H * M)) ^ d := by
    rw [Real.norm_of_nonneg (hscale_pos j).le]
    dsimp [scale]
    have hH' : 1 ≤ 2 * H := by linarith
    have hM' : 1 ≤ 2 * M := by linarith
    calc
      (hbase : ℝ) ^ (exps j).1.val * (mbase : ℝ) ^ (exps j).2.val ≤
          (2 * H) ^ (exps j).1.val * (2 * M) ^ (exps j).2.val := by gcongr
      _ ≤ (2 * H) ^ d * (2 * M) ^ d := by
        gcongr <;> exact Nat.le_of_lt_succ (Fin.isLt _)
      _ = _ := by rw [← mul_pow]; congr 1; ring
  have hprod : ‖∏ j, scale j‖ ≤ (4 * (H * M)) ^ (d * n) := by
    rw [norm_prod, pow_mul]
    simpa using Finset.prod_le_prod (f := fun j => ‖scale j‖)
      (g := fun _ => (4 * (H * M)) ^ d) (s := Finset.univ)
      (fun _ _ => norm_nonneg _) (fun j _ => hscale j)
  calc
    1 ≤ ‖((Int.castRingHom ℝ).mapMatrix I).det‖ := integer_det_ge_one I hdet
    _ = ‖A.det‖ * ‖∏ j, scale j‖ := by
      rw [hmat, Matrix.det_mul, Matrix.det_diagonal, norm_mul]
    _ ≤ (C * δ ^ (∑ j : Fin n, j.val)) * (4 * (H * M)) ^ (d * n) := by
      gcongr
      exact hbound t δ hδ hδ1 hclose
    _ = _ := by ring

private theorem exponent_injective {d : ℕ} {α : ℝ} (ha : Irrational α) :
    Function.Injective (fun z : Fin (d + 1) × Fin (d + 1) =>
      (z.1.val : ℝ) - α * (z.2.val : ℝ)) := by
  intro x y he
  by_cases h : x.2 = y.2
  · have hr : (x.1.val : ℝ) = y.1.val := by
      dsimp at he
      rw [h] at he
      linarith
    exact Prod.ext (Fin.ext (by exact_mod_cast hr)) h
  · exfalso
    have hne : (x.2.val : ℝ) - y.2.val ≠ 0 := sub_ne_zero.mpr (fun hh =>
      h (Fin.ext (by exact_mod_cast hh)))
    have hr : α = ((x.1.val : ℝ) - y.1.val) / ((x.2.val : ℝ) - y.2.val) := by
      apply (eq_div_iff hne).2
      dsimp at he
      linarith
    apply ha
    refine ⟨((x.1.val : ℚ) - y.1.val) / ((x.2.val : ℚ) - y.2.val), ?_⟩
    push_cast
    exact hr.symm

private theorem small_bound {ε C H M : ℝ} (hε : 0 < ε) (hC : 0 < C) (hH : 1 ≤ H) (hM : 1 ≤ M)
    {s q : ℕ} (hs : 1 ≤ s) (hr : (q : ℝ) ≤ ε * s) :
    let K := 1 + C * 4 ^ q
    let δ := (K * (H * M) ^ ε)⁻¹
    0 < δ ∧ δ ≤ 1 ∧ C * (4 * (H * M)) ^ q * δ ^ s < 1 := by
  dsimp only
  let K := 1 + C * 4 ^ q
  let V := (H * M) ^ ε
  have hHM : 1 ≤ H * M := one_le_mul_of_one_le_of_one_le hH hM
  have hV : 1 ≤ V := Real.one_le_rpow hHM hε.le
  have hK : 1 ≤ K := by
    dsimp [K]
    linarith only [show 0 ≤ C * 4 ^ q by positivity]
  have hKV : 1 ≤ K * V := one_le_mul_of_one_le_of_one_le hK hV
  have hKVp : 0 < K * V := zero_lt_one.trans_le hKV
  refine ⟨inv_pos.mpr hKVp, inv_le_one_of_one_le₀ hKV, ?_⟩
  change C * (4 * (H * M)) ^ q * ((K * V)⁻¹) ^ s < 1
  rw [inv_pow, ← div_eq_mul_inv]
  apply (div_lt_one (pow_pos hKVp _)).2
  have hp : (H * M) ^ q ≤ V ^ s := by
    dsimp only [V]
    rw [← Real.rpow_mul_natCast (by positivity : 0 ≤ H * M), ← Real.rpow_natCast]
    exact Real.rpow_le_rpow_of_exponent_le hHM hr
  have hmul : C * 4 ^ q < K ^ s :=
    (by dsimp [K]; linarith : C * 4 ^ q < K).trans_le
      (by simpa using pow_le_pow_right₀ hK hs)
  rw [mul_pow (4 : ℝ) (H * M), mul_pow K V, ← mul_assoc]
  exact mul_lt_mul_of_lt_of_le_of_nonneg_of_pos hmul hp (by positivity) (by positivity)

end OMA.S_mo_459833

open OMA.S_mo_459833

set_option maxHeartbeats 800000 in
theorem OMA.solution : type_of% @OMA.S_mo_459833.main := by
  classical
  intro α _ hir ε hε
  obtain ⟨d, hd⟩ := exists_nat_gt (2 / ε)
  let n := (d + 1) ^ 2
  let s := ∑ j : Fin n, j.val
  have hn : 1 ≤ n := pow_pos (show 0 < d + 1 by omega) 2
  have hd₂ : 2 < (d : ℝ) * ε := (div_lt_iff₀ hε).mp hd
  have hdpos : 0 < (d : ℝ) := by nlinarith
  have hdN : 1 ≤ d := by exact_mod_cast hdpos
  have hs2 : s * 2 = n * (n - 1) := by
    dsimp [s]
    rw [Fin.sum_univ_eq_sum_range (fun x : ℕ => x), Finset.sum_range_id_mul_two]
  have hs : 1 ≤ s := by
    have hn2 : 2 ≤ n := by dsimp [n]; nlinarith
    nlinarith [Nat.sub_add_cancel hn]
  have hineq : ((d * n : ℕ) : ℝ) ≤ ε * (s : ℝ) := by
    have hn' : (d : ℝ) ^ 2 ≤ (n : ℝ) - 1 := by
      dsimp [n]
      push_cast
      nlinarith
    have hmid : 2 * (d : ℝ) ≤ ε * ((n : ℝ) - 1) := calc
      2 * (d : ℝ) ≤ ((d : ℝ) * ε) * d := mul_le_mul_of_nonneg_right hd₂.le hdpos.le
      _ = ε * (d : ℝ) ^ 2 := by ring
      _ ≤ _ := mul_le_mul_of_nonneg_left hn' hε.le
    have hs2' : (s : ℝ) * 2 = (n : ℝ) * ((n : ℝ) - 1) := by
      exact_mod_cast (show (s : ℝ) * (2 : ℕ) = (n : ℝ) * ((n - 1 : ℕ) : ℝ) by exact_mod_cast hs2)
    push_cast
    nlinarith only [mul_le_mul_of_nonneg_right hmid (Nat.cast_nonneg n), congrArg (ε * ·) hs2']
  let enum : Fin n ≃ Fin (d + 1) × Fin (d + 1) :=
    (Fintype.equivFinOfCardEq (by simp [n, pow_two])).symm
  let e (j : Fin n) : ℝ := (enum j).1.val - α * (enum j).2.val
  have he : Function.Injective e := (exponent_injective hir).comp enum.injective
  obtain ⟨C, hC, hbound⟩ := exp_det_upper e he
  let K : ℝ := 1 + C * 4 ^ (d * n)
  refine ⟨(n : ℝ) * (K + 1), ?_⟩
  intro H M hH hM h₀ m₀ _ _ _ _
  let V := (H * M) ^ ε
  let δ := (K * V)⁻¹
  obtain ⟨hδ, hδ1, hsmall⟩ := small_bound hε hC hH hM hs hineq
  have hHpos : 0 < H := zero_lt_one.trans_le hH
  have hMpos : 0 < M := zero_lt_one.trans_le hM
  let S : Set (ℤ × ℤ) := {p |
    H ≤ p.1 ∧ (p.1 : ℝ) ≤ 2 * H ∧ M ≤ p.2 ∧ (p.2 : ℝ) ≤ 2 * M ∧
    (p.2 : ℝ) * (p.1 : ℝ) ^ α = (m₀ : ℝ) * (h₀ : ℝ) ^ α}
  have hfinite : S.Finite := by
    apply ((Set.finite_Icc (a := (0 : ℤ)) (b := ⌈2 * H⌉)).prod
      (Set.finite_Icc (a := (0 : ℤ)) (b := ⌈2 * M⌉))).subset
    rintro ⟨a, b⟩ ⟨ha, ha', hb, hb', _⟩
    exact ⟨⟨by exact_mod_cast (hHpos.le.trans ha),
      by exact_mod_cast ha'.trans (Int.le_ceil _)⟩, ⟨by exact_mod_cast (hMpos.le.trans hb), by exact_mod_cast hb'.trans (Int.le_ceil _)⟩⟩
  let Z := hfinite.toFinset.image Prod.fst
  have hcard : count α H M h₀ m₀ = Z.card := by
    unfold count
    change S.ncard = Z.card
    rw [← hfinite.coe_toFinset, Set.ncard_coe_finset]
    dsimp [Z]
    symm
    apply Finset.card_image_of_injOn
    intro a ha b hb hab
    have hsa : a ∈ S := hfinite.mem_toFinset.mp ha
    have hsb : b ∈ S := hfinite.mem_toFinset.mp hb
    obtain ⟨ha0, _, _, _, hae⟩ := hsa
    obtain ⟨_, _, _, _, hbe⟩ := hsb
    apply Prod.ext hab
    rw [← hab] at hbe
    exact_mod_cast mul_right_cancel₀ (Real.rpow_pos_of_pos (hHpos.trans_le ha0) _).ne'
      (hae.trans hbe.symm)
  have hprop (a : ℤ) (ha : a ∈ Z) :
      ∃ b : ℤ, H ≤ a ∧ (a : ℝ) ≤ 2 * H ∧ M ≤ b ∧ (b : ℝ) ≤ 2 * M ∧
        (b : ℝ) * (a : ℝ) ^ α = (m₀ : ℝ) * (h₀ : ℝ) ^ α := by
    obtain ⟨⟨a', b⟩, hp, hEq⟩ := Finset.mem_image.mp ha
    change a' = a at hEq
    subst a'
    exact ⟨b, hfinite.mem_toFinset.mp hp⟩
  let loc (a : ℤ) := Real.log ((a : ℝ) / H)
  -- Each interval of width δ in the log coordinate contains fewer than n solutions.
  let bucket (a : ℤ) := ⌊loc a / δ⌋₊
  let buckets := Finset.range (⌊1 / δ⌋₊ + 1)
  have hloc (a : ℤ) (ha : a ∈ Z) : 0 ≤ loc a ∧ loc a ≤ 1 := by
    obtain ⟨_, ha, ha', _⟩ := hprop a ha
    have hb : 1 ≤ (a : ℝ) / H := (le_div_iff₀ hHpos).mpr (by simpa using ha)
    have hu : (a : ℝ) / H ≤ 2 := (div_le_iff₀ hHpos).mpr ha'
    exact ⟨Real.log_nonneg hb, ((Real.log_le_log (zero_lt_one.trans_le hb) hu).trans
      (Real.log_two_lt_d9.le.trans (by norm_num)))⟩
  have hmaps (a : ℤ) (ha : a ∈ Z) : bucket a ∈ buckets := by
    apply Finset.mem_range.2
    exact Nat.lt_succ_of_le (Nat.floor_mono (div_le_div_of_nonneg_right (hloc a ha).2 hδ.le))
  have hbin_le (j : ℕ) : (Z.filter (fun a => bucket a = j)).card ≤ n := by
    by_contra! hbig
    let F := Z.filter (fun a => bucket a = j)
    change n < F.card at hbig
    let a := F.orderEmbOfCardLe hbig.le
    have ha_mem (i : Fin n) : a i ∈ F := F.orderEmbOfCardLe_mem _ i
    have haZ (i : Fin n) : a i ∈ Z := (Finset.mem_filter.mp (ha_mem i)).1
    choose b ha hb ha' hb' heq using fun i : Fin n => hprop (a i) (haZ i)
    let : NeZero n := ⟨by omega⟩
    have hpos (i : Fin n) : 0 < (a i : ℝ) := hHpos.trans_le (ha i)
    have hbpos (i : Fin n) : 0 < (b i : ℝ) := hMpos.trans_le (ha' i)
    have hbucket (i : Fin n) : (j : ℝ) * δ ≤ loc (a i) ∧ loc (a i) < ((j : ℝ) + 1) * δ := by
      have hj : bucket (a i) = j := (Finset.mem_filter.mp (ha_mem i)).2
      have hlo := Nat.floor_le (div_nonneg (hloc _ (haZ i)).1 hδ.le)
      have hhi := Nat.lt_floor_add_one (loc (a i) / δ)
      change (bucket (a i) : ℝ) ≤ loc (a i) / δ at hlo
      change loc (a i) / δ < (bucket (a i) : ℝ) + 1 at hhi
      rw [hj] at hlo hhi
      exact ⟨(le_div_iff₀ hδ).mp hlo, (div_lt_iff₀ hδ).mp hhi⟩
    have hclose (i : Fin n) : ‖Real.log ((a i : ℝ) / (a 0 : ℝ))‖ ≤ δ := by
      have hh : Real.log ((a i : ℝ) / (a 0 : ℝ)) = loc (a i) - loc (a 0) := by
        dsimp [loc]
        rw [Real.log_div (hpos i).ne' (hpos 0).ne', Real.log_div (hpos i).ne' hHpos.ne',
          Real.log_div (hpos 0).ne' hHpos.ne']
        ring
      rw [hh, Real.norm_eq_abs]
      exact abs_le.mpr ⟨by linarith [(hbucket i).1, (hbucket 0).2],
        by linarith [(hbucket i).2, (hbucket 0).1]⟩
    have hlower := local_bound enum α e (fun _ => rfl) he C hC hbound H M δ hH hM hδ.le hδ1
      a b (a 0) (b 0) (hpos 0) (hbpos 0) (hb 0) (hb' 0) hpos hbpos
      a.strictMono (fun i => (heq i).trans (heq 0).symm) hclose
    exact (not_lt_of_ge hlower) hsmall
  have hsum : Z.card ≤ buckets.card * n := calc
    Z.card = ∑ j ∈ buckets, (Z.filter (fun a => bucket a = j)).card :=
      Finset.card_eq_sum_card_fiberwise hmaps
    _ ≤ ∑ _ ∈ buckets, n := Finset.sum_le_sum (fun j _ => hbin_le j)
    _ = _ := by simp
  rw [hcard]
  have hcardb : (buckets.card : ℝ) ≤ K * V + 1 := by
    dsimp [buckets]
    rw [Finset.card_range, Nat.cast_add, Nat.cast_one]
    have hh := Nat.floor_le (by positivity : 0 ≤ 1 / δ)
    have hfloor : (⌊1 / δ⌋₊ : ℝ) ≤ K * V := by simpa [δ, one_div] using hh
    gcongr
  have hV : 1 ≤ V := Real.one_le_rpow (one_le_mul_of_one_le_of_one_le hH hM) hε.le
  calc
    (Z.card : ℝ) ≤ (buckets.card : ℝ) * n := by exact_mod_cast hsum
    _ ≤ (K * V + 1) * n := mul_le_mul_of_nonneg_right hcardb (Nat.cast_nonneg _)
    _ ≤ (n : ℝ) * (K + 1) * V := by
      calc
        (K * V + 1) * n ≤ (K * V + V) * n :=
          mul_le_mul_of_nonneg_right (by gcongr) (Nat.cast_nonneg _)
        _ = _ := by ring
