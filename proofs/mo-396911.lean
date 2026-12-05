import OMAStatements.S_mo_396911

namespace OMA.P_mo_396911

private def sgn (x : Bool) : ℝ := if x then 1 else -1

private lemma sgn_sq (x : Bool) : (sgn x) ^ 2 = 1 := by
  cases x <;> norm_num [sgn]

private def yVec (m : ℕ) (b : Bool) (s : Fin m → Bool) (i : Bool × Fin m) : ℝ :=
  if i.1 = b then sgn (s i.2) else 0

private noncomputable def wVec (m : ℕ) (i : Bool × Fin m) : ℝ :=
  if i.1 = false then (Real.sqrt m)⁻¹ else 0

private def finSuccEquiv (m : ℕ) : (Fin (m + 1) → Bool) ≃ Bool × (Fin m → Bool) where
  toFun s := (s 0, fun j => s j.succ)
  invFun p := Fin.cons p.1 p.2
  left_inv s := by
    ext i
    refine Fin.cases ?_ (fun _ => ?_) i
    · simp
    · simp
  right_inv p := by
    ext
    · simp
    · rfl

private lemma finSuccEquiv_symm_apply (m : ℕ) (p : Bool × (Fin m → Bool)) :
    (finSuccEquiv m).symm p = Fin.cons p.1 p.2 := rfl

private lemma sum_prod_fin_bool {m : ℕ} (f : Fin m → Bool → ℝ) :
    (∑ s : Fin m → Bool, ∏ j : Fin m, f j (s j)) =
      ∏ j : Fin m, (f j false + f j true) := by
  induction m with
  | zero =>
    simp
  | succ m ih =>
    have hbij : (∑ s : Fin (m + 1) → Bool, ∏ j : Fin (m + 1), f j (s j)) =
        ∑ p : Bool × (Fin m → Bool), f 0 p.1 * ∏ j : Fin m, f j.succ (p.2 j) := by
      refine Fintype.sum_equiv (finSuccEquiv m) _ _ fun s => ?_
      rw [Fin.prod_univ_succ]
      rfl
    rw [hbij, Fintype.sum_prod_type]
    have hpull : ∀ b : Bool, (∑ s : Fin m → Bool, f 0 b * ∏ j : Fin m, f j.succ (s j)) =
        f 0 b * ∑ s : Fin m → Bool, ∏ j : Fin m, f j.succ (s j) := fun b => by
      rw [Finset.mul_sum]
    simp_rw [hpull, ih (fun j b => f j.succ b), Fintype.sum_bool]
    rw [Fin.prod_univ_succ, add_comm (f 0 true * _), ← add_mul]

private lemma sum_sgn_coord {m : ℕ} (j : Fin m) :
    (∑ s : Fin m → Bool, sgn (s j)) = 0 := by
  let flip : (Fin m → Bool) → (Fin m → Bool) := fun s => Function.update s j (!s j)
  have hflip_inv : Function.Involutive flip := by
    intro s
    ext k
    by_cases hk : k = j
    · subst hk; simp [flip]
    · simp [flip, hk]
  have hsum : (∑ s : Fin m → Bool, sgn (s j)) =
      ∑ s : Fin m → Bool, sgn (flip s j) :=
    (Fintype.sum_bijective flip hflip_inv.bijective _ _ fun _ => rfl).symm
  have hneg : (∑ s : Fin m → Bool, sgn (flip s j)) =
      - ∑ s : Fin m → Bool, sgn (s j) := by
    rw [← Finset.sum_neg_distrib]
    refine Finset.sum_congr rfl fun s _ => ?_
    simp only [flip, Function.update_self]
    cases s j <;> norm_num [sgn]
  linarith

private lemma aux_deriv_h (x : ℝ) :
    HasDerivAt (fun t : ℝ => t * (Real.exp t + Real.exp (-t)) - (Real.exp t - Real.exp (-t)))
      (x * (Real.exp x - Real.exp (-x))) x := by
  have hneg : HasDerivAt (fun t : ℝ => Real.exp (-t)) (Real.exp (-x) * (-1)) x :=
    (hasDerivAt_neg x).exp
  have h1 : HasDerivAt (fun t : ℝ => Real.exp t + Real.exp (-t))
      (Real.exp x + Real.exp (-x) * (-1)) x :=
    (Real.hasDerivAt_exp x).fun_add hneg
  have h2 : HasDerivAt (fun t : ℝ => t * (Real.exp t + Real.exp (-t)))
      (1 * (Real.exp x + Real.exp (-x)) + x * (Real.exp x + Real.exp (-x) * (-1))) x :=
    (hasDerivAt_id x).fun_mul h1
  have h3 : HasDerivAt (fun t : ℝ => Real.exp t - Real.exp (-t))
      (Real.exp x - Real.exp (-x) * (-1)) x :=
    (Real.hasDerivAt_exp x).fun_sub hneg
  exact (h2.fun_sub h3).congr_deriv (by ring)

private lemma aux_h_nonneg {x : ℝ} (hx : 0 ≤ x) :
    0 ≤ x * (Real.exp x + Real.exp (-x)) - (Real.exp x - Real.exp (-x)) := by
  let h : ℝ → ℝ := fun t => t * (Real.exp t + Real.exp (-t)) - (Real.exp t - Real.exp (-t))
  have hmono : MonotoneOn h (Set.Ici 0) := by
    refine monotoneOn_of_deriv_nonneg (convex_Ici 0) ?_ ?_ ?_
    · exact fun t _ => (aux_deriv_h t).continuousAt.continuousWithinAt
    · exact fun t _ => (aux_deriv_h t).differentiableAt.differentiableWithinAt
    · intro t ht
      rw [interior_Ici] at ht
      rw [(aux_deriv_h t).deriv]
      have ht0 : 0 ≤ t := le_of_lt ht
      have hexp : Real.exp (-t) ≤ Real.exp t := Real.exp_le_exp.mpr (by linarith)
      exact mul_nonneg ht0 (sub_nonneg.mpr hexp)
  have h0 : h 0 = 0 := by simp [h]
  simpa [h, h0] using hmono (Set.mem_Ici.mpr le_rfl) hx hx

private lemma aux_deriv_g (x : ℝ) :
    HasDerivAt (fun t : ℝ => Real.exp (-t ^ 2 / 2) * ((Real.exp t + Real.exp (-t)) / 2))
      (-(Real.exp (-x ^ 2 / 2) / 2 *
        (x * (Real.exp x + Real.exp (-x)) - (Real.exp x - Real.exp (-x))))) x := by
  have he1 : HasDerivAt (fun t : ℝ => -t ^ 2 / 2) ((-(2 * x ^ (2 - 1))) / 2) x :=
    ((hasDerivAt_pow 2 x).fun_neg).div_const 2
  have he2 : HasDerivAt (fun t : ℝ => Real.exp (-t ^ 2 / 2))
      (Real.exp (-x ^ 2 / 2) * ((-(2 * x ^ (2 - 1))) / 2)) x :=
    he1.exp
  have hneg : HasDerivAt (fun t : ℝ => Real.exp (-t)) (Real.exp (-x) * (-1)) x :=
    (hasDerivAt_neg x).exp
  have he3 : HasDerivAt (fun t : ℝ => (Real.exp t + Real.exp (-t)) / 2)
      ((Real.exp x + Real.exp (-x) * (-1)) / 2) x :=
    ((Real.hasDerivAt_exp x).fun_add hneg).div_const 2
  exact (he2.fun_mul he3).congr_deriv (by ring)

private lemma cosh_half_le_exp_half_sq (x : ℝ) :
    (Real.exp x + Real.exp (-x)) / 2 ≤ Real.exp (x ^ 2 / 2) := by
  let g : ℝ → ℝ := fun t => Real.exp (-t ^ 2 / 2) * ((Real.exp t + Real.exp (-t)) / 2)
  have hle_nonneg : ∀ y : ℝ, 0 ≤ y → g y ≤ 1 := by
    intro y hy
    have hanti : AntitoneOn g (Set.Ici 0) := by
      refine antitoneOn_of_deriv_nonpos (convex_Ici 0) ?_ ?_ ?_
      · exact fun t _ => (aux_deriv_g t).continuousAt.continuousWithinAt
      · exact fun t _ => (aux_deriv_g t).differentiableAt.differentiableWithinAt
      · intro t ht
        rw [interior_Ici] at ht
        rw [(aux_deriv_g t).deriv]
        have hpos : 0 ≤ Real.exp (-t ^ 2 / 2) / 2 := by positivity
        exact neg_nonpos.mpr (mul_nonneg hpos (aux_h_nonneg (le_of_lt ht)))
    have hg0 : g 0 = 1 := by simp [g]
    simpa [g, hg0] using hanti (Set.mem_Ici.mpr le_rfl) hy hy
  have hg_all : g x ≤ 1 := by
    rcases le_total 0 x with hx | hx
    · exact hle_nonneg x hx
    · have hsym : g x = g (-x) := by
        simp only [g, neg_sq, neg_neg, add_comm]
      rw [hsym]
      exact hle_nonneg (-x) (neg_nonneg.mpr hx)
  have hexp_pos : 0 < Real.exp (x ^ 2 / 2) := Real.exp_pos _
  have hmul := mul_le_mul_of_nonneg_left hg_all (le_of_lt hexp_pos)
  have hcancel : Real.exp (x ^ 2 / 2) * g x = (Real.exp x + Real.exp (-x)) / 2 := by
    simp only [g]
    rw [← mul_assoc, ← Real.exp_add]
    have hzero : x ^ 2 / 2 + -x ^ 2 / 2 = 0 := by ring
    rw [hzero, Real.exp_zero, one_mul]
  linarith

private lemma yVec_sq_sum {m : ℕ} (b : Bool) (s : Fin m → Bool) :
    (∑ i : Bool × Fin m, (yVec m b s i) ^ 2) = (m : ℝ) := by
  rw [Fintype.sum_prod_type, Fintype.sum_bool]
  cases b
  · simp [yVec, sgn_sq]
  · simp [yVec, sgn_sq]

private lemma yVec_mean_zero {m : ℕ} (i : Bool × Fin m) :
    OMA.S_mo_396911.mean (fun b s => yVec m b s i) = 0 := by
  simp only [OMA.S_mo_396911.mean, yVec]
  cases hi : i.1
  · have hsum : (∑ s : Fin m → Bool, sgn (s i.2)) = 0 := sum_sgn_coord i.2
    simp [hsum]
  · have hsum : (∑ s : Fin m → Bool, sgn (s i.2)) = 0 := sum_sgn_coord i.2
    simp [hsum]

private lemma yVec_sq_mean_false {m : ℕ} (_hm : 0 < m) (j : Fin m) :
    OMA.S_mo_396911.mean (fun b' s' => (yVec m b' s' (false, j)) ^ 2) = (1 / 2 : ℝ) := by
  simp only [OMA.S_mo_396911.mean, yVec]
  simp only [Bool.false_eq_true, ↓reduceIte, sgn_sq,
    Finset.sum_const, Finset.card_univ, Fintype.card_fun, Fintype.card_fin, Fintype.card_bool,
    nsmul_eq_mul]
  have h2m : (2 : ℝ) ^ m ≠ 0 := pow_ne_zero m (by norm_num)
  field_simp [h2m]
  norm_num

private lemma yVec_subGaussian {m : ℕ} (v : Bool × Fin m → ℝ) (t : ℝ) :
    OMA.S_mo_396911.mean (fun b s => Real.exp (t * ∑ i, v i * yVec m b s i)) ≤
      Real.exp (t ^ 2 * (∑ i, (v i) ^ 2) / 2) := by
  have hblock : ∀ b : Bool,
      (∑ s : Fin m → Bool, Real.exp (t * ∑ i : Bool × Fin m, v i * yVec m b s i)) / (2 : ℝ) ^ m ≤
        Real.exp (t ^ 2 * (∑ i : Bool × Fin m, (v i) ^ 2) / 2) := by
    intro b
    have hinner : ∀ s : Fin m → Bool,
        (t * ∑ i : Bool × Fin m, v i * yVec m b s i) =
          ∑ j : Fin m, (t * v (b, j)) * sgn (s j) := by
      intro s
      rw [Fintype.sum_prod_type, Fintype.sum_bool]
      cases b
      · simp only [yVec, Bool.true_eq_false, ↓reduceIte, mul_zero, Finset.sum_const_zero, zero_add,
          Finset.mul_sum]
        refine Finset.sum_congr rfl fun j _ => by ring
      · simp only [yVec, Bool.false_eq_true, ↓reduceIte, mul_zero, Finset.sum_const_zero, add_zero,
          Finset.mul_sum]
        refine Finset.sum_congr rfl fun j _ => by ring
    have hexp_prod : (∑ s : Fin m → Bool, Real.exp (t * ∑ i, v i * yVec m b s i)) =
        ∏ j : Fin m, (Real.exp (t * v (b, j)) + Real.exp (-(t * v (b, j)))) := by
      have h1 : ∀ s : Fin m → Bool, Real.exp (t * ∑ i, v i * yVec m b s i) =
          ∏ j : Fin m, Real.exp ((t * v (b, j)) * sgn (s j)) := by
        intro s
        rw [hinner s, Real.exp_sum]
      simp_rw [h1]
      rw [sum_prod_fin_bool (fun j c => Real.exp ((t * v (b, j)) * sgn c))]
      refine Finset.prod_congr rfl fun j _ => ?_
      simp [sgn, add_comm]
    have h2m_prod : ((2 : ℝ) ^ m)⁻¹ = ∏ _j : Fin m, (2 : ℝ)⁻¹ := by
      simp
    rw [div_eq_mul_inv, hexp_prod, h2m_prod, ← Finset.prod_mul_distrib]
    have hprod_le :
        (∏ j : Fin m, (Real.exp (t * v (b, j)) + Real.exp (-(t * v (b, j)))) * (2 : ℝ)⁻¹) ≤
          ∏ j : Fin m, Real.exp ((t * v (b, j)) ^ 2 / 2) := by
      refine Finset.prod_le_prod (fun j _ => by positivity) (fun j _ => ?_)
      rw [← div_eq_mul_inv]
      exact cosh_half_le_exp_half_sq (t * v (b, j))
    refine hprod_le.trans ?_
    rw [← Real.exp_sum, Real.exp_le_exp]
    have hsum_sq : (∑ j : Fin m, (t * v (b, j)) ^ 2 / 2) =
        t ^ 2 * (∑ j : Fin m, (v (b, j)) ^ 2) / 2 := by
      rw [← Finset.sum_div, Finset.mul_sum]
      congr 1
      refine Finset.sum_congr rfl fun j _ => by ring
    rw [hsum_sq]
    have hle_sum : (∑ j : Fin m, (v (b, j)) ^ 2) ≤ ∑ i : Bool × Fin m, (v i) ^ 2 := by
      rw [Fintype.sum_prod_type, Fintype.sum_bool]
      cases b
      · exact le_add_of_nonneg_left (Finset.sum_nonneg fun _ _ => sq_nonneg _)
      · exact le_add_of_nonneg_right (Finset.sum_nonneg fun _ _ => sq_nonneg _)
    have ht2 : 0 ≤ t ^ 2 / 2 := by positivity
    nlinarith
  have hfalse := hblock false
  have htrue := hblock true
  have h2m : (0 : ℝ) < (2 : ℝ) ^ m := by positivity
  simp only [OMA.S_mo_396911.mean]
  have hdiv :
      ((∑ s : Fin m → Bool, Real.exp (t * ∑ i, v i * yVec m false s i)) +
        ∑ s : Fin m → Bool, Real.exp (t * ∑ i, v i * yVec m true s i)) / (2 * 2 ^ m) =
      (((∑ s : Fin m → Bool, Real.exp (t * ∑ i, v i * yVec m false s i)) / 2 ^ m) +
        ((∑ s : Fin m → Bool, Real.exp (t * ∑ i, v i * yVec m true s i)) / 2 ^ m)) / 2 := by
    field_simp
  rw [hdiv]
  linarith

end OMA.P_mo_396911

theorem OMA.solution : type_of% @OMA.S_mo_396911.main := by
  intro K hK
  let N : ℕ := Nat.ceil (4 * K)
  let m : ℕ := N * N + 1
  have hm_pos : 0 < m := Nat.succ_pos _
  have hm_real_pos : (0 : ℝ) < m := by exact_mod_cast hm_pos
  refine ⟨m, hm_pos, OMA.P_mo_396911.yVec m, OMA.P_mo_396911.wVec m, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · intro i
    simp only [OMA.P_mo_396911.wVec]
    split_ifs <;> positivity
  · rw [Fintype.sum_prod_type, Fintype.sum_bool]
    simp only [OMA.P_mo_396911.wVec, Bool.true_eq_false, ↓reduceIte, ne_eq, OfNat.ofNat_ne_zero,
      not_false_eq_true, zero_pow, Finset.sum_const_zero, zero_add, inv_pow,
      Real.sq_sqrt (Nat.cast_nonneg m), Finset.sum_const, Finset.card_univ, Fintype.card_fin,
      nsmul_eq_mul]
    exact mul_inv_cancel₀ (ne_of_gt hm_real_pos)
  · exact OMA.P_mo_396911.yVec_mean_zero
  · exact OMA.P_mo_396911.yVec_sq_sum
  · exact OMA.P_mo_396911.yVec_subGaussian
  · have hdiff : ∀ b : Bool, ∀ s : Fin m → Bool,
        |∑ i : Bool × Fin m, OMA.P_mo_396911.wVec m i *
          ((OMA.P_mo_396911.yVec m b s i) ^ 2 -
            OMA.S_mo_396911.mean (fun b' s' => (OMA.P_mo_396911.yVec m b' s' i) ^ 2))| =
          Real.sqrt m / 2 := by
      intro b s
      rw [Fintype.sum_prod_type, Fintype.sum_bool]
      simp only [OMA.P_mo_396911.wVec, Bool.true_eq_false, ↓reduceIte, zero_mul,
        Finset.sum_const_zero, zero_add]
      have hterm : ∀ j : Fin m,
          (Real.sqrt m)⁻¹ * ((OMA.P_mo_396911.yVec m b s (false, j)) ^ 2 -
            OMA.S_mo_396911.mean (fun b' s' => (OMA.P_mo_396911.yVec m b' s' (false, j)) ^ 2)) =
            if b = false then (Real.sqrt m)⁻¹ * (1 / 2 : ℝ) else -((Real.sqrt m)⁻¹ * (1 / 2 : ℝ)) := by
        intro j
        rw [OMA.P_mo_396911.yVec_sq_mean_false hm_pos j]
        cases b
        · simp [OMA.P_mo_396911.yVec, OMA.P_mo_396911.sgn_sq]; norm_num
        · simp [OMA.P_mo_396911.yVec]
      rw [Finset.sum_congr rfl fun j _ => hterm j]
      have hsqrt_pos : 0 < Real.sqrt m := Real.sqrt_pos.mpr hm_real_pos
      have hm_sq : (m : ℝ) = Real.sqrt m * Real.sqrt m :=
        (Real.mul_self_sqrt (le_of_lt hm_real_pos)).symm
      have hmul_sqrt : (m : ℝ) * (Real.sqrt m)⁻¹ = Real.sqrt m := by
        calc
          (m : ℝ) * (Real.sqrt m)⁻¹ = (Real.sqrt m * Real.sqrt m) * (Real.sqrt m)⁻¹ := by
            nth_rw 1 [hm_sq]
          _ = Real.sqrt m := by rw [mul_assoc, mul_inv_cancel₀ hsqrt_pos.ne', mul_one]
      cases b
      · simp only [↓reduceIte, Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
        rw [← mul_assoc, hmul_sqrt, abs_of_nonneg (by positivity)]
        ring
      · simp only [Bool.true_eq_false, ↓reduceIte, Finset.sum_const, Finset.card_univ,
          Fintype.card_fin, nsmul_eq_mul, mul_neg]
        rw [← mul_assoc, hmul_sqrt, abs_neg, abs_of_nonneg (by positivity)]
        ring
    simp_rw [hdiff]
    have hmean_const : @OMA.S_mo_396911.mean m (fun _ _ => Real.exp (Real.sqrt m / 2 / K)) =
        Real.exp (Real.sqrt m / 2 / K) := by
      simp only [OMA.S_mo_396911.mean, Finset.sum_const, Finset.card_univ, Fintype.card_fun,
        Fintype.card_fin, Fintype.card_bool, nsmul_eq_mul]
      have h2m : (2 : ℝ) ^ m ≠ 0 := pow_ne_zero m (by norm_num)
      field_simp [h2m]
      push_cast
      ring
    rw [hmean_const]
    have hN : 4 * K ≤ (N : ℝ) := Nat.le_ceil _
    have hsq_le : (4 * K) ^ 2 ≤ (m : ℝ) := by
      have h1 : (4 * K) ^ 2 ≤ (N : ℝ) ^ 2 := by nlinarith
      have h2 : (N : ℝ) ^ 2 ≤ (m : ℝ) := by
        simp only [m]
        push_cast
        nlinarith
      linarith
    have hsqrt_ge : 4 * K ≤ Real.sqrt m := by
      rw [← Real.sqrt_sq (show 0 ≤ 4 * K by positivity)]
      exact Real.sqrt_le_sqrt hsq_le
    have harg_ge : 2 ≤ Real.sqrt m / 2 / K := by
      rw [div_div, le_div_iff₀ (by positivity)]
      linarith
    have hexp_ge : (3 : ℝ) ≤ Real.exp (Real.sqrt m / 2 / K) := by
      have h1 := Real.add_one_le_exp (Real.sqrt m / 2 / K)
      linarith
    linarith
