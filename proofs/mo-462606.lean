import OMAStatements.S_mo_462606

namespace OMA.S_mo_462606

private def twoPointOp : (Bool → ℝ) →ₗ[ℝ] (Bool → ℝ) where
  toFun g b := 4 * g b + g (!b)
  map_add' g h := by
    ext b
    simp
    ring
  map_smul' c g := by
    ext b
    simp
    ring

private lemma normalized_term_bound {r : ℝ} (hr : 0 < r) (hr₂ : r ≤ 2) :
    |r * Real.log r| ≤ 2 := by
  apply abs_le.mpr
  by_cases h : r ≤ 1
  · have h₁ := Real.log_le_sub_one_of_pos (inv_pos.mpr hr)
    rw [Real.log_inv] at h₁
    have h₂ := mul_le_mul_of_nonneg_left h₁ hr.le
    rw [mul_sub, mul_inv_cancel₀ hr.ne', mul_one, mul_neg] at h₂
    exact ⟨by linarith, mul_nonpos_of_nonneg_of_nonpos hr.le
      (Real.log_nonpos hr.le h) |>.trans (by norm_num)⟩
  · have h₁ : 1 ≤ r := le_of_lt (lt_of_not_ge h)
    have h₂ : Real.log r ≤ 1 := (Real.log_le_sub_one_of_pos hr).trans (by linarith)
    have h₃ := mul_nonneg hr.le (Real.log_nonneg h₁)
    exact ⟨by linarith, (mul_le_mul_of_nonneg_left h₂ hr.le).trans (by simpa using hr₂)⟩

private lemma norm_sq {α : Type*} [Fintype α] (g : α → ℝ) :
    probabilityNorm g ^ 2 = (∑ x, g x ^ 2) / Fintype.card α := by
  unfold probabilityNorm
  exact Real.sq_sqrt (div_nonneg (Finset.sum_nonneg fun _ _ => sq_nonneg _) (by positivity))

private lemma two_point_bound (g : Bool → ℝ) (hg : ∀ b, 0 ≤ g b) :
    squaredLogSum g ≤ ∑ b, g b * twoPointOp g b := by
  have hn : probabilityNorm g ^ 2 = (∑ b, g b ^ 2) / 2 := by
    simpa using norm_sq g
  have hnorm : 0 ≤ probabilityNorm g := Real.sqrt_nonneg _
  unfold squaredLogSum
  calc
    (∑ b, (g b * Real.log (g b / probabilityNorm g)) ^ 2)
        ≤ ∑ _b : Bool, 4 * probabilityNorm g ^ 2 := by
      refine Finset.sum_le_sum fun b _ => ?_
      by_cases hb : g b = 0
      · simpa [hb] using mul_nonneg (by norm_num : 0 ≤ (4 : ℝ)) (sq_nonneg (probabilityNorm g))
      have hpos : 0 < g b := lt_of_le_of_ne (hg b) (Ne.symm hb)
      have hsingle : g b ^ 2 ≤ ∑ a, g a ^ 2 :=
        Finset.single_le_sum (f := fun a => g a ^ 2) (fun a _ => sq_nonneg (g a)) (Finset.mem_univ b)
      have hnormpos : 0 < probabilityNorm g := by
        by_contra! h
        have heq : probabilityNorm g = 0 := le_antisymm h hnorm
        rw [heq] at hn
        nlinarith [sq_pos_of_pos hpos]
      have hb_le : g b ≤ 2 * probabilityNorm g := by
        by_contra! h
        have hs := (sq_lt_sq₀ (by positivity : 0 ≤ 2 * probabilityNorm g) hpos.le).mpr h
        nlinarith [sq_nonneg (probabilityNorm g)]
      have hratio := normalized_term_bound (div_pos hpos hnormpos)
        ((div_le_iff₀ hnormpos).mpr hb_le)
      have hfactor :
          g b * Real.log (g b / probabilityNorm g) =
            probabilityNorm g * ((g b / probabilityNorm g) *
              Real.log (g b / probabilityNorm g)) := by
        rw [← mul_assoc, mul_div_cancel₀ _ hnormpos.ne']
      rw [hfactor, mul_pow]
      have hs : ((g b / probabilityNorm g) * Real.log (g b / probabilityNorm g)) ^ 2 ≤ 2 ^ 2 :=
        sq_le_sq.mpr (by simpa using hratio)
      calc
        _ ≤ probabilityNorm g ^ 2 * 2 ^ 2 :=
          mul_le_mul_of_nonneg_left hs (sq_nonneg _)
        _ = _ := by ring
    _ = 4 * ∑ b, g b ^ 2 := by simp [hn]; ring
    _ ≤ _ := by
      rw [Finset.mul_sum]
      refine Finset.sum_le_sum fun b _ => ?_
      change 4 * g b ^ 2 ≤ g b * (4 * g b + g (!b))
      nlinarith [mul_nonneg (hg b) (hg (!b))]

private abbrev Cube (n : ℕ) := Fin n → Bool

private def flipEquiv {n : ℕ} (i : Fin n) : Cube n ≃ Cube n where
  toFun x := Function.update x i (!x i)
  invFun x := Function.update x i (!x i)
  left_inv x := by
    funext j
    by_cases h : j = i
    · subst j
      simp
    · simp [Function.update_of_ne h]
  right_inv x := by
    funext j
    by_cases h : j = i
    · subst j
      simp
    · simp [Function.update_of_ne h]

private lemma lifted_bound {n : ℕ} (f : Cube n → ℝ) :
    (∑ x, f x * ∑ i, coordinateAction twoPointOp i f x) ≤ 5 * n * ∑ x, f x ^ 2 := by
  calc
    _ = ∑ i : Fin n, ∑ x, f x * coordinateAction twoPointOp i f x := by
      simp_rw [Finset.mul_sum]
      exact Finset.sum_comm
    _ ≤ ∑ _i : Fin n, 5 * ∑ x, f x ^ 2 := by
      refine Finset.sum_le_sum fun i _ => ?_
      calc
        _ ≤ ∑ x, (9 * f x ^ 2 + f (flipEquiv i x) ^ 2) / 2 := by
          refine Finset.sum_le_sum fun x _ => ?_
          have haction : coordinateAction twoPointOp i f x =
              4 * f x + f (flipEquiv i x) := by
            change 4 * f (Function.update x i (x i)) + f (flipEquiv i x) = _
            simp
          rw [haction]
          nlinarith [sq_nonneg (f x - f (flipEquiv i x))]
        _ = _ := by
          rw [← Finset.sum_div, Finset.sum_add_distrib, ← Finset.mul_sum,
            (flipEquiv i).sum_comp (fun x => f x ^ 2)]
          ring
    _ = _ := by
      rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
      ring

set_option maxHeartbeats 1000000 in
private lemma spike_bound (n : ℕ) (hn : n = 512) :
    ∃ f : Cube n → ℝ, (∀ x, 0 < f x) ∧
      (∑ x, f x * ∑ i, coordinateAction twoPointOp i f x) < squaredLogSum f := by
  classical
  let q : ℝ := 2 ^ n
  have hq : 1 ≤ q := one_le_pow₀ (by norm_num)
  have hqpos : 0 < q := lt_of_lt_of_le zero_lt_one hq
  let base : Cube n := fun _ => false
  let f : Cube n → ℝ := fun x => if x = base then 1 else 1 / q
  have hfbase : f base = 1 := by simp [f]
  have hfpos (x : Cube n) : 0 < f x := by
    unfold f
    split_ifs
    · norm_num
    · positivity
  have hcard : (Fintype.card (Cube n) : ℝ) = q := by
    simp [Cube, q]
  have hsum_lo : 1 ≤ ∑ x, f x ^ 2 := by
    have h := Finset.single_le_sum (f := fun x => f x ^ 2)
      (fun x _ => sq_nonneg (f x)) (Finset.mem_univ base)
    simpa [hfbase] using h
  have hsum_hi : ∑ x, f x ^ 2 ≤ 2 := by
    calc
      _ ≤ ∑ x : Cube n, ((if x = base then (1 : ℝ) else 0) + 1 / q ^ 2) := by
        refine Finset.sum_le_sum fun x _ => ?_
        by_cases hx : x = base
        · simp [f, hx]
          positivity
        · simp [f, hx]
      _ = 1 + q * (1 / q ^ 2) := by
        rw [Finset.sum_add_distrib]
        simp [q]
      _ ≤ 2 := by
        have hq_sq : q ≤ q ^ 2 := by
          simpa [pow_two] using mul_le_mul_of_nonneg_left hq hqpos.le
        have h : q / q ^ 2 ≤ 1 := (div_le_one (sq_pos_of_pos hqpos)).mpr hq_sq
        rw [mul_one_div]
        linarith
  have hnorm_sq : probabilityNorm f ^ 2 = (∑ x, f x ^ 2) / q := by
    rw [norm_sq, hcard]
  have hnormpos : 0 < probabilityNorm f := by
    unfold probabilityNorm
    rw [hcard]
    exact Real.sqrt_pos_of_pos (div_pos (by linarith) hqpos)
  have hnorm_bound : probabilityNorm f ^ 2 ≤ 2 / q := by
    rw [hnorm_sq]
    exact div_le_div_of_nonneg_right hsum_hi hqpos.le
  have hlog := Real.strictMonoOn_log.monotoneOn
    (show probabilityNorm f ^ 2 ∈ Set.Ioi 0 from sq_pos_of_pos hnormpos)
    (show 2 / q ∈ Set.Ioi 0 from div_pos (by norm_num) hqpos) hnorm_bound
  have hlogq : Real.log q = n * Real.log 2 := Real.log_pow _ _
  rw [Real.log_pow, Real.log_div (by norm_num : (2 : ℝ) ≠ 0) hqpos.ne', hlogq] at hlog
  have hlogtwo : (1 : ℝ) / 2 ≤ Real.log 2 := by
    have h := Real.log_le_sub_one_of_pos (inv_pos.mpr (by norm_num : 0 < (2 : ℝ)))
    rw [Real.log_inv] at h
    norm_num at h
    linarith
  have hpeak : (511 : ℝ) / 4 ≤ Real.log (f base / probabilityNorm f) := by
    rw [hfbase, one_div, Real.log_inv]
    norm_num [hn] at hlog
    linarith
  have hspike : (511 / 4 : ℝ) ^ 2 ≤ squaredLogSum f := by
    calc
      _ ≤ (Real.log (f base / probabilityNorm f)) ^ 2 :=
        (sq_le_sq₀ (by norm_num) (by linarith)).mpr hpeak
      _ = (f base * Real.log (f base / probabilityNorm f)) ^ 2 := by
        simp [hfbase]
      _ ≤ _ := Finset.single_le_sum
        (f := fun x => (f x * Real.log (f x / probabilityNorm f)) ^ 2)
        (fun x _ => sq_nonneg _) (Finset.mem_univ base)
  refine ⟨f, hfpos, ?_⟩
  calc
    _ ≤ 5 * n * ∑ x, f x ^ 2 := lifted_bound f
    _ ≤ 5 * n * 2 := mul_le_mul_of_nonneg_left hsum_hi (by positivity)
    _ < (511 / 4 : ℝ) ^ 2 := by norm_num [hn]
    _ ≤ _ := hspike

end OMA.S_mo_462606

open OMA.S_mo_462606

theorem OMA.solution : type_of% @OMA.S_mo_462606.main :=
  ⟨512, fun _ => twoPointOp, fun _ => two_point_bound, spike_bound 512 rfl⟩
