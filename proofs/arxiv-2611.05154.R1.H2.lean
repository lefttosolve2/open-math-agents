import OMAReductions.R_arxiv_2611_05154_R1
open MeasureTheory Real Filter Topology Set FourierTransform
open scoped Real Complex ENNReal NNReal Pointwise
open ENNReal (ofReal ofReal_mul ofReal_le_ofReal ofReal_rpow_of_nonneg ofReal_pos ofReal_zero ofReal_one ofReal_add ofReal_coe_nnreal ofReal_le_ofReal_iff ofReal_prod_of_nonneg ofReal_tsum_of_nonneg ofReal_ne_top rpow_le_rpow)
open Complex (norm_real continuous_ofReal ofReal_ne_zero norm_cpow_eq_rpow_re_of_pos)
open Metric (ball mem_ball isOpen_ball)
open Circle (smul_def norm_coe)
namespace P1
noncomputable def q_0 (a : ℂ) (j : ℕ) : ℂ :=
  ∏ k ∈ Finset.range j,(a + (k : ℂ))
lemma q_1 (a : ℂ) : q_0 a 0 = 1:= by simp [q_0]
lemma q_2 (a : ℂ) (j : ℕ) :
    q_0 a (j + 1) = q_0 a j * (a + (j : ℂ)):= by
  simp [q_0,Finset.prod_range_succ]
lemma q_3 (a : ℂ) (j : ℕ) :
    q_0 a (j + 1) = a * q_0 (a + 1) j:= by
  induction j with
  | zero => simp [q_0]
  | succ k ih =>
    rw [q_2,ih,q_2,mul_assoc]
    congr 1; push_cast; ring
lemma q_4 (a : ℂ) (j : ℕ)
    (ha : ∀ k : ℕ,a + (k : ℂ) ≠ 0) :
    Complex.Gamma (a + (j : ℂ)) = q_0 a j * Complex.Gamma a:= by
  induction j with
  | zero => simp [q_0]
  | succ k ih =>
    rw [Nat.cast_succ,show a + ((k : ℂ) + 1) = (a + (k : ℂ)) + 1 by ring,
      Complex.Gamma_add_one (a + (k : ℂ)) (ha k),ih,q_2]
    ring
lemma q_5 {a : ℂ} (ha : 0 < a.re) (j : ℕ) :
    (∏ k ∈ Finset.range j,(a.re + (k : ℝ))) ≤ ‖q_0 a j‖ := by
  unfold q_0
  rw [norm_prod]
  refine Finset.prod_le_prod (fun k _ => by positivity) fun k _ => ?_
  have hre : (a + (k : ℂ)).re = a.re + (k : ℝ):= by simp
  calc a.re + (k : ℝ) = (a + (k : ℂ)).re:= hre.symm
    _ ≤ |(a + (k : ℂ)).re| := le_abs_self _
    _ ≤ ‖a + (k : ℂ)‖ := Complex.abs_re_le_norm _
lemma q_6 {a : ℂ} (ha : 0 < a.re) (j : ℕ) :
    q_0 a j ≠ 0:= by
  have hpos : 0 < ∏ k ∈ Finset.range j,(a.re + (k : ℝ)) :=
    Finset.prod_pos fun k _ => by positivity
  exact norm_pos_iff.mp (lt_of_lt_of_le hpos (q_5 ha j))
lemma q_7 {a : ℂ} {δ : ℝ} (hδ : 0 < δ) (ha : δ ≤ a.re) (j : ℕ) :
    min 1 δ * ((j - 1).factorial : ℝ) ≤ ‖q_0 a j‖ := by
  cases j with
  | zero =>
    simp only [q_1,norm_one,Nat.zero_sub,Nat.factorial_zero,Nat.cast_one,mul_one]
    exact min_le_left 1 δ
  | succ m =>
    have h1:= q_5 (lt_of_lt_of_le hδ ha) (m + 1)
    have hprod : ∏ k ∈ Finset.range (m + 1),(a.re + (k : ℝ)) ≥ δ * (m.factorial : ℝ):= by
      rw [Finset.prod_range_succ']
      simp only [Nat.cast_zero,add_zero]
      have hfac : (m.factorial : ℝ) ≤ ∏ k ∈ Finset.range m,(a.re + ((k + 1 : ℕ) : ℝ)):= by
        have hfact_eq : ∀ t : ℕ,(t.factorial : ℝ) = ∏ k ∈ Finset.range t,((k + 1 : ℕ) : ℝ):= fun t => by
          induction t with
          | zero => simp
          | succ r ihr => rw [Nat.factorial_succ,Nat.cast_mul,Finset.prod_range_succ,ihr,mul_comm]
        rw [hfact_eq m]
        refine Finset.prod_le_prod (fun k _ => by positivity) fun k _ => by linarith
      calc δ * (m.factorial : ℝ)
          ≤ a.re * ∏ k ∈ Finset.range m,(a.re + ((k + 1 : ℕ) : ℝ)) :=
            mul_le_mul ha hfac (by positivity) (by linarith)
        _ = (∏ k ∈ Finset.range m,(a.re + ((k + 1 : ℕ) : ℝ))) * a.re:= mul_comm _ _
    have hm1 : min 1 δ * (m.factorial : ℝ) ≤ δ * (m.factorial : ℝ) :=
      mul_le_mul_of_nonneg_right (min_le_right 1 δ) (by positivity)
    simpa only [Nat.add_sub_cancel] using hm1.trans (hprod.trans h1)
noncomputable def q_8 (a : ℂ) (r : ℝ) (j : ℕ) : ℂ :=
  ((-(π * r) ^ 2 : ℝ) : ℂ) ^ j / ((j.factorial : ℂ) * q_0 a j)
noncomputable def q_9 (a : ℂ) (r : ℝ) : ℂ :=
  ∑' j : ℕ,q_8 a r j
lemma q_10 {a : ℂ} (ha : 0 < a.re) (r : ℝ) : Summable (q_8 a r):= by
  have hnorm : Summable (fun j : ℕ => ‖q_8 a r j‖):= by
    let c:= min 1 a.re
    have hc : 0 < c:= lt_min one_pos ha
    refine Summable.of_nonneg_of_le (fun _ => norm_nonneg _) (fun j => ?_)
      ((Real.summable_pow_div_factorial ((π * r) ^ 2)).mul_left c⁻¹)
    unfold q_8
    rw [norm_div,norm_pow,norm_real,norm_eq_abs,abs_neg,abs_of_nonneg (sq_nonneg _),
      norm_mul,Complex.norm_natCast]
    have hden : c * (j.factorial : ℝ) ≤ (j.factorial : ℝ) * ‖q_0 a j‖ := by
      have hr:= q_7 ha le_rfl j
      have hf1 : (1 : ℝ) ≤ ((j - 1).factorial : ℝ):= by exact_mod_cast Nat.factorial_pos (j - 1)
      have hge : c ≤ ‖q_0 a j‖ := (le_mul_of_one_le_right hc.le hf1).trans hr
      calc c * (j.factorial : ℝ) = (j.factorial : ℝ) * c:= mul_comm _ _
        _ ≤ (j.factorial : ℝ) * ‖q_0 a j‖ := mul_le_mul_of_nonneg_left hge (by positivity)
    calc ((π * r) ^ 2) ^ j / ((j.factorial : ℝ) * ‖q_0 a j‖)
        ≤ ((π * r) ^ 2) ^ j / (c * (j.factorial : ℝ)) :=
          div_le_div_of_nonneg_left (by positivity) (by positivity) hden
      _ = c⁻¹ * (((π * r) ^ 2) ^ j / (j.factorial : ℝ)):= by ring
  exact hnorm.of_norm
lemma q_11 (a : ℂ) : q_9 a 0 = 1:= by
  unfold q_9
  rw [tsum_eq_single 0]
  · simp [q_8,q_1]
  · intro j hj
    simp [q_8,zero_pow hj]
lemma q_12 {α r : ℝ} (hα : ∀ j : ℕ, α + (j : ℝ) ≠ 0) :
    q_9 (α : ℂ) r =
      ((Gamma α * ∑' j : ℕ,(-((π * r) ^ 2)) ^ j / ((j.factorial : ℝ) * Gamma (α + j)) : ℝ) : ℂ):= by
  have hαC : ∀ j : ℕ,(α : ℂ) + (j : ℂ) ≠ 0:= fun j => by
    rw [← Complex.ofReal_natCast, ← Complex.ofReal_add]
    exact ofReal_ne_zero.mpr (hα j)
  have hGne : Complex.Gamma (α : ℂ) ≠ 0:= by
    rw [Complex.Gamma_ofReal]
    exact ofReal_ne_zero.mpr (Gamma_ne_zero fun m => by
      have:= hα m; intro hm; apply this; linarith)
  rw [Complex.ofReal_mul,Complex.ofReal_tsum, ← tsum_mul_left, ← Complex.Gamma_ofReal]
  unfold q_9
  refine tsum_congr fun j => ?_
  unfold q_8
  have hG:= q_4 (α : ℂ) j hαC
  push_cast
  rw [← Complex.Gamma_ofReal,Complex.ofReal_add,Complex.ofReal_natCast,hG]
  have hrne : q_0 (α : ℂ) j ≠ 0:= by
    intro h0; apply Finset.prod_eq_zero_iff.mp at h0
    obtain ⟨k,_,hk⟩:= h0
    exact hαC k hk
  have hfne : (j.factorial : ℂ) ≠ 0:= Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero j)
  field_simp [hGne,hrne,hfne]
lemma q_13 {u v : ℂ} (hu : 0 < u.re) (hv : 0 < v.re) :
    ‖Complex.betaIntegral u v‖ ≤ Gamma u.re * Gamma v.re / Gamma (u.re + v.re):= by
  unfold Complex.betaIntegral
  have hint_real : IntervalIntegrable (fun x : ℝ => x ^ (u.re - 1) * (1 - x) ^ (v.re - 1)) volume 0 1:= by
    have hc:= Complex.betaIntegral_convergent (u:= (u.re : ℂ)) (v:= (v.re : ℂ)) (by simpa) (by simpa)
    refine hc.norm.congr_ae ?_
    rw [uIoc_of_le zero_le_one]
    filter_upwards [ae_restrict_mem measurableSet_Ioc] with x hx
    by_cases hx1 : x = 1
    · subst hx1
      by_cases hv1 : v.re - 1 = 0
      · have hvc : (v.re : ℂ) - 1 = 0:= by rw [← Complex.ofReal_one, ← Complex.ofReal_sub,hv1,Complex.ofReal_zero]
        simp [hv1,hvc]
      · have hvc : (v.re : ℂ) - 1 ≠ 0:= by
          rw [← Complex.ofReal_one, ← Complex.ofReal_sub]; exact ofReal_ne_zero.mpr hv1
        simp [Complex.zero_cpow hvc,zero_rpow hv1]
    · have hx0 : 0 < x:= hx.1
      have h1x : 0 < 1 - x:= sub_pos.mpr (lt_of_le_of_ne hx.2 hx1)
      rw [norm_mul,norm_cpow_eq_rpow_re_of_pos hx0,
        show (1 - (x : ℂ)) = ((1 - x : ℝ) : ℂ) by push_cast; rfl,
        norm_cpow_eq_rpow_re_of_pos h1x]
      simp
  have hnorm_le : ‖∫ x : ℝ in (0 : ℝ)..1,(x : ℂ) ^ (u - 1) * (1 - (x : ℂ)) ^ (v - 1)‖ ≤
      ∫ x : ℝ in (0 : ℝ)..1,x ^ (u.re - 1) * (1 - x) ^ (v.re - 1):= by
    refine intervalIntegral.norm_integral_le_of_norm_le zero_le_one ?_ hint_real
    filter_upwards with x hx
    by_cases hx1 : x = 1
    · subst hx1
      by_cases heq : v - 1 = 0
      · have : v.re - 1 = 0:= by
          have:= congrArg Complex.re heq; simpa using this
        simp [heq,this]
      · simp [Complex.zero_cpow heq]; exact rpow_nonneg le_rfl _
    · have hx0 : 0 < x:= hx.1
      have h1x : 0 < 1 - x:= sub_pos.mpr (lt_of_le_of_ne hx.2 hx1)
      rw [norm_mul,norm_cpow_eq_rpow_re_of_pos hx0, ← Complex.ofReal_one, ← Complex.ofReal_sub,
        norm_cpow_eq_rpow_re_of_pos h1x]
      simp
  have heval : ∫ x : ℝ in (0 : ℝ)..1,x ^ (u.re - 1) * (1 - x) ^ (v.re - 1) =
      Gamma u.re * Gamma v.re / Gamma (u.re + v.re):= by
    have hC:= Complex.Gamma_mul_Gamma_eq_betaIntegral (s:= (u.re : ℂ)) (t:= (v.re : ℂ)) (by simpa) (by simpa)
    have hB : Complex.betaIntegral (u.re : ℂ) (v.re : ℂ) =
        ((∫ x : ℝ in (0 : ℝ)..1,x ^ (u.re - 1) * (1 - x) ^ (v.re - 1) : ℝ) : ℂ):= by
      unfold Complex.betaIntegral
      rw [← intervalIntegral.integral_ofReal]
      refine intervalIntegral.integral_congr_ae ?_
      have hne01 : ∀ᵐ x : ℝ ∂volume,x ≠ 0 ∧ x ≠ 1 :=
        (ae_iff.mpr (by simp)).and (ae_iff.mpr (by simp))
      filter_upwards [hne01] with x ⟨hx0,hx1⟩ hx
      rw [uIoc_of_le zero_le_one] at hx
      have hxp : 0 < x:= hx.1
      have h1xp : 0 < 1 - x:= sub_pos.mpr (lt_of_le_of_ne hx.2 hx1)
      rw [Complex.ofReal_mul,Complex.ofReal_cpow hxp.le,Complex.ofReal_cpow h1xp.le]
      push_cast; rfl
    rw [hB, ← Complex.ofReal_add,Complex.Gamma_ofReal,Complex.Gamma_ofReal,Complex.Gamma_ofReal,
      ← Complex.ofReal_mul, ← Complex.ofReal_mul] at hC
    have hR:= Complex.ofReal_injective hC
    have hGpos : Gamma (u.re + v.re) ≠ 0:= (Gamma_pos_of_pos (add_pos hu hv)).ne'
    exact (eq_div_iff hGpos).mpr (by linarith)
  exact hnorm_le.trans heval.le
lemma q_14 {a : ℂ} (ha : 0 < a.re) (ha_half : a - 1 / 2 ≠ 0) :
    ‖Complex.Gamma a / Complex.Gamma (a - 1 / 2)‖ ≤
      ‖a - 1 / 2‖ * (Gamma a.re / Gamma (a.re + 1 / 2)):= by
  have hstep : Complex.Gamma (a + 1 / 2) = (a - 1 / 2) * Complex.Gamma (a - 1 / 2):= by
    rw [show a + 1 / 2 = (a - 1 / 2) + 1 by ring,Complex.Gamma_add_one (a - 1 / 2) ha_half]
  have hbeta:= Complex.Gamma_mul_Gamma_eq_betaIntegral ha (show 0 < ((1 / 2 : ℂ)).re by norm_num)
  have hG12 : Complex.Gamma (1 / 2 : ℂ) = (√π : ℂ):= by
    rw [show (1 / 2 : ℂ) = ((1 / 2 : ℝ) : ℂ) by norm_num,Complex.Gamma_ofReal,Gamma_one_half_eq]
  have hG_add_ne : Complex.Gamma (a + 1 / 2) ≠ 0 :=
    Complex.Gamma_ne_zero_of_re_pos (by simp; linarith)
  have hG_sub_ne : Complex.Gamma (a - 1 / 2) ≠ 0:= fun h0 => by
    rw [h0,mul_zero] at hstep; exact hG_add_ne hstep
  have hsqne : (√π : ℂ) ≠ 0:= ofReal_ne_zero.mpr (sqrt_pos.mpr pi_pos).ne'
  have hid : Complex.Gamma a / Complex.Gamma (a - 1 / 2) =
      (a - 1 / 2) / (√π : ℂ) * Complex.betaIntegral a (1 / 2):= by
    rw [hG12] at hbeta
    have h1 : Complex.Gamma a * (√π : ℂ) = (a - 1 / 2) * Complex.Gamma (a - 1 / 2) * Complex.betaIntegral a (1 / 2):= by
      rw [← hstep]; exact hbeta
    rw [div_eq_iff hG_sub_ne,div_mul_eq_mul_div,div_mul_eq_mul_div,eq_div_iff hsqne]
    linear_combination h1
  rw [hid,norm_mul,norm_div,norm_real,norm_eq_abs,abs_of_pos (sqrt_pos.mpr pi_pos)]
  have hb:= q_13 ha (show 0 < ((1 / 2 : ℂ)).re by norm_num)
  simp only [show ((1 / 2 : ℂ)).re = 1 / 2 by norm_num,Gamma_one_half_eq] at hb
  calc ‖a - 1 / 2‖ / √π * ‖Complex.betaIntegral a (1 / 2)‖
      ≤ ‖a - 1 / 2‖ / √π * (Gamma a.re * √π / Gamma (a.re + 1 / 2)) :=
        mul_le_mul_of_nonneg_left hb (by positivity)
    _ = ‖a - 1 / 2‖ * (Gamma a.re / Gamma (a.re + 1 / 2)):= by
        field_simp [(sqrt_pos.mpr pi_pos).ne']
lemma q_15 (n : ℕ) {α : ℂ} (hα : 0 < α.re) :
    ∃ C : ℝ,0 < C ∧
      ∀ y : ℝ, ‖Complex.Gamma ((α.re : ℂ) + (y : ℂ) * Complex.I + ((n : ℝ) / 2 : ℂ)) /
          Complex.Gamma ((α.re : ℂ) + (y : ℂ) * Complex.I)‖ ≤
        C * (1 + |y|) ^ n:= by
  induction n using Nat.strong_induction_on with
  | h n ih =>
    match n with
    | 0 =>
      refine ⟨1,one_pos,fun y => ?_⟩
      have hne : Complex.Gamma ((α.re : ℂ) + (y : ℂ) * Complex.I) ≠ 0 :=
        Complex.Gamma_ne_zero_of_re_pos (by simp; linarith)
      simp [div_self hne]
    | 1 =>
      let C1 : ℝ:= (α.re + 1) * (Gamma (α.re + 1 / 2) / Gamma (α.re + 1))
      have hC1 : 0 < C1:= by
        dsimp [C1]
        exact mul_pos (by linarith) (div_pos (Gamma_pos_of_pos (by linarith))
          (Gamma_pos_of_pos (by linarith)))
      refine ⟨C1,hC1,fun y => ?_⟩
      set w : ℂ:= (α.re : ℂ) + (y : ℂ) * Complex.I
      have hwre : w.re = α.re:= by simp [w]
      have hwpos : 0 < w.re:= by rw [hwre]; exact hα
      have hw12 : 0 < (w + 1 / 2).re:= by simp [hwre]; linarith
      have hwne : w ≠ 0:= fun h0 => by have:= congrArg Complex.re h0; simp [hwre] at this; linarith
      have h:= q_14 (a:= w + 1 / 2) hw12 (by simpa using hwne)
      simp only [add_sub_cancel_right] at h
      have hnorm_w : ‖w‖ ≤ (α.re + 1) * (1 + |y|):= by
        calc ‖w‖ ≤ ‖(α.re : ℂ)‖ + ‖(y : ℂ) * Complex.I‖ := norm_add_le _ _
          _ = α.re + |y| := by simp [abs_of_pos hα]
          _ ≤ (α.re + 1) * (1 + |y|):= by nlinarith [abs_nonneg y]
      have hre1 : (w + 1 / 2).re = α.re + 1 / 2:= by simp [hwre]
      rw [hre1,show α.re + 1 / 2 + 1 / 2 = α.re + 1 by ring] at h
      simp only [Nat.cast_one,pow_one]
      refine h.trans ?_
      dsimp [C1]
      rw [mul_assoc,mul_comm (Gamma (α.re + 1 / 2) / Gamma (α.re + 1)), ← mul_assoc]
      exact mul_le_mul_of_nonneg_right hnorm_w
        (div_pos (Gamma_pos_of_pos (by linarith)) (Gamma_pos_of_pos (by linarith))).le
    | m + 2 =>
      obtain ⟨Cm,hCm,hbd⟩:= ih m (by omega)
      let C2 : ℝ:= (α.re + (m : ℝ) / 2 + 1) * (α.re + (m : ℝ) / 2 + 2) * Cm
      have hC2 : 0 < C2:= by dsimp [C2]; positivity
      refine ⟨C2,hC2,fun y => ?_⟩
      set w : ℂ:= (α.re : ℂ) + (y : ℂ) * Complex.I
      have hwre : w.re = α.re:= by simp [w]
      have hshift : w + (((m + 2 : ℕ) : ℝ) / 2 : ℂ) = (w + ((m : ℝ) / 2 : ℂ)) + 1:= by
        push_cast; ring
      have hne : w + ((m : ℝ) / 2 : ℂ) ≠ 0:= by
        intro h0
        have:= congrArg Complex.re h0
        simp [hwre] at this
        have : 0 ≤ (m : ℝ) / 2:= by positivity
        linarith
      rw [hshift,Complex.Gamma_add_one (w + ((m : ℝ) / 2 : ℂ)) hne,mul_div_assoc,norm_mul]
      have hfac : ‖w + ((m : ℝ) / 2 : ℂ)‖ ≤ (α.re + (m : ℝ) / 2 + 1) * (1 + |y|):= by
        have h1 : w + ((m : ℝ) / 2 : ℂ) = ((α.re + (m : ℝ) / 2 : ℝ) : ℂ) + (y : ℂ) * Complex.I:= by
          dsimp [w]; push_cast; ring
        rw [h1]
        calc ‖((α.re + (m : ℝ) / 2 : ℝ) : ℂ) + (y : ℂ) * Complex.I‖
            ≤ ‖((α.re + (m : ℝ) / 2 : ℝ) : ℂ)‖ + ‖(y : ℂ) * Complex.I‖ := norm_add_le _ _
          _ = α.re + (m : ℝ) / 2 + |y| := by
              rw [norm_real,norm_eq_abs,abs_of_pos (by positivity),norm_mul,Complex.norm_I,mul_one,
                norm_real,norm_eq_abs]
          _ ≤ (α.re + (m : ℝ) / 2 + 1) * (1 + |y|):= by nlinarith [abs_nonneg y,(show (0 : ℝ) ≤ (m : ℝ) / 2 by positivity)]
      have h1y : 1 ≤ 1 + |y| := by linarith [abs_nonneg y]
      have hstep:= mul_le_mul hfac (hbd y) (norm_nonneg _) (by positivity)
      calc ‖w + ((m : ℝ) / 2 : ℂ)‖ * ‖Complex.Gamma (w + ((m : ℝ) / 2 : ℂ)) / Complex.Gamma w‖
          ≤ ((α.re + (m : ℝ) / 2 + 1) * (1 + |y|)) * (Cm * (1 + |y|) ^ m):= hstep
        _ = (α.re + (m : ℝ) / 2 + 1) * Cm * (1 + |y|) ^ (m + 1):= by rw [pow_succ]; ring
        _ ≤ (α.re + (m : ℝ) / 2 + 1) * Cm * (1 + |y|) ^ (m + 2):= by
            refine mul_le_mul_of_nonneg_left ?_ (by positivity)
            rw [pow_succ]; exact le_mul_of_one_le_right (by positivity) h1y
        _ ≤ C2 * (1 + |y|) ^ (m + 2):= by
            refine mul_le_mul_of_nonneg_right ?_ (by positivity)
            dsimp [C2]
            have hge1 : 1 ≤ α.re + (m : ℝ) / 2 + 2:= by linarith [show (0 : ℝ) ≤ (m : ℝ) / 2 by positivity]
            nlinarith [mul_pos (show 0 < α.re + (m : ℝ) / 2 + 1 by positivity) hCm]
lemma q_16 {a : ℂ} (ha : 1 / 2 < a.re) (j : ℕ) :
    ∫ s : ℝ in (-1 : ℝ)..1,((1 - s ^ 2 : ℝ) : ℂ) ^ (a - 3 / 2) * ((s : ℂ) ^ (2 * j)) =
      Complex.Gamma (a - 1 / 2) * Complex.Gamma ((j : ℂ) + 1 / 2) / Complex.Gamma (a + (j : ℂ)):= by
  have ha12 : 0 < (a - 1 / 2).re:= by simp; linarith
  have hj12 : 0 < ((j : ℂ) + 1 / 2).re:= by simp; positivity
  have heven : ∫ s : ℝ in (-1 : ℝ)..1,((1 - s ^ 2 : ℝ) : ℂ) ^ (a - 3 / 2) * ((s : ℂ) ^ (2 * j)) =
      2 * ∫ s : ℝ in (0 : ℝ)..1,((1 - s ^ 2 : ℝ) : ℂ) ^ (a - 3 / 2) * ((s : ℂ) ^ (2 * j)):= by
    have hsplit : (∫ s : ℝ in (-1 : ℝ)..1,((1 - s ^ 2 : ℝ) : ℂ) ^ (a - 3 / 2) * ((s : ℂ) ^ (2 * j))) =
        (∫ s : ℝ in (-1 : ℝ)..0,((1 - s ^ 2 : ℝ) : ℂ) ^ (a - 3 / 2) * ((s : ℂ) ^ (2 * j))) +
        (∫ s : ℝ in (0 : ℝ)..1,((1 - s ^ 2 : ℝ) : ℂ) ^ (a - 3 / 2) * ((s : ℂ) ^ (2 * j))):= by
      have hint01 : IntervalIntegrable (fun s : ℝ => ((1 - s ^ 2 : ℝ) : ℂ) ^ (a - 3 / 2) * ((s : ℂ) ^ (2 * j))) volume 0 1:= by
        have h1 : IntervalIntegrable (fun s : ℝ => (1 - s) ^ (a.re - 3 / 2)) volume 0 1:= by
          have h:= intervalIntegral.intervalIntegrable_rpow' (a:= (0 : ℝ)) (b:= 1) (r:= a.re - 3 / 2) (by linarith)
          simpa using (h.comp_sub_left 1).symm
        refine (h1.const_mul (max 1 ((2 : ℝ) ^ (a.re - 3 / 2)))).mono_fun' ?_ ?_
        · have hm : Measurable (fun s : ℝ => ((1 - s ^ 2 : ℝ) : ℂ) ^ (a - 3 / 2) * ((s : ℂ) ^ (2 * j))) :=
            ((continuous_ofReal.comp (continuous_const.sub (continuous_id.pow 2))).measurable.pow_const _).mul
              (continuous_ofReal.measurable.pow_const _)
          exact hm.aestronglyMeasurable
        · rw [uIoc_of_le zero_le_one]
          filter_upwards [ae_restrict_mem measurableSet_Ioc] with s hs
          by_cases hs1 : s = 1
          · subst hs1
            simp only [one_pow,sub_self,Complex.ofReal_zero]
            by_cases heq : a - 3 / 2 = 0
            · have : a.re - 3 / 2 = 0:= by have:= congrArg Complex.re heq; simpa using this
              simp [heq,this]
            · simp [Complex.zero_cpow heq]
              positivity
          · have h1s : 0 < 1 - s:= sub_pos.mpr (lt_of_le_of_ne hs.2 hs1)
            have h1ps : 1 ≤ 1 + s:= by linarith [hs.1]
            have h1ps2 : 1 + s ≤ 2:= by linarith [hs.2]
            have h1s2 : 0 < 1 - s ^ 2:= by nlinarith [hs.1,h1s]
            rw [norm_mul,norm_cpow_eq_rpow_re_of_pos h1s2,norm_pow,norm_real,
              norm_eq_abs,abs_of_pos hs.1]
            have hre : (a - 3 / 2).re = a.re - 3 / 2:= by simp
            rw [hre,show 1 - s ^ 2 = (1 + s) * (1 - s) by ring,Real.mul_rpow (by linarith) h1s.le]
            have hfac : (1 + s) ^ (a.re - 3 / 2) ≤ max 1 ((2 : ℝ) ^ (a.re - 3 / 2)):= by
              by_cases hpos : 0 ≤ a.re - 3 / 2
              · exact (rpow_le_rpow (by linarith) h1ps2 hpos).trans (le_max_right _ _)
              · exact (rpow_le_rpow_of_nonpos zero_lt_one h1ps (le_of_not_ge hpos)).trans
                  (by rw [Real.one_rpow]; exact le_max_left _ _)
            have hsj : s ^ (2 * j) ≤ 1:= pow_le_one₀ hs.1.le hs.2
            calc (1 + s) ^ (a.re - 3 / 2) * (1 - s) ^ (a.re - 3 / 2) * s ^ (2 * j)
                ≤ max 1 ((2 : ℝ) ^ (a.re - 3 / 2)) * (1 - s) ^ (a.re - 3 / 2) * 1 :=
                  mul_le_mul (mul_le_mul_of_nonneg_right hfac (rpow_nonneg h1s.le _)) hsj (pow_nonneg hs.1.le _)
                    (mul_nonneg (le_trans zero_le_one (le_max_left _ _)) (rpow_nonneg h1s.le _))
              _ = max 1 ((2 : ℝ) ^ (a.re - 3 / 2)) * (1 - s) ^ (a.re - 3 / 2):= mul_one _
      have hint_neg : IntervalIntegrable (fun s : ℝ => ((1 - s ^ 2 : ℝ) : ℂ) ^ (a - 3 / 2) * ((s : ℂ) ^ (2 * j))) volume (-1) 0:= by
        have h:= (hint01.comp_sub_left 0).symm
        simpa [zero_sub,neg_sq,pow_mul] using h
      exact (intervalIntegral.integral_add_adjacent_intervals hint_neg hint01).symm
    have hneg : ∫ s : ℝ in (-1 : ℝ)..0,((1 - s ^ 2 : ℝ) : ℂ) ^ (a - 3 / 2) * ((s : ℂ) ^ (2 * j)) =
        ∫ s : ℝ in (0 : ℝ)..1,((1 - s ^ 2 : ℝ) : ℂ) ^ (a - 3 / 2) * ((s : ℂ) ^ (2 * j)):= by
      have h:= intervalIntegral.integral_comp_neg (a:= (0 : ℝ)) (b:= 1)
        (fun s : ℝ => ((1 - s ^ 2 : ℝ) : ℂ) ^ (a - 3 / 2) * ((s : ℂ) ^ (2 * j)))
      simpa [neg_zero,neg_sq,pow_mul] using h.symm
    rw [hsplit,hneg, ← two_mul (∫ s : ℝ in (0 : ℝ)..1,((1 - s ^ 2 : ℝ) : ℂ) ^ (a - 3 / 2) * ((s : ℂ) ^ (2 * j)))]
  have hsub : 2 * ∫ s : ℝ in (0 : ℝ)..1,((1 - s ^ 2 : ℝ) : ℂ) ^ (a - 3 / 2) * ((s : ℂ) ^ (2 * j)) =
      Complex.betaIntegral ((j : ℂ) + 1 / 2) (a - 1 / 2):= by
    unfold Complex.betaIntegral
    rw [intervalIntegral.integral_of_le zero_le_one,intervalIntegral.integral_of_le zero_le_one,
      integral_Ioc_eq_integral_Ioo,integral_Ioc_eq_integral_Ioo]
    have himg : (fun s : ℝ => s ^ 2) '' Ioo (0 : ℝ) 1 = Ioo (0 : ℝ) 1:= by
      ext u; constructor
      · rintro ⟨s,⟨hs0,hs1⟩,rfl⟩; exact ⟨sq_pos_of_pos hs0,by nlinarith⟩
      · rintro ⟨hu0,hu1⟩; refine ⟨√u,⟨sqrt_pos.mpr hu0, ?_⟩,Real.sq_sqrt hu0.le⟩
        rw [sqrt_lt' zero_lt_one]; linarith
    have hinj : Set.InjOn (fun s : ℝ => s ^ 2) (Ioo (0 : ℝ) 1):= by
      intro s1 hs1 s2 hs2 heq; nlinarith [hs1.1,hs2.1]
    have hderiv : ∀ s ∈ Ioo (0 : ℝ) 1,HasDerivWithinAt (fun x : ℝ => x ^ 2) (2 * s) (Ioo (0 : ℝ) 1) s :=
      fun s _ => (show HasDerivAt (fun x : ℝ => x ^ 2) (2 * s) s by simpa using hasDerivAt_pow 2 s).hasDerivWithinAt
    have hchg:= integral_image_eq_integral_abs_deriv_smul measurableSet_Ioo hderiv hinj
      (fun u : ℝ => (u : ℂ) ^ (((j : ℂ) + 1 / 2) - 1) * (1 - (u : ℂ)) ^ ((a - 1 / 2) - 1))
    rw [himg] at hchg
    rw [hchg, ← integral_const_mul]
    refine setIntegral_congr_fun measurableSet_Ioo fun s hs => ?_
    have hs0 : 0 < s:= hs.1
    rw [abs_of_pos (by linarith : 0 < 2 * s),Complex.real_smul]
    have hcp : ((s ^ 2 : ℝ) : ℂ) ^ (((j : ℂ) + 1 / 2) - 1) = (s : ℂ) ^ (2 * j) / (s : ℂ):= by
      have h1 : ((s ^ 2 : ℝ) : ℂ) = ((s : ℂ) ^ (2 : ℕ)):= by push_cast; rfl
      rw [show ((j : ℂ) + 1 / 2) - 1 = (((((2 * j : ℕ) : ℝ) - 1) / 2 : ℝ) : ℂ) by push_cast; ring,
        ← Complex.ofReal_cpow (sq_nonneg s), ← rpow_natCast s 2, ← rpow_mul hs0.le,
        show ((2 : ℕ) : ℝ) * ((((2 * j : ℕ) : ℝ) - 1) / 2) = ((2 * j : ℕ) : ℝ) - 1 by push_cast; ring,
        rpow_sub hs0,rpow_natCast,rpow_one]
      push_cast; rfl
    rw [hcp,show (a - 1 / 2) - 1 = a - 3 / 2 by ring]
    have hsne : (s : ℂ) ≠ 0:= ofReal_ne_zero.mpr hs0.ne'
    push_cast
    field_simp [hsne]
  have hB:= Complex.Gamma_mul_Gamma_eq_betaIntegral hj12 ha12
  rw [show ((j : ℂ) + 1 / 2) + (a - 1 / 2) = a + (j : ℂ) by ring] at hB
  have hGne : Complex.Gamma (a + (j : ℂ)) ≠ 0:= Complex.Gamma_ne_zero_of_re_pos (by simp; linarith)
  rw [heven,hsub]
  exact (eq_div_iff hGne).mpr (by linear_combination -hB)
lemma q_17 {a : ℂ} (ha : 1 / 2 < a.re) (r : ℝ) :
    q_9 a r =
      (Complex.Gamma a / ((√π : ℂ) * Complex.Gamma (a - 1 / 2))) *
        ∫ s : ℝ in (-1 : ℝ)..1,((1 - s ^ 2 : ℝ) : ℂ) ^ (a - 3 / 2) * (Real.cos (2 * π * r * s) : ℂ):= by
  have ha0 : 0 < a.re:= by linarith
  have ha12 : 0 < (a - 1 / 2).re:= by simp; linarith
  have hGne : Complex.Gamma (a - 1 / 2) ≠ 0:= Complex.Gamma_ne_zero_of_re_pos ha12
  have hGa_ne : Complex.Gamma a ≠ 0:= Complex.Gamma_ne_zero_of_re_pos ha0
  have hsqne : (√π : ℂ) ≠ 0:= ofReal_ne_zero.mpr (sqrt_pos.mpr pi_pos).ne'
  have hcos_ser : ∀ s : ℝ,(Real.cos (2 * π * r * s) : ℂ) =
      ∑' j : ℕ,(((-1 : ℝ) ^ j * (2 * π * r) ^ (2 * j) / ((2 * j).factorial : ℝ) : ℝ) : ℂ) * (s : ℂ) ^ (2 * j):= by
    intro s
    have h:= Real.hasSum_cos (2 * π * r * s)
    rw [← h.tsum_eq,Complex.ofReal_tsum]
    refine tsum_congr fun j => ?_
    rw [mul_pow]; push_cast; ring
  have hI_int : IntervalIntegrable (fun s : ℝ => (1 - s ^ 2) ^ (a.re - 3 / 2)) volume (-1) 1:= by
    have h01 : IntervalIntegrable (fun s : ℝ => (1 - s ^ 2) ^ (a.re - 3 / 2)) volume 0 1:= by
      have h1 : IntervalIntegrable (fun s : ℝ => (1 - s) ^ (a.re - 3 / 2)) volume 0 1:= by
        have h:= intervalIntegral.intervalIntegrable_rpow' (a:= (0 : ℝ)) (b:= 1) (r:= a.re - 3 / 2) (by linarith)
        simpa using (h.comp_sub_left 1).symm
      refine (h1.const_mul (max 1 ((2 : ℝ) ^ (a.re - 3 / 2)))).mono_fun' ?_ ?_
      · exact ((continuous_const.sub (continuous_id.pow 2)).measurable.pow_const _).aestronglyMeasurable
      · rw [uIoc_of_le zero_le_one]
        filter_upwards [ae_restrict_mem measurableSet_Ioc] with s hs
        by_cases hs1 : s = 1
        · subst hs1
          simp only [one_pow,sub_self,norm_eq_abs,abs_of_nonneg (rpow_nonneg le_rfl _)]
          exact le_mul_of_one_le_left (rpow_nonneg le_rfl _) (le_max_left _ _)
        · have h1s : 0 < 1 - s:= sub_pos.mpr (lt_of_le_of_ne hs.2 hs1)
          have h1s2 : 0 < 1 - s ^ 2:= by nlinarith [hs.1,h1s]
          rw [norm_eq_abs,abs_of_pos (rpow_pos_of_pos h1s2 _),
            show 1 - s ^ 2 = (1 + s) * (1 - s) by ring,Real.mul_rpow (by linarith [hs.1]) h1s.le]
          have hfac : (1 + s) ^ (a.re - 3 / 2) ≤ max 1 ((2 : ℝ) ^ (a.re - 3 / 2)):= by
            by_cases hpos : 0 ≤ a.re - 3 / 2
            · exact (rpow_le_rpow (by linarith [hs.1]) (by linarith [hs.2]) hpos).trans (le_max_right _ _)
            · exact (rpow_le_rpow_of_nonpos zero_lt_one (by linarith [hs.1]) (le_of_not_ge hpos)).trans
                (by rw [Real.one_rpow]; exact le_max_left _ _)
          exact mul_le_mul_of_nonneg_right hfac (by positivity)
    exact IntervalIntegrable.trans (by simpa [zero_sub,neg_sq] using (h01.comp_sub_left 0).symm) h01
  have hswap : ∫ s : ℝ in (-1 : ℝ)..1,((1 - s ^ 2 : ℝ) : ℂ) ^ (a - 3 / 2) * (Real.cos (2 * π * r * s) : ℂ) =
      ∑' j : ℕ,(((-1 : ℝ) ^ j * (2 * π * r) ^ (2 * j) / ((2 * j).factorial : ℝ) : ℝ) : ℂ) *
        ∫ s : ℝ in (-1 : ℝ)..1,((1 - s ^ 2 : ℝ) : ℂ) ^ (a - 3 / 2) * (s : ℂ) ^ (2 * j):= by
    simp_rw [hcos_ser, ← tsum_mul_left, ← intervalIntegral.integral_const_mul]
    rw [intervalIntegral.integral_of_le (by norm_num : (-1 : ℝ) ≤ 1)]
    have hsum_int : ∀ j : ℕ,Integrable (fun s : ℝ =>
        ((1 - s ^ 2 : ℝ) : ℂ) ^ (a - 3 / 2) *
          (((((-1 : ℝ) ^ j * (2 * π * r) ^ (2 * j) / ((2 * j).factorial : ℝ) : ℝ) : ℂ) * (s : ℂ) ^ (2 * j))))
        (volume.restrict (Ioc (-1 : ℝ) 1)):= by
      intro j
      refine (hI_int.1.const_mul (|(2 * π * r) ^ (2 * j) / ((2 * j).factorial : ℝ)|)).mono' ?_ ?_
      · exact (((continuous_ofReal.comp (continuous_const.sub (continuous_id.pow 2))).measurable.pow_const _).mul
          (measurable_const.mul (continuous_ofReal.measurable.pow_const _))).aestronglyMeasurable
      · filter_upwards [ae_restrict_mem measurableSet_Ioc] with s hs
        by_cases hs1 : s = 1
        · subst hs1
          simp only [one_pow,sub_self,Complex.ofReal_zero]
          by_cases h0 : a - 3 / 2 = 0
          · have hre0 : a.re - 3 / 2 = 0:= by have:= congrArg Complex.re h0; simpa using this
            rw [h0,Complex.cpow_zero,one_mul,hre0,rpow_zero,mul_one,Complex.ofReal_one,one_pow,mul_one,
              norm_real,norm_eq_abs,mul_div_assoc,abs_mul,abs_pow,abs_neg,abs_one,one_pow,one_mul]
          · simp [Complex.zero_cpow h0]; positivity
        · have h1s2 : 0 < 1 - s ^ 2:= by nlinarith [hs.1,lt_of_le_of_ne hs.2 hs1]
          rw [norm_mul,norm_mul,norm_cpow_eq_rpow_re_of_pos h1s2,norm_real,norm_eq_abs,
            norm_pow,norm_real,norm_eq_abs]
          have hre : (a - 3 / 2).re = a.re - 3 / 2:= by simp
          rw [hre]
          have hs_le : |s| ^ (2 * j) ≤ 1:= pow_le_one₀ (abs_nonneg s) (abs_le.mpr ⟨hs.1.le,hs.2⟩)
          have hcoef : |(-1 : ℝ) ^ j * (2 * π * r) ^ (2 * j) / ((2 * j).factorial : ℝ)| =
              |(2 * π * r) ^ (2 * j) / ((2 * j).factorial : ℝ)| := by
            rw [mul_div_assoc,abs_mul,abs_pow,abs_neg,abs_one,one_pow,one_mul]
          rw [hcoef]
          calc (1 - s ^ 2) ^ (a.re - 3 / 2) * (|(2 * π * r) ^ (2 * j) / ((2 * j).factorial : ℝ)| * |s| ^ (2 * j))
              ≤ (1 - s ^ 2) ^ (a.re - 3 / 2) * (|(2 * π * r) ^ (2 * j) / ((2 * j).factorial : ℝ)| * 1) :=
                mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hs_le (abs_nonneg _)) (by positivity)
            _ = |(2 * π * r) ^ (2 * j) / ((2 * j).factorial : ℝ)| * (1 - s ^ 2) ^ (a.re - 3 / 2):= by ring
    have hnorm_sum : Summable (fun j : ℕ => ∫ s in Ioc (-1 : ℝ) 1,
        ‖((1 - s ^ 2 : ℝ) : ℂ) ^ (a - 3 / 2) *
          (((((-1 : ℝ) ^ j * (2 * π * r) ^ (2 * j) / ((2 * j).factorial : ℝ) : ℝ) : ℂ) * (s : ℂ) ^ (2 * j)))‖):= by
      let M0 : ℝ:= ∫ s in Ioc (-1 : ℝ) 1,(1 - s ^ 2) ^ (a.re - 3 / 2)
      have hM0 : 0 ≤ M0:= setIntegral_nonneg measurableSet_Ioc fun s hs => by
        by_cases hs1 : s = 1
        · subst hs1; simp only [one_pow,sub_self]; exact rpow_nonneg le_rfl _
        · exact rpow_nonneg (by nlinarith [hs.1,lt_of_le_of_ne hs.2 hs1]) _
      have hs_exp : Summable (fun j : ℕ => ((2 * π * |r|) ^ (2 * j) / ((2 * j).factorial : ℝ)) * M0):= by
        have h1 : Summable (fun k : ℕ => (2 * π * |r|) ^ k / (k.factorial : ℝ)) :=
          Real.summable_pow_div_factorial _
        exact (h1.comp_injective (fun x y (h : 2 * x = 2 * y) => by omega)).mul_right M0
      refine Summable.of_nonneg_of_le (fun j => setIntegral_nonneg measurableSet_Ioc fun _ _ => norm_nonneg _)
        (fun j => ?_) hs_exp
      calc ∫ s in Ioc (-1 : ℝ) 1, ‖_‖
          ≤ ∫ s in Ioc (-1 : ℝ) 1,((2 * π * |r|) ^ (2 * j) / ((2 * j).factorial : ℝ)) * (1 - s ^ 2) ^ (a.re - 3 / 2):= by
            refine setIntegral_mono_on (hsum_int j).norm (hI_int.1.const_mul _) measurableSet_Ioc fun s hs => ?_
            by_cases hs1 : s = 1
            · subst hs1
              simp only [one_pow,sub_self,Complex.ofReal_zero]
              by_cases h0 : a - 3 / 2 = 0
              · have hre0 : a.re - 3 / 2 = 0:= by have:= congrArg Complex.re h0; simpa using this
                rw [h0,Complex.cpow_zero,one_mul,hre0,rpow_zero,mul_one,Complex.ofReal_one,one_pow,mul_one,
                  norm_real,norm_eq_abs,abs_div,abs_mul,abs_pow,abs_neg,abs_one,one_pow,one_mul,
                  abs_pow,abs_mul,abs_mul,abs_of_pos (zero_lt_two : (0 : ℝ) < 2),abs_of_pos pi_pos,
                  abs_of_pos ((Nat.cast_pos (α := ℝ)).mpr (Nat.factorial_pos (2 * j)))]
              · simp [Complex.zero_cpow h0]; positivity
            · have h1s2 : 0 < 1 - s ^ 2:= by nlinarith [hs.1,lt_of_le_of_ne hs.2 hs1]
              rw [norm_mul,norm_mul,norm_cpow_eq_rpow_re_of_pos h1s2,norm_real,norm_eq_abs,
                norm_pow,norm_real,norm_eq_abs]
              have hre : (a - 3 / 2).re = a.re - 3 / 2:= by simp
              rw [hre]
              have hs_le : |s| ^ (2 * j) ≤ 1:= pow_le_one₀ (abs_nonneg s) (abs_le.mpr ⟨hs.1.le,hs.2⟩)
              have hcoef : |(-1 : ℝ) ^ j * (2 * π * r) ^ (2 * j) / ((2 * j).factorial : ℝ)| =
                  (2 * π * |r|) ^ (2 * j) / ((2 * j).factorial : ℝ):= by
                rw [abs_div,abs_mul,abs_pow,abs_neg,abs_one,one_pow,one_mul,abs_pow,
                  abs_mul,abs_mul,abs_of_pos (zero_lt_two : (0 : ℝ) < 2),abs_of_pos pi_pos,
                  abs_of_pos ((Nat.cast_pos (α := ℝ)).mpr (Nat.factorial_pos (2 * j)))]
              rw [hcoef]
              calc (1 - s ^ 2) ^ (a.re - 3 / 2) * (((2 * π * |r|) ^ (2 * j) / ((2 * j).factorial : ℝ)) * |s| ^ (2 * j))
                  ≤ (1 - s ^ 2) ^ (a.re - 3 / 2) * (((2 * π * |r|) ^ (2 * j) / ((2 * j).factorial : ℝ)) * 1) :=
                    mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hs_le (by positivity)) (by positivity)
                _ = ((2 * π * |r|) ^ (2 * j) / ((2 * j).factorial : ℝ)) * (1 - s ^ 2) ^ (a.re - 3 / 2):= by ring
        _ = ((2 * π * |r|) ^ (2 * j) / ((2 * j).factorial : ℝ)) * M0:= integral_const_mul _ _
    rw [← integral_tsum_of_summable_integral_norm hsum_int hnorm_sum]
    refine tsum_congr fun j => ?_
    rw [intervalIntegral.integral_of_le (by norm_num : (-1 : ℝ) ≤ 1)]
    refine setIntegral_congr_fun measurableSet_Ioc fun s _ => by ring
  rw [hswap, ← tsum_mul_left]
  unfold q_9
  refine tsum_congr fun j => ?_
  rw [q_16 ha j]
  have hfac_half : (j.factorial : ℂ) * Complex.Gamma ((j : ℂ) + 1 / 2) =
      ((2 * j).factorial : ℂ) * (√π : ℂ) / (4 : ℂ) ^ j:= by
    have hR : (j.factorial : ℝ) * Gamma ((j : ℝ) + 1 / 2) = ((2 * j).factorial : ℝ) * √π / (4 : ℝ) ^ j:= by
      induction j with
      | zero => norm_num [Gamma_one_half_eq]
      | succ k ih =>
        rw [Nat.cast_succ,show (k : ℝ) + 1 + 1 / 2 = ((k : ℝ) + 1 / 2) + 1 by ring,
          Gamma_add_one (by positivity),Nat.factorial_succ,Nat.cast_mul]
        have h2 : (2 * (k + 1)).factorial = (2 * k + 2) * (2 * k + 1) * (2 * k).factorial:= by
          rw [show 2 * (k + 1) = (2 * k + 1) + 1 by omega,Nat.factorial_succ,Nat.factorial_succ]; ring
        rw [h2,Nat.cast_mul,Nat.cast_mul,pow_succ]
        calc ((k + 1 : ℕ) : ℝ) * (k.factorial : ℝ) * (((k : ℝ) + 1 / 2) * Gamma ((k : ℝ) + 1 / 2))
            = ((k + 1 : ℕ) : ℝ) * ((k : ℝ) + 1 / 2) * ((k.factorial : ℝ) * Gamma ((k : ℝ) + 1 / 2)):= by ring
          _ = ((k + 1 : ℕ) : ℝ) * ((k : ℝ) + 1 / 2) * (((2 * k).factorial : ℝ) * √π / (4 : ℝ) ^ k):= by rw [ih]
          _ = ((2 * k + 2 : ℕ) : ℝ) * ((2 * k + 1 : ℕ) : ℝ) * ((2 * k).factorial : ℝ) * √π / ((4 : ℝ) ^ k * 4):= by
              push_cast; ring
    rw [show (j : ℂ) + 1 / 2 = (((j : ℝ) + 1 / 2 : ℝ) : ℂ) by push_cast; rfl,Complex.Gamma_ofReal]
    have hC:= congrArg Complex.ofReal hR
    simpa [Complex.ofReal_mul,Complex.ofReal_div,Complex.ofReal_pow,Complex.ofReal_natCast] using hC
  have ha_ne : ∀ k : ℕ,a + (k : ℂ) ≠ 0:= fun k h0 => by
    have:= congrArg Complex.re h0; simp at this; linarith
  rw [q_4 a j ha_ne]
  have h2j_ne : ((2 * j).factorial : ℂ) ≠ 0:= Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero _)
  have hj_ne : (j.factorial : ℂ) ≠ 0:= Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero _)
  have hr_ne : q_0 a j ≠ 0:= q_6 ha0 j
  have h4_ne : (4 : ℂ) ^ j ≠ 0:= pow_ne_zero j (by norm_num)
  have hG_half_eq : Complex.Gamma ((j : ℂ) + 1 / 2) =
      ((2 * j).factorial : ℂ) * (√π : ℂ) / ((4 : ℂ) ^ j * (j.factorial : ℂ)):= by
    rw [eq_div_iff (mul_ne_zero h4_ne hj_ne)]
    rw [eq_div_iff h4_ne] at hfac_half
    linear_combination hfac_half
  rw [hG_half_eq]
  unfold q_8
  have hpow2 : (2 * π * r : ℂ) ^ (2 * j) = (4 : ℂ) ^ j * ((π * r : ℂ) ^ 2) ^ j:= by
    rw [pow_mul,show (2 * π * r : ℂ) ^ 2 = 4 * (π * r : ℂ) ^ 2 by ring,mul_pow]
  set Ga1:= Complex.Gamma (a - 1 / 2)
  have hnegpow : (-((π : ℂ) * (r : ℂ)) ^ 2) ^ j = (-1 : ℂ) ^ j * (((π : ℂ) * (r : ℂ)) ^ 2) ^ j:= by
    rw [← mul_pow]; congr 1; ring
  push_cast
  rw [hpow2,hnegpow]
  field_simp [hGne,hGa_ne,hsqne,h2j_ne,hj_ne,hr_ne,h4_ne]
lemma q_18 {a : ℂ} (ha : 1 / 2 < a.re) (r : ℝ) :
    ‖q_9 a r‖ ≤ ‖a - 1 / 2‖ / (a.re - 1 / 2):= by
  rw [q_17 ha r,norm_mul,norm_div,norm_mul,norm_real,norm_eq_abs,
    abs_of_pos (sqrt_pos.mpr pi_pos)]
  have ha0 : 0 < a.re:= by linarith
  have ha_half : a - 1 / 2 ≠ 0:= fun h0 => by have:= congrArg Complex.re h0; simp at this; linarith
  have hgam:= q_14 ha0 ha_half
  have hint_val : ∫ s : ℝ in (-1 : ℝ)..1,(1 - s ^ 2) ^ (a.re - 3 / 2) =
      Gamma (a.re - 1 / 2) * √π / Gamma a.re:= by
    have hC:= q_16 (a:= (a.re : ℂ)) (by simpa using ha) 0
    simp only [mul_zero,pow_zero,mul_one,Nat.cast_zero,add_zero,zero_add] at hC
    have hL : ∫ s : ℝ in (-1 : ℝ)..1,((1 - s ^ 2 : ℝ) : ℂ) ^ ((a.re : ℂ) - 3 / 2) =
        ((∫ s : ℝ in (-1 : ℝ)..1,(1 - s ^ 2) ^ (a.re - 3 / 2) : ℝ) : ℂ):= by
      rw [← intervalIntegral.integral_ofReal]
      refine intervalIntegral.integral_congr_ae ?_
      have hne : ∀ᵐ s : ℝ ∂volume,s ≠ 1:= ae_iff.mpr (by simp)
      filter_upwards [hne] with s hs1 hs
      rw [uIoc_of_le (by norm_num : (-1 : ℝ) ≤ 1)] at hs
      have h1s2 : 0 < 1 - s ^ 2:= by nlinarith [hs.1,lt_of_le_of_ne hs.2 hs1]
      rw [show ((a.re : ℂ) - 3 / 2) = ((a.re - 3 / 2 : ℝ) : ℂ) by push_cast; rfl,Complex.ofReal_cpow h1s2.le]
    rw [hL,show ((a.re : ℂ) - 1 / 2) = ((a.re - 1 / 2 : ℝ) : ℂ) by push_cast; rfl,
      show (1 / 2 : ℂ) = ((1 / 2 : ℝ) : ℂ) by norm_num,
      Complex.Gamma_ofReal,Complex.Gamma_ofReal,Complex.Gamma_ofReal,Gamma_one_half_eq,
      ← Complex.ofReal_mul, ← Complex.ofReal_div] at hC
    exact Complex.ofReal_injective hC
  have hint_I : IntervalIntegrable (fun s : ℝ => (1 - s ^ 2) ^ (a.re - 3 / 2)) volume (-1) 1:= by
    have h01 : IntervalIntegrable (fun s : ℝ => (1 - s ^ 2) ^ (a.re - 3 / 2)) volume 0 1:= by
      have h1 : IntervalIntegrable (fun s : ℝ => (1 - s) ^ (a.re - 3 / 2)) volume 0 1:= by
        simpa using ((intervalIntegral.intervalIntegrable_rpow' (a:= (0 : ℝ)) (b:= 1) (r:= a.re - 3 / 2) (by linarith)).comp_sub_left 1).symm
      refine (h1.const_mul (max 1 ((2 : ℝ) ^ (a.re - 3 / 2)))).mono_fun'
        ((continuous_const.sub (continuous_id.pow 2)).measurable.pow_const _).aestronglyMeasurable ?_
      rw [uIoc_of_le zero_le_one]
      filter_upwards [ae_restrict_mem measurableSet_Ioc] with s hs
      by_cases hs1 : s = 1
      · subst hs1
        simp only [one_pow,sub_self,norm_eq_abs,abs_of_nonneg (rpow_nonneg le_rfl _)]
        exact le_mul_of_one_le_left (rpow_nonneg le_rfl _) (le_max_left _ _)
      · have h1s : 0 < 1 - s:= sub_pos.mpr (lt_of_le_of_ne hs.2 hs1)
        have h1s2 : 0 < 1 - s ^ 2:= by nlinarith [hs.1,h1s]
        rw [norm_eq_abs,abs_of_pos (rpow_pos_of_pos h1s2 _),
          show 1 - s ^ 2 = (1 + s) * (1 - s) by ring,Real.mul_rpow (by linarith [hs.1]) h1s.le]
        have hfac : (1 + s) ^ (a.re - 3 / 2) ≤ max 1 ((2 : ℝ) ^ (a.re - 3 / 2)):= by
          by_cases hpos : 0 ≤ a.re - 3 / 2
          · exact (rpow_le_rpow (by linarith [hs.1]) (by linarith [hs.2]) hpos).trans (le_max_right _ _)
          · exact (rpow_le_rpow_of_nonpos zero_lt_one (by linarith [hs.1]) (le_of_not_ge hpos)).trans
              (by rw [Real.one_rpow]; exact le_max_left _ _)
        exact mul_le_mul_of_nonneg_right hfac (by positivity)
    exact IntervalIntegrable.trans (by simpa [zero_sub,neg_sq] using (h01.comp_sub_left 0).symm) h01
  have hI_le : ‖∫ s : ℝ in (-1 : ℝ)..1,((1 - s ^ 2 : ℝ) : ℂ) ^ (a - 3 / 2) * (Real.cos (2 * π * r * s) : ℂ)‖ ≤
      Gamma (a.re - 1 / 2) * √π / Gamma a.re:= by
    rw [← hint_val]
    refine intervalIntegral.norm_integral_le_of_norm_le (by norm_num : (-1 : ℝ) ≤ 1) ?_ hint_I
    filter_upwards with s hs
    by_cases hs1 : s = 1
    · subst hs1
      simp only [one_pow,sub_self,Complex.ofReal_zero]
      by_cases h0 : a - 3 / 2 = 0
      · have hre0 : a.re - 3 / 2 = 0:= by have:= congrArg Complex.re h0; simpa using this
        rw [h0,Complex.cpow_zero,one_mul,hre0,rpow_zero,norm_real,norm_eq_abs]
        exact Real.abs_cos_le_one _
      · simp [Complex.zero_cpow h0]; positivity
    · have h1s2 : 0 < 1 - s ^ 2:= by nlinarith [hs.1,lt_of_le_of_ne hs.2 hs1]
      rw [norm_mul,norm_cpow_eq_rpow_re_of_pos h1s2,norm_real,norm_eq_abs]
      have hre : (a - 3 / 2).re = a.re - 3 / 2:= by simp
      rw [hre]
      exact mul_le_of_le_one_right (rpow_pos_of_pos h1s2 _).le (Real.abs_cos_le_one _)
  have hGstep : Gamma (a.re + 1 / 2) = (a.re - 1 / 2) * Gamma (a.re - 1 / 2):= by
    rw [show a.re + 1 / 2 = (a.re - 1 / 2) + 1 by ring,Gamma_add_one (by linarith)]
  have hG_a : Gamma a.re ≠ 0:= (Gamma_pos_of_pos ha0).ne'
  have hG_ah : Gamma (a.re - 1 / 2) ≠ 0:= (Gamma_pos_of_pos (by linarith)).ne'
  have hsq : √π ≠ 0:= (sqrt_pos.mpr pi_pos).ne'
  have hsub_pos : 0 < a.re - 1 / 2:= by linarith
  have hgam' : ‖Complex.Gamma a‖ / (√π * ‖Complex.Gamma (a - 1 / 2)‖) ≤
      ‖a - 1 / 2‖ * (Gamma a.re / Gamma (a.re + 1 / 2)) / √π := by
    rw [norm_div] at hgam
    rw [div_mul_eq_div_div,div_right_comm]
    exact div_le_div_of_nonneg_right hgam (sqrt_nonneg _)
  calc ‖Complex.Gamma a‖ / (√π * ‖Complex.Gamma (a - 1 / 2)‖) *
        ‖∫ s : ℝ in (-1 : ℝ)..1,((1 - s ^ 2 : ℝ) : ℂ) ^ (a - 3 / 2) * (Real.cos (2 * π * r * s) : ℂ)‖
      ≤ (‖a - 1 / 2‖ * (Gamma a.re / Gamma (a.re + 1 / 2)) / √π) *
          (Gamma (a.re - 1 / 2) * √π / Gamma a.re) :=
        mul_le_mul hgam' hI_le (norm_nonneg _) (by positivity)
    _ = ‖a - 1 / 2‖ / (a.re - 1 / 2):= by
        rw [hGstep]
        set t : ℝ:= a.re - 1 / 2
        field_simp [hG_a,hG_ah,hsq,hsub_pos.ne']
lemma q_19 {a : ℂ} (ha : 0 < a.re) (r : ℝ) :
    HasDerivAt (q_9 a) (-2 * (π : ℂ) ^ 2 * (r : ℂ) / a * q_9 (a + 1) r) r:= by
  have ha_ne : a ≠ 0:= fun h0 => by have:= congrArg Complex.re h0; simp at this; linarith
  let R : ℝ:= |r| + 1
  have hRpos : 0 < R:= by dsimp [R]; positivity
  have hmem : r ∈ ball r 1:= Metric.mem_ball_self one_pos
  have hterm_deriv : ∀ j : ℕ, ∀ x : ℝ,
      HasDerivAt (fun t : ℝ => q_8 a t j)
        (if j = 0 then 0 else (-2 * (π : ℂ) ^ 2 * (x : ℂ) / a) * q_8 (a + 1) x (j - 1)) x:= by
    intro j x
    cases j with
    | zero =>
      simp only [q_8,pow_zero,Nat.factorial_zero,Nat.cast_one,q_1,mul_one,div_one, ↓reduceIte]
      exact hasDerivAt_const x (1 : ℂ)
    | succ k =>
      simp only [Nat.succ_ne_zero, ↓reduceIte,Nat.add_sub_cancel]
      unfold q_8
      have hbase : HasDerivAt (fun t : ℝ => ((-(π * t) ^ 2 : ℝ) : ℂ)) (-2 * (π : ℂ) ^ 2 * (x : ℂ)) x:= by
        have h1 : HasDerivAt (fun t : ℝ => -(π * t) ^ 2) (-2 * π ^ 2 * x) x:= by
          have h2:= ((hasDerivAt_id x).const_mul π).pow 2 |>.neg
          exact h2.congr_deriv (by norm_num; ring)
        simpa [Complex.ofReal_mul,Complex.ofReal_neg,Complex.ofReal_pow] using h1.ofReal_comp
      have hp:= (hbase.pow (k + 1)).div_const (((k + 1).factorial : ℂ) * q_0 a (k + 1))
      refine hp.congr_deriv ?_
      rw [Nat.factorial_succ,Nat.cast_mul,q_3]
      have hk1 : ((k + 1 : ℕ) : ℂ) ≠ 0:= Nat.cast_ne_zero.mpr (Nat.succ_ne_zero k)
      have hkf : (k.factorial : ℂ) ≠ 0:= Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero k)
      have hr : q_0 (a + 1) k ≠ 0:= q_6 (by simp; linarith) k
      push_cast
      field_simp [ha_ne,hk1,hkf,hr]
  let c : ℝ:= min 1 a.re
  have hc : 0 < c:= lt_min one_pos ha
  let u : ℕ → ℝ:= fun j =>
    if j = 0 then 0 else (2 * π ^ 2 * R / ‖a‖) * (c⁻¹ * (((π * R) ^ 2) ^ (j - 1) / ((j - 1).factorial : ℝ)))
  have hu_sum : Summable u:= by
    have hs : Summable (fun k : ℕ => (2 * π ^ 2 * R / ‖a‖) * (c⁻¹ * (((π * R) ^ 2) ^ k / (k.factorial : ℝ)))) :=
      ((Real.summable_pow_div_factorial ((π * R) ^ 2)).mul_left c⁻¹).mul_left _
    rw [← summable_nat_add_iff 1]
    simpa [u] using hs
  have hbound : ∀ j : ℕ, ∀ x ∈ ball r 1,
      ‖if j = 0 then 0 else (-2 * (π : ℂ) ^ 2 * (x : ℂ) / a) * q_8 (a + 1) x (j - 1)‖ ≤ u j:= by
    intro j x hx
    cases j with
    | zero => simp [u]
    | succ k =>
      simp only [Nat.succ_ne_zero, ↓reduceIte,Nat.add_sub_cancel,u]
      have hxR : |x| ≤ R:= by
        rw [mem_ball,Real.dist_eq] at hx
        dsimp [R]; linarith [abs_sub_abs_le_abs_sub x r]
      rw [norm_mul,norm_div,norm_mul,norm_mul,norm_neg,Complex.norm_ofNat,norm_pow,
        norm_real,norm_real,norm_eq_abs,norm_eq_abs,abs_of_pos pi_pos]
      have h1 : 2 * π ^ 2 * |x| / ‖a‖ ≤ 2 * π ^ 2 * R / ‖a‖ :=
        div_le_div_of_nonneg_right (by nlinarith [pi_pos]) (norm_nonneg a)
      have h2 : ‖q_8 (a + 1) x k‖ ≤ c⁻¹ * (((π * R) ^ 2) ^ k / (k.factorial : ℝ)):= by
        unfold q_8
        rw [norm_div,norm_pow,norm_real,norm_eq_abs,abs_neg,abs_of_nonneg (sq_nonneg _),
          norm_mul,Complex.norm_natCast]
        have hxr : (π * x) ^ 2 ≤ (π * R) ^ 2:= by
          rw [mul_pow,mul_pow]
          refine mul_le_mul_of_nonneg_left ?_ (sq_nonneg π)
          rw [← sq_abs x]; exact pow_le_pow_left₀ (abs_nonneg x) hxR 2
        have hden : c * (k.factorial : ℝ) ≤ (k.factorial : ℝ) * ‖q_0 (a + 1) k‖ := by
          have hr:= q_7 (a:= a + 1) (δ := a.re) ha (by simp) k
          have hf1 : (1 : ℝ) ≤ ((k - 1).factorial : ℝ):= by exact_mod_cast Nat.factorial_pos (k - 1)
          have hge : c ≤ ‖q_0 (a + 1) k‖ := (le_mul_of_one_le_right hc.le hf1).trans hr
          calc c * (k.factorial : ℝ) = (k.factorial : ℝ) * c:= mul_comm _ _
            _ ≤ (k.factorial : ℝ) * ‖q_0 (a + 1) k‖ := mul_le_mul_of_nonneg_left hge (by positivity)
        calc ((π * x) ^ 2) ^ k / ((k.factorial : ℝ) * ‖q_0 (a + 1) k‖)
            ≤ ((π * R) ^ 2) ^ k / (c * (k.factorial : ℝ)) :=
              div_le_div₀ (by positivity) (pow_le_pow_left₀ (sq_nonneg _) hxr k) (by positivity) hden
          _ = c⁻¹ * (((π * R) ^ 2) ^ k / (k.factorial : ℝ)):= by ring
      exact mul_le_mul h1 h2 (norm_nonneg _) (by positivity)
  have hhd:= hasDerivAt_tsum_of_isPreconnected hu_sum isOpen_ball (convex_ball r 1).isPreconnected
    (fun j x _ => hterm_deriv j x) hbound hmem (q_10 ha r) hmem
  have hsum_eq : ∑' j : ℕ,(if j = 0 then (0 : ℂ) else (-2 * (π : ℂ) ^ 2 * (r : ℂ) / a) * q_8 (a + 1) r (j - 1)) =
      -2 * (π : ℂ) ^ 2 * (r : ℂ) / a * q_9 (a + 1) r:= by
    have hsum : Summable (fun j : ℕ => if j = 0 then (0 : ℂ) else (-2 * (π : ℂ) ^ 2 * (r : ℂ) / a) * q_8 (a + 1) r (j - 1)):= by
      rw [← summable_nat_add_iff 1]
      have h1:= (q_10 (a:= a + 1) (by simp; linarith) r).mul_left (-2 * (π : ℂ) ^ 2 * (r : ℂ) / a)
      exact h1.congr fun j => by simp
    rw [hsum.tsum_eq_zero_add]
    simp only [↓reduceIte,zero_add,Nat.succ_ne_zero,Nat.add_sub_cancel]
    rw [tsum_mul_left]; rfl
  rw [hsum_eq] at hhd
  exact hhd
lemma q_21 {a : ℂ} {ε : ℝ} (hε0 : 0 < ε) (hε1 : ε < 1 / 2)
    (hare : a.re = 1 + ε) {φ φ' : ℝ → ℝ}
    (hφ_deriv : ∀ s : ℝ,HasDerivAt φ (φ' s) s) (hφ'_cont : Continuous φ')
    (hφ_bd : ∀ s ∈ Icc (-1 : ℝ) 1, |φ s| ≤ 1 ∧ |φ' s| ≤ 1)
    {r : ℝ} (hr : 2 ≤ r) :
    ‖∫ s : ℝ in (-1 : ℝ)..1,((φ s : ℝ) : ℂ) * ((1 - s ^ 2 : ℝ) : ℂ) ^ (a - 3 / 2) *
        Complex.exp (2 * π * Complex.I * (r : ℂ) * (s : ℂ))‖ ≤
      (2 / (1 / 2 + ε) + (1 + 2 * ‖a - 3 / 2‖) / (π * (1 / 2 - ε)) + 2 / π) * r ^ (-(1 / 2 + ε)):= by
  have hrpos : 0 < r:= by linarith
  let d : ℝ:= 1 / r
  have hd_pos : 0 < d:= by dsimp [d]; positivity
  have hd_half : d ≤ 1 / 2:= by dsimp [d]; rw [one_div,one_div]; exact inv_anti₀ two_pos hr
  have h1 : -1 ≤ -1 + d:= by linarith
  have h2 : -1 + d ≤ 1 - d:= by linarith
  have h3 : 1 - d ≤ 1:= by linarith
  let f : ℝ → ℂ:= fun s =>
    ((φ s : ℝ) : ℂ) * ((1 - s ^ 2 : ℝ) : ℂ) ^ (a - 3 / 2) *
      Complex.exp (2 * π * Complex.I * (r : ℂ) * (s : ℂ))
  have hf_norm : ∀ s ∈ Ioo (-1 : ℝ) 1, ‖f s‖ ≤ (1 - s ^ 2) ^ (ε - 1 / 2):= by
    intro s hs
    have h1s2 : 0 < 1 - s ^ 2:= by nlinarith [hs.1,hs.2]
    dsimp only [f]
    rw [norm_mul,norm_mul,norm_real,norm_eq_abs,
      norm_cpow_eq_rpow_re_of_pos h1s2,Complex.norm_exp]
    have him : (2 * π * Complex.I * (r : ℂ) * (s : ℂ)).re = 0:= by
      rw [show (2 * π * Complex.I * (r : ℂ) * (s : ℂ)) = ((2 * π * r * s : ℝ) : ℂ) * Complex.I by push_cast; ring]
      simp only [Complex.mul_re,Complex.ofReal_re,Complex.ofReal_im,Complex.I_re,Complex.I_im]; norm_num
    rw [him,exp_zero,mul_one]
    have hre : (a - 3 / 2).re = ε - 1 / 2:= by simp [hare]; ring
    rw [hre]
    exact mul_le_of_le_one_left (rpow_pos_of_pos h1s2 _).le (hφ_bd s ⟨hs.1.le,hs.2.le⟩).1
  have hbase_int : IntervalIntegrable (fun s : ℝ => (1 - s ^ 2) ^ (ε - 1 / 2)) volume (-1) 1:= by
    have h01 : IntervalIntegrable (fun s : ℝ => (1 - s ^ 2) ^ (ε - 1 / 2)) volume 0 1:= by
      have h1' : IntervalIntegrable (fun s : ℝ => (1 - s) ^ (ε - 1 / 2)) volume 0 1:= by
        simpa using ((intervalIntegral.intervalIntegrable_rpow' (a:= (0 : ℝ)) (b:= 1) (r:= ε - 1 / 2) (by linarith)).comp_sub_left 1).symm
      refine h1'.mono_fun' ((continuous_const.sub (continuous_id.pow 2)).measurable.pow_const _).aestronglyMeasurable ?_
      rw [uIoc_of_le zero_le_one]
      filter_upwards [ae_restrict_mem measurableSet_Ioc] with s hs
      by_cases hs1 : s = 1
      · subst hs1
        simp only [one_pow,sub_self,norm_eq_abs,abs_of_nonneg (rpow_nonneg le_rfl _)]
        exact le_rfl
      · have h1s : 0 < 1 - s:= sub_pos.mpr (lt_of_le_of_ne hs.2 hs1)
        have h1s2 : 0 < 1 - s ^ 2:= by nlinarith [hs.1,h1s]
        rw [norm_eq_abs,abs_of_pos (rpow_pos_of_pos h1s2 _)]
        exact rpow_le_rpow_of_nonpos h1s (by nlinarith [hs.1]) (by linarith)
    exact IntervalIntegrable.trans (by simpa [zero_sub,neg_sq] using (h01.comp_sub_left 0).symm) h01
  have hf_int : IntervalIntegrable f volume (-1) 1:= by
    refine hbase_int.mono_fun' ?_ ?_
    · have hφc : Continuous φ := continuous_iff_continuousAt.mpr fun s => (hφ_deriv s).continuousAt
      have hm : Measurable f :=
        ((continuous_ofReal.comp hφc).measurable.mul
          ((continuous_ofReal.comp (continuous_const.sub (continuous_id.pow 2))).measurable.pow_const _)).mul
          (Complex.continuous_exp.comp (continuous_const.mul continuous_ofReal)).measurable
      exact hm.aestronglyMeasurable
    · rw [uIoc_of_le (by norm_num : (-1 : ℝ) ≤ 1)]
      filter_upwards [ae_restrict_mem measurableSet_Ioc] with s hs
      by_cases hs1 : s = 1
      · subst hs1
        have hne : a - 3 / 2 ≠ 0:= fun h0 => by have:= congrArg Complex.re h0; simp [hare] at this; linarith
        simp [f,Complex.zero_cpow hne]; positivity
      · exact hf_norm s ⟨hs.1,lt_of_le_of_ne hs.2 hs1⟩
  have hsplit : ∫ s in (-1 : ℝ)..1,f s =
      (∫ s in (-1 : ℝ)..(-1 + d),f s) + (∫ s in (-1 + d)..(1 - d),f s) + (∫ s in (1 - d)..1,f s):= by
    have hL : IntervalIntegrable f volume (-1) (-1 + d):= hf_int.mono_set (uIcc_subset_uIcc (by simp) (by rw [uIcc_of_le (by norm_num)]; exact ⟨h1,by linarith⟩))
    have hM : IntervalIntegrable f volume (-1 + d) (1 - d):= hf_int.mono_set (uIcc_subset_uIcc (by rw [uIcc_of_le (by norm_num)]; exact ⟨h1,by linarith⟩) (by rw [uIcc_of_le (by norm_num)]; exact ⟨by linarith,h3⟩))
    have hR : IntervalIntegrable f volume (1 - d) 1:= hf_int.mono_set (uIcc_subset_uIcc (by rw [uIcc_of_le (by norm_num)]; exact ⟨by linarith,h3⟩) (by simp))
    rw [intervalIntegral.integral_add_adjacent_intervals hL hM,intervalIntegral.integral_add_adjacent_intervals (hL.trans hM) hR]
  have hRight : ‖∫ s in (1 - d)..1,f s‖ ≤ r ^ (-(1 / 2 + ε)) / (1 / 2 + ε):= by
    have hi : IntervalIntegrable (fun s : ℝ => (1 - s) ^ (ε - 1 / 2)) volume (1 - d) 1:= by
      have h:= (intervalIntegral.intervalIntegrable_rpow' (a:= (0 : ℝ)) (b:= d) (r:= ε - 1 / 2) (by linarith)).comp_sub_left 1
      simpa using h.symm
    have hle : ‖∫ s in (1 - d)..1,f s‖ ≤ ∫ s in (1 - d)..1,(1 - s) ^ (ε - 1 / 2):= by
      refine intervalIntegral.norm_integral_le_of_norm_le h3 ?_ hi
      filter_upwards with s hs
      by_cases hs1 : s = 1
      · subst hs1
        have hne : a - 3 / 2 ≠ 0:= fun h0 => by have:= congrArg Complex.re h0; simp [hare] at this; linarith
        simp [f,Complex.zero_cpow hne]; positivity
      · have h1s : 0 < 1 - s:= sub_pos.mpr (lt_of_le_of_ne hs.2 hs1)
        exact (hf_norm s ⟨by linarith [hs.1],lt_of_le_of_ne hs.2 hs1⟩).trans
          (rpow_le_rpow_of_nonpos h1s (by nlinarith [hs.1,hd_half]) (by linarith))
    have hev : ∫ s in (1 - d)..1,(1 - s) ^ (ε - 1 / 2) = r ^ (-(1 / 2 + ε)) / (1 / 2 + ε):= by
      have hsub:= intervalIntegral.integral_comp_sub_left (fun u : ℝ => u ^ (ε - 1 / 2)) 1 (a:= 1 - d) (b:= 1)
      simp only [sub_self,sub_sub_cancel] at hsub
      rw [hsub,integral_rpow (Or.inl (by linarith : (-1 : ℝ) < ε - 1 / 2)),
        zero_rpow (by linarith),sub_zero]
      rw [show ε - 1 / 2 + 1 = 1 / 2 + ε by ring,show d = r⁻¹ by simp [d],
        Real.inv_rpow hrpos.le, ← rpow_neg hrpos.le]
    exact hle.trans hev.le
  have hLeft : ‖∫ s in (-1 : ℝ)..(-1 + d),f s‖ ≤ r ^ (-(1 / 2 + ε)) / (1 / 2 + ε):= by
    have hi : IntervalIntegrable (fun s : ℝ => (1 + s) ^ (ε - 1 / 2)) volume (-1) (-1 + d):= by
      have h:= (intervalIntegral.intervalIntegrable_rpow' (a:= (0 : ℝ)) (b:= d) (r:= ε - 1 / 2) (by linarith)).comp_add_left 1
      convert h using 1 <;> ring
    have hle : ‖∫ s in (-1 : ℝ)..(-1 + d),f s‖ ≤ ∫ s in (-1 : ℝ)..(-1 + d),(1 + s) ^ (ε - 1 / 2):= by
      refine intervalIntegral.norm_integral_le_of_norm_le h1 ?_ hi
      filter_upwards with s hs
      have h1s : 0 < 1 + s:= by linarith [hs.1]
      exact (hf_norm s ⟨hs.1,by linarith [hs.2,hd_half]⟩).trans
        (rpow_le_rpow_of_nonpos h1s (by nlinarith [hs.2,hd_half]) (by linarith))
    have hev : ∫ s in (-1 : ℝ)..(-1 + d),(1 + s) ^ (ε - 1 / 2) = r ^ (-(1 / 2 + ε)) / (1 / 2 + ε):= by
      have hsub:= intervalIntegral.integral_comp_add_left (fun u : ℝ => u ^ (ε - 1 / 2)) 1 (a:= -1) (b:= -1 + d)
      simp only [add_neg_cancel,show 1 + (-1 + d) = d by ring] at hsub
      rw [hsub,integral_rpow (Or.inl (by linarith : (-1 : ℝ) < ε - 1 / 2)),
        zero_rpow (by linarith),sub_zero]
      rw [show ε - 1 / 2 + 1 = 1 / 2 + ε by ring,show d = r⁻¹ by simp [d],
        Real.inv_rpow hrpos.le, ← rpow_neg hrpos.le]
    exact hle.trans hev.le
  have hMid : ‖∫ s in (-1 + d)..(1 - d),f s‖ ≤
      ((1 + 2 * ‖a - 3 / 2‖) / (π * (1 / 2 - ε)) + 2 / π) * r ^ (-(1 / 2 + ε)):= by
    let u : ℝ → ℂ:= fun s => ((φ s : ℝ) : ℂ) * ((1 - s ^ 2 : ℝ) : ℂ) ^ (a - 3 / 2)
    let u' : ℝ → ℂ:= fun s =>
      ((φ' s : ℝ) : ℂ) * ((1 - s ^ 2 : ℝ) : ℂ) ^ (a - 3 / 2) +
      ((φ s : ℝ) : ℂ) * ((a - 3 / 2) * ((1 - s ^ 2 : ℝ) : ℂ) ^ (a - 5 / 2) * ((-2 * s : ℝ) : ℂ))
    let v : ℝ → ℂ:= fun s => Complex.exp (2 * π * Complex.I * (r : ℂ) * (s : ℂ)) / (2 * π * Complex.I * (r : ℂ))
    let v' : ℝ → ℂ:= fun s => Complex.exp (2 * π * Complex.I * (r : ℂ) * (s : ℂ))
    have hc_ne : (2 * π * Complex.I * (r : ℂ)) ≠ 0:= by
      refine mul_ne_zero (mul_ne_zero (mul_ne_zero (by norm_num) ?_) Complex.I_ne_zero) ?_
      · exact ofReal_ne_zero.mpr pi_pos.ne'
      · exact ofReal_ne_zero.mpr hrpos.ne'
    have hpos_mid : ∀ s ∈ uIcc (-1 + d) (1 - d),0 < 1 - s ^ 2:= by
      intro s hs; rw [uIcc_of_le h2] at hs
      nlinarith [hs.1,hs.2,hd_pos]
    have hu_deriv : ∀ s ∈ uIcc (-1 + d) (1 - d),HasDerivAt u (u' s) s:= by
      intro s hs
      have h1s2 : 0 < 1 - s ^ 2:= hpos_mid s hs
      have hbase : HasDerivAt (fun t : ℝ => ((1 - t ^ 2 : ℝ) : ℂ)) ((-2 * s : ℝ) : ℂ) s:= by
        have h1' : HasDerivAt (fun t : ℝ => 1 - t ^ 2) (-2 * s) s :=
          ((hasDerivAt_pow 2 s).const_sub (1 : ℝ)).congr_deriv (by norm_num)
        exact h1'.ofReal_comp
      have hslit : ((1 - s ^ 2 : ℝ) : ℂ) ∈ Complex.slitPlane:= Or.inl (by rw [Complex.ofReal_re]; exact h1s2)
      have hcp : HasDerivAt (fun t : ℝ => ((1 - t ^ 2 : ℝ) : ℂ) ^ (a - 3 / 2))
          ((a - 3 / 2) * ((1 - s ^ 2 : ℝ) : ℂ) ^ (a - 5 / 2) * ((-2 * s : ℝ) : ℂ)) s:= by
        have h2' := ((Complex.hasStrictDerivAt_cpow_const (c:= a - 3 / 2) hslit).hasDerivAt).comp s hbase
        exact h2'.congr_deriv (by rw [show a - 3 / 2 - 1 = a - 5 / 2 by ring])
      exact (hφ_deriv s).ofReal_comp.mul hcp
    have hv_deriv : ∀ s ∈ uIcc (-1 + d) (1 - d),HasDerivAt v (v' s) s:= by
      intro s _
      have h1' : HasDerivAt (fun t : ℝ => Complex.exp (2 * π * Complex.I * (r : ℂ) * (t : ℂ)))
          (Complex.exp (2 * π * Complex.I * (r : ℂ) * (s : ℂ)) * (2 * π * Complex.I * (r : ℂ))) s:= by
        have hlin : HasDerivAt (fun t : ℝ => 2 * π * Complex.I * (r : ℂ) * (t : ℂ)) (2 * π * Complex.I * (r : ℂ)) s:= by
          simpa using (Complex.ofRealCLM.hasDerivAt (x:= s)).const_mul (2 * π * Complex.I * (r : ℂ))
        exact hlin.cexp
      exact (h1'.div_const _).congr_deriv (by rw [mul_div_cancel_right₀ _ hc_ne])
    have hu'_cont : ContinuousOn u' (uIcc (-1 + d) (1 - d)):= by
      intro s hs
      have h1s2 : 0 < 1 - s ^ 2:= hpos_mid s hs
      have hslit : ((1 - s ^ 2 : ℝ) : ℂ) ∈ Complex.slitPlane:= Or.inl (by rw [Complex.ofReal_re]; exact h1s2)
      have hφc : Continuous φ := continuous_iff_continuousAt.mpr fun t => (hφ_deriv t).continuousAt
      have hbase_c : ContinuousAt (fun t : ℝ => ((1 - t ^ 2 : ℝ) : ℂ)) s :=
        continuous_ofReal.continuousAt.comp (continuousAt_const.sub (continuousAt_id.pow 2))
      have hc1 : ContinuousAt (fun t : ℝ => ((1 - t ^ 2 : ℝ) : ℂ) ^ (a - 3 / 2)) s :=
        ContinuousAt.comp (f:= fun t : ℝ => ((1 - t ^ 2 : ℝ) : ℂ)) (continuousAt_cpow_const hslit) hbase_c
      have hc2 : ContinuousAt (fun t : ℝ => ((1 - t ^ 2 : ℝ) : ℂ) ^ (a - 5 / 2)) s :=
        ContinuousAt.comp (f:= fun t : ℝ => ((1 - t ^ 2 : ℝ) : ℂ)) (continuousAt_cpow_const hslit) hbase_c
      exact (((continuous_ofReal.comp hφ'_cont).continuousAt.mul hc1).add
        ((continuous_ofReal.comp hφc).continuousAt.mul
          ((continuousAt_const.mul hc2).mul (continuous_ofReal.continuousAt.comp
            (continuousAt_const.mul continuousAt_id))))).continuousWithinAt
    have hv'_cont : ContinuousOn v' (uIcc (-1 + d) (1 - d)) :=
      (Complex.continuous_exp.comp (continuous_const.mul continuous_ofReal)).continuousOn
    have hibp:= intervalIntegral.integral_mul_deriv_eq_deriv_mul hu_deriv hv_deriv
      hu'_cont.intervalIntegrable hv'_cont.intervalIntegrable
    have hf_eq : ∀ s : ℝ,f s = u s * v' s:= fun _ => rfl
    simp_rw [hf_eq]
    rw [hibp]
    have hnorm_v : ∀ s : ℝ, ‖v s‖ = 1 / (2 * π * r):= fun s => by
      dsimp only [v]
      rw [norm_div,Complex.norm_exp,norm_mul,norm_mul,norm_mul,Complex.norm_ofNat,
        norm_real,Complex.norm_I,norm_real,norm_eq_abs,norm_eq_abs,
        abs_of_pos pi_pos,abs_of_pos hrpos]
      have him : (2 * π * Complex.I * (r : ℂ) * (s : ℂ)).re = 0:= by
        rw [show (2 * π * Complex.I * (r : ℂ) * (s : ℂ)) = ((2 * π * r * s : ℝ) : ℂ) * Complex.I by push_cast; ring]
        simp only [Complex.mul_re,Complex.ofReal_re,Complex.ofReal_im,Complex.I_re,Complex.I_im]; norm_num
      rw [him,exp_zero,mul_one]
    have hbd_end : ∀ s : ℝ,s = 1 - d ∨ s = -1 + d → ‖u s * v s‖ ≤ (1 / (2 * π)) * r ^ (-(1 / 2 + ε)):= by
      intro s hs
      have hsq : 1 - s ^ 2 = d * (2 - d):= by rcases hs with rfl | rfl <;> ring
      have hge : d ≤ 1 - s ^ 2:= by rw [hsq]; nlinarith [hd_pos,hd_half]
      have h1s2 : 0 < 1 - s ^ 2:= lt_of_lt_of_le hd_pos hge
      have hsIcc : s ∈ Icc (-1 : ℝ) 1:= by rcases hs with rfl | rfl <;> constructor <;> linarith
      rw [norm_mul,hnorm_v s]
      dsimp only [u]
      rw [norm_mul,norm_real,norm_eq_abs,norm_cpow_eq_rpow_re_of_pos h1s2]
      have hre : (a - 3 / 2).re = ε - 1 / 2:= by simp [hare]; ring
      rw [hre]
      have hu_le : |φ s| * (1 - s ^ 2) ^ (ε - 1 / 2) ≤ r ^ (1 / 2 - ε):= by
        have h1' : (1 - s ^ 2) ^ (ε - 1 / 2) ≤ d ^ (ε - 1 / 2) :=
          rpow_le_rpow_of_nonpos hd_pos hge (by linarith)
        have h2' : d ^ (ε - 1 / 2) = r ^ (1 / 2 - ε):= by
          rw [show d = r⁻¹ by simp [d],Real.inv_rpow hrpos.le, ← rpow_neg hrpos.le]
          congr 1; ring
        exact (mul_le_of_le_one_left (rpow_pos_of_pos h1s2 _).le (hφ_bd s hsIcc).1).trans (h1'.trans h2'.le)
      calc |φ s| * (1 - s ^ 2) ^ (ε - 1 / 2) * (1 / (2 * π * r))
          ≤ r ^ (1 / 2 - ε) * (1 / (2 * π * r)):= mul_le_mul_of_nonneg_right hu_le (by positivity)
        _ = (1 / (2 * π)) * r ^ (-(1 / 2 + ε)):= by
            rw [show -(1 / 2 + ε) = (1 / 2 - ε) - (1 : ℝ) by ring,rpow_sub hrpos (1 / 2 - ε) 1,rpow_one]; ring
    have hrem : ‖∫ s in (-1 + d)..(1 - d),u' s * v s‖ ≤
        ((1 + 2 * ‖a - 3 / 2‖) / (π * (1 / 2 - ε)) + 1 / π) * r ^ (-(1 / 2 + ε)):= by
      have hterm_bd : ∀ s ∈ Ioc (-1 + d) (1 - d),
          ‖u' s * v s‖ ≤ (1 / (2 * π * r)) *
            (r ^ (1 / 2 - ε) + 2 * ‖a - 3 / 2‖ * (|s| * (1 - s ^ 2) ^ (ε - 3 / 2))):= by
        intro s hs
        have hge : d ≤ 1 - s ^ 2:= by
          have hs_abs : |s| ≤ 1 - d:= abs_le.mpr ⟨by linarith [hs.1],hs.2⟩
          have hsq : s ^ 2 ≤ (1 - d) ^ 2:= by rw [← sq_abs s]; exact pow_le_pow_left₀ (abs_nonneg s) hs_abs 2
          nlinarith [hd_pos,hd_half]
        have h1s2 : 0 < 1 - s ^ 2:= lt_of_lt_of_le hd_pos hge
        have hsIcc : s ∈ Icc (-1 : ℝ) 1:= ⟨by linarith [hs.1],by linarith [hs.2]⟩
        rw [norm_mul,hnorm_v s,mul_comm _ (1 / (2 * π * r))]
        refine mul_le_mul_of_nonneg_left ?_ (by positivity)
        dsimp only [u']
        refine (norm_add_le _ _).trans (add_le_add ?_ ?_)
        · rw [norm_mul,norm_real,norm_eq_abs,norm_cpow_eq_rpow_re_of_pos h1s2]
          have hre : (a - 3 / 2).re = ε - 1 / 2:= by simp [hare]; ring
          rw [hre]
          have h1' : (1 - s ^ 2) ^ (ε - 1 / 2) ≤ r ^ (1 / 2 - ε):= by
            have:= rpow_le_rpow_of_nonpos hd_pos hge (by linarith : ε - 1 / 2 ≤ 0)
            rwa [show d = r⁻¹ by simp [d],Real.inv_rpow hrpos.le, ← rpow_neg hrpos.le,
              show -(ε - 1 / 2) = 1 / 2 - ε by ring] at this
          exact (mul_le_of_le_one_left (rpow_pos_of_pos h1s2 _).le (hφ_bd s hsIcc).2).trans h1'
        · rw [norm_mul,norm_mul,norm_mul,norm_real,norm_real,norm_eq_abs,
            norm_eq_abs,norm_cpow_eq_rpow_re_of_pos h1s2,abs_mul,abs_neg,
            abs_of_pos (zero_lt_two : (0 : ℝ) < 2)]
          have hre : (a - 5 / 2).re = ε - 3 / 2:= by simp [hare]; ring
          rw [hre]
          have h1' : |φ s| * (‖a - 3 / 2‖ * (1 - s ^ 2) ^ (ε - 3 / 2) * (2 * |s|)) ≤
              1 * (‖a - 3 / 2‖ * (1 - s ^ 2) ^ (ε - 3 / 2) * (2 * |s|)) :=
            mul_le_mul_of_nonneg_right (hφ_bd s hsIcc).1 (by positivity)
          linarith
      have hint_rhs : IntervalIntegrable (fun s : ℝ => (1 / (2 * π * r)) *
          (r ^ (1 / 2 - ε) + 2 * ‖a - 3 / 2‖ * (|s| * (1 - s ^ 2) ^ (ε - 3 / 2)))) volume (-1 + d) (1 - d):= by
        refine ContinuousOn.intervalIntegrable ?_
        intro s hs
        have h1s2 : 0 < 1 - s ^ 2:= hpos_mid s hs
        exact (continuousAt_const.mul (continuousAt_const.add (continuousAt_const.mul
          (continuousAt_id.abs.mul ((continuousAt_const.sub (continuousAt_id.pow 2)).rpow continuousAt_const (Or.inl h1s2.ne')))))).continuousWithinAt
      have hint_2s : ∫ s in (-1 + d)..(1 - d), |s| * (1 - s ^ 2) ^ (ε - 3 / 2) ≤ r ^ (1 / 2 - ε) / (1 / 2 - ε):= by
        have h0 : (-1 + d : ℝ) ≤ 0:= by linarith
        have h0' : (0 : ℝ) ≤ 1 - d:= by linarith
        have hcont0 : ContinuousOn (fun s : ℝ => |s| * (1 - s ^ 2) ^ (ε - 3 / 2)) (uIcc (-1 + d) (1 - d)):= by
          intro s hs; have h1s2:= hpos_mid s hs
          exact (continuousAt_id.abs.mul ((continuousAt_const.sub (continuousAt_id.pow 2)).rpow continuousAt_const (Or.inl h1s2.ne'))).continuousWithinAt
        have hL_int : IntervalIntegrable (fun s : ℝ => |s| * (1 - s ^ 2) ^ (ε - 3 / 2)) volume (-1 + d) 0 :=
          (hcont0.mono (uIcc_subset_uIcc (by simp) (by rw [uIcc_of_le h2]; exact ⟨h0,h0'⟩))).intervalIntegrable
        have hR_int : IntervalIntegrable (fun s : ℝ => |s| * (1 - s ^ 2) ^ (ε - 3 / 2)) volume 0 (1 - d) :=
          (hcont0.mono (uIcc_subset_uIcc (by rw [uIcc_of_le h2]; exact ⟨h0,h0'⟩) (by simp))).intervalIntegrable
        rw [← intervalIntegral.integral_add_adjacent_intervals hL_int hR_int]
        have hsym : ∫ s in (-1 + d)..0, |s| * (1 - s ^ 2) ^ (ε - 3 / 2) =
            ∫ s in (0 : ℝ)..(1 - d), |s| * (1 - s ^ 2) ^ (ε - 3 / 2):= by
          have h:= intervalIntegral.integral_comp_neg (a:= (0 : ℝ)) (b:= 1 - d) (fun s : ℝ => |s| * (1 - s ^ 2) ^ (ε - 3 / 2))
          simpa [neg_zero,neg_sub,show -(1 - d) = -1 + d by ring,abs_neg,neg_sq] using h.symm
        rw [hsym, ← two_mul]
        have heq_pos : ∫ s in (0 : ℝ)..(1 - d), |s| * (1 - s ^ 2) ^ (ε - 3 / 2) =
            ∫ s in (0 : ℝ)..(1 - d),s * (1 - s ^ 2) ^ (ε - 3 / 2):= by
          refine intervalIntegral.integral_congr fun s hs => ?_
          rw [uIcc_of_le h0'] at hs; rw [abs_of_nonneg hs.1]
        rw [heq_pos]
        have hftc : ∀ s ∈ uIcc (0 : ℝ) (1 - d),
            HasDerivAt (fun t : ℝ => (1 - t ^ 2) ^ (ε - 1 / 2) / (1 - 2 * ε)) (s * (1 - s ^ 2) ^ (ε - 3 / 2)) s:= by
          intro s hs
          rw [uIcc_of_le h0'] at hs
          have h1s2 : 0 < 1 - s ^ 2:= by nlinarith [hs.1,hs.2,hd_pos]
          have hbase : HasDerivAt (fun t : ℝ => 1 - t ^ 2) (-2 * s) s :=
            ((hasDerivAt_pow 2 s).const_sub (1 : ℝ)).congr_deriv (by norm_num)
          have hp:= ((Real.hasDerivAt_rpow_const (p:= ε - 1 / 2) (Or.inl h1s2.ne')).comp s hbase).div_const (1 - 2 * ε)
          refine hp.congr_deriv ?_
          rw [show ε - 1 / 2 - 1 = ε - 3 / 2 by ring,div_eq_iff (by linarith : 1 - 2 * ε ≠ 0)]
          ring
        have hcont_pos : ContinuousOn (fun s : ℝ => s * (1 - s ^ 2) ^ (ε - 3 / 2)) (uIcc 0 (1 - d)):= by
          intro s hs; rw [uIcc_of_le h0'] at hs
          have h1s2 : 0 < 1 - s ^ 2:= by nlinarith [hs.1,hs.2,hd_pos]
          exact (continuousAt_id.mul ((continuousAt_const.sub (continuousAt_id.pow 2)).rpow continuousAt_const (Or.inl h1s2.ne'))).continuousWithinAt
        rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hftc hcont_pos.intervalIntegrable]
        simp only [zero_pow two_ne_zero,sub_zero,Real.one_rpow]
        have hge_end : d ≤ 1 - (1 - d) ^ 2:= by nlinarith [hd_pos,hd_half]
        have hpow_end : (1 - (1 - d) ^ 2) ^ (ε - 1 / 2) ≤ r ^ (1 / 2 - ε):= by
          calc (1 - (1 - d) ^ 2) ^ (ε - 1 / 2) ≤ d ^ (ε - 1 / 2) :=
                rpow_le_rpow_of_nonpos hd_pos hge_end (by linarith : ε - 1 / 2 ≤ 0)
            _ = r ^ (1 / 2 - ε):= by
                rw [show d = r⁻¹ by simp [d],Real.inv_rpow hrpos.le, ← rpow_neg hrpos.le]
                congr 1; ring
        have h12e : 0 < 1 - 2 * ε := by linarith
        calc 2 * ((1 - (1 - d) ^ 2) ^ (ε - 1 / 2) / (1 - 2 * ε) - 1 / (1 - 2 * ε))
            ≤ 2 * (r ^ (1 / 2 - ε) / (1 - 2 * ε)):= by
              refine mul_le_mul_of_nonneg_left ?_ zero_le_two
              have h1' : (1 - (1 - d) ^ 2) ^ (ε - 1 / 2) / (1 - 2 * ε) ≤ r ^ (1 / 2 - ε) / (1 - 2 * ε) :=
                div_le_div_of_nonneg_right hpow_end h12e.le
              linarith [div_pos one_pos h12e]
          _ = r ^ (1 / 2 - ε) / (1 / 2 - ε):= by field_simp [h12e.ne',(by linarith : 1 / 2 - ε ≠ 0)]
      have hle_int:= intervalIntegral.norm_integral_le_of_norm_le h2
        (by filter_upwards with s hs; exact hterm_bd s hs) hint_rhs
      have hcont_t : IntervalIntegrable (fun s : ℝ => |s| * (1 - s ^ 2) ^ (ε - 3 / 2)) volume (-1 + d) (1 - d):= by
        refine ContinuousOn.intervalIntegrable fun s hs => ?_
        have h1s2:= hpos_mid s hs
        exact (continuousAt_id.abs.mul ((continuousAt_const.sub (continuousAt_id.pow 2)).rpow continuousAt_const (Or.inl h1s2.ne'))).continuousWithinAt
      rw [intervalIntegral.integral_const_mul,intervalIntegral.integral_add intervalIntegrable_const
        (hcont_t.const_mul _),intervalIntegral.integral_const,smul_eq_mul,intervalIntegral.integral_const_mul] at hle_int
      have hlen : (1 - d) - (-1 + d) ≤ 2:= by linarith
      have hrpow_id : r ^ (1 / 2 - ε) / r = r ^ (-(1 / 2 + ε)):= by
        rw [show -(1 / 2 + ε) = (1 / 2 - ε) - (1 : ℝ) by ring,rpow_sub hrpos (1 / 2 - ε) 1,rpow_one]
      have hstep : ((1 - d) - (-1 + d)) * r ^ (1 / 2 - ε) + 2 * ‖a - 3 / 2‖ * ∫ s in (-1 + d)..(1 - d), |s| * (1 - s ^ 2) ^ (ε - 3 / 2) ≤
          2 * r ^ (1 / 2 - ε) + 2 * ‖a - 3 / 2‖ * (r ^ (1 / 2 - ε) / (1 / 2 - ε)) :=
        add_le_add (mul_le_mul_of_nonneg_right hlen (by positivity)) (mul_le_mul_of_nonneg_left hint_2s (by positivity))
      calc ‖∫ s in (-1 + d)..(1 - d),u' s * v s‖
          ≤ (1 / (2 * π * r)) * (2 * r ^ (1 / 2 - ε) + 2 * ‖a - 3 / 2‖ * (r ^ (1 / 2 - ε) / (1 / 2 - ε))) :=
            hle_int.trans (mul_le_mul_of_nonneg_left hstep (by positivity))
        _ = (1 / π + ‖a - 3 / 2‖ / (π * (1 / 2 - ε))) * (r ^ (1 / 2 - ε) / r):= by
            field_simp [pi_pos.ne',hrpos.ne',(by linarith : 1 / 2 - ε ≠ 0)]
        _ ≤ ((1 + 2 * ‖a - 3 / 2‖) / (π * (1 / 2 - ε)) + 1 / π) * r ^ (-(1 / 2 + ε)):= by
            rw [hrpow_id]
            refine mul_le_mul_of_nonneg_right ?_ (by positivity)
            have : ‖a - 3 / 2‖ / (π * (1 / 2 - ε)) ≤ (1 + 2 * ‖a - 3 / 2‖) / (π * (1 / 2 - ε)) :=
              div_le_div_of_nonneg_right (by linarith [norm_nonneg (a - 3 / 2)]) (by positivity)
            linarith
    have htr1 : ‖u (1 - d) * v (1 - d) - u (-1 + d) * v (-1 + d) - ∫ s in (-1 + d)..(1 - d),u' s * v s‖ ≤
        ‖u (1 - d) * v (1 - d)‖ + ‖u (-1 + d) * v (-1 + d)‖ + ‖∫ s in (-1 + d)..(1 - d),u' s * v s‖ := by
      calc _ ≤ ‖u (1 - d) * v (1 - d) - u (-1 + d) * v (-1 + d)‖ + ‖∫ s in (-1 + d)..(1 - d),u' s * v s‖ := norm_sub_le _ _
        _ ≤ ‖u (1 - d) * v (1 - d)‖ + ‖u (-1 + d) * v (-1 + d)‖ + ‖∫ s in (-1 + d)..(1 - d),u' s * v s‖ := by
            gcongr; exact norm_sub_le _ _
    have hb1:= hbd_end (1 - d) (Or.inl rfl)
    have hb2:= hbd_end (-1 + d) (Or.inr rfl)
    calc _ ≤ (1 / (2 * π)) * r ^ (-(1 / 2 + ε)) + (1 / (2 * π)) * r ^ (-(1 / 2 + ε)) +
            ((1 + 2 * ‖a - 3 / 2‖) / (π * (1 / 2 - ε)) + 1 / π) * r ^ (-(1 / 2 + ε)) :=
          htr1.trans (add_le_add (add_le_add hb1 hb2) hrem)
      _ = ((1 + 2 * ‖a - 3 / 2‖) / (π * (1 / 2 - ε)) + 2 / π) * r ^ (-(1 / 2 + ε)):= by ring
  rw [hsplit]
  have htr : ‖(∫ s in (-1 : ℝ)..(-1 + d),f s) + (∫ s in (-1 + d)..(1 - d),f s) + (∫ s in (1 - d)..1,f s)‖ ≤
      ‖∫ s in (-1 : ℝ)..(-1 + d),f s‖ + ‖∫ s in (-1 + d)..(1 - d),f s‖ + ‖∫ s in (1 - d)..1,f s‖ := by
    calc _ ≤ ‖(∫ s in (-1 : ℝ)..(-1 + d),f s) + (∫ s in (-1 + d)..(1 - d),f s)‖ + ‖∫ s in (1 - d)..1,f s‖ := norm_add_le _ _
      _ ≤ _:= by gcongr; exact norm_add_le _ _
  have hsum:= add_le_add (add_le_add hLeft hMid) hRight
  exact htr.trans (hsum.trans (le_of_eq (by ring)))
lemma q_22 {a : ℂ} {ε : ℝ} (hε0 : 0 < ε) (hε1 : ε < 1 / 2)
    (hare : a.re = 1 + ε) {r : ℝ} (hr : 0 ≤ r) :
    let Kε : ℝ:= max (3 / (1 / 2 + ε))
      ((Gamma (1 + ε) / (√π * Gamma (3 / 2 + ε))) * (2 / (1 / 2 + ε) + 3 / (π * (1 / 2 - ε)) + 2 / π) * 3)
    ‖q_9 a r‖ ≤ Kε * (1 + ‖a‖) ^ 2 * (1 + r) ^ (-(1 / 2 + ε)):= by
  intro Kε
  have ha12 : 1 / 2 < a.re:= by linarith
  have ha0 : 0 < a.re:= by linarith
  have ha_half : a - 1 / 2 ≠ 0:= fun h0 => by have:= congrArg Complex.re h0; simp [hare] at this; linarith
  have h1a : 1 ≤ 1 + ‖a‖ := by linarith [norm_nonneg a]
  have h12 : ‖a - 1 / 2‖ ≤ 1 + ‖a‖ := by
    calc ‖a - 1 / 2‖ ≤ ‖a‖ + ‖(1 / 2 : ℂ)‖ := norm_sub_le _ _
      _ = ‖a‖ + 1 / 2:= by norm_num
      _ ≤ 1 + ‖a‖ := by linarith
  by_cases hr2 : r < 2
  · have h1:= q_18 ha12 r
    rw [hare,show 1 + ε - 1 / 2 = 1 / 2 + ε by ring] at h1
    have hrpow : 1 / 3 ≤ (1 + r) ^ (-(1 / 2 + ε)):= by
      have h1r : 1 + r ≤ 3:= by linarith
      calc (1 / 3 : ℝ) = (3 : ℝ) ^ (-(1 : ℝ)):= by norm_num
        _ ≤ (3 : ℝ) ^ (-(1 / 2 + ε)):= rpow_le_rpow_of_exponent_le (by norm_num) (by linarith)
        _ ≤ (1 + r) ^ (-(1 / 2 + ε)):= rpow_le_rpow_of_nonpos (by linarith) h1r (by linarith)
    have hKge : 3 / (1 / 2 + ε) ≤ Kε := le_max_left _ _
    have hsq : 1 + ‖a‖ ≤ (1 + ‖a‖) ^ 2:= by nlinarith [norm_nonneg a]
    calc ‖q_9 a r‖ ≤ ‖a - 1 / 2‖ / (1 / 2 + ε):= h1
      _ ≤ (1 + ‖a‖) / (1 / 2 + ε):= div_le_div_of_nonneg_right h12 (by positivity)
      _ = (3 / (1 / 2 + ε)) * (1 + ‖a‖) * (1 / 3):= by ring
      _ ≤ Kε * (1 + ‖a‖) ^ 2 * (1 + r) ^ (-(1 / 2 + ε)):= by
          exact mul_le_mul (mul_le_mul hKge hsq (by positivity) (by linarith [div_pos (by norm_num : (0 : ℝ) < 3) (by positivity : 0 < 1 / 2 + ε)]))
            hrpow (by norm_num) (by positivity)
  · push Not at hr2
    rw [q_17 ha12 r,norm_mul,norm_div,norm_mul,norm_real,norm_eq_abs,
      abs_of_pos (sqrt_pos.mpr pi_pos)]
    have hcos_eq : ∫ s : ℝ in (-1 : ℝ)..1,((1 - s ^ 2 : ℝ) : ℂ) ^ (a - 3 / 2) * (Real.cos (2 * π * r * s) : ℂ) =
        (1 / 2 : ℂ) * ((∫ s : ℝ in (-1 : ℝ)..1,((1 : ℝ) : ℂ) * ((1 - s ^ 2 : ℝ) : ℂ) ^ (a - 3 / 2) *
            Complex.exp (2 * π * Complex.I * (r : ℂ) * (s : ℂ))) +
          (∫ s : ℝ in (-1 : ℝ)..1,((1 : ℝ) : ℂ) * ((1 - s ^ 2 : ℝ) : ℂ) ^ (a - 3 / 2) *
            Complex.exp (2 * π * Complex.I * (r : ℂ) * ((-s : ℝ) : ℂ)))):= by
      have hint1 : IntervalIntegrable (fun s : ℝ => ((1 - s ^ 2 : ℝ) : ℂ) ^ (a - 3 / 2) *
          Complex.exp (2 * π * Complex.I * (r : ℂ) * (s : ℂ))) volume (-1) 1:= by
        have h01 : IntervalIntegrable (fun s : ℝ => (1 - s ^ 2) ^ (ε - 1 / 2)) volume (-1) 1:= by
          have h0 : IntervalIntegrable (fun s : ℝ => (1 - s ^ 2) ^ (ε - 1 / 2)) volume 0 1:= by
            have h1' : IntervalIntegrable (fun s : ℝ => (1 - s) ^ (ε - 1 / 2)) volume 0 1:= by
              simpa using ((intervalIntegral.intervalIntegrable_rpow' (a:= (0 : ℝ)) (b:= 1) (r:= ε - 1 / 2) (by linarith)).comp_sub_left 1).symm
            refine h1'.mono_fun' ((continuous_const.sub (continuous_id.pow 2)).measurable.pow_const _).aestronglyMeasurable ?_
            rw [uIoc_of_le zero_le_one]
            filter_upwards [ae_restrict_mem measurableSet_Ioc] with s hs
            by_cases hs1 : s = 1
            · subst hs1
              simp only [one_pow,sub_self,norm_eq_abs,abs_of_nonneg (rpow_nonneg le_rfl _)]
              exact le_rfl
            · have h1s : 0 < 1 - s:= sub_pos.mpr (lt_of_le_of_ne hs.2 hs1)
              rw [norm_eq_abs,abs_of_pos (rpow_pos_of_pos (by nlinarith [hs.1,h1s]) _)]
              exact rpow_le_rpow_of_nonpos h1s (by nlinarith [hs.1]) (by linarith)
          exact IntervalIntegrable.trans (by simpa [zero_sub,neg_sq] using (h0.comp_sub_left 0).symm) h0
        refine h01.mono_fun' ?_ ?_
        · exact (((continuous_ofReal.comp (continuous_const.sub (continuous_id.pow 2))).measurable.pow_const _).mul
            (Complex.continuous_exp.comp (continuous_const.mul continuous_ofReal)).measurable).aestronglyMeasurable
        · rw [uIoc_of_le (by norm_num : (-1 : ℝ) ≤ 1)]
          filter_upwards [ae_restrict_mem measurableSet_Ioc] with s hs
          by_cases hs1 : s = 1
          · subst hs1
            have hne : a - 3 / 2 ≠ 0:= fun h0 => by have:= congrArg Complex.re h0; simp [hare] at this; linarith
            simp [Complex.zero_cpow hne]; positivity
          · have h1s2 : 0 < 1 - s ^ 2:= by nlinarith [hs.1,lt_of_le_of_ne hs.2 hs1]
            rw [norm_mul,norm_cpow_eq_rpow_re_of_pos h1s2,Complex.norm_exp]
            have him : (2 * π * Complex.I * (r : ℂ) * (s : ℂ)).re = 0:= by
              rw [show (2 * π * Complex.I * (r : ℂ) * (s : ℂ)) = ((2 * π * r * s : ℝ) : ℂ) * Complex.I by push_cast; ring]
              simp only [Complex.mul_re,Complex.ofReal_re,Complex.ofReal_im,Complex.I_re,Complex.I_im]; norm_num
            have hre : (a - 3 / 2).re = ε - 1 / 2:= by simp [hare]; ring
            rw [him,exp_zero,mul_one,hre]
      have hint2 : IntervalIntegrable (fun s : ℝ => ((1 - s ^ 2 : ℝ) : ℂ) ^ (a - 3 / 2) *
          Complex.exp (2 * π * Complex.I * (r : ℂ) * ((-s : ℝ) : ℂ))) volume (-1) 1:= by
        simpa [zero_sub,neg_sq] using (hint1.comp_sub_left 0).symm
      simp only [Complex.ofReal_one,one_mul]
      rw [← intervalIntegral.integral_add hint1 hint2, ← intervalIntegral.integral_const_mul]
      refine intervalIntegral.integral_congr fun s _ => ?_
      rw [Complex.ofReal_cos,Complex.cos]
      have h1' : ((2 * π * r * s : ℝ) : ℂ) * Complex.I = 2 * π * Complex.I * (r : ℂ) * (s : ℂ):= by push_cast; ring
      have h2' : -(((2 * π * r * s : ℝ) : ℂ) * Complex.I) = 2 * π * Complex.I * (r : ℂ) * ((-s : ℝ) : ℂ):= by push_cast; ring
      rw [show Complex.exp (((2 * π * r * s : ℝ) : ℂ) * Complex.I) = Complex.exp (2 * π * Complex.I * (r : ℂ) * (s : ℂ)) by rw [h1'],
        show Complex.exp (-((2 * π * r * s : ℝ) : ℂ) * Complex.I) = Complex.exp (2 * π * Complex.I * (r : ℂ) * ((-s : ℝ) : ℂ)) by
          congr 1; push_cast; ring]
      ring
    have hsym_int : (∫ s : ℝ in (-1 : ℝ)..1,((1 : ℝ) : ℂ) * ((1 - s ^ 2 : ℝ) : ℂ) ^ (a - 3 / 2) *
          Complex.exp (2 * π * Complex.I * (r : ℂ) * ((-s : ℝ) : ℂ))) =
        ∫ s : ℝ in (-1 : ℝ)..1,((1 : ℝ) : ℂ) * ((1 - s ^ 2 : ℝ) : ℂ) ^ (a - 3 / 2) *
          Complex.exp (2 * π * Complex.I * (r : ℂ) * (s : ℂ)):= by
      have h:= intervalIntegral.integral_comp_neg (a:= (-1 : ℝ)) (b:= 1)
        (fun s : ℝ => ((1 : ℝ) : ℂ) * ((1 - s ^ 2 : ℝ) : ℂ) ^ (a - 3 / 2) *
          Complex.exp (2 * π * Complex.I * (r : ℂ) * (s : ℂ)))
      simpa [neg_sq] using h
    have hhalf_two : ∀ z : ℂ,(1 / 2 : ℂ) * (z + z) = z:= fun z => by ring
    rw [hcos_eq,hsym_int,hhalf_two]
    have hibp:= q_21 hε0 hε1 hare (φ := fun _ => 1) (φ' := fun _ => 0)
      (fun s => hasDerivAt_const s 1) continuous_const (fun _ _ => by norm_num) hr2
    have hgam:= q_14 ha0 ha_half
    rw [hare,show 1 + ε + 1 / 2 = 3 / 2 + ε by ring,norm_div] at hgam
    have hgam' : ‖Complex.Gamma a‖ / (√π * ‖Complex.Gamma (a - 1 / 2)‖) ≤
        (1 + ‖a‖) * (Gamma (1 + ε) / (√π * Gamma (3 / 2 + ε))):= by
      rw [div_mul_eq_div_div,div_right_comm]
      calc ‖Complex.Gamma a‖ / ‖Complex.Gamma (a - 1 / 2)‖ / √π
          ≤ (‖a - 1 / 2‖ * (Gamma (1 + ε) / Gamma (3 / 2 + ε))) / √π :=
            div_le_div_of_nonneg_right hgam (sqrt_nonneg _)
        _ ≤ ((1 + ‖a‖) * (Gamma (1 + ε) / Gamma (3 / 2 + ε))) / √π :=
            div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_right h12 (by positivity)) (sqrt_nonneg _)
        _ = (1 + ‖a‖) * (Gamma (1 + ε) / (√π * Gamma (3 / 2 + ε))):= by ring
    have h32 : ‖a - 3 / 2‖ ≤ 3 / 2 + ‖a‖ := by
      calc ‖a - 3 / 2‖ ≤ ‖a‖ + ‖(3 / 2 : ℂ)‖ := norm_sub_le _ _
        _ = ‖a‖ + 3 / 2:= by norm_num
        _ = 3 / 2 + ‖a‖ := add_comm _ _
    have hrpow : r ^ (-(1 / 2 + ε)) ≤ (3 / 2) * (1 + r) ^ (-(1 / 2 + ε)):= by
      have h1r : 1 + r ≤ (3 / 2) * r:= by linarith
      have h1:= rpow_le_rpow_of_nonpos (by linarith) h1r (by linarith : -(1 / 2 + ε) ≤ 0)
      rw [Real.mul_rpow (by norm_num) (by linarith)] at h1
      have h32p : (2 / 3 : ℝ) ≤ (3 / 2 : ℝ) ^ (-(1 / 2 + ε)):= by
        calc (2 / 3 : ℝ) = (3 / 2 : ℝ) ^ (-(1 : ℝ)):= by norm_num
          _ ≤ (3 / 2 : ℝ) ^ (-(1 / 2 + ε)):= rpow_le_rpow_of_exponent_le (by norm_num) (by linarith)
      have h2:= mul_le_mul_of_nonneg_right h32p (rpow_pos_of_pos (by linarith : 0 < r) (-(1 / 2 + ε))).le
      linarith
    have hKge : (Gamma (1 + ε) / (√π * Gamma (3 / 2 + ε))) *
        (2 / (1 / 2 + ε) + 3 / (π * (1 / 2 - ε)) + 2 / π) * 3 ≤ Kε := le_max_right _ _
    have hfac2 : 2 / (1 / 2 + ε) + (1 + 2 * ‖a - 3 / 2‖) / (π * (1 / 2 - ε)) + 2 / π ≤
        2 * (2 / (1 / 2 + ε) + 3 / (π * (1 / 2 - ε)) + 2 / π) * (1 + ‖a‖):= by
      have hnum : 1 + 2 * ‖a - 3 / 2‖ ≤ 6 * (1 + ‖a‖):= by linarith [norm_nonneg a]
      have hA : (1 + 2 * ‖a - 3 / 2‖) / (π * (1 / 2 - ε)) ≤ 2 * (3 / (π * (1 / 2 - ε))) * (1 + ‖a‖):= by
        rw [show 2 * (3 / (π * (1 / 2 - ε))) * (1 + ‖a‖) = (6 * (1 + ‖a‖)) / (π * (1 / 2 - ε)) by ring]
        exact div_le_div_of_nonneg_right hnum (by positivity)
      have hB : 2 / (1 / 2 + ε) ≤ 2 * (2 / (1 / 2 + ε)) * (1 + ‖a‖):= by
        nlinarith [norm_nonneg a,div_pos two_pos (show 0 < 1 / 2 + ε by positivity)]
      have hC : 2 / π ≤ 2 * (2 / π) * (1 + ‖a‖):= by nlinarith [norm_nonneg a,div_pos two_pos pi_pos]
      linarith
    have hibp2 : ‖∫ s : ℝ in (-1 : ℝ)..1,((1 : ℝ) : ℂ) * ((1 - s ^ 2 : ℝ) : ℂ) ^ (a - 3 / 2) *
          Complex.exp (2 * π * Complex.I * (r : ℂ) * (s : ℂ))‖ ≤
        3 * (2 / (1 / 2 + ε) + 3 / (π * (1 / 2 - ε)) + 2 / π) * (1 + ‖a‖) * (1 + r) ^ (-(1 / 2 + ε)):= by
      calc _ ≤ (2 / (1 / 2 + ε) + (1 + 2 * ‖a - 3 / 2‖) / (π * (1 / 2 - ε)) + 2 / π) * r ^ (-(1 / 2 + ε)):= hibp
        _ ≤ (2 * (2 / (1 / 2 + ε) + 3 / (π * (1 / 2 - ε)) + 2 / π) * (1 + ‖a‖)) *
              ((3 / 2) * (1 + r) ^ (-(1 / 2 + ε))) :=
            mul_le_mul hfac2 hrpow (by positivity) (by positivity)
        _ = 3 * (2 / (1 / 2 + ε) + 3 / (π * (1 / 2 - ε)) + 2 / π) * (1 + ‖a‖) * (1 + r) ^ (-(1 / 2 + ε)):= by ring
    calc ‖Complex.Gamma a‖ / (√π * ‖Complex.Gamma (a - 1 / 2)‖) *
          ‖∫ s : ℝ in (-1 : ℝ)..1,((1 : ℝ) : ℂ) * ((1 - s ^ 2 : ℝ) : ℂ) ^ (a - 3 / 2) *
            Complex.exp (2 * π * Complex.I * (r : ℂ) * (s : ℂ))‖
        ≤ ((1 + ‖a‖) * (Gamma (1 + ε) / (√π * Gamma (3 / 2 + ε)))) *
            (3 * (2 / (1 / 2 + ε) + 3 / (π * (1 / 2 - ε)) + 2 / π) * (1 + ‖a‖) * (1 + r) ^ (-(1 / 2 + ε))) :=
          mul_le_mul hgam' hibp2 (norm_nonneg _) (by positivity)
      _ = ((Gamma (1 + ε) / (√π * Gamma (3 / 2 + ε))) *
            (2 / (1 / 2 + ε) + 3 / (π * (1 / 2 - ε)) + 2 / π) * 3) * (1 + ‖a‖) ^ 2 * (1 + r) ^ (-(1 / 2 + ε)):= by ring
      _ ≤ Kε * (1 + ‖a‖) ^ 2 * (1 + r) ^ (-(1 / 2 + ε)):= by
          gcongr
lemma q_23 {a : ℂ} (ha : 1 / 2 < a.re) (r : ℝ) :
    HasDerivAt (fun x : ℝ => q_9 a x)
      ((-(2 * π) : ℂ) * (Complex.Gamma a / ((√π : ℂ) * Complex.Gamma (a - 1 / 2))) *
        ∫ s : ℝ in (-1 : ℝ)..1,
          ((s : ℂ) * ((1 - s ^ 2 : ℝ) : ℂ) ^ (a - 3 / 2) * (sin (2 * π * r * s) : ℂ))) r:= by
  let c : ℂ:= Complex.Gamma a / ((√π : ℂ) * Complex.Gamma (a - 1 / 2))
  let F : ℝ → ℝ → ℂ:= fun x s => ((1 - s ^ 2 : ℝ) : ℂ) ^ (a - 3 / 2) * (Real.cos (2 * π * x * s) : ℂ)
  let F' : ℝ → ℝ → ℂ:= fun x s =>
    ((1 - s ^ 2 : ℝ) : ℂ) ^ (a - 3 / 2) * ((-(2 * π * s * sin (2 * π * x * s)) : ℝ) : ℂ)
  let bound : ℝ → ℝ:= fun s => (2 * π) * (1 - s ^ 2) ^ (a.re - 3 / 2)
  have hbase_int : IntegrableOn (fun s : ℝ => (1 - s ^ 2) ^ (a.re - 3 / 2)) (Ioc (-1 : ℝ) 1) volume:= by
    rw [← intervalIntegrable_iff_integrableOn_Ioc_of_le (by norm_num : (-1 : ℝ) ≤ 1)]
    have h01 : IntervalIntegrable (fun s : ℝ => (1 - s ^ 2) ^ (a.re - 3 / 2)) volume 0 1:= by
      have h1' : IntervalIntegrable (fun s : ℝ => 1 + (1 - s) ^ (a.re - 3 / 2)) volume 0 1:= by
        refine intervalIntegrable_const.add ?_
        simpa using ((intervalIntegral.intervalIntegrable_rpow' (a:= (0 : ℝ)) (b:= 1) (r:= a.re - 3 / 2) (by linarith)).comp_sub_left 1).symm
      refine h1'.mono_fun' ((continuous_const.sub (continuous_id.pow 2)).measurable.pow_const _).aestronglyMeasurable ?_
      rw [uIoc_of_le zero_le_one]
      filter_upwards [ae_restrict_mem measurableSet_Ioc] with s hs
      by_cases hs1 : s = 1
      · subst hs1
        by_cases hre0 : a.re - 3 / 2 = 0
        · simp [hre0]
        · simp only [one_pow,sub_self,zero_rpow hre0,norm_zero]
          have : 0 ≤ 1 + (0 : ℝ) ^ (a.re - 3 / 2):= by positivity
          simp
      · have h1s : 0 < 1 - s:= sub_pos.mpr (lt_of_le_of_ne hs.2 hs1)
        have h1s2 : 0 < 1 - s ^ 2:= by nlinarith [hs.1,h1s]
        rw [norm_eq_abs,abs_of_pos (rpow_pos_of_pos h1s2 _)]
        by_cases hexp : 0 ≤ a.re - 3 / 2
        · have hle1 : (1 - s ^ 2) ^ (a.re - 3 / 2) ≤ 1 :=
            rpow_le_one h1s2.le (by nlinarith [hs.1]) hexp
          linarith [rpow_pos_of_pos h1s (a.re - 3 / 2)]
        · have hle : (1 - s ^ 2) ^ (a.re - 3 / 2) ≤ (1 - s) ^ (a.re - 3 / 2) :=
            rpow_le_rpow_of_nonpos h1s (by nlinarith [hs.1]) (le_of_not_ge hexp)
          linarith
    exact IntervalIntegrable.trans (by simpa [zero_sub,neg_sq] using (h01.comp_sub_left 0).symm) h01
  have hbound_int : Integrable bound (volume.restrict (Ioc (-1 : ℝ) 1)):= hbase_int.const_mul (2 * π)
  have hF_meas : ∀ x : ℝ,AEStronglyMeasurable (F x) (volume.restrict (Ioc (-1 : ℝ) 1)):= fun x =>
    (((continuous_ofReal.comp (continuous_const.sub (continuous_id.pow 2))).measurable.pow_const _).mul
      (continuous_ofReal.comp (Real.continuous_cos.comp (continuous_const.mul continuous_id))).measurable).aestronglyMeasurable
  have hF'_meas : AEStronglyMeasurable (F' r) (volume.restrict (Ioc (-1 : ℝ) 1)) :=
    (((continuous_ofReal.comp (continuous_const.sub (continuous_id.pow 2))).measurable.pow_const _).mul
      (continuous_ofReal.comp
        ((continuous_const.mul continuous_id).mul (Real.continuous_sin.comp (continuous_const.mul continuous_id))).neg).measurable).aestronglyMeasurable
  have hF_int : Integrable (F r) (volume.restrict (Ioc (-1 : ℝ) 1)):= by
    refine hbase_int.mono' (hF_meas r) ?_
    filter_upwards [ae_restrict_mem measurableSet_Ioc] with s hs
    by_cases hs1 : s = 1
    · subst hs1
      by_cases h0 : a - 3 / 2 = 0
      · have hre0 : a.re - 3 / 2 = 0:= by have:= congrArg Complex.re h0; simpa using this
        dsimp only [F]
        rw [one_pow,sub_self,h0,Complex.cpow_zero,one_mul,hre0,rpow_zero,norm_real,norm_eq_abs]
        exact Real.abs_cos_le_one _
      · simp [F,Complex.zero_cpow h0]; positivity
    · have h1s2 : 0 < 1 - s ^ 2:= by nlinarith [hs.1,lt_of_le_of_ne hs.2 hs1]
      dsimp only [F]
      rw [norm_mul,norm_cpow_eq_rpow_re_of_pos h1s2,norm_real,norm_eq_abs]
      have hre : (a - 3 / 2).re = a.re - 3 / 2:= by simp
      rw [hre]
      exact mul_le_of_le_one_right (rpow_pos_of_pos h1s2 _).le (Real.abs_cos_le_one _)
  have h_bound : ∀ᵐ s ∂(volume.restrict (Ioc (-1 : ℝ) 1)), ∀ x ∈ (Set.univ : Set ℝ), ‖F' x s‖ ≤ bound s:= by
    filter_upwards [ae_restrict_mem measurableSet_Ioc] with s hs x _
    by_cases hs1 : s = 1
    · subst hs1
      by_cases h0 : a - 3 / 2 = 0
      · have hre0 : a.re - 3 / 2 = 0:= by have:= congrArg Complex.re h0; simpa using this
        simp only [F',bound,h0,Complex.cpow_zero,one_mul,hre0,rpow_zero,mul_one,
          norm_real,norm_eq_abs,abs_neg,abs_mul,
          abs_of_pos (by positivity : 0 < 2 * π)]
        exact mul_le_of_le_one_right (by positivity) (Real.abs_sin_le_one _)
      · simp [F',bound,Complex.zero_cpow h0]; positivity
    · have h1s2 : 0 < 1 - s ^ 2:= by nlinarith [hs.1,lt_of_le_of_ne hs.2 hs1]
      dsimp only [F',bound]
      rw [norm_mul,norm_cpow_eq_rpow_re_of_pos h1s2,norm_real,norm_eq_abs,abs_neg,
        abs_mul,abs_mul,abs_of_pos (by positivity : 0 < 2 * π)]
      have hre : (a - 3 / 2).re = a.re - 3 / 2:= by simp
      rw [hre]
      have hsabs : |s| ≤ 1:= abs_le.mpr ⟨hs.1.le,hs.2⟩
      have hssin : |s| * |sin (2 * π * x * s)| ≤ 1 :=
        mul_le_one₀ hsabs (abs_nonneg _) (Real.abs_sin_le_one _)
      calc (1 - s ^ 2) ^ (a.re - 3 / 2) * (2 * π * |s| * |sin (2 * π * x * s)|)
          = 2 * π * (1 - s ^ 2) ^ (a.re - 3 / 2) * (|s| * |sin (2 * π * x * s)|):= by ring
        _ ≤ 2 * π * (1 - s ^ 2) ^ (a.re - 3 / 2) * 1 :=
            mul_le_mul_of_nonneg_left hssin (by positivity)
        _ = 2 * π * (1 - s ^ 2) ^ (a.re - 3 / 2):= mul_one _
  have h_diff : ∀ᵐ s ∂(volume.restrict (Ioc (-1 : ℝ) 1)), ∀ x ∈ (Set.univ : Set ℝ),
      HasDerivAt (fun y : ℝ => F y s) (F' x s) x:= by
    refine Eventually.of_forall fun s x _ => ?_
    have hlin : HasDerivAt (fun y : ℝ => 2 * π * y * s) (2 * π * s) x:= by
      have h1:= ((hasDerivAt_id x).const_mul (2 * π)).mul_const s
      exact h1.congr_deriv (by ring)
    have hcos : HasDerivAt (fun y : ℝ => Real.cos (2 * π * y * s)) (-(2 * π * s * sin (2 * π * x * s))) x :=
      (Real.hasDerivAt_cos _).comp x hlin |>.congr_deriv (by ring)
    exact hcos.ofReal_comp.const_mul _
  have hmain:= (hasDerivAt_integral_of_dominated_loc_of_deriv_le (μ := volume.restrict (Ioc (-1 : ℝ) 1))
    Filter.univ_mem (Eventually.of_forall hF_meas) hF_int hF'_meas h_bound hbound_int h_diff).2
  have hfun_eq : (fun x : ℝ => q_9 a x) = fun x : ℝ => c * ∫ s,F x s ∂(volume.restrict (Ioc (-1 : ℝ) 1)):= by
    ext x
    rw [q_17 ha x,intervalIntegral.integral_of_le (by norm_num : (-1 : ℝ) ≤ 1)]
  rw [hfun_eq]
  have hd:= hmain.const_mul c
  refine hd.congr_deriv ?_
  rw [← intervalIntegral.integral_of_le (by norm_num : (-1 : ℝ) ≤ 1)]
  have hpull : ∫ s : ℝ in (-1 : ℝ)..1,F' r s =
      (-(2 * π) : ℂ) * ∫ s : ℝ in (-1 : ℝ)..1,
        ((s : ℂ) * ((1 - s ^ 2 : ℝ) : ℂ) ^ (a - 3 / 2) * (sin (2 * π * r * s) : ℂ)):= by
    rw [← intervalIntegral.integral_const_mul]
    refine intervalIntegral.integral_congr fun s _ => ?_
    dsimp only [F']; push_cast; ring
  rw [hpull]; ring
lemma q_24 {a : ℂ} {ε : ℝ} (hε0 : 0 < ε) (hε1 : ε < 1 / 2)
    (hare : a.re = 1 + ε) {r : ℝ} (hr : 0 ≤ r) :
    let Kε : ℝ:= max (3 / (1 / 2 + ε))
      ((Gamma (1 + ε) / (√π * Gamma (3 / 2 + ε))) *
        (2 / (1 / 2 + ε) + 3 / (π * (1 / 2 - ε)) + 2 / π) * 3)
    ‖deriv (fun x : ℝ => q_9 a x) r‖ ≤ (2 * π * Kε) * (1 + ‖a‖) ^ 2 * (1 + r) ^ (-(1 / 2 + ε)):= by
  intro Kε
  have ha12 : 1 / 2 < a.re:= by linarith
  have ha0 : 0 < a.re:= by linarith
  have ha_half : 0 < (a - 1 / 2).re:= by simp; linarith
  have hhd:= q_23 ha12 r
  rw [hhd.deriv,norm_mul,norm_mul,norm_neg,
    show ‖(2 * π : ℂ)‖ = 2 * π by rw [show (2 * π : ℂ) = ((2 * π : ℝ) : ℂ) by push_cast; rfl,norm_real,norm_eq_abs,abs_of_pos (by positivity)]]
  have h12 : ‖a - 1 / 2‖ ≤ 1 + ‖a‖ := by
    calc ‖a - 1 / 2‖ ≤ ‖a‖ + ‖(1 / 2 : ℂ)‖ := norm_sub_le _ _
      _ = ‖a‖ + 1 / 2:= by norm_num
      _ ≤ 1 + ‖a‖ := by linarith
  have hKε_pos : 0 < Kε := lt_of_lt_of_le (div_pos (by norm_num) (by positivity)) (le_max_left _ _)
  suffices hsuff : ‖Complex.Gamma a / ((√π : ℂ) * Complex.Gamma (a - 1 / 2))‖ *
      ‖∫ s : ℝ in (-1 : ℝ)..1,
        ((s : ℂ) * ((1 - s ^ 2 : ℝ) : ℂ) ^ (a - 3 / 2) * (sin (2 * π * r * s) : ℂ))‖ ≤
      Kε * (1 + ‖a‖) ^ 2 * (1 + r) ^ (-(1 / 2 + ε)) by
    calc 2 * π * ‖Complex.Gamma a / ((√π : ℂ) * Complex.Gamma (a - 1 / 2))‖ *
          ‖∫ s : ℝ in (-1 : ℝ)..1,((s : ℂ) * ((1 - s ^ 2 : ℝ) : ℂ) ^ (a - 3 / 2) * (sin (2 * π * r * s) : ℂ))‖
        = (2 * π) * (‖Complex.Gamma a / ((√π : ℂ) * Complex.Gamma (a - 1 / 2))‖ *
          ‖∫ s : ℝ in (-1 : ℝ)..1,((s : ℂ) * ((1 - s ^ 2 : ℝ) : ℂ) ^ (a - 3 / 2) * (sin (2 * π * r * s) : ℂ))‖):= by ring
      _ ≤ (2 * π) * (Kε * (1 + ‖a‖) ^ 2 * (1 + r) ^ (-(1 / 2 + ε))) :=
          mul_le_mul_of_nonneg_left hsuff (by positivity)
      _ = (2 * π * Kε) * (1 + ‖a‖) ^ 2 * (1 + r) ^ (-(1 / 2 + ε)):= by ring
  by_cases hr2 : r < 2
  ·
    have hnorm_c : ‖Complex.Gamma a / ((√π : ℂ) * Complex.Gamma (a - 1 / 2))‖ *
        ‖∫ s : ℝ in (-1 : ℝ)..1,((s : ℂ) * ((1 - s ^ 2 : ℝ) : ℂ) ^ (a - 3 / 2) * (sin (2 * π * r * s) : ℂ))‖ ≤
        ‖a - 1 / 2‖ / (1 / 2 + ε):= by
      have hint_re : IntervalIntegrable (fun s : ℝ => (1 - s ^ 2) ^ (a.re - 3 / 2)) volume (-1) 1:= by
        have h01 : IntervalIntegrable (fun s : ℝ => (1 - s ^ 2) ^ (a.re - 3 / 2)) volume 0 1:= by
          have h1' : IntervalIntegrable (fun s : ℝ => (1 - s) ^ (a.re - 3 / 2)) volume 0 1:= by
            simpa using ((intervalIntegral.intervalIntegrable_rpow' (a:= (0 : ℝ)) (b:= 1) (r:= a.re - 3 / 2) (by linarith)).comp_sub_left 1).symm
          refine h1'.mono_fun' ((continuous_const.sub (continuous_id.pow 2)).measurable.pow_const _).aestronglyMeasurable ?_
          rw [uIoc_of_le zero_le_one]
          filter_upwards [ae_restrict_mem measurableSet_Ioc] with s hs
          by_cases hs1 : s = 1
          · subst hs1
            simp only [one_pow,sub_self,norm_eq_abs,abs_of_nonneg (rpow_nonneg le_rfl _)]
            exact le_rfl
          · have h1s : 0 < 1 - s:= sub_pos.mpr (lt_of_le_of_ne hs.2 hs1)
            rw [norm_eq_abs,abs_of_pos (rpow_pos_of_pos (by nlinarith [hs.1,h1s]) _)]
            exact rpow_le_rpow_of_nonpos h1s (by nlinarith [hs.1]) (by linarith)
        exact IntervalIntegrable.trans (by simpa [zero_sub,neg_sq] using (h01.comp_sub_left 0).symm) h01
      have hnorm_int : ‖∫ s : ℝ in (-1 : ℝ)..1,((s : ℂ) * ((1 - s ^ 2 : ℝ) : ℂ) ^ (a - 3 / 2) * (sin (2 * π * r * s) : ℂ))‖ ≤
          ∫ s : ℝ in (-1 : ℝ)..1,(1 - s ^ 2) ^ (a.re - 3 / 2):= by
        refine intervalIntegral.norm_integral_le_of_norm_le (by norm_num) ?_ hint_re
        filter_upwards with s hs
        by_cases hs1 : s = 1
        · subst hs1
          have hne : a - 3 / 2 ≠ 0:= fun h0 => by have:= congrArg Complex.re h0; simp [hare] at this; linarith
          simp [Complex.zero_cpow hne]; positivity
        · have h1s2 : 0 < 1 - s ^ 2:= by nlinarith [hs.1,lt_of_le_of_ne hs.2 hs1]
          rw [norm_mul,norm_mul,norm_real,norm_real,norm_eq_abs,norm_eq_abs,
            norm_cpow_eq_rpow_re_of_pos h1s2]
          have hre : (a - 3 / 2).re = a.re - 3 / 2:= by simp
          rw [hre]
          have hs1' : |s| ≤ 1:= abs_le.mpr ⟨hs.1.le,hs.2⟩
          calc |s| * (1 - s ^ 2) ^ (a.re - 3 / 2) * |sin (2 * π * r * s)|
              ≤ 1 * (1 - s ^ 2) ^ (a.re - 3 / 2) * 1:= by
                have:= rpow_pos_of_pos h1s2 (a.re - 3 / 2); have:= Real.abs_sin_le_one (2 * π * r * s); gcongr
            _ = (1 - s ^ 2) ^ (a.re - 3 / 2):= by ring
      have hval : ∫ s : ℝ in (-1 : ℝ)..1,(1 - s ^ 2) ^ (a.re - 3 / 2) =
          √π * Gamma (a.re - 1 / 2) / Gamma a.re:= by
        have h0:= q_16 (a:= (a.re : ℂ)) (by simpa using ha12) 0
        simp only [mul_zero,pow_zero,mul_one,Nat.cast_zero,add_zero,zero_add] at h0
        have hG12 : Complex.Gamma (1 / 2 : ℂ) = (√π : ℂ):= by
          rw [show (1 / 2 : ℂ) = ((1 / 2 : ℝ) : ℂ) by norm_num,Complex.Gamma_ofReal,Gamma_one_half_eq]
        rw [hG12] at h0
        have hre0:= congrArg Complex.re h0
        have hLHS : (∫ s : ℝ in (-1 : ℝ)..1,((1 - s ^ 2 : ℝ) : ℂ) ^ ((a.re : ℂ) - 3 / 2)).re =
            ∫ s : ℝ in (-1 : ℝ)..1,(1 - s ^ 2) ^ (a.re - 3 / 2):= by
          have hcongr : ∫ s : ℝ in (-1 : ℝ)..1,((1 - s ^ 2 : ℝ) : ℂ) ^ ((a.re : ℂ) - 3 / 2) =
              ∫ s : ℝ in (-1 : ℝ)..1,(((1 - s ^ 2) ^ (a.re - 3 / 2) : ℝ) : ℂ):= by
            refine intervalIntegral.integral_congr_ae ?_
            rw [uIoc_of_le (by norm_num : (-1 : ℝ) ≤ 1)]
            filter_upwards with s hs
            by_cases hs1 : s = 1
            · subst hs1
              have hne : ((a.re : ℂ) - 3 / 2) ≠ 0:= fun h0 => by have:= congrArg Complex.re h0; simp [hare] at this; linarith
              simp [Complex.zero_cpow hne,zero_rpow (by linarith : a.re - 3 / 2 ≠ 0)]
            · have h1s2 : 0 < 1 - s ^ 2:= by nlinarith [hs.1,lt_of_le_of_ne hs.2 hs1]
              rw [show ((a.re : ℂ) - 3 / 2) = ((a.re - 3 / 2 : ℝ) : ℂ) by push_cast; rfl,Complex.ofReal_cpow h1s2.le]
          rw [hcongr,intervalIntegral.integral_ofReal,Complex.ofReal_re]
        have hRHS : (Complex.Gamma ((a.re : ℂ) - 1 / 2) * (√π : ℂ) / Complex.Gamma (a.re : ℂ)).re =
            √π * Gamma (a.re - 1 / 2) / Gamma a.re:= by
          rw [show ((a.re : ℂ) - 1 / 2) = ((a.re - 1 / 2 : ℝ) : ℂ) by push_cast; rfl,
            Complex.Gamma_ofReal,Complex.Gamma_ofReal]
          rw [← Complex.ofReal_mul, ← Complex.ofReal_div,Complex.ofReal_re]; ring
        rw [hLHS,hRHS] at hre0; exact hre0
      have ha_half_ne : a - 1 / 2 ≠ 0:= fun h0 => by have:= congrArg Complex.re h0; simp [hare] at this; linarith
      have hgam:= q_14 ha0 ha_half_ne
      rw [norm_div,norm_mul,norm_real,norm_eq_abs,abs_of_pos (sqrt_pos.mpr pi_pos)]
      rw [norm_div] at hgam
      have hGpos1 : 0 < Gamma a.re:= Gamma_pos_of_pos ha0
      have hGpos2 : 0 < Gamma (a.re - 1 / 2):= Gamma_pos_of_pos (by linarith)
      have hGrec : Gamma (a.re + 1 / 2) = (a.re - 1 / 2) * Gamma (a.re - 1 / 2):= by
        rw [show a.re + 1 / 2 = (a.re - 1 / 2) + 1 by ring,Gamma_add_one (by linarith)]
      calc ‖Complex.Gamma a‖ / (√π * ‖Complex.Gamma (a - 1 / 2)‖) *
            ‖∫ s : ℝ in (-1 : ℝ)..1,((s : ℂ) * ((1 - s ^ 2 : ℝ) : ℂ) ^ (a - 3 / 2) * (sin (2 * π * r * s) : ℂ))‖
          ≤ (‖Complex.Gamma a‖ / ‖Complex.Gamma (a - 1 / 2)‖ / √π) * (√π * Gamma (a.re - 1 / 2) / Gamma a.re):= by
            rw [div_mul_eq_div_div,div_right_comm, ← hval]
            exact mul_le_mul_of_nonneg_left hnorm_int (by positivity)
        _ ≤ ((‖a - 1 / 2‖ * (Gamma a.re / Gamma (a.re + 1 / 2))) / √π) *
              (√π * Gamma (a.re - 1 / 2) / Gamma a.re):= by
            gcongr
        _ = ‖a - 1 / 2‖ / (1 / 2 + ε):= by
            rw [hGrec,hare,show 1 + ε - 1 / 2 = 1 / 2 + ε by ring]
            have hsq : √π ≠ 0:= (sqrt_pos.mpr pi_pos).ne'
            have hG1' : Gamma (1 + ε) ≠ 0:= (Gamma_pos_of_pos (by positivity)).ne'
            have hG2' : Gamma (1 / 2 + ε) ≠ 0:= (Gamma_pos_of_pos (by positivity)).ne'
            rw [show a.re = 1 + ε from hare] at *
            field_simp [hsq,hG1',hG2',(by positivity : (0 : ℝ) < 1 / 2 + ε).ne']
    have hrpow : (1 / 3 : ℝ) ≤ (1 + r) ^ (-(1 / 2 + ε)):= by
      have h1r : 1 + r ≤ 3:= by linarith
      calc (1 / 3 : ℝ) = (3 : ℝ) ^ (-(1 : ℝ)):= by norm_num
        _ ≤ (3 : ℝ) ^ (-(1 / 2 + ε)):= rpow_le_rpow_of_exponent_le (by norm_num) (by linarith)
        _ ≤ (1 + r) ^ (-(1 / 2 + ε)):= rpow_le_rpow_of_nonpos (by linarith) h1r (by linarith)
    have hKge : 3 / (1 / 2 + ε) ≤ Kε := le_max_left _ _
    have hsq : 1 + ‖a‖ ≤ (1 + ‖a‖) ^ 2:= by nlinarith [norm_nonneg a]
    calc _ ≤ ‖a - 1 / 2‖ / (1 / 2 + ε):= hnorm_c
      _ ≤ (1 + ‖a‖) / (1 / 2 + ε):= div_le_div_of_nonneg_right h12 (by positivity)
      _ = (3 / (1 / 2 + ε)) * (1 + ‖a‖) * (1 / 3):= by ring
      _ ≤ Kε * (1 + ‖a‖) ^ 2 * (1 + r) ^ (-(1 / 2 + ε)):= by
          exact mul_le_mul (mul_le_mul hKge hsq (by positivity) (by positivity)) hrpow (by norm_num) (by positivity)
  ·
    push Not at hr2
    rw [norm_div,norm_mul,norm_real,norm_eq_abs,abs_of_pos (sqrt_pos.mpr pi_pos)]
    have hsin_eq : ∫ s : ℝ in (-1 : ℝ)..1,
        ((s : ℂ) * ((1 - s ^ 2 : ℝ) : ℂ) ^ (a - 3 / 2) * (sin (2 * π * r * s) : ℂ)) =
        (1 / Complex.I) * ∫ s : ℝ in (-1 : ℝ)..1,
          ((s : ℂ) * ((1 - s ^ 2 : ℝ) : ℂ) ^ (a - 3 / 2) *
            Complex.exp (2 * π * Complex.I * (r : ℂ) * (s : ℂ))):= by
      have hint1 : IntervalIntegrable (fun s : ℝ => ((s : ℂ) * ((1 - s ^ 2 : ℝ) : ℂ) ^ (a - 3 / 2) *
          Complex.exp (2 * π * Complex.I * (r : ℂ) * (s : ℂ)))) volume (-1) 1:= by
        have h01 : IntervalIntegrable (fun s : ℝ => (1 - s ^ 2) ^ (ε - 1 / 2)) volume (-1) 1:= by
          have h0 : IntervalIntegrable (fun s : ℝ => (1 - s ^ 2) ^ (ε - 1 / 2)) volume 0 1:= by
            have h1' : IntervalIntegrable (fun s : ℝ => (1 - s) ^ (ε - 1 / 2)) volume 0 1:= by
              simpa using ((intervalIntegral.intervalIntegrable_rpow' (a:= (0 : ℝ)) (b:= 1) (r:= ε - 1 / 2) (by linarith)).comp_sub_left 1).symm
            refine h1'.mono_fun' ((continuous_const.sub (continuous_id.pow 2)).measurable.pow_const _).aestronglyMeasurable ?_
            rw [uIoc_of_le zero_le_one]
            filter_upwards [ae_restrict_mem measurableSet_Ioc] with s hs
            by_cases hs1 : s = 1
            · subst hs1
              simp only [one_pow,sub_self,norm_eq_abs,abs_of_nonneg (rpow_nonneg le_rfl _)]
              exact le_rfl
            · have h1s : 0 < 1 - s:= sub_pos.mpr (lt_of_le_of_ne hs.2 hs1)
              rw [norm_eq_abs,abs_of_pos (rpow_pos_of_pos (by nlinarith [hs.1,h1s]) _)]
              exact rpow_le_rpow_of_nonpos h1s (by nlinarith [hs.1]) (by linarith)
          exact IntervalIntegrable.trans (by simpa [zero_sub,neg_sq] using (h0.comp_sub_left 0).symm) h0
        refine h01.mono_fun' ?_ ?_
        · exact ((continuous_ofReal.measurable.mul
            ((continuous_ofReal.comp (continuous_const.sub (continuous_id.pow 2))).measurable.pow_const _)).mul
            (Complex.continuous_exp.comp (continuous_const.mul continuous_ofReal)).measurable).aestronglyMeasurable
        · rw [uIoc_of_le (by norm_num : (-1 : ℝ) ≤ 1)]
          filter_upwards [ae_restrict_mem measurableSet_Ioc] with s hs
          by_cases hs1 : s = 1
          · subst hs1
            have hne : a - 3 / 2 ≠ 0:= fun h0 => by have:= congrArg Complex.re h0; simp [hare] at this; linarith
            simp [Complex.zero_cpow hne]; positivity
          · have h1s2 : 0 < 1 - s ^ 2:= by nlinarith [hs.1,lt_of_le_of_ne hs.2 hs1]
            rw [norm_mul,norm_mul,norm_real,norm_eq_abs,
              norm_cpow_eq_rpow_re_of_pos h1s2,Complex.norm_exp]
            have him : (2 * π * Complex.I * (r : ℂ) * (s : ℂ)).re = 0:= by
              rw [show (2 * π * Complex.I * (r : ℂ) * (s : ℂ)) = ((2 * π * r * s : ℝ) : ℂ) * Complex.I by push_cast; ring]
              simp only [Complex.mul_re,Complex.ofReal_re,Complex.ofReal_im,Complex.I_re,Complex.I_im]; norm_num
            have hre : (a - 3 / 2).re = ε - 1 / 2:= by simp [hare]; ring
            rw [him,exp_zero,mul_one,hre]
            exact mul_le_of_le_one_left (rpow_pos_of_pos h1s2 _).le (abs_le.mpr ⟨hs.1.le,hs.2⟩)
      have hint2 : IntervalIntegrable (fun s : ℝ => ((s : ℂ) * ((1 - s ^ 2 : ℝ) : ℂ) ^ (a - 3 / 2) *
          Complex.exp (2 * π * Complex.I * (r : ℂ) * ((-s : ℝ) : ℂ)))) volume (-1) 1:= by
        have hc : IntervalIntegrable (fun s : ℝ => (((-s : ℝ) : ℂ) * ((1 - s ^ 2 : ℝ) : ℂ) ^ (a - 3 / 2) *
            Complex.exp (2 * π * Complex.I * (r : ℂ) * ((-s : ℝ) : ℂ)))) volume (-1) 1:= by
          simpa [zero_sub,neg_sq] using (hint1.comp_sub_left 0).symm
        have hneg:= hc.neg
        exact ⟨hneg.1.congr (Eventually.of_forall fun s => by simp),
          hneg.2.congr (Eventually.of_forall fun s => by simp)⟩
      have hodd : (∫ s : ℝ in (-1 : ℝ)..1,((s : ℂ) * ((1 - s ^ 2 : ℝ) : ℂ) ^ (a - 3 / 2) *
            Complex.exp (2 * π * Complex.I * (r : ℂ) * ((-s : ℝ) : ℂ)))) =
          -(∫ s : ℝ in (-1 : ℝ)..1,((s : ℂ) * ((1 - s ^ 2 : ℝ) : ℂ) ^ (a - 3 / 2) *
            Complex.exp (2 * π * Complex.I * (r : ℂ) * (s : ℂ)))):= by
        have h:= intervalIntegral.integral_comp_neg (a:= (-1 : ℝ)) (b:= 1)
          (fun s : ℝ => ((s : ℂ) * ((1 - s ^ 2 : ℝ) : ℂ) ^ (a - 3 / 2) *
            Complex.exp (2 * π * Complex.I * (r : ℂ) * (s : ℂ))))
        have hneg_eq : ∫ s : ℝ in (-1 : ℝ)..1,(((-s : ℝ) : ℂ) * ((1 - (-s) ^ 2 : ℝ) : ℂ) ^ (a - 3 / 2) *
              Complex.exp (2 * π * Complex.I * (r : ℂ) * ((-s : ℝ) : ℂ))) =
            -(∫ s : ℝ in (-1 : ℝ)..1,((s : ℂ) * ((1 - s ^ 2 : ℝ) : ℂ) ^ (a - 3 / 2) *
              Complex.exp (2 * π * Complex.I * (r : ℂ) * ((-s : ℝ) : ℂ)))):= by
          rw [← intervalIntegral.integral_neg]
          refine intervalIntegral.integral_congr fun s _ => by simp
        rw [neg_neg] at h
        have h' : -(∫ s : ℝ in (-1 : ℝ)..1,((s : ℂ) * ((1 - s ^ 2 : ℝ) : ℂ) ^ (a - 3 / 2) *
              Complex.exp (2 * π * Complex.I * (r : ℂ) * ((-s : ℝ) : ℂ)))) =
            ∫ s : ℝ in (-1 : ℝ)..1,((s : ℂ) * ((1 - s ^ 2 : ℝ) : ℂ) ^ (a - 3 / 2) *
              Complex.exp (2 * π * Complex.I * (r : ℂ) * (s : ℂ))):= hneg_eq.symm.trans h
        exact neg_eq_iff_eq_neg.mp h'
      have hsplit : ∫ s : ℝ in (-1 : ℝ)..1,((s : ℂ) * ((1 - s ^ 2 : ℝ) : ℂ) ^ (a - 3 / 2) * (sin (2 * π * r * s) : ℂ)) =
          (1 / (2 * Complex.I)) * ((∫ s : ℝ in (-1 : ℝ)..1,((s : ℂ) * ((1 - s ^ 2 : ℝ) : ℂ) ^ (a - 3 / 2) *
            Complex.exp (2 * π * Complex.I * (r : ℂ) * (s : ℂ)))) -
          (∫ s : ℝ in (-1 : ℝ)..1,((s : ℂ) * ((1 - s ^ 2 : ℝ) : ℂ) ^ (a - 3 / 2) *
            Complex.exp (2 * π * Complex.I * (r : ℂ) * ((-s : ℝ) : ℂ))))):= by
        rw [← intervalIntegral.integral_sub hint1 hint2, ← intervalIntegral.integral_const_mul]
        refine intervalIntegral.integral_congr fun s _ => ?_
        rw [Complex.ofReal_sin,Complex.sin]
        have he1 : Complex.exp (-((2 * π * r * s : ℝ) : ℂ) * Complex.I) =
            Complex.exp (2 * π * Complex.I * (r : ℂ) * ((-s : ℝ) : ℂ)):= by congr 1; push_cast; ring
        have he2 : Complex.exp (((2 * π * r * s : ℝ) : ℂ) * Complex.I) =
            Complex.exp (2 * π * Complex.I * (r : ℂ) * (s : ℂ)):= by congr 1; push_cast; ring
        have hIinv : (1 : ℂ) / (2 * Complex.I) = -(Complex.I / 2):= by
          rw [div_eq_iff (mul_ne_zero two_ne_zero Complex.I_ne_zero)]
          linear_combination Complex.I_sq
        rw [he1,he2,hIinv]; ring
      rw [hsplit,hodd,sub_neg_eq_add, ← two_mul, ← mul_assoc]
      have h1 : (1 / (2 * Complex.I) : ℂ) * 2 = 1 / Complex.I:= by
        field_simp [Complex.I_ne_zero]
      rw [h1]
    rw [hsin_eq,norm_mul,norm_div,norm_one,Complex.norm_I,div_one,one_mul]
    have hibp:= q_21 hε0 hε1 hare (φ := id) (φ' := fun _ => 1)
      (fun s => hasDerivAt_id s) continuous_const
      (fun s hs => ⟨abs_le.mpr hs,by norm_num⟩) hr2
    have ha_half_ne : a - 1 / 2 ≠ 0:= fun h0 => by have:= congrArg Complex.re h0; simp [hare] at this; linarith
    have hgam:= q_14 ha0 ha_half_ne
    rw [hare,show 1 + ε + 1 / 2 = 3 / 2 + ε by ring,norm_div] at hgam
    have hgam' : ‖Complex.Gamma a‖ / (√π * ‖Complex.Gamma (a - 1 / 2)‖) ≤
        (1 + ‖a‖) * (Gamma (1 + ε) / (√π * Gamma (3 / 2 + ε))):= by
      rw [div_mul_eq_div_div,div_right_comm]
      calc ‖Complex.Gamma a‖ / ‖Complex.Gamma (a - 1 / 2)‖ / √π
          ≤ (‖a - 1 / 2‖ * (Gamma (1 + ε) / Gamma (3 / 2 + ε))) / √π :=
            div_le_div_of_nonneg_right hgam (sqrt_nonneg _)
        _ ≤ ((1 + ‖a‖) * (Gamma (1 + ε) / Gamma (3 / 2 + ε))) / √π :=
            div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_right h12 (by positivity)) (sqrt_nonneg _)
        _ = (1 + ‖a‖) * (Gamma (1 + ε) / (√π * Gamma (3 / 2 + ε))):= by ring
    have h32 : ‖a - 3 / 2‖ ≤ 3 / 2 + ‖a‖ := by
      calc ‖a - 3 / 2‖ ≤ ‖a‖ + ‖(3 / 2 : ℂ)‖ := norm_sub_le _ _
        _ = ‖a‖ + 3 / 2:= by norm_num
        _ = 3 / 2 + ‖a‖ := add_comm _ _
    have hrpow : r ^ (-(1 / 2 + ε)) ≤ (3 / 2) * (1 + r) ^ (-(1 / 2 + ε)):= by
      have h1r : 1 + r ≤ (3 / 2) * r:= by linarith
      have h1:= rpow_le_rpow_of_nonpos (by linarith) h1r (by linarith : -(1 / 2 + ε) ≤ 0)
      rw [Real.mul_rpow (by norm_num) (by linarith)] at h1
      have h32p : (2 / 3 : ℝ) ≤ (3 / 2 : ℝ) ^ (-(1 / 2 + ε)):= by
        calc (2 / 3 : ℝ) = (3 / 2 : ℝ) ^ (-(1 : ℝ)):= by norm_num
          _ ≤ (3 / 2 : ℝ) ^ (-(1 / 2 + ε)):= rpow_le_rpow_of_exponent_le (by norm_num) (by linarith)
      have h2:= mul_le_mul_of_nonneg_right h32p (rpow_pos_of_pos (by linarith : 0 < r) (-(1 / 2 + ε))).le
      linarith
    have hKge : (Gamma (1 + ε) / (√π * Gamma (3 / 2 + ε))) *
        (2 / (1 / 2 + ε) + 3 / (π * (1 / 2 - ε)) + 2 / π) * 3 ≤ Kε := le_max_right _ _
    have hfac2 : 2 / (1 / 2 + ε) + (1 + 2 * ‖a - 3 / 2‖) / (π * (1 / 2 - ε)) + 2 / π ≤
        2 * (2 / (1 / 2 + ε) + 3 / (π * (1 / 2 - ε)) + 2 / π) * (1 + ‖a‖):= by
      have hnum : 1 + 2 * ‖a - 3 / 2‖ ≤ 6 * (1 + ‖a‖):= by linarith [norm_nonneg a]
      have hA : (1 + 2 * ‖a - 3 / 2‖) / (π * (1 / 2 - ε)) ≤ 2 * (3 / (π * (1 / 2 - ε))) * (1 + ‖a‖):= by
        rw [show 2 * (3 / (π * (1 / 2 - ε))) * (1 + ‖a‖) = (6 * (1 + ‖a‖)) / (π * (1 / 2 - ε)) by ring]
        exact div_le_div_of_nonneg_right hnum (by positivity)
      have hB : 2 / (1 / 2 + ε) ≤ 2 * (2 / (1 / 2 + ε)) * (1 + ‖a‖):= by
        nlinarith [norm_nonneg a,div_pos two_pos (show 0 < 1 / 2 + ε by positivity)]
      have hC : 2 / π ≤ 2 * (2 / π) * (1 + ‖a‖):= by nlinarith [norm_nonneg a,div_pos two_pos pi_pos]
      linarith
    have hibp2 : ‖∫ s : ℝ in (-1 : ℝ)..1,((s : ℂ) * ((1 - s ^ 2 : ℝ) : ℂ) ^ (a - 3 / 2) *
          Complex.exp (2 * π * Complex.I * (r : ℂ) * (s : ℂ)))‖ ≤
        3 * (2 / (1 / 2 + ε) + 3 / (π * (1 / 2 - ε)) + 2 / π) * (1 + ‖a‖) * (1 + r) ^ (-(1 / 2 + ε)):= by
      calc _ ≤ (2 / (1 / 2 + ε) + (1 + 2 * ‖a - 3 / 2‖) / (π * (1 / 2 - ε)) + 2 / π) * r ^ (-(1 / 2 + ε)):= hibp
        _ ≤ (2 * (2 / (1 / 2 + ε) + 3 / (π * (1 / 2 - ε)) + 2 / π) * (1 + ‖a‖)) *
              ((3 / 2) * (1 + r) ^ (-(1 / 2 + ε))) :=
            mul_le_mul hfac2 hrpow (by positivity) (by positivity)
        _ = 3 * (2 / (1 / 2 + ε) + 3 / (π * (1 / 2 - ε)) + 2 / π) * (1 + ‖a‖) * (1 + r) ^ (-(1 / 2 + ε)):= by ring
    calc ‖Complex.Gamma a‖ / (√π * ‖Complex.Gamma (a - 1 / 2)‖) *
          ‖∫ s : ℝ in (-1 : ℝ)..1,((s : ℂ) * ((1 - s ^ 2 : ℝ) : ℂ) ^ (a - 3 / 2) *
            Complex.exp (2 * π * Complex.I * (r : ℂ) * (s : ℂ)))‖
        ≤ ((1 + ‖a‖) * (Gamma (1 + ε) / (√π * Gamma (3 / 2 + ε)))) *
            (3 * (2 / (1 / 2 + ε) + 3 / (π * (1 / 2 - ε)) + 2 / π) * (1 + ‖a‖) * (1 + r) ^ (-(1 / 2 + ε))) :=
          mul_le_mul hgam' hibp2 (norm_nonneg _) (by positivity)
      _ = ((Gamma (1 + ε) / (√π * Gamma (3 / 2 + ε))) *
            (2 / (1 / 2 + ε) + 3 / (π * (1 / 2 - ε)) + 2 / π) * 3) * (1 + ‖a‖) ^ 2 * (1 + r) ^ (-(1 / 2 + ε)):= by ring
      _ ≤ Kε * (1 + ‖a‖) ^ 2 * (1 + r) ^ (-(1 / 2 + ε)):= by gcongr
lemma q_25 {a : ℂ} {ε : ℝ} (hε0 : 0 < ε) (hε1 : ε < 1 / 2)
    (hare : a.re = 1 + ε) {r : ℝ} (hr0 : 0 ≤ r) (hr2 : r ≤ 2) :
    let Kε : ℝ:= max (3 / (1 / 2 + ε))
      ((Gamma (1 + ε) / (√π * Gamma (3 / 2 + ε))) *
        (2 / (1 / 2 + ε) + 3 / (π * (1 / 2 - ε)) + 2 / π) * 3)
    ‖q_9 a r - (exp (-(π * r ^ 2)) : ℂ)‖ ≤ (2 * π * Kε * (1 + ‖a‖) ^ 2 + 4 * π) * r:= by
  intro Kε
  let g : ℝ → ℂ:= fun x => q_9 a x - (exp (-(π * x ^ 2)) : ℂ)
  have hg0 : g 0 = 0:= by simp [g,q_11]
  have hKε_pos : 0 < Kε := lt_of_lt_of_le (div_pos (by norm_num) (by positivity)) (le_max_left _ _)
  let M : ℝ:= 2 * π * Kε * (1 + ‖a‖) ^ 2 + 4 * π
  have hM_nn : 0 ≤ M:= by dsimp [M]; positivity
  have hg_diff : ∀ x ∈ Icc (0 : ℝ) r,
      HasDerivWithinAt g (deriv (fun y : ℝ => q_9 a y) x -
        ((-(2 * π * x) * exp (-(π * x ^ 2)) : ℝ) : ℂ)) (Icc 0 r) x:= by
    intro x _
    have h1:= q_23 (a:= a) (by linarith) x
    have h1' : HasDerivAt (fun y : ℝ => q_9 a y) (deriv (fun y : ℝ => q_9 a y) x) x:= by
      rw [h1.deriv]; exact h1
    have h2 : HasDerivAt (fun y : ℝ => exp (-(π * y ^ 2))) (-(2 * π * x) * exp (-(π * x ^ 2))) x:= by
      have hsq : HasDerivAt (fun y : ℝ => -(π * y ^ 2)) (-(2 * π * x)) x:= by
        have h:= ((hasDerivAt_pow 2 x).const_mul π).neg
        exact h.congr_deriv (by ring)
      exact (Real.hasDerivAt_exp _).comp x hsq |>.congr_deriv (by ring)
    exact (h1'.sub h2.ofReal_comp).hasDerivWithinAt
  have hg_bd : ∀ x ∈ Icc (0 : ℝ) r,
      ‖deriv (fun y : ℝ => q_9 a y) x - ((-(2 * π * x) * exp (-(π * x ^ 2)) : ℝ) : ℂ)‖ ≤ M:= by
    intro x hx
    have h1:= q_24 hε0 hε1 hare hx.1
    have hr1 : (1 + x) ^ (-(1 / 2 + ε)) ≤ 1 :=
      rpow_le_one_of_one_le_of_nonpos (by linarith [hx.1]) (by linarith)
    have h1' : ‖deriv (fun y : ℝ => q_9 a y) x‖ ≤ 2 * π * Kε * (1 + ‖a‖) ^ 2:= by
      calc _ ≤ (2 * π * Kε) * (1 + ‖a‖) ^ 2 * (1 + x) ^ (-(1 / 2 + ε)):= h1
        _ ≤ (2 * π * Kε) * (1 + ‖a‖) ^ 2 * 1:= mul_le_mul_of_nonneg_left hr1 (by positivity)
        _ = 2 * π * Kε * (1 + ‖a‖) ^ 2:= by ring
    have h2' : ‖((-(2 * π * x) * exp (-(π * x ^ 2)) : ℝ) : ℂ)‖ ≤ 4 * π := by
      rw [norm_real,norm_eq_abs,abs_mul,abs_neg,abs_mul,abs_of_pos (by positivity : 0 < 2 * π),
        abs_of_nonneg hx.1,abs_of_pos (exp_pos _)]
      have hexp1 : exp (-(π * x ^ 2)) ≤ 1:= exp_le_one_iff.mpr (by nlinarith [pi_pos,sq_nonneg x])
      have hx2 : x ≤ 2:= hx.2.trans hr2
      calc 2 * π * x * exp (-(π * x ^ 2)) ≤ 2 * π * 2 * 1:= by
            gcongr
        _ = 4 * π := by ring
    calc ‖deriv (fun y : ℝ => q_9 a y) x - _‖
        ≤ ‖deriv (fun y : ℝ => q_9 a y) x‖ + ‖((-(2 * π * x) * exp (-(π * x ^ 2)) : ℝ) : ℂ)‖ := norm_sub_le _ _
      _ ≤ 2 * π * Kε * (1 + ‖a‖) ^ 2 + 4 * π := add_le_add h1' h2'
  have hmvt:= Convex.norm_image_sub_le_of_norm_hasDerivWithin_le hg_diff hg_bd (convex_Icc 0 r)
    (left_mem_Icc.mpr hr0) (right_mem_Icc.mpr hr0)
  rw [hg0,sub_zero,sub_zero,norm_eq_abs,abs_of_nonneg hr0] at hmvt
  exact hmvt
end P1
namespace P2
abbrev Space (n : ℕ):= EuclideanSpace ℝ (Fin n)
lemma q_26 {n : ℕ} (x : Space n) {r c : ℝ} (hc : 0 < c) :
    volume (ball x (c * r)) = ofReal (c ^ n) * volume (ball x r):= by
  have htr : ∀ ρ : ℝ,volume (ball x ρ) = volume (ball (0 : Space n) ρ):= fun ρ => by
    have hpre : (fun y : Space n => y + (-x)) ⁻¹' ball (0 : Space n) ρ = ball x ρ := by
      ext y; simp [mem_ball,dist_eq_norm,sub_eq_add_neg]
    rw [← hpre,measure_preimage_add_right volume (-x) (ball (0 : Space n) ρ)]
  rw [htr (c * r),htr r]
  have hsmul : c • ball (0 : Space n) r = ball (0 : Space n) (c * r):= by
    ext y; rw [Set.mem_smul_set]; constructor
    · rintro ⟨z,hz,rfl⟩
      rw [mem_ball,dist_zero_right] at hz ⊢
      rw [norm_smul,norm_eq_abs,abs_of_pos hc]
      exact mul_lt_mul_of_pos_left hz hc
    · intro hy
      rw [mem_ball,dist_zero_right] at hy
      refine ⟨c⁻¹ • y, ?_,smul_inv_smul₀ hc.ne' y⟩
      rw [mem_ball,dist_zero_right,norm_smul,norm_eq_abs,abs_of_pos (inv_pos.mpr hc),
        inv_mul_eq_div,div_lt_iff₀ hc]
      linarith
  rw [← hsmul,Measure.addHaar_smul volume c (ball (0 : Space n) r),
    finrank_euclideanSpace_fin,abs_of_pos (pow_pos hc n)]
lemma q_27 {n : ℕ} (x : Space n) {r : ℝ} (hr : 0 < r) :
    0 < volume (ball x r) :=
  Metric.measure_ball_pos volume x hr
lemma q_28 {n : ℕ} (x : Space n) (r : ℝ) :
    volume (ball x r) < ⊤ :=
  measure_ball_lt_top
noncomputable def q_29 {n : ℕ} (f : Space n → ℝ≥0∞) (x : Space n) (r : ℝ) : ℝ≥0∞ :=
  (volume (ball x r))⁻¹ * ∫⁻ y in ball x r,f y
noncomputable def q_30 {n : ℕ} (R : ℝ) (f : Space n → ℝ≥0∞) (x : Space n) : ℝ≥0∞ :=
  ⨆ r : {r : ℝ // 0 < r ∧ r ≤ R},q_29 f x r.val
noncomputable def q_31 {n : ℕ} (f : Space n → ℝ≥0∞) (x : Space n) : ℝ≥0∞ :=
  ⨆ r : {r : ℝ // 0 < r},q_29 f x r.val
lemma q_32 {n : ℕ} (f : Space n → ℝ≥0∞) {r : ℝ} (hr : 0 < r) :
    LowerSemicontinuous (fun x : Space n => q_29 f x r):= by
  intro x y hy
  have htr : ∀ x' : Space n,volume (ball x' r) = volume (ball x r):= fun x' => by
    have hpre : ∀ z : Space n,(fun w : Space n => w + (-z)) ⁻¹' ball (0 : Space n) r = ball z r:= fun z => by
      ext w; simp [mem_ball,dist_eq_norm,sub_eq_add_neg]
    rw [← hpre x', ← hpre x,measure_preimage_add_right,measure_preimage_add_right]
  have hlt : volume (ball x r) * y < ∫⁻ z in ball x r,f z:= by
    unfold q_29 at hy
    have hpos : volume (ball x r) ≠ 0:= (q_27 x hr).ne'
    have htop : volume (ball x r) ≠ ⊤ := (q_28 x r).ne
    have h1:= ENNReal.mul_lt_mul_left hpos htop hy
    rw [mul_comm y,mul_right_comm,ENNReal.inv_mul_cancel hpos htop,one_mul] at h1
    exact h1
  let ρ : ℕ → ℝ:= fun k => r * (1 - 1 / ((k : ℝ) + 2))
  have hmono : Monotone fun k => ball x (ρ k):= fun j k hjk => Metric.ball_subset_ball (by
    dsimp [ρ]; refine mul_le_mul_of_nonneg_left ?_ hr.le
    have : 1 / ((k : ℝ) + 2) ≤ 1 / ((j : ℝ) + 2) :=
      div_le_div_of_nonneg_left zero_le_one (by positivity) (by have : (j : ℝ) ≤ k:= Nat.cast_le.mpr hjk; linarith)
    linarith)
  have hunion : (⋃ k : ℕ,ball x (ρ k)) = ball x r:= by
    ext z; simp only [mem_iUnion,mem_ball]; constructor
    · rintro ⟨k,hk⟩
      have hρ : ρ k < r:= by dsimp [ρ]; nlinarith [div_pos one_pos (show (0 : ℝ) < (k : ℝ) + 2 by positivity)]
      exact hk.trans hρ
    · intro hz
      obtain ⟨k,hk⟩:= exists_nat_gt (r / (r - dist z x))
      refine ⟨k, ?_⟩
      have h1 : r / (r - dist z x) < (k : ℝ) + 2:= by linarith
      have h2 : r < ((k : ℝ) + 2) * (r - dist z x):= (div_lt_iff₀ (sub_pos.mpr hz)).mp h1
      have h3 : r / ((k : ℝ) + 2) < r - dist z x:= (div_lt_iff₀ (by positivity)).mpr (by linarith)
      dsimp [ρ]; rw [mul_sub,mul_one,mul_one_div]; linarith
  have hsup : (⨆ k : ℕ, ∫⁻ z in ball x (ρ k),f z) = ∫⁻ z in ball x r,f z:= by
    rw [← hunion,setLIntegral_iUnion_of_directed f hmono.directed_le]
  rw [← hsup] at hlt
  obtain ⟨k,hk⟩:= lt_iSup_iff.mp hlt
  have hδ : 0 < r - ρ k:= by dsimp [ρ]; nlinarith [div_pos one_pos (show (0 : ℝ) < (k : ℝ) + 2 by positivity)]
  filter_upwards [Metric.ball_mem_nhds x hδ] with x' hx'
  have hsub : ball x (ρ k) ⊆ ball x' r:= fun z hz => by
    rw [mem_ball] at hz hx' ⊢
    calc dist z x' ≤ dist z x + dist x x' := dist_triangle z x x'
      _ = dist z x + dist x' x:= by rw [dist_comm x x']
      _ < ρ k + (r - ρ k):= add_lt_add hz hx'
      _ = r:= by ring
  unfold q_29
  rw [htr x']
  have hpos : volume (ball x r) ≠ 0:= (q_27 x hr).ne'
  have htop : volume (ball x r) ≠ ⊤ := (q_28 x r).ne
  have hle : ∫⁻ z in ball x (ρ k),f z ≤ ∫⁻ z in ball x' r,f z:= lintegral_mono_set hsub
  have hlt' : volume (ball x r) * y < ∫⁻ z in ball x' r,f z:= hk.trans_le hle
  have h2:= ENNReal.mul_lt_mul_left (ENNReal.inv_ne_zero.mpr htop) (ENNReal.inv_ne_top.mpr hpos) hlt'
  rw [mul_right_comm,ENNReal.mul_inv_cancel hpos htop,one_mul,mul_comm _ (volume (ball x r))⁻¹] at h2
  exact h2
lemma q_33 {n : ℕ} (R : ℝ) (f : Space n → ℝ≥0∞) :
    Measurable (q_30 R f) :=
  (lowerSemicontinuous_iSup fun r => q_32 f r.2.1).measurable
lemma q_35 {n : ℕ} {R : ℝ} {f g : Space n → ℝ≥0∞} (h : ∀ x,f x ≤ g x) (x : Space n) :
    q_30 R f x ≤ q_30 R g x :=
  iSup_mono fun _ => mul_le_mul_of_nonneg_left (setLIntegral_mono' isOpen_ball.measurableSet fun y _ => h y) zero_le
lemma q_36 {n : ℕ} (R : ℝ) {f g : Space n → ℝ≥0∞} (hf : Measurable f) (x : Space n) :
    q_30 R (fun y => f y + g y) x ≤ q_30 R f x + q_30 R g x:= by
  refine iSup_le fun r => ?_
  unfold q_29
  rw [lintegral_add_left hf,mul_add]
  exact add_le_add (le_iSup (fun s : {r : ℝ // 0 < r ∧ r ≤ R} => q_29 f x s.val) r)
    (le_iSup (fun s : {r : ℝ // 0 < r ∧ r ≤ R} => q_29 g x s.val) r)
lemma q_37 {n : ℕ} (R : ℝ) (c : ℝ≥0∞) (x : Space n) :
    q_30 R (fun _ => c) x ≤ c:= by
  refine iSup_le fun r => ?_
  unfold q_29
  rw [setLIntegral_const]
  have hpos : volume (ball x r.val) ≠ 0:= (q_27 x r.2.1).ne'
  have htop : volume (ball x r.val) ≠ ⊤ := (q_28 x r.val).ne
  rw [mul_left_comm,ENNReal.inv_mul_cancel hpos htop,mul_one]
lemma q_38 {n : ℕ} {R t : ℝ} (ht : 0 < t) (f : Space n → ℝ≥0∞) :
    volume {x : Space n | ofReal t < q_30 R f x} ≤
      ofReal ((4 : ℝ) ^ n / t) * ∫⁻ y,f y:= by
  let E : Set (Space n):= {x | ofReal t < q_30 R f x}
  have hex : ∀ x : Space n,x ∈ E → ∃ r : ℝ,0 < r ∧ r ≤ R ∧ ofReal t < q_29 f x r:= by
    intro x hx
    change ofReal t < q_30 R f x at hx
    obtain ⟨⟨r,hr0,hrR⟩,hlt⟩:= lt_iSup_iff.mp hx
    exact ⟨r,hr0,hrR,hlt⟩
  classical
  let rad : Space n → ℝ:= fun x => if hx : x ∈ E then (hex x hx).choose else 0
  have hrad_pos : ∀ x ∈ E,0 < rad x:= fun x hx => by simp only [rad,dif_pos hx]; exact (hex x hx).choose_spec.1
  have hrad_le : ∀ x ∈ E,rad x ≤ R:= fun x hx => by simp only [rad,dif_pos hx]; exact (hex x hx).choose_spec.2.1
  have hrad_gt : ∀ x ∈ E,ofReal t < q_29 f x (rad x):= fun x hx => by
    simp only [rad,dif_pos hx]; exact (hex x hx).choose_spec.2.2
  obtain ⟨u,huE,hdisj,hcov⟩:= Vitali.exists_disjoint_subfamily_covering_enlargement_ball E id rad R hrad_le 4 (by norm_num)
  have hE_sub : E ⊆ ⋃ b ∈ u,ball b (4 * rad b):= by
    intro x hx
    obtain ⟨b,hbu,hsub⟩:= hcov x hx
    exact Set.mem_biUnion hbu (hsub (Metric.mem_ball_self (hrad_pos x hx)))
  have hu_count : u.Countable:= by
    refine hdisj.countable_of_nonempty_interior fun b hbu => ?_
    rw [isOpen_ball.interior_eq]
    exact ⟨b,Metric.mem_ball_self (hrad_pos b (huE hbu))⟩
  have hball_bd : ∀ b ∈ u,volume (ball b (rad b)) ≤
      (ofReal t)⁻¹ * ∫⁻ y in ball b (rad b),f y:= by
    intro b hbu
    have hgt:= hrad_gt b (huE hbu)
    unfold q_29 at hgt
    have hpos : volume (ball b (rad b)) ≠ 0:= (q_27 b (hrad_pos b (huE hbu))).ne'
    have htop : volume (ball b (rad b)) ≠ ⊤ := (q_28 b (rad b)).ne
    have ht0 : ofReal t ≠ 0:= by rw [Ne,ENNReal.ofReal_eq_zero,not_le]; exact ht
    have h1:= ENNReal.mul_lt_mul_left hpos htop hgt
    rw [mul_right_comm,ENNReal.inv_mul_cancel hpos htop,one_mul] at h1
    have h2:= mul_le_mul_of_nonneg_left h1.le (zero_le : 0 ≤ (ofReal t)⁻¹)
    rwa [← mul_assoc,ENNReal.inv_mul_cancel ht0 ofReal_ne_top,one_mul] at h2
  have : Countable u:= hu_count.to_subtype
  calc volume E
      ≤ volume (⋃ b ∈ u,ball b (4 * rad b)):= measure_mono hE_sub
    _ ≤ ∑' b : u,volume (ball b.val (4 * rad b.val)):= by
        rw [Set.biUnion_eq_iUnion]; exact measure_iUnion_le _
    _ = ∑' b : u,ofReal ((4 : ℝ) ^ n) * volume (ball b.val (rad b.val)):= by
        refine tsum_congr fun b => q_26 b.val (by norm_num)
    _ = ofReal ((4 : ℝ) ^ n) * ∑' b : u,volume (ball b.val (rad b.val)):= ENNReal.tsum_mul_left
    _ ≤ ofReal ((4 : ℝ) ^ n) * ∑' b : u,((ofReal t)⁻¹ * ∫⁻ y in ball b.val (rad b.val),f y):= by
        gcongr with b; exact hball_bd b.val b.2
    _ = ofReal ((4 : ℝ) ^ n) * ((ofReal t)⁻¹ * ∑' b : u, ∫⁻ y in ball b.val (rad b.val),f y):= by
        rw [ENNReal.tsum_mul_left]
    _ = ofReal ((4 : ℝ) ^ n / t) * ∑' b : u, ∫⁻ y in ball b.val (rad b.val),f y:= by
        rw [← mul_assoc,div_eq_mul_inv,ofReal_mul (by positivity),ENNReal.ofReal_inv_of_pos ht]
    _ = ofReal ((4 : ℝ) ^ n / t) * ∫⁻ y in ⋃ b : u,ball b.val (rad b.val),f y:= by
        congr 1
        symm
        refine lintegral_iUnion (fun _ => isOpen_ball.measurableSet) ?_ f
        intro a b hab
        exact hdisj a.2 b.2 (Subtype.coe_ne_coe.mpr hab)
    _ ≤ ofReal ((4 : ℝ) ^ n / t) * ∫⁻ y,f y :=
        mul_le_mul_of_nonneg_left (setLIntegral_le_lintegral _ _) zero_le
lemma q_39 {α : Type*} [MeasurableSpace α] (μ : Measure α) [SigmaFinite μ]
    {F : α → ℝ≥0∞} (hF : Measurable F) {p : ℝ} (hp : 0 < p) :
    ∫⁻ x,(F x) ^ p ∂μ =
      ∫⁻ t in Ioi (0 : ℝ),ofReal (p * t ^ (p - 1)) * μ {x | ofReal t < F x}:= by
  have h1D : ∀ a : ℝ≥0∞,a ^ p =
      ∫⁻ t in Ioi (0 : ℝ), {t : ℝ | ofReal t < a}.indicator (fun t => ofReal (p * t ^ (p - 1))) t:= by
    intro a
    by_cases ha0 : a = 0
    · subst ha0
      rw [ENNReal.zero_rpow_of_pos hp]
      rw [lintegral_congr fun t => indicator_of_notMem (show t ∉ {t : ℝ | ofReal t < 0} by simp)
        (fun t => ofReal (p * t ^ (p - 1))),lintegral_zero]
    · by_cases hatop : a = ⊤
      · subst hatop
        rw [ENNReal.top_rpow_of_pos hp]
        symm
        have heq : ∫⁻ t in Ioi (0 : ℝ), {t : ℝ | ofReal t < ⊤}.indicator (fun t => ofReal (p * t ^ (p - 1))) t =
            ∫⁻ t in Ioi (0 : ℝ),ofReal (p * t ^ (p - 1)) :=
          setLIntegral_congr_fun measurableSet_Ioi fun t _ =>
            indicator_of_mem (show t ∈ {t : ℝ | ofReal t < ⊤} from ENNReal.ofReal_lt_top) _
        rw [heq]
        refine eq_top_iff.mpr (le_of_forall_lt fun c hc => ?_)
        obtain ⟨M,hM⟩:= exists_nat_gt ((c.toReal + 1) ^ (1 / p))
        have hMpos : (0 : ℝ) < (M : ℝ):= lt_of_le_of_lt (by positivity) hM
        have hsub : Ioc (0 : ℝ) (M : ℝ) ⊆ Ioi (0 : ℝ):= fun _ ht => ht.1
        have hval : ∫⁻ t in Ioc (0 : ℝ) (M : ℝ),ofReal (p * t ^ (p - 1)) = ofReal ((M : ℝ) ^ p):= by
          have hint : IntervalIntegrable (fun t : ℝ => p * t ^ (p - 1)) volume 0 (M : ℝ) :=
            (intervalIntegral.intervalIntegrable_rpow' (by linarith)).const_mul p
          have hnn : ∀ᵐ t ∂volume.restrict (Ioc (0 : ℝ) (M : ℝ)),0 ≤ p * t ^ (p - 1):= by
            filter_upwards [ae_restrict_mem measurableSet_Ioc] with t ht
            exact mul_nonneg hp.le (rpow_nonneg ht.1.le _)
          rw [← ofReal_integral_eq_lintegral_ofReal hint.1 hnn,
            ← intervalIntegral.integral_of_le hMpos.le,intervalIntegral.integral_const_mul,
            integral_rpow (Or.inl (by linarith)),sub_add_cancel,zero_rpow hp.ne',sub_zero]
          congr 1; field_simp [hp.ne']
        have hgt : c < ofReal ((M : ℝ) ^ p):= by
          have h1 : c.toReal + 1 < (M : ℝ) ^ p:= by
            have:= rpow_lt_rpow (by positivity) hM hp
            rwa [← rpow_mul (by positivity),one_div_mul_cancel hp.ne',rpow_one] at this
          rw [← ENNReal.ofReal_toReal hc.ne]
          exact ENNReal.ofReal_lt_ofReal_iff (by positivity) |>.mpr (by linarith)
        exact hgt.trans_le (hval ▸ lintegral_mono_set hsub)
      · set r : ℝ:= a.toReal
        have hr0 : 0 < r:= ENNReal.toReal_pos ha0 hatop
        have har : a = ofReal r:= (ENNReal.ofReal_toReal hatop).symm
        rw [har,ofReal_rpow_of_nonneg hr0.le hp.le]
        have hset : Ioi (0 : ℝ) ∩ {t : ℝ | ofReal t < ofReal r} = Ioo (0 : ℝ) r:= by
          ext t; simp only [mem_inter_iff,mem_Ioi,mem_ofPred_eq,mem_Ioo]
          exact ⟨fun ⟨ht0,hlt⟩ => ⟨ht0,(ENNReal.ofReal_lt_ofReal_iff hr0).mp hlt⟩,
            fun ⟨ht0,hlt⟩ => ⟨ht0,(ENNReal.ofReal_lt_ofReal_iff hr0).mpr hlt⟩⟩
        rw [lintegral_indicator (isOpen_lt ENNReal.continuous_ofReal continuous_const).measurableSet,
          Measure.restrict_restrict (isOpen_lt ENNReal.continuous_ofReal continuous_const).measurableSet,
          inter_comm,hset,Measure.restrict_congr_set Ioo_ae_eq_Ioc]
        have hint : IntervalIntegrable (fun t : ℝ => p * t ^ (p - 1)) volume 0 r :=
          (intervalIntegral.intervalIntegrable_rpow' (by linarith)).const_mul p
        have hnn : ∀ᵐ t ∂volume.restrict (Ioc (0 : ℝ) r),0 ≤ p * t ^ (p - 1):= by
          filter_upwards [ae_restrict_mem measurableSet_Ioc] with t ht
          exact mul_nonneg hp.le (rpow_nonneg ht.1.le _)
        rw [← ofReal_integral_eq_lintegral_ofReal hint.1 hnn,
          ← intervalIntegral.integral_of_le hr0.le,intervalIntegral.integral_const_mul,
          integral_rpow (Or.inl (by linarith)),sub_add_cancel,zero_rpow hp.ne',sub_zero]
        congr 1; field_simp [hp.ne']
  have hmeas2 : Measurable (Function.uncurry fun (x : α) (t : ℝ) =>
      {q : α × ℝ | ofReal q.2 < F q.1}.indicator (fun q => ofReal (p * q.2 ^ (p - 1))) (x,t)):= by
    have hS : MeasurableSet {q : α × ℝ | ofReal q.2 < F q.1} :=
      measurableSet_lt (ENNReal.continuous_ofReal.measurable.comp measurable_snd) (hF.comp measurable_fst)
    exact (ENNReal.continuous_ofReal.measurable.comp (measurable_const.mul (measurable_snd.pow_const _))).indicator hS
  have hswap:= lintegral_lintegral_swap (μ := μ) (ν := volume.restrict (Ioi (0 : ℝ))) hmeas2.aemeasurable
  calc ∫⁻ x,(F x) ^ p ∂μ
      = ∫⁻ x,(∫⁻ t in Ioi (0 : ℝ), {q : α × ℝ | ofReal q.2 < F q.1}.indicator
          (fun q => ofReal (p * q.2 ^ (p - 1))) (x,t)) ∂μ := by
        refine lintegral_congr fun x => ?_
        rw [h1D (F x)]
        refine setLIntegral_congr_fun measurableSet_Ioi fun t _ => ?_
        by_cases h : ofReal t < F x <;> simp [h]
    _ = ∫⁻ t in Ioi (0 : ℝ), ∫⁻ x, {q : α × ℝ | ofReal q.2 < F q.1}.indicator
          (fun q => ofReal (p * q.2 ^ (p - 1))) (x,t) ∂μ := hswap
    _ = ∫⁻ t in Ioi (0 : ℝ),ofReal (p * t ^ (p - 1)) * μ {x | ofReal t < F x}:= by
        refine setLIntegral_congr_fun measurableSet_Ioi fun t _ => ?_
        have hS : MeasurableSet {x : α | ofReal t < F x}:= measurableSet_lt measurable_const hF
        have heq : (fun x => {q : α × ℝ | ofReal q.2 < F q.1}.indicator
            (fun q => ofReal (p * q.2 ^ (p - 1))) (x,t)) =
            {x : α | ofReal t < F x}.indicator (fun _ => ofReal (p * t ^ (p - 1))):= by
          ext x; by_cases h : ofReal t < F x <;> simp [h]
        rw [heq,lintegral_indicator_const hS]
lemma q_40 {n : ℕ} (R : ℝ) {p : ℝ} (hp : 1 < p)
    {f : Space n → ℝ≥0∞} (hf : Measurable f) :
    ∫⁻ x,(q_30 R f x) ^ p ≤ ofReal ((2 : ℝ) ^ p * (4 : ℝ) ^ n * p / (p - 1)) * ∫⁻ y,(f y) ^ p:= by
  have hp0 : 0 < p:= by linarith
  have hp1 : 0 < p - 1:= by linarith
  rw [q_39 volume (q_33 R f) hp0]
  have htail : ∀ t : ℝ,0 < t →
      volume {x : Space n | ofReal t < q_30 R f x} ≤
        ofReal (2 * (4 : ℝ) ^ n / t) * ∫⁻ y, {y : Space n | ofReal (t / 2) < f y}.indicator f y:= by
    intro t ht
    let S : Set (Space n):= {y | ofReal (t / 2) < f y}
    have hS : MeasurableSet S:= measurableSet_lt measurable_const hf
    let f1 : Space n → ℝ≥0∞ := S.indicator f
    let f2 : Space n → ℝ≥0∞ := fun y => ofReal (t / 2)
    have hle : ∀ y,f y ≤ f1 y + f2 y:= fun y => by
      dsimp only [f1,f2]
      by_cases hy : y ∈ S
      · rw [indicator_of_mem hy]; exact le_add_right le_rfl
      · simp only [S,mem_ofPred_eq,not_lt] at hy
        exact hy.trans (le_add_left le_rfl)
    have hsub : {x : Space n | ofReal t < q_30 R f x} ⊆
        {x : Space n | ofReal (t / 2) < q_30 R f1 x}:= by
      intro x hx
      have h1 : q_30 R f x ≤ q_30 R f1 x + ofReal (t / 2) :=
        (q_35 hle x).trans ((q_36 R (hf.indicator hS) x).trans
          (add_le_add le_rfl (q_37 R _ x)))
      have h2 : ofReal (t / 2) + ofReal (t / 2) < q_30 R f1 x + ofReal (t / 2):= by
        rw [← ofReal_add (by positivity) (by positivity),add_halves]; exact hx.trans_le h1
      exact (ENNReal.add_lt_add_iff_right ofReal_ne_top).mp h2
    calc volume {x : Space n | ofReal t < q_30 R f x}
        ≤ volume {x : Space n | ofReal (t / 2) < q_30 R f1 x}:= measure_mono hsub
      _ ≤ ofReal ((4 : ℝ) ^ n / (t / 2)) * ∫⁻ y,f1 y:= q_38 (half_pos ht) f1
      _ = ofReal (2 * (4 : ℝ) ^ n / t) * ∫⁻ y,f1 y:= by congr 2; ring
  have hstep1 : ∫⁻ t in Ioi (0 : ℝ),ofReal (p * t ^ (p - 1)) * volume {x | ofReal t < q_30 R f x} ≤
      ofReal (2 * (4 : ℝ) ^ n * p) *
        ∫⁻ t in Ioi (0 : ℝ), ∫⁻ y : Space n,
          {q : ℝ × Space n | ofReal (q.1 / 2) < f q.2}.indicator
            (fun q => ofReal (q.1 ^ (p - 2)) * f q.2) (t,y):= by
    rw [← lintegral_const_mul _ (by
      have hS : MeasurableSet {q : ℝ × Space n | ofReal (q.1 / 2) < f q.2} :=
        measurableSet_lt (ENNReal.continuous_ofReal.measurable.comp (measurable_fst.div_const 2)) (hf.comp measurable_snd)
      have hm : Measurable (fun q : ℝ × Space n =>
          {q : ℝ × Space n | ofReal (q.1 / 2) < f q.2}.indicator
            (fun q => ofReal (q.1 ^ (p - 2)) * f q.2) q) :=
        ((ENNReal.continuous_ofReal.measurable.comp (measurable_fst.pow_const _)).mul (hf.comp measurable_snd)).indicator hS
      exact hm.lintegral_prod_right')]
    refine setLIntegral_mono_ae' measurableSet_Ioi (Eventually.of_forall fun t ht => ?_)
    have ht0 : 0 < t:= ht
    have hmul_eq : ofReal (p * t ^ (p - 1)) * ofReal (2 * (4 : ℝ) ^ n / t) =
        ofReal (2 * (4 : ℝ) ^ n * p) * ofReal (t ^ (p - 2)):= by
      rw [← ofReal_mul (by positivity), ← ofReal_mul (by positivity)]
      congr 1
      rw [show p - 1 = (p - 2) + 1 by ring,rpow_add ht0,rpow_one]
      field_simp [ht0.ne']
    have hpull : ofReal (t ^ (p - 2)) * ∫⁻ y, {y | ofReal (t / 2) < f y}.indicator f y =
        ∫⁻ y, {q : ℝ × Space n | ofReal (q.1 / 2) < f q.2}.indicator
          (fun q => ofReal (q.1 ^ (p - 2)) * f q.2) (t,y):= by
      rw [← lintegral_const_mul _ (hf.indicator (measurableSet_lt measurable_const hf))]
      refine lintegral_congr fun y => ?_
      by_cases hy : ofReal (t / 2) < f y <;> simp [hy]
    calc ofReal (p * t ^ (p - 1)) * volume {x | ofReal t < q_30 R f x}
        ≤ ofReal (p * t ^ (p - 1)) *
            (ofReal (2 * (4 : ℝ) ^ n / t) * ∫⁻ y, {y | ofReal (t / 2) < f y}.indicator f y) :=
          mul_le_mul_of_nonneg_left (htail t ht0) zero_le
      _ = ofReal (2 * (4 : ℝ) ^ n * p) *
            (ofReal (t ^ (p - 2)) * ∫⁻ y, {y | ofReal (t / 2) < f y}.indicator f y):= by
          rw [← mul_assoc,hmul_eq,mul_assoc]
      _ = ofReal (2 * (4 : ℝ) ^ n * p) *
            ∫⁻ y, {q : ℝ × Space n | ofReal (q.1 / 2) < f q.2}.indicator
              (fun q => ofReal (q.1 ^ (p - 2)) * f q.2) (t,y):= by rw [hpull]
  have hm2 : Measurable (Function.uncurry fun (t : ℝ) (y : Space n) =>
      {q : ℝ × Space n | ofReal (q.1 / 2) < f q.2}.indicator
        (fun q => ofReal (q.1 ^ (p - 2)) * f q.2) (t,y)):= by
    have hS : MeasurableSet {q : ℝ × Space n | ofReal (q.1 / 2) < f q.2} :=
      measurableSet_lt (ENNReal.continuous_ofReal.measurable.comp (measurable_fst.div_const 2)) (hf.comp measurable_snd)
    exact ((ENNReal.continuous_ofReal.measurable.comp (measurable_fst.pow_const _)).mul (hf.comp measurable_snd)).indicator hS
  have hswap:= lintegral_lintegral_swap (μ := volume.restrict (Ioi (0 : ℝ))) (ν := (volume : Measure (Space n))) hm2.aemeasurable
  have hinner : ∀ y : Space n,
      ∫⁻ t in Ioi (0 : ℝ), {q : ℝ × Space n | ofReal (q.1 / 2) < f q.2}.indicator
        (fun q => ofReal (q.1 ^ (p - 2)) * f q.2) (t,y) =
      ofReal ((2 : ℝ) ^ (p - 1) / (p - 1)) * (f y) ^ p:= by
    intro y
    have hpull : ∫⁻ t in Ioi (0 : ℝ), {q : ℝ × Space n | ofReal (q.1 / 2) < f q.2}.indicator
          (fun q => ofReal (q.1 ^ (p - 2)) * f q.2) (t,y) =
        f y * ∫⁻ t in Ioi (0 : ℝ), {t : ℝ | ofReal (t / 2) < f y}.indicator (fun t => ofReal (t ^ (p - 2))) t:= by
      have hSy : MeasurableSet {t : ℝ | ofReal (t / 2) < f y} :=
        measurableSet_lt (ENNReal.continuous_ofReal.measurable.comp (measurable_id.div_const 2)) measurable_const
      have hmy : Measurable (fun t : ℝ =>
          {t : ℝ | ofReal (t / 2) < f y}.indicator (fun t => ofReal (t ^ (p - 2))) t) :=
        (ENNReal.continuous_ofReal.measurable.comp (measurable_id.pow_const _)).indicator hSy
      rw [← lintegral_const_mul _ hmy]
      refine setLIntegral_congr_fun measurableSet_Ioi fun t _ => ?_
      by_cases h : ofReal (t / 2) < f y <;> simp [h,mul_comm]
    rw [hpull]
    by_cases hfy0 : f y = 0
    · simp [hfy0,ENNReal.zero_rpow_of_pos hp0]
    · by_cases hfytop : f y = ⊤
      · simp only [hfytop,ENNReal.top_rpow_of_pos hp0]
        have hpos_int : 0 < ∫⁻ t in Ioi (0 : ℝ), {t : ℝ | ofReal (t / 2) < ⊤}.indicator
            (fun t => ofReal (t ^ (p - 2))) t:= by
          have hsub : Ioc (1 : ℝ) 2 ⊆ Ioi (0 : ℝ):= fun _ ht => lt_trans zero_lt_one ht.1
          have hle : ∫⁻ t in Ioc (1 : ℝ) 2,ofReal (t ^ (p - 2)) ≤
              ∫⁻ t in Ioi (0 : ℝ), {t : ℝ | ofReal (t / 2) < ⊤}.indicator
                (fun t => ofReal (t ^ (p - 2))) t:= by
            calc ∫⁻ t in Ioc (1 : ℝ) 2,ofReal (t ^ (p - 2))
                = ∫⁻ t in Ioc (1 : ℝ) 2, {t : ℝ | ofReal (t / 2) < ⊤}.indicator
                    (fun t => ofReal (t ^ (p - 2))) t :=
                  setLIntegral_congr_fun measurableSet_Ioc fun t _ =>
                    (indicator_of_mem (show t ∈ {t : ℝ | ofReal (t / 2) < ⊤} from ENNReal.ofReal_lt_top)
                      (fun t => ofReal (t ^ (p - 2)))).symm
              _ ≤ _:= lintegral_mono_set hsub
          have hpos2 : 0 < ∫⁻ t in Ioc (1 : ℝ) 2,ofReal (t ^ (p - 2)):= by
            have hmin : 0 < min (1 : ℝ) ((2 : ℝ) ^ (p - 2)):= lt_min one_pos (rpow_pos_of_pos two_pos _)
            have hpt : ∀ t ∈ Ioc (1 : ℝ) 2,ofReal (min 1 ((2 : ℝ) ^ (p - 2))) ≤ ofReal (t ^ (p - 2)):= by
              intro t ht; refine ofReal_le_ofReal ?_
              by_cases hge : 0 ≤ p - 2
              · exact (min_le_left _ _).trans (Real.one_le_rpow ht.1.le hge)
              · exact (min_le_right _ _).trans (rpow_le_rpow_of_nonpos (by linarith [ht.1]) ht.2 (le_of_not_ge hge))
            have h2:= setLIntegral_mono' (μ := volume) measurableSet_Ioc hpt
            rw [setLIntegral_const,Real.volume_Ioc,show (2 : ℝ) - 1 = 1 by norm_num,ofReal_one,mul_one] at h2
            exact lt_of_lt_of_le (ofReal_pos.mpr hmin) h2
          exact hpos2.trans_le hle
        rw [ENNReal.top_mul hpos_int.ne',ENNReal.mul_top (ofReal_pos.mpr (by positivity)).ne']
      · set r : ℝ:= (f y).toReal
        have hr0 : 0 < r:= ENNReal.toReal_pos hfy0 hfytop
        have hfyr : f y = ofReal r:= (ENNReal.ofReal_toReal hfytop).symm
        rw [hfyr]
        have hset : Ioi (0 : ℝ) ∩ {t : ℝ | ofReal (t / 2) < ofReal r} = Ioo (0 : ℝ) (2 * r):= by
          ext t; simp only [mem_inter_iff,mem_Ioi,mem_ofPred_eq,mem_Ioo]
          constructor
          · rintro ⟨ht0,hlt⟩; exact ⟨ht0,by linarith [(ENNReal.ofReal_lt_ofReal_iff hr0).mp hlt]⟩
          · rintro ⟨ht0,hlt⟩; exact ⟨ht0,(ENNReal.ofReal_lt_ofReal_iff hr0).mpr (by linarith)⟩
        have hSr : MeasurableSet {t : ℝ | ofReal (t / 2) < ofReal r} :=
          measurableSet_lt (ENNReal.continuous_ofReal.measurable.comp (measurable_id.div_const 2)) measurable_const
        rw [lintegral_indicator hSr,Measure.restrict_restrict hSr,
          inter_comm,hset,Measure.restrict_congr_set Ioo_ae_eq_Ioc]
        have hint : IntervalIntegrable (fun t : ℝ => t ^ (p - 2)) volume 0 (2 * r) :=
          intervalIntegral.intervalIntegrable_rpow' (by linarith)
        have hnn : ∀ᵐ t ∂volume.restrict (Ioc (0 : ℝ) (2 * r)),0 ≤ t ^ (p - 2):= by
          filter_upwards [ae_restrict_mem measurableSet_Ioc] with t ht
          exact rpow_nonneg ht.1.le _
        rw [← ofReal_integral_eq_lintegral_ofReal hint.1 hnn,
          ← intervalIntegral.integral_of_le (by linarith),integral_rpow (Or.inl (by linarith)),
          zero_rpow (by linarith),sub_zero,show p - 2 + 1 = p - 1 by ring,
          ← ofReal_mul hr0.le,ofReal_rpow_of_nonneg hr0.le hp0.le,
          ← ofReal_mul (by positivity)]
        congr 1
        rw [Real.mul_rpow two_pos.le hr0.le]
        have hrp : r * r ^ (p - 1) = r ^ p:= by
          rw [mul_comm, ← rpow_add_one hr0.ne',sub_add_cancel]
        calc r * ((2 : ℝ) ^ (p - 1) * r ^ (p - 1) / (p - 1))
            = (2 : ℝ) ^ (p - 1) / (p - 1) * (r * r ^ (p - 1)):= by ring
          _ = (2 : ℝ) ^ (p - 1) / (p - 1) * r ^ p:= by rw [hrp]
  calc ∫⁻ t in Ioi (0 : ℝ),ofReal (p * t ^ (p - 1)) * volume {x | ofReal t < q_30 R f x}
      ≤ ofReal (2 * (4 : ℝ) ^ n * p) *
          ∫⁻ t in Ioi (0 : ℝ), ∫⁻ y : Space n,
            {q : ℝ × Space n | ofReal (q.1 / 2) < f q.2}.indicator
              (fun q => ofReal (q.1 ^ (p - 2)) * f q.2) (t,y):= hstep1
    _ = ofReal (2 * (4 : ℝ) ^ n * p) *
          ∫⁻ y : Space n,ofReal ((2 : ℝ) ^ (p - 1) / (p - 1)) * (f y) ^ p:= by
        rw [hswap]; congr 1; exact lintegral_congr hinner
    _ = ofReal ((2 : ℝ) ^ p * (4 : ℝ) ^ n * p / (p - 1)) * ∫⁻ y,(f y) ^ p:= by
        rw [lintegral_const_mul _ (hf.pow_const p), ← mul_assoc, ← ofReal_mul (by positivity)]
        congr 2
        have h2p : 2 * (2 : ℝ) ^ (p - 1) = (2 : ℝ) ^ p:= by
          rw [mul_comm, ← rpow_add_one two_ne_zero,sub_add_cancel]
        calc 2 * (4 : ℝ) ^ n * p * ((2 : ℝ) ^ (p - 1) / (p - 1))
            = (2 * (2 : ℝ) ^ (p - 1)) * (4 : ℝ) ^ n * p / (p - 1):= by ring
          _ = (2 : ℝ) ^ p * (4 : ℝ) ^ n * p / (p - 1):= by rw [h2p]
theorem q_41 {n : ℕ} {p : ℝ} (hp : 1 < p)
    {f : Space n → ℝ≥0∞} (hf : Measurable f) :
    ∫⁻ x,(q_31 f x) ^ p ≤ ofReal ((2 : ℝ) ^ p * (4 : ℝ) ^ n * p / (p - 1)) * ∫⁻ y,(f y) ^ p:= by
  have hp0 : 0 < p:= by linarith
  have hsup : ∀ x : Space n,q_31 f x = ⨆ N : ℕ,q_30 ((N : ℝ) + 1) f x:= fun x => by
    apply le_antisymm
    · refine iSup_le fun r => ?_
      obtain ⟨N,hN⟩:= exists_nat_ge r.val
      refine le_iSup_of_le N ?_
      exact le_iSup (fun s : {s : ℝ // 0 < s ∧ s ≤ (N : ℝ) + 1} => q_29 f x s.val) ⟨r.val,r.2,by linarith⟩
    · refine iSup_le fun N => iSup_le fun r => ?_
      exact le_iSup (fun s : {s : ℝ // 0 < s} => q_29 f x s.val) ⟨r.val,r.2.1⟩
  have hpow : ∀ x : Space n,(q_31 f x) ^ p = ⨆ N : ℕ,(q_30 ((N : ℝ) + 1) f x) ^ p:= fun x => by
    rw [hsup x]; exact (ENNReal.orderIsoRpow p hp0).map_iSup _
  calc ∫⁻ x,(q_31 f x) ^ p
      = ∫⁻ x, ⨆ N : ℕ,(q_30 ((N : ℝ) + 1) f x) ^ p:= lintegral_congr hpow
    _ = ⨆ N : ℕ, ∫⁻ x,(q_30 ((N : ℝ) + 1) f x) ^ p:= by
        refine lintegral_iSup (fun N => (q_33 ((N : ℝ) + 1) f).pow_const p) ?_
        intro N M hNM x
        refine rpow_le_rpow (iSup_le fun r => ?_) hp0.le
        have hNM' : (N : ℝ) ≤ (M : ℝ):= Nat.cast_le.mpr hNM
        exact le_iSup (fun s : {s : ℝ // 0 < s ∧ s ≤ (M : ℝ) + 1} => q_29 f x s.val) ⟨r.val,r.2.1,by linarith [r.2.2]⟩
    _ ≤ ofReal ((2 : ℝ) ^ p * (4 : ℝ) ^ n * p / (p - 1)) * ∫⁻ y,(f y) ^ p :=
        iSup_le fun N => q_40 ((N : ℝ) + 1) hp hf
theorem q_42 {n : ℕ} {p : ℝ} (hp : 1 < p)
    {f : Space n → ℝ≥0∞} (hf : AEMeasurable f volume) :
    ∫⁻ x,(q_31 f x) ^ p ≤ ofReal ((2 : ℝ) ^ p * (4 : ℝ) ^ n * p / (p - 1)) * ∫⁻ y,(f y) ^ p:= by
  have hball : ∀ (x : Space n) (r : ℝ),q_29 f x r = q_29 (hf.mk f) x r:= fun x r => by
    unfold q_29
    congr 1
    exact lintegral_congr_ae (ae_restrict_of_ae hf.ae_eq_mk)
  have hmax : ∀ x : Space n,q_31 f x = q_31 (hf.mk f) x:= fun x => by
    unfold q_31
    exact iSup_congr fun r => hball x r.val
  have hRHS : ∫⁻ y,(f y) ^ p = ∫⁻ y,(hf.mk f y) ^ p :=
    lintegral_congr_ae (hf.ae_eq_mk.mono fun y hy => by dsimp only; rw [hy])
  simp_rw [hmax]
  rw [hRHS]
  exact q_41 hp hf.measurable_mk
end P2
section
open scoped ComplexInnerProductSpace
namespace P3A
abbrev Space (n : ℕ):= EuclideanSpace ℝ (Fin n)
lemma q_43 {n : ℕ} {h : Space n → ℂ}
    (hh1 : Integrable h volume) (hh2 : MemLp h 2 volume) :
    ∀ᵐ x : Space n ∂volume,(𝓕⁻ (hh2.toLp h) : Lp ℂ 2 volume) x = 𝓕⁻ h x:= by
  let gL2 : Lp ℂ 2 volume:= 𝓕⁻ (hh2.toLp h)
  have hgL2_loc : LocallyIntegrable (fun x : Space n => (gL2 : Space n → ℂ) x) volume :=
    (Lp.memLp gL2).locallyIntegrable one_le_two
  have hg_cont : Continuous (𝓕⁻ h):= by
    have h1 : 𝓕⁻ h = fun x => 𝓕 h (-x):= by
      ext x; exact Real.fourierInv_eq_fourier_neg h x
    rw [h1]
    exact (VectorFourier.fourierIntegral_continuous continuous_fourierChar
      (continuous_inner (𝕜 := ℝ)) hh1).comp continuous_neg
  have hg_loc : LocallyIntegrable (𝓕⁻ h) volume:= hg_cont.locallyIntegrable
  refine ae_eq_of_integral_contDiff_smul_eq hgL2_loc hg_loc fun φ hφ_diff hφ_supp => ?_
  let φC : Space n → ℂ:= fun x => (φ x : ℂ)
  have hφC_diff : ContDiff ℝ (⊤ : ℕ∞) φC:= Complex.ofRealCLM.contDiff.comp hφ_diff
  have hφC_supp : HasCompactSupport φC:= hφ_supp.comp_left Complex.ofReal_zero
  let φS : SchwartzMap (Space n) ℂ:= hφC_supp.toSchwartzMap hφC_diff
  have hφS_apply : ∀ x, φS x = (φ x : ℂ):= fun _ => rfl
  have hLHS : ∫ x : Space n, φ x • (gL2 : Space n → ℂ) x = ⟪φS.toLp 2 volume,gL2⟫ := by
    rw [L2.inner_def]
    refine integral_congr_ae ?_
    filter_upwards [φS.coeFn_toLp 2 volume] with x hx
    rw [hx,hφS_apply x,RCLike.inner_apply,Complex.conj_ofReal,
      Complex.real_smul,mul_comm]
  have hinner : ⟪φS.toLp 2 volume,gL2⟫ = ⟪(𝓕 φS).toLp 2 volume,hh2.toLp h⟫ := by
    rw [← Lp.inner_fourier_eq (φS.toLp 2 volume) gL2]
    have h1 : 𝓕 gL2 = hh2.toLp h:= FourierInvPair.fourier_fourierInv_eq (hh2.toLp h)
    rw [h1,SchwartzMap.toLp_fourier_eq]
  have hRHS1 : ⟪(𝓕 φS).toLp 2 volume,hh2.toLp h⟫ = ∫ ξ : Space n,star (𝓕 (φS : Space n → ℂ) ξ) * h ξ := by
    rw [L2.inner_def]
    refine integral_congr_ae ?_
    filter_upwards [(𝓕 φS).coeFn_toLp 2 volume,hh2.coeFn_toLp] with ξ hξ1 hξ2
    rw [hξ1,hξ2,RCLike.inner_apply,SchwartzMap.fourier_coe,Complex.star_def,mul_comm]
  have hstar_fourier : ∀ ξ : Space n,star (𝓕 (φS : Space n → ℂ) ξ) = 𝓕⁻ (φS : Space n → ℂ) ξ := by
    intro ξ
    rw [fourier_eq,Real.fourierInv_eq]
    have hconj : star (∫ x : Space n, 𝐞 (-inner ℝ x ξ) • φS x) =
        ∫ x : Space n,star (𝐞 (-inner ℝ x ξ) • φS x):= by
      simpa [Complex.star_def] using (Complex.conjCLE.integral_comp_comm
        (φ := fun x : Space n => 𝐞 (-inner ℝ x ξ) • φS x)).symm
    rw [hconj]
    refine integral_congr_ae (Eventually.of_forall fun x => ?_)
    dsimp only
    rw [hφS_apply x,smul_def,smul_eq_mul,smul_def,smul_eq_mul,
      Real.fourierChar_apply,Real.fourierChar_apply]
    simp only [Complex.star_def,map_mul,Complex.conj_ofReal, ← Complex.exp_conj,
      Complex.conj_I]
    congr 2; push_cast; ring
  have hfub : ∫ ξ : Space n,(𝓕⁻ (φS : Space n → ℂ) ξ) * h ξ = ∫ x : Space n, φ x • 𝓕⁻ h x:= by
    simp_rw [Real.fourierInv_eq]
    have hprod_int : Integrable (Function.uncurry fun (ξ x : Space n) =>
        (𝐞 (inner ℝ ξ x) • φS x) * h ξ) (volume.prod volume):= by
      have hdom : Integrable (Function.uncurry fun (ξ x : Space n) => ‖h ξ‖ * ‖φS x‖) (volume.prod volume) :=
        hh1.norm.mul_prod φS.integrable.norm
      refine hdom.mono' ?_ (Eventually.of_forall fun ⟨ξ,x⟩ => ?_)
      · exact (((continuous_fourierChar.comp (continuous_inner (𝕜 := ℝ))).smul
          (φS.continuous.comp continuous_snd)).aestronglyMeasurable).mul
          (hh1.aestronglyMeasurable.comp_fst)
      · dsimp only [Function.uncurry]
        rw [norm_mul,smul_def,smul_eq_mul,norm_mul,norm_coe,one_mul,mul_comm]
    have h1 : ∫ ξ : Space n,(∫ v : Space n, 𝐞 (inner ℝ v ξ) • φS v) * h ξ =
        ∫ ξ : Space n, ∫ x : Space n,(𝐞 (inner ℝ ξ x) • φS x) * h ξ := by
      refine integral_congr_ae (Eventually.of_forall fun ξ => ?_)
      dsimp only
      rw [← integral_mul_const]
      refine integral_congr_ae (Eventually.of_forall fun x => ?_)
      dsimp only; rw [real_inner_comm x ξ]
    have h2 : ∫ x : Space n, φ x • (∫ v : Space n, 𝐞 (inner ℝ v x) • h v) =
        ∫ x : Space n, ∫ ξ : Space n,(𝐞 (inner ℝ ξ x) • φS x) * h ξ := by
      refine integral_congr_ae (Eventually.of_forall fun x => ?_)
      dsimp only
      rw [Complex.real_smul, ← integral_const_mul]
      refine integral_congr_ae (Eventually.of_forall fun ξ => ?_)
      dsimp only
      rw [hφS_apply x,smul_def,smul_def,smul_eq_mul,smul_eq_mul]; ring
    rw [h1,h2,integral_integral_swap hprod_int]
  rw [hLHS,hinner,hRHS1]
  simp_rw [hstar_fourier]
  exact hfub
lemma q_44 {n : ℕ} {h : Space n → ℂ}
    (hh1 : Integrable h volume) (hh2 : MemLp h 2 volume) :
    ∫⁻ x : Space n,ofReal (‖𝓕⁻ h x‖ ^ 2) = ∫⁻ ξ : Space n,ofReal (‖h ξ‖ ^ 2):= by
  let gL2 : Lp ℂ 2 volume:= 𝓕⁻ (hh2.toLp h)
  have hae : (gL2 : Space n → ℂ) =ᵐ[volume] 𝓕⁻ h:= q_43 hh1 hh2
  have hnorm_eq : eLpNorm (gL2 : Space n → ℂ) 2 volume = eLpNorm (hh2.toLp h : Space n → ℂ) 2 volume:= by
    have h1 : ‖gL2‖ = ‖hh2.toLp h‖ := by
      have h2:= Lp.norm_fourier_eq gL2
      rw [FourierInvPair.fourier_fourierInv_eq (hh2.toLp h)] at h2
      exact h2.symm
    have h2 : ofReal ‖gL2‖ = ofReal ‖hh2.toLp h‖ := congrArg ofReal h1
    rw [Lp.norm_def,Lp.norm_def,ENNReal.ofReal_toReal (Lp.eLpNorm_ne_top gL2),
      ENNReal.ofReal_toReal (Lp.eLpNorm_ne_top (hh2.toLp h))] at h2
    exact h2
  have h1 : eLpNorm (𝓕⁻ h) 2 volume = eLpNorm h 2 volume:= by
    rw [← eLpNorm_congr_ae hae,hnorm_eq,eLpNorm_congr_ae hh2.coeFn_toLp]
  have hsq : ∀ (F : Space n → ℂ),(eLpNorm F 2 volume) ^ (2 : ℝ) = ∫⁻ x : Space n,ofReal (‖F x‖ ^ 2):= by
    intro F
    rw [eLpNorm_eq_lintegral_rpow_enorm_toReal (by norm_num) ENNReal.ofNat_ne_top]
    simp only [ENNReal.toReal_ofNat]
    rw [← ENNReal.rpow_mul,one_div_mul_cancel (by norm_num : (2 : ℝ) ≠ 0),ENNReal.rpow_one]
    refine lintegral_congr fun x => ?_
    rw [← ofReal_norm,ofReal_rpow_of_nonneg (norm_nonneg _) (by norm_num : (0 : ℝ) ≤ 2),
      rpow_two]
  rw [← hsq (𝓕⁻ h), ← hsq h,h1]
lemma q_45 {n : ℕ} {h : Space n → ℂ}
    (hh1 : Integrable h volume) (hh2 : MemLp h 2 volume) :
    ∫⁻ ξ : Space n,ofReal (‖𝓕 h ξ‖ ^ 2) = ∫⁻ x : Space n,ofReal (‖h x‖ ^ 2):= by
  have hneg : ∀ ξ : Space n, 𝓕 h ξ = 𝓕⁻ h (-ξ):= fun ξ => by
    rw [Real.fourierInv_eq_fourier_neg,neg_neg]
  simp_rw [hneg]
  have hmp : MeasurePreserving (fun ξ : Space n => -ξ) volume volume:= Measure.measurePreserving_neg volume
  have heq : ∫⁻ ξ : Space n,ofReal (‖𝓕⁻ h (-ξ)‖ ^ 2) =
      ∫⁻ ξ : Space n,ofReal (‖𝓕⁻ h ξ‖ ^ 2) :=
    hmp.lintegral_comp_emb (MeasurableEquiv.neg (Space n)).measurableEmbedding
      (fun ξ => ofReal (‖𝓕⁻ h ξ‖ ^ 2))
  rw [heq]
  exact q_44 hh1 hh2
noncomputable def q_46 (n : ℕ) (δ : ℝ) (x : Space n) : ℝ :=
  δ ^ (-(n : ℤ)) * exp (-(π * ‖x‖ ^ 2 / δ ^ 2))
lemma q_47 {n : ℕ} {δ : ℝ} (hδ : 0 < δ) (x : Space n) : 0 < q_46 n δ x:= by
  unfold q_46; positivity
lemma q_48 {n : ℕ} (δ : ℝ) : Continuous (q_46 n δ):= by
  unfold q_46; fun_prop
lemma q_49 (n : ℕ) : ∫ x : Space n,exp (-(π * ‖x‖ ^ 2)) = 1:= by
  have h:= GaussianFourier.integral_rexp_neg_mul_sq_norm (V:= Space n) pi_pos
  simpa [neg_mul,div_self pi_pos.ne'] using h
lemma q_50 (n : ℕ) :
    Integrable (fun x : Space n => exp (-(π * ‖x‖ ^ 2))) volume:= by
  have h:= (GaussianFourier.integrable_cexp_neg_mul_sq_norm_add (V:= Space n) (b:= (π : ℂ))
    (by simp [pi_pos]) 0 0).norm
  refine h.congr (Eventually.of_forall fun x => ?_)
  simp [Complex.norm_exp,neg_mul, ← Complex.ofReal_pow]
lemma q_51 {n : ℕ} {δ : ℝ} (hδ : 0 < δ) :
    Integrable (q_46 n δ) volume:= by
  have hsc:= (q_50 n).comp_smul (inv_pos.mpr hδ).ne'
  refine (hsc.const_mul (δ ^ (-(n : ℤ)))).congr (Eventually.of_forall fun x => ?_)
  dsimp only [q_46]
  congr 2
  rw [norm_smul,norm_eq_abs,abs_of_pos (inv_pos.mpr hδ),mul_pow,inv_pow]
  ring
lemma q_52 {n : ℕ} {δ : ℝ} (hδ : 0 < δ) :
    ∫ x : Space n,q_46 n δ x = 1:= by
  unfold q_46
  rw [integral_const_mul]
  have h1 : (fun x : Space n => exp (-(π * ‖x‖ ^ 2 / δ ^ 2))) =
      fun x => exp (-(π * ‖δ⁻¹ • x‖ ^ 2)):= by
    ext x
    rw [norm_smul,norm_eq_abs,abs_of_pos (inv_pos.mpr hδ),mul_pow,inv_pow]
    congr 1; ring
  rw [h1,Measure.integral_comp_smul_of_nonneg volume (fun y : Space n => exp (-(π * ‖y‖ ^ 2)))
    δ⁻¹ (hR:= (inv_pos.mpr hδ).le)]
  rw [finrank_euclideanSpace_fin,q_49 n,smul_eq_mul,mul_one,
    inv_pow,inv_inv, ← zpow_natCast, ← zpow_add₀ hδ.ne',neg_add_cancel,zpow_zero]
lemma q_53 {n : ℕ} {δ : ℝ} (hδ : 0 < δ) (ξ : Space n) :
    𝓕 (fun x : Space n => (q_46 n δ x : ℂ)) ξ =
      (exp (-(π * δ ^ 2 * ‖ξ‖ ^ 2)) : ℂ):= by
  let b : ℂ:= ((π / δ ^ 2 : ℝ) : ℂ)
  have hb : 0 < b.re:= by dsimp [b]; positivity
  have hft:= fourier_gaussian_innerProductSpace (V:= Space n) hb ξ
  rw [finrank_euclideanSpace_fin] at hft
  have hfun : (fun x : Space n => (q_46 n δ x : ℂ)) =
      fun x => ((δ ^ (-(n : ℤ)) : ℝ) : ℂ) * Complex.exp (-b * (‖x‖ : ℂ) ^ 2):= by
    ext x
    simp only [q_46,b,Complex.ofReal_mul,Complex.ofReal_exp]
    congr 2; push_cast; ring
  rw [hfun,fourier_eq]
  have hpull : ∫ x : Space n, 𝐞 (-inner ℝ x ξ) • (((δ ^ (-(n : ℤ)) : ℝ) : ℂ) * Complex.exp (-b * (‖x‖ : ℂ) ^ 2)) =
      ((δ ^ (-(n : ℤ)) : ℝ) : ℂ) * 𝓕 (fun x : Space n => Complex.exp (-b * (‖x‖ : ℂ) ^ 2)) ξ := by
    rw [fourier_eq, ← integral_const_mul]
    refine integral_congr_ae (Eventually.of_forall fun x => ?_)
    simp only [smul_def,smul_eq_mul]; ring
  rw [hpull,hft]
  have hpi_b : (π : ℂ) / b = ((δ ^ 2 : ℝ) : ℂ):= by
    dsimp [b]; rw [← Complex.ofReal_div,div_div_cancel₀ pi_pos.ne']
  have hpow : ((δ ^ 2 : ℝ) : ℂ) ^ ((n : ℂ) / 2) = ((δ ^ n : ℝ) : ℂ):= by
    rw [show (n : ℂ) / 2 = (((n : ℝ) / 2 : ℝ) : ℂ) by push_cast; rfl,
      ← Complex.ofReal_cpow (sq_nonneg δ), ← rpow_natCast δ 2, ← rpow_mul hδ.le,
      show ((2 : ℕ) : ℝ) * ((n : ℝ) / 2) = (n : ℝ) by push_cast; ring,rpow_natCast]
  have hexp_eq : -(π : ℂ) ^ 2 * (‖ξ‖ : ℂ) ^ 2 / b = ((-(π * δ ^ 2 * ‖ξ‖ ^ 2) : ℝ) : ℂ):= by
    dsimp [b]; push_cast; field_simp [ofReal_ne_zero.mpr pi_pos.ne',ofReal_ne_zero.mpr hδ.ne']
  rw [hpi_b,hpow,hexp_eq, ← Complex.ofReal_exp, ← mul_assoc, ← Complex.ofReal_mul,
    show δ ^ (-(n : ℤ)) * δ ^ n = 1 by rw [← zpow_natCast δ n, ← zpow_add₀ hδ.ne',neg_add_cancel,zpow_zero],
    Complex.ofReal_one,one_mul]
noncomputable def q_54 (n : ℕ) (δ : ℝ) (f : Space n → ℂ) (x : Space n) : ℂ :=
  ∫ y : Space n,(q_46 n δ y : ℂ) * f (x - y)
lemma q_55 {n : ℕ} {δ : ℝ} (hδ : 0 < δ) {f : Space n → ℂ} (hf : Integrable f volume) :
    Integrable (q_54 n δ f) volume:= by
  have hprod : Integrable (Function.uncurry fun (x y : Space n) => (q_46 n δ y : ℂ) * f (x - y))
      (volume.prod volume):= by
    have hdom : Integrable (Function.uncurry fun (x y : Space n) => ‖q_46 n δ y‖ * ‖f (x - y)‖)
        (volume.prod volume):= by
      have hmeas : AEStronglyMeasurable (Function.uncurry fun (x y : Space n) => ‖q_46 n δ y‖ * ‖f (x - y)‖)
          (volume.prod volume) :=
        ((q_48 δ).norm.aestronglyMeasurable.comp_snd).mul
          (hf.norm.aestronglyMeasurable.comp_quasiMeasurePreserving (quasiMeasurePreserving_sub (μ := volume) (ν := volume)))
      have hlin : ∫⁻ p : Space n × Space n, ‖‖q_46 n δ p.2‖ * ‖f (p.1 - p.2)‖‖ₑ ∂(volume.prod volume) < ⊤ := by
        rw [lintegral_prod_symm]
        · have hinner : ∀ y : Space n,
              ∫⁻ x : Space n, ‖‖q_46 n δ y‖ * ‖f (x - y)‖‖ₑ =
              ‖q_46 n δ y‖ₑ * ∫⁻ u : Space n, ‖f u‖ₑ := fun y => by
            have h1 : (fun x : Space n => ‖‖q_46 n δ y‖ * ‖f (x - y)‖‖ₑ) =
                fun x => ‖q_46 n δ y‖ₑ * ‖f (x - y)‖ₑ := by
              ext x; rw [enorm_mul,enorm_norm,enorm_norm]
            rw [h1,lintegral_const_mul' _ _ enorm_ne_top,
              lintegral_sub_right_eq_self (fun u : Space n => ‖f u‖ₑ) y]
          simp_rw [hinner]
          rw [lintegral_mul_const'' _ (q_51 hδ).aestronglyMeasurable.enorm]
          exact ENNReal.mul_lt_top (q_51 hδ).2 hf.2
        · exact hmeas.enorm
      exact ⟨hmeas,hlin⟩
    refine hdom.mono' ?_ (Eventually.of_forall fun ⟨x,y⟩ => by simp)
    exact ((continuous_ofReal.comp (q_48 δ)).aestronglyMeasurable.comp_snd).mul
      (hf.aestronglyMeasurable.comp_quasiMeasurePreserving (quasiMeasurePreserving_sub (μ := volume) (ν := volume)))
  exact hprod.integral_prod_left
lemma q_56 {n : ℕ} {δ : ℝ} (hδ : 0 < δ) {f : Space n → ℂ} (hf : Integrable f volume) (ξ : Space n) :
    𝓕 (q_54 n δ f) ξ = (exp (-(π * δ ^ 2 * ‖ξ‖ ^ 2)) : ℂ) * 𝓕 f ξ := by
  rw [fourier_eq, ← q_53 hδ ξ,fourier_eq,fourier_eq]
  have hprod : Integrable (Function.uncurry fun (x y : Space n) =>
      𝐞 (-inner ℝ x ξ) • ((q_46 n δ y : ℂ) * f (x - y))) (volume.prod volume):= by
    have hdom : Integrable (Function.uncurry fun (x y : Space n) => ‖q_46 n δ y‖ * ‖f (x - y)‖)
        (volume.prod volume):= by
      have hmeas : AEStronglyMeasurable (Function.uncurry fun (x y : Space n) => ‖q_46 n δ y‖ * ‖f (x - y)‖)
          (volume.prod volume) :=
        ((q_48 δ).norm.aestronglyMeasurable.comp_snd).mul
          (hf.norm.aestronglyMeasurable.comp_quasiMeasurePreserving (quasiMeasurePreserving_sub (μ := volume) (ν := volume)))
      have hlin : ∫⁻ p : Space n × Space n, ‖‖q_46 n δ p.2‖ * ‖f (p.1 - p.2)‖‖ₑ ∂(volume.prod volume) < ⊤ := by
        rw [lintegral_prod_symm]
        · have hinner : ∀ y : Space n,
              ∫⁻ x : Space n, ‖‖q_46 n δ y‖ * ‖f (x - y)‖‖ₑ =
              ‖q_46 n δ y‖ₑ * ∫⁻ u : Space n, ‖f u‖ₑ := fun y => by
            have h1 : (fun x : Space n => ‖‖q_46 n δ y‖ * ‖f (x - y)‖‖ₑ) =
                fun x => ‖q_46 n δ y‖ₑ * ‖f (x - y)‖ₑ := by
              ext x; rw [enorm_mul,enorm_norm,enorm_norm]
            rw [h1,lintegral_const_mul' _ _ enorm_ne_top,
              lintegral_sub_right_eq_self (fun u : Space n => ‖f u‖ₑ) y]
          simp_rw [hinner]
          rw [lintegral_mul_const'' _ (q_51 hδ).aestronglyMeasurable.enorm]
          exact ENNReal.mul_lt_top (q_51 hδ).2 hf.2
        · exact hmeas.enorm
      exact ⟨hmeas,hlin⟩
    refine hdom.mono' ?_ (Eventually.of_forall fun ⟨x,y⟩ => by
      dsimp only [Function.uncurry]
      rw [smul_def,smul_eq_mul,norm_mul,norm_coe,one_mul,norm_mul,norm_real])
    exact ((continuous_fourierChar.comp (continuous_neg.comp
      ((continuous_fst : Continuous (Prod.fst : Space n × Space n → Space n)).inner continuous_const))).aestronglyMeasurable).smul
      (((continuous_ofReal.comp (q_48 δ)).aestronglyMeasurable.comp_snd).mul
        (hf.aestronglyMeasurable.comp_quasiMeasurePreserving (quasiMeasurePreserving_sub (μ := volume) (ν := volume))))
  have h1 : ∫ x : Space n, 𝐞 (-inner ℝ x ξ) • q_54 n δ f x =
      ∫ x : Space n, ∫ y : Space n, 𝐞 (-inner ℝ x ξ) • ((q_46 n δ y : ℂ) * f (x - y)):= by
    refine integral_congr_ae (Eventually.of_forall fun x => ?_)
    dsimp only; unfold q_54
    rw [smul_def,smul_eq_mul, ← integral_const_mul]
    refine integral_congr_ae (Eventually.of_forall fun y => ?_)
    dsimp only; rw [smul_def,smul_eq_mul]
  rw [h1,integral_integral_swap hprod]
  have hshift : ∀ y : Space n,
      ∫ x : Space n, 𝐞 (-inner ℝ x ξ) • ((q_46 n δ y : ℂ) * f (x - y)) =
      (𝐞 (-inner ℝ y ξ) • (q_46 n δ y : ℂ)) * ∫ u : Space n, 𝐞 (-inner ℝ u ξ) • f u:= by
    intro y
    rw [← integral_add_right_eq_self
      (fun x : Space n => 𝐞 (-inner ℝ x ξ) • ((q_46 n δ y : ℂ) * f (x - y))) y]
    simp only [add_sub_cancel_right]
    rw [← integral_const_mul]
    refine integral_congr_ae (Eventually.of_forall fun u => ?_)
    dsimp only
    simp only [smul_def,smul_eq_mul,Real.fourierChar_apply,inner_add_left,neg_add]
    have hexp : Complex.exp (((2 * π * (-inner ℝ u ξ + -inner ℝ y ξ) : ℝ) : ℂ) * Complex.I) =
        Complex.exp (((2 * π * -inner ℝ y ξ : ℝ) : ℂ) * Complex.I) *
        Complex.exp (((2 * π * -inner ℝ u ξ : ℝ) : ℂ) * Complex.I):= by
      rw [← Complex.exp_add]; congr 1; push_cast; ring
    rw [hexp]; ring
  simp_rw [hshift]
  rw [integral_mul_const]
lemma q_57 {n : ℕ} {δ p : ℝ} (hδ : 0 < δ) (hp : 1 ≤ p)
    {f : Space n → ℂ} (hf_meas : AEStronglyMeasurable f volume) :
    ∫⁻ x : Space n,ofReal (‖q_54 n δ f x‖ ^ p) ≤
      ∫⁻ x : Space n,ofReal (‖f x‖ ^ p):= by
  have hp0 : 0 < p:= by linarith
  have hpt : ∀ x : Space n,ofReal (‖q_54 n δ f x‖ ^ p) ≤
      ∫⁻ y : Space n,ofReal (q_46 n δ y) * ofReal (‖f (x - y)‖ ^ p):= by
    intro x
    by_cases hInt : Integrable (fun y : Space n => (q_46 n δ y : ℂ) * f (x - y)) volume
    · have hnorm : ‖q_54 n δ f x‖ ≤ ∫ y : Space n,q_46 n δ y * ‖f (x - y)‖ := by
        refine (norm_integral_le_integral_norm _).trans_eq ?_
        refine integral_congr_ae (Eventually.of_forall fun y => ?_)
        dsimp only; rw [norm_mul,norm_real,norm_eq_abs,abs_of_pos (q_47 hδ y)]
      have hG1 : ∫⁻ y : Space n,ofReal (q_46 n δ y) = 1:= by
        rw [← ofReal_integral_eq_lintegral_ofReal (q_51 hδ)
          (Eventually.of_forall fun y => (q_47 hδ y).le),
          q_52 hδ,ofReal_one]
      have hlin_norm : ofReal (∫ y : Space n,q_46 n δ y * ‖f (x - y)‖) =
          ∫⁻ y : Space n,ofReal (q_46 n δ y) * ofReal ‖f (x - y)‖ := by
        have hgi : Integrable (fun y : Space n => q_46 n δ y * ‖f (x - y)‖) volume:= by
          refine hInt.norm.congr (Eventually.of_forall fun y => ?_)
          dsimp only; rw [norm_mul,norm_real,norm_eq_abs,abs_of_pos (q_47 hδ y)]
        rw [ofReal_integral_eq_lintegral_ofReal hgi (Eventually.of_forall fun y => mul_nonneg (q_47 hδ y).le (norm_nonneg _))]
        refine lintegral_congr fun y => ofReal_mul (q_47 hδ y).le
      have hjensen : (∫⁻ y : Space n,ofReal (q_46 n δ y) * ofReal ‖f (x - y)‖) ^ p ≤
          ∫⁻ y : Space n,ofReal (q_46 n δ y) * (ofReal ‖f (x - y)‖) ^ p:= by
        by_cases hp1 : p = 1
        · subst hp1; simp
        · have hp_gt1 : 1 < p:= lt_of_le_of_ne hp (Ne.symm hp1)
          let q:= p / (p - 1)
          have hq : 1 < q:= by
            dsimp [q]; rw [one_lt_div (by linarith)]; linarith
          have hconj : p.HolderConjugate q:= by
            refine Real.holderConjugate_iff.mpr ⟨hp_gt1, ?_⟩
            dsimp [q]; field_simp [(by linarith : p - 1 ≠ 0)]; ring
          have hG_meas : AEMeasurable (fun y : Space n => ofReal (q_46 n δ y)) volume :=
            (ENNReal.continuous_ofReal.comp (q_48 δ)).measurable.aemeasurable
          have hf_meas' : AEMeasurable (fun y : Space n => ofReal ‖f (x - y)‖) volume :=
            (ENNReal.continuous_ofReal.comp continuous_norm).measurable.comp_aemeasurable
              (hf_meas.aemeasurable.comp_quasiMeasurePreserving (Measure.measurePreserving_sub_left volume x).quasiMeasurePreserving)
          have hrewrite : ∀ y : Space n,
              ofReal (q_46 n δ y) * ofReal ‖f (x - y)‖ =
              (ofReal (q_46 n δ y) ^ (1 / p) * ofReal ‖f (x - y)‖) *
              (ofReal (q_46 n δ y) ^ (1 / q)):= fun y => by
            rw [mul_right_comm, ← ENNReal.rpow_add_of_nonneg (1 / p) (1 / q) (by positivity) (by positivity)]
            have hsum : 1 / p + 1 / q = 1:= by
              dsimp [q]; field_simp [(by linarith : p - 1 ≠ 0),hp0.ne']; ring
            rw [hsum,ENNReal.rpow_one]
          simp_rw [hrewrite]
          have hhol:= ENNReal.lintegral_mul_le_Lp_mul_Lq volume hconj
            (f:= fun y : Space n => ofReal (q_46 n δ y) ^ (1 / p) * ofReal ‖f (x - y)‖)
            (g:= fun y : Space n => ofReal (q_46 n δ y) ^ (1 / q))
            (hG_meas.pow_const (1 / p) |>.mul hf_meas')
            (hG_meas.pow_const (1 / q))
          have hGpow : ∀ y : Space n,
              (ofReal (q_46 n δ y) ^ (1 / p) * ofReal ‖f (x - y)‖) ^ p =
              ofReal (q_46 n δ y) * ofReal ‖f (x - y)‖ ^ p:= fun y => by
            rw [ENNReal.mul_rpow_of_nonneg _ _ hp0.le, ← ENNReal.rpow_mul,one_div_mul_cancel hp0.ne',
              ENNReal.rpow_one]
          have hGpow2 : ∀ y : Space n,
              (ofReal (q_46 n δ y) ^ (1 / q)) ^ q = ofReal (q_46 n δ y):= fun y => by
            have hq0 : 0 < q:= by linarith
            rw [← ENNReal.rpow_mul,one_div_mul_cancel hq0.ne',ENNReal.rpow_one]
          simp_rw [hGpow,hGpow2] at hhol
          rw [hG1,ENNReal.one_rpow,mul_one] at hhol
          have hrp:= rpow_le_rpow hhol hp0.le
          rw [← ENNReal.rpow_mul,one_div_mul_cancel hp0.ne',ENNReal.rpow_one] at hrp
          exact hrp
      calc ofReal (‖q_54 n δ f x‖ ^ p)
          = (ofReal ‖q_54 n δ f x‖) ^ p:= (ofReal_rpow_of_nonneg (norm_nonneg _) hp0.le).symm
        _ ≤ (ofReal (∫ y : Space n,q_46 n δ y * ‖f (x - y)‖)) ^ p :=
            rpow_le_rpow (ofReal_le_ofReal hnorm) hp0.le
        _ = (∫⁻ y : Space n,ofReal (q_46 n δ y) * ofReal ‖f (x - y)‖) ^ p:= by
            rw [hlin_norm]
        _ ≤ ∫⁻ y : Space n,ofReal (q_46 n δ y) * (ofReal ‖f (x - y)‖) ^ p:= hjensen
        _ = ∫⁻ y : Space n,ofReal (q_46 n δ y) * ofReal (‖f (x - y)‖ ^ p):= by
            refine lintegral_congr fun y => by rw [ofReal_rpow_of_nonneg (norm_nonneg _) hp0.le]
    · have h0 : q_54 n δ f x = 0:= integral_undef hInt
      rw [h0,norm_zero,zero_rpow hp0.ne',ofReal_zero]
      exact zero_le
  have hm_prod : AEMeasurable (Function.uncurry fun (x y : Space n) =>
      ofReal (q_46 n δ y) * ofReal (‖f (x - y)‖ ^ p)) (volume.prod volume) :=
    ((ENNReal.continuous_ofReal.comp (q_48 δ)).measurable.aemeasurable.comp_snd).mul
      ((ENNReal.continuous_ofReal.measurable.comp (continuous_norm.measurable.pow_const p)).comp_aemeasurable
        (hf_meas.aemeasurable.comp_quasiMeasurePreserving (quasiMeasurePreserving_sub (μ := volume) (ν := volume))))
  calc ∫⁻ x : Space n,ofReal (‖q_54 n δ f x‖ ^ p)
      ≤ ∫⁻ x : Space n, ∫⁻ y : Space n,ofReal (q_46 n δ y) * ofReal (‖f (x - y)‖ ^ p) :=
        lintegral_mono hpt
    _ = ∫⁻ y : Space n, ∫⁻ x : Space n,ofReal (q_46 n δ y) * ofReal (‖f (x - y)‖ ^ p) :=
        lintegral_lintegral_swap hm_prod
    _ = ∫⁻ y : Space n,ofReal (q_46 n δ y) * ∫⁻ u : Space n,ofReal (‖f u‖ ^ p):= by
        refine lintegral_congr fun y => ?_
        rw [lintegral_const_mul' _ _ ofReal_ne_top,
          lintegral_sub_right_eq_self (fun u : Space n => ofReal (‖f u‖ ^ p)) y]
    _ = (∫⁻ y : Space n,ofReal (q_46 n δ y)) * ∫⁻ u : Space n,ofReal (‖f u‖ ^ p) :=
        lintegral_mul_const'' _ (ENNReal.continuous_ofReal.comp (q_48 δ)).measurable.aemeasurable
    _ = ∫⁻ u : Space n,ofReal (‖f u‖ ^ p):= by
        rw [← ofReal_integral_eq_lintegral_ofReal (q_51 hδ)
          (Eventually.of_forall fun y => (q_47 hδ y).le),
          q_52 hδ,ofReal_one,one_mul]
lemma q_58 (n : ℕ) :
    ∃ Cg : ℝ,0 < Cg ∧ ∀ (t : ℝ),0 < t → ∀ (f : Space n → ℂ) (x : Space n),
      ofReal ‖q_54 n t f x‖ ≤
        ofReal Cg * P2.q_31 (fun y => ofReal ‖f y‖) x:= by
  let v1 : ℝ:= (volume (ball (0 : Space n) 1)).toReal
  have hv1_pos : 0 < v1:= by
    dsimp [v1]
    exact ENNReal.toReal_pos (Metric.measure_ball_pos volume 0 one_pos).ne' (measure_ball_lt_top).ne
  have hser_sum : Summable (fun k : ℕ => ((2 : ℝ) ^ (k + 1)) ^ n * exp (-(π * ((2 : ℝ) ^ k) ^ 2))):= by
    refine Summable.of_nonneg_of_le (fun _ => by positivity) (fun k => ?_)
      ((summable_geometric_two).mul_left ((2 : ℝ) ^ n * ((n + 1).factorial : ℝ) / π ^ (n + 1)))
    have h4k : (2 : ℝ) ^ k ≤ ((2 : ℝ) ^ k) ^ 2:= by
      have h1 : (1 : ℝ) ≤ (2 : ℝ) ^ k:= one_le_pow₀ (by norm_num)
      nlinarith
    have hexp_ge : ((π * (2 : ℝ) ^ k) ^ (n + 1) / ((n + 1).factorial : ℝ)) ≤ exp (π * ((2 : ℝ) ^ k) ^ 2):= by
      have h1:= Real.pow_div_factorial_le_exp (π * (2 : ℝ) ^ k) (by positivity) (n + 1)
      exact h1.trans (exp_le_exp.mpr (by nlinarith [pi_pos]))
    have hexp_neg : exp (-(π * ((2 : ℝ) ^ k) ^ 2)) ≤ ((n + 1).factorial : ℝ) / (π * (2 : ℝ) ^ k) ^ (n + 1):= by
      rw [exp_neg,le_div_iff₀ (by positivity),inv_mul_le_iff₀ (exp_pos _)]
      have h1:= (div_le_iff₀ (by positivity : (0 : ℝ) < ((n + 1).factorial : ℝ))).mp hexp_ge
      linarith
    calc ((2 : ℝ) ^ (k + 1)) ^ n * exp (-(π * ((2 : ℝ) ^ k) ^ 2))
        ≤ ((2 : ℝ) ^ (k + 1)) ^ n * (((n + 1).factorial : ℝ) / (π * (2 : ℝ) ^ k) ^ (n + 1)) :=
          mul_le_mul_of_nonneg_left hexp_neg (by positivity)
      _ = ((2 : ℝ) ^ n * ((n + 1).factorial : ℝ) / π ^ (n + 1)) * (1 / 2 : ℝ) ^ k:= by
          rw [pow_succ',mul_pow,mul_pow,pow_succ ((2 : ℝ) ^ k) n,one_div,inv_pow]
          have h2k : ((2 : ℝ) ^ k) ≠ 0:= by positivity
          have hpin : π ^ (n + 1) ≠ 0:= by positivity
          field_simp [h2k,hpin]
  let S : ℝ:= ∑' k : ℕ,((2 : ℝ) ^ (k + 1)) ^ n * exp (-(π * ((2 : ℝ) ^ k) ^ 2))
  have hS_nn : 0 ≤ S:= tsum_nonneg fun _ => by positivity
  let Cg : ℝ:= v1 * (1 + S)
  refine ⟨Cg,by dsimp [Cg]; positivity,fun t ht f x => ?_⟩
  by_cases hInt : Integrable (fun y : Space n => (q_46 n t y : ℂ) * f (x - y)) volume
  · have hnorm : ‖q_54 n t f x‖ ≤ ∫ y : Space n,q_46 n t y * ‖f (x - y)‖ := by
      refine (norm_integral_le_integral_norm _).trans_eq ?_
      refine integral_congr_ae (Eventually.of_forall fun y => ?_)
      dsimp only; rw [norm_mul,norm_real,norm_eq_abs,abs_of_pos (q_47 ht y)]
    have hgi : Integrable (fun y : Space n => q_46 n t y * ‖f (x - y)‖) volume:= by
      refine hInt.norm.congr (Eventually.of_forall fun y => ?_)
      dsimp only; rw [norm_mul,norm_real,norm_eq_abs,abs_of_pos (q_47 ht y)]
    have hlin : ofReal ‖q_54 n t f x‖ ≤
        ∫⁻ y : Space n,ofReal (q_46 n t y * ‖f (x - y)‖):= by
      rw [← ofReal_integral_eq_lintegral_ofReal hgi (Eventually.of_forall fun y => mul_nonneg (q_47 ht y).le (norm_nonneg _))]
      exact ofReal_le_ofReal hnorm
    let B0 : Set (Space n):= ball 0 t
    let Sk : ℕ → Set (Space n):= fun k => ball 0 ((2 : ℝ) ^ (k + 1) * t) \ ball 0 ((2 : ℝ) ^ k * t)
    have hcov : (Set.univ : Set (Space n)) ⊆ B0 ∪ ⋃ k : ℕ,Sk k:= by
      intro y _
      by_cases hy : ‖y‖ < t
      · exact Or.inl (by simpa [B0,mem_ball,dist_zero_right] using hy)
      · right
        push Not at hy
        obtain ⟨k,hk1,hk2⟩ : ∃ k : ℕ,(2 : ℝ) ^ k * t ≤ ‖y‖ ∧ ‖y‖ < (2 : ℝ) ^ (k + 1) * t:= by
          have hge1 : 1 ≤ ‖y‖ / t:= (one_le_div ht).mpr hy
          obtain ⟨m,hm⟩:= exists_nat_gt (‖y‖ / t)
          have hlt2 : ‖y‖ / t < (2 : ℝ) ^ m:= hm.trans (by exact_mod_cast Nat.lt_two_pow_self)
          have hex : ∀ N : ℕ,1 ≤ ‖y‖ / t → ‖y‖ / t < (2 : ℝ) ^ N →
              ∃ k : ℕ,(2 : ℝ) ^ k ≤ ‖y‖ / t ∧ ‖y‖ / t < (2 : ℝ) ^ (k + 1):= by
            intro N
            induction N with
            | zero => intro h1 h2; simp at h2; linarith
            | succ r ihr =>
              intro h1 h2
              by_cases hmid : ‖y‖ / t < (2 : ℝ) ^ r
              · exact ihr h1 hmid
              · push Not at hmid; exact ⟨r,hmid,h2⟩
          obtain ⟨k,hk1,hk2⟩:= hex m hge1 hlt2
          exact ⟨k,(le_div_iff₀ ht).mp hk1,(div_lt_iff₀ ht).mp hk2⟩
        exact Set.mem_iUnion.mpr ⟨k,by simp [Sk,mem_ball,dist_zero_right,hk1,hk2]⟩
    have hball_avg_le : ∀ (r : ℝ),0 < r →
        ∫⁻ y in ball (0 : Space n) r,ofReal ‖f (x - y)‖ ≤
          ofReal (r ^ n * v1) * P2.q_31 (fun z => ofReal ‖f z‖) x:= by
      intro r hr
      have hvol : volume (ball x r) = ofReal (r ^ n * v1):= by
        have hsc:= P2.q_26 (0 : Space n) (r:= 1) hr
        rw [mul_one] at hsc
        rw [Measure.addHaar_ball_center volume x r,hsc,
          ofReal_mul (by positivity),ENNReal.ofReal_toReal (measure_ball_lt_top).ne]
      have hmp : MeasurePreserving (fun y : Space n => x - y) volume volume :=
        Measure.measurePreserving_sub_left volume x
      have hpre : (fun y : Space n => x - y) ⁻¹' ball x r = ball 0 r:= by
        ext y; simp [mem_ball,dist_eq_norm]
      have hshift : ∫⁻ y in ball (0 : Space n) r,ofReal ‖f (x - y)‖ =
          ∫⁻ z in ball x r,ofReal ‖f z‖ := by
        rw [← hpre]
        exact hmp.setLIntegral_comp_preimage_emb (MeasurableEquiv.subLeft x).measurableEmbedding
          (fun z => ofReal ‖f z‖) (ball x r)
      have hne0 : volume (ball x r) ≠ 0:= (Metric.measure_ball_pos volume x hr).ne'
      have hnetop : volume (ball x r) ≠ ⊤ := (measure_ball_lt_top).ne
      have havg_eq : ∫⁻ z in ball x r,ofReal ‖f z‖ =
          volume (ball x r) * P2.q_29 (fun z => ofReal ‖f z‖) x r:= by
        unfold P2.q_29
        rw [← mul_assoc,ENNReal.mul_inv_cancel hne0 hnetop,one_mul]
      rw [hshift,havg_eq,hvol]
      exact mul_le_mul_of_nonneg_left
        (le_iSup (fun ρ : {ρ : ℝ // 0 < ρ} => P2.q_29 (fun z => ofReal ‖f z‖) x ρ.val) ⟨r,hr⟩) zero_le
    have hB0_bd : ∫⁻ y in B0,ofReal (q_46 n t y * ‖f (x - y)‖) ≤
        ofReal v1 * P2.q_31 (fun z => ofReal ‖f z‖) x:= by
      have hpt0 : ∀ y ∈ B0,ofReal (q_46 n t y * ‖f (x - y)‖) ≤
          ofReal (t ^ (-(n : ℤ))) * ofReal ‖f (x - y)‖ := fun y _ => by
        rw [ofReal_mul (q_47 ht y).le]
        refine mul_le_mul_of_nonneg_right (ofReal_le_ofReal ?_) zero_le
        unfold q_46
        exact mul_le_of_le_one_right (by positivity) (exp_le_one_iff.mpr (neg_nonpos.mpr (by positivity)))
      calc ∫⁻ y in B0,ofReal (q_46 n t y * ‖f (x - y)‖)
          ≤ ∫⁻ y in B0,ofReal (t ^ (-(n : ℤ))) * ofReal ‖f (x - y)‖ :=
            setLIntegral_mono_ae' isOpen_ball.measurableSet (Eventually.of_forall hpt0)
        _ = ofReal (t ^ (-(n : ℤ))) * ∫⁻ y in B0,ofReal ‖f (x - y)‖ :=
            lintegral_const_mul' _ _ ofReal_ne_top
        _ ≤ ofReal (t ^ (-(n : ℤ))) * (ofReal (t ^ n * v1) * P2.q_31 (fun z => ofReal ‖f z‖) x) :=
            mul_le_mul_of_nonneg_left (hball_avg_le t ht) zero_le
        _ = ofReal v1 * P2.q_31 (fun z => ofReal ‖f z‖) x:= by
            rw [← mul_assoc, ← ofReal_mul (by positivity)]
            congr 2
            rw [← mul_assoc, ← zpow_natCast t n, ← zpow_add₀ ht.ne',neg_add_cancel,zpow_zero,one_mul]
    have hSk_bd : ∀ k : ℕ, ∫⁻ y in Sk k,ofReal (q_46 n t y * ‖f (x - y)‖) ≤
        ofReal (v1 * (((2 : ℝ) ^ (k + 1)) ^ n * exp (-(π * ((2 : ℝ) ^ k) ^ 2)))) *
          P2.q_31 (fun z => ofReal ‖f z‖) x:= by
      intro k
      have hSk_meas : MeasurableSet (Sk k):= isOpen_ball.measurableSet.diff isOpen_ball.measurableSet
      have hptk : ∀ y ∈ Sk k,ofReal (q_46 n t y * ‖f (x - y)‖) ≤
          ofReal (t ^ (-(n : ℤ)) * exp (-(π * ((2 : ℝ) ^ k) ^ 2))) * ofReal ‖f (x - y)‖ := by
        intro y hy
        have hyn : (2 : ℝ) ^ k * t ≤ ‖y‖ := by
          have h1:= hy.2; simp only [mem_ball,dist_zero_right,not_lt] at h1; exact h1
        rw [ofReal_mul (q_47 ht y).le]
        refine mul_le_mul_of_nonneg_right (ofReal_le_ofReal ?_) zero_le
        unfold q_46
        refine mul_le_mul_of_nonneg_left (exp_le_exp.mpr ?_) (by positivity)
        have hsq : ((2 : ℝ) ^ k) ^ 2 ≤ ‖y‖ ^ 2 / t ^ 2:= by
          rw [le_div_iff₀ (sq_pos_of_pos ht), ← mul_pow]
          exact pow_le_pow_left₀ (by positivity) hyn 2
        have hpi:= mul_le_mul_of_nonneg_left hsq pi_pos.le
        rw [← mul_div_assoc] at hpi
        linarith
      have hrk : 0 < (2 : ℝ) ^ (k + 1) * t:= by positivity
      calc ∫⁻ y in Sk k,ofReal (q_46 n t y * ‖f (x - y)‖)
          ≤ ∫⁻ y in Sk k,ofReal (t ^ (-(n : ℤ)) * exp (-(π * ((2 : ℝ) ^ k) ^ 2))) *
              ofReal ‖f (x - y)‖ :=
            setLIntegral_mono_ae' hSk_meas (Eventually.of_forall hptk)
        _ = ofReal (t ^ (-(n : ℤ)) * exp (-(π * ((2 : ℝ) ^ k) ^ 2))) *
              ∫⁻ y in Sk k,ofReal ‖f (x - y)‖ :=
            lintegral_const_mul' _ _ ofReal_ne_top
        _ ≤ ofReal (t ^ (-(n : ℤ)) * exp (-(π * ((2 : ℝ) ^ k) ^ 2))) *
              ∫⁻ y in ball (0 : Space n) ((2 : ℝ) ^ (k + 1) * t),ofReal ‖f (x - y)‖ :=
            mul_le_mul_of_nonneg_left (lintegral_mono_set Set.sdiff_subset) zero_le
        _ ≤ ofReal (t ^ (-(n : ℤ)) * exp (-(π * ((2 : ℝ) ^ k) ^ 2))) *
              (ofReal (((2 : ℝ) ^ (k + 1) * t) ^ n * v1) * P2.q_31 (fun z => ofReal ‖f z‖) x) :=
            mul_le_mul_of_nonneg_left (hball_avg_le _ hrk) zero_le
        _ = ofReal (v1 * (((2 : ℝ) ^ (k + 1)) ^ n * exp (-(π * ((2 : ℝ) ^ k) ^ 2)))) *
              P2.q_31 (fun z => ofReal ‖f z‖) x:= by
            rw [← mul_assoc, ← ofReal_mul (by positivity)]
            congr 2
            rw [mul_pow]
            have htn : t ^ (-(n : ℤ)) * t ^ n = 1:= by
              rw [← zpow_natCast t n, ← zpow_add₀ ht.ne',neg_add_cancel,zpow_zero]
            calc t ^ (-(n : ℤ)) * exp (-(π * ((2 : ℝ) ^ k) ^ 2)) * (((2 : ℝ) ^ (k + 1)) ^ n * t ^ n * v1)
                = (t ^ (-(n : ℤ)) * t ^ n) * (v1 * (((2 : ℝ) ^ (k + 1)) ^ n * exp (-(π * ((2 : ℝ) ^ k) ^ 2)))):= by ring
              _ = v1 * (((2 : ℝ) ^ (k + 1)) ^ n * exp (-(π * ((2 : ℝ) ^ k) ^ 2))):= by rw [htn,one_mul]
    calc ofReal ‖q_54 n t f x‖
        ≤ ∫⁻ y : Space n,ofReal (q_46 n t y * ‖f (x - y)‖):= hlin
      _ = ∫⁻ y in (Set.univ : Set (Space n)),ofReal (q_46 n t y * ‖f (x - y)‖):= by
          rw [Measure.restrict_univ]
      _ ≤ ∫⁻ y in B0 ∪ ⋃ k : ℕ,Sk k,ofReal (q_46 n t y * ‖f (x - y)‖) :=
          lintegral_mono_set hcov
      _ ≤ (∫⁻ y in B0,ofReal (q_46 n t y * ‖f (x - y)‖)) +
            ∫⁻ y in ⋃ k : ℕ,Sk k,ofReal (q_46 n t y * ‖f (x - y)‖) :=
          lintegral_union_le _ _ _
      _ ≤ (∫⁻ y in B0,ofReal (q_46 n t y * ‖f (x - y)‖)) +
            ∑' k : ℕ, ∫⁻ y in Sk k,ofReal (q_46 n t y * ‖f (x - y)‖) :=
          add_le_add le_rfl (lintegral_iUnion_le _ _)
      _ ≤ ofReal v1 * P2.q_31 (fun z => ofReal ‖f z‖) x +
            ∑' k : ℕ,ofReal (v1 * (((2 : ℝ) ^ (k + 1)) ^ n * exp (-(π * ((2 : ℝ) ^ k) ^ 2)))) *
              P2.q_31 (fun z => ofReal ‖f z‖) x :=
          add_le_add hB0_bd (ENNReal.tsum_le_tsum hSk_bd)
      _ = (ofReal v1 +
            ∑' k : ℕ,ofReal (v1 * (((2 : ℝ) ^ (k + 1)) ^ n * exp (-(π * ((2 : ℝ) ^ k) ^ 2))))) *
            P2.q_31 (fun z => ofReal ‖f z‖) x:= by
          rw [ENNReal.tsum_mul_right, ← add_mul]
      _ = ofReal Cg * P2.q_31 (fun z => ofReal ‖f z‖) x:= by
          congr 1
          rw [← ofReal_tsum_of_nonneg (fun _ => by positivity) (hser_sum.mul_left v1),
            tsum_mul_left, ← ofReal_add hv1_pos.le (by positivity)]
          congr 1; dsimp [Cg,S]; ring
  · have h0 : q_54 n t f x = 0:= integral_undef hInt
    rw [h0,norm_zero,ofReal_zero]
    exact zero_le
lemma q_59 (n : ℕ) :
    ∃ C : ℝ,0 < C ∧ ∀ (f : Space n → ℂ),AEStronglyMeasurable f volume →
      ∫⁻ x : Space n,(⨆ t : {t : ℝ // 0 < t},ofReal ‖q_54 n t.val f x‖) ^ (2 : ℝ) ≤
        ofReal C * ∫⁻ x : Space n,ofReal (‖f x‖ ^ (2 : ℝ)):= by
  obtain ⟨Cg,hCg,hdom⟩:= q_58 n
  let Chl : ℝ:= (2 : ℝ) ^ (2 : ℝ) * (4 : ℝ) ^ n * 2 / (2 - 1)
  have hChl : 0 < Chl:= by dsimp [Chl]; positivity
  refine ⟨Cg ^ 2 * Chl,by positivity,fun f hf => ?_⟩
  have hpt : ∀ x : Space n,
      (⨆ t : {t : ℝ // 0 < t},ofReal ‖q_54 n t.val f x‖) ^ (2 : ℝ) ≤
        ofReal (Cg ^ 2) * (P2.q_31 (fun y => ofReal ‖f y‖) x) ^ (2 : ℝ):= by
    intro x
    have hsup : (⨆ t : {t : ℝ // 0 < t},ofReal ‖q_54 n t.val f x‖) ≤
        ofReal Cg * P2.q_31 (fun y => ofReal ‖f y‖) x :=
      iSup_le fun t => hdom t.val t.2 f x
    calc _ ≤ (ofReal Cg * P2.q_31 (fun y => ofReal ‖f y‖) x) ^ (2 : ℝ) :=
          rpow_le_rpow hsup (by norm_num)
      _ = (ofReal Cg) ^ (2 : ℝ) * (P2.q_31 (fun y => ofReal ‖f y‖) x) ^ (2 : ℝ) :=
          ENNReal.mul_rpow_of_nonneg _ _ (by norm_num)
      _ = ofReal (Cg ^ 2) * (P2.q_31 (fun y => ofReal ‖f y‖) x) ^ (2 : ℝ):= by
          rw [ofReal_rpow_of_nonneg hCg.le (by norm_num),rpow_two]
  have hf_am : AEMeasurable (fun y : Space n => ofReal ‖f y‖) volume :=
    (ENNReal.continuous_ofReal.comp continuous_norm).measurable.comp_aemeasurable hf.aemeasurable
  have hHL:= P2.q_42 (n:= n) (p:= 2) one_lt_two hf_am
  have hRHS_eq : ∫⁻ x : Space n,(ofReal ‖f x‖) ^ (2 : ℝ) =
      ∫⁻ x : Space n,ofReal (‖f x‖ ^ (2 : ℝ)) :=
    lintegral_congr fun x => ofReal_rpow_of_nonneg (norm_nonneg _) (by norm_num)
  rw [hRHS_eq] at hHL
  calc ∫⁻ x : Space n,(⨆ t : {t : ℝ // 0 < t},ofReal ‖q_54 n t.val f x‖) ^ (2 : ℝ)
      ≤ ∫⁻ x : Space n,ofReal (Cg ^ 2) * (P2.q_31 (fun y => ofReal ‖f y‖) x) ^ (2 : ℝ) :=
        lintegral_mono hpt
    _ = ofReal (Cg ^ 2) * ∫⁻ x : Space n,(P2.q_31 (fun y => ofReal ‖f y‖) x) ^ (2 : ℝ) :=
        lintegral_const_mul' _ _ ofReal_ne_top
    _ ≤ ofReal (Cg ^ 2) * (ofReal Chl * ∫⁻ x : Space n,ofReal (‖f x‖ ^ (2 : ℝ))) :=
        mul_le_mul_of_nonneg_left hHL zero_le
    _ = ofReal (Cg ^ 2 * Chl) * ∫⁻ x : Space n,ofReal (‖f x‖ ^ (2 : ℝ)):= by
        rw [← mul_assoc, ← ofReal_mul (sq_nonneg Cg)]
end P3A
end
namespace P3B
abbrev Space (n : ℕ):= EuclideanSpace ℝ (Fin n)
noncomputable def q_60 (n : ℕ) (α : ℂ) (δ t : ℝ) (f : Space n → ℂ) (x : Space n) : ℂ :=
  ∫ ξ : Space n, 𝐞 (inner ℝ ξ x) •
    (P1.q_9 (α + (n : ℂ) / 2) (t * ‖ξ‖) *
      (exp (-(π * δ ^ 2 * ‖ξ‖ ^ 2)) : ℂ) * 𝓕 f ξ)
lemma q_61 {n : ℕ} (u v : Space n) (hu : ‖u‖ = 1) (hv : ‖v‖ = 1) :
    ∃ U : Space n ≃ₗᵢ[ℝ] Space n,U u = v:= by
  by_cases huv : u = v
  · exact ⟨LinearIsometryEquiv.refl ℝ (Space n),by simp [huv]⟩
  · let w : Space n:= u - v
    have hw : w ≠ 0:= sub_ne_zero.mpr huv
    have hwn : ‖w‖ ^ 2 ≠ 0:= pow_ne_zero 2 (norm_ne_zero_iff.mpr hw)
    let f : Space n →ₗ[ℝ] Space n :=
      LinearMap.id - (2 / ‖w‖ ^ 2 : ℝ) • ((innerSL ℝ w).toLinearMap.smulRight w)
    have hf_apply : ∀ x : Space n,f x = x - (2 * inner ℝ w x / ‖w‖ ^ 2) • w:= by
      intro x
      simp only [f,LinearMap.sub_apply,LinearMap.id_apply,LinearMap.smul_apply,
        LinearMap.smulRight_apply,ContinuousLinearMap.coe_coe,innerSL_apply_apply,smul_smul]
      congr 1; ring
    have hf_norm : ∀ x : Space n, ‖f x‖ = ‖x‖ := by
      intro x
      rw [← sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _),hf_apply,norm_sub_sq_real,norm_smul,
        norm_eq_abs,mul_pow,sq_abs,inner_smul_right,real_inner_comm x w]
      field_simp [hwn]; ring
    have hf_invol : ∀ x : Space n,f (f x) = x:= by
      intro x
      rw [hf_apply,hf_apply,inner_sub_right,inner_smul_right,real_inner_self_eq_norm_sq]
      have hcoef : 2 * (inner ℝ w x - 2 * inner ℝ w x / ‖w‖ ^ 2 * ‖w‖ ^ 2) / ‖w‖ ^ 2 =
          -(2 * inner ℝ w x / ‖w‖ ^ 2):= by
        field_simp [hwn]; ring
      rw [hcoef,neg_smul,sub_neg_eq_add,sub_add_cancel]
    let e : Space n ≃ₗ[ℝ] Space n :=
      LinearEquiv.ofLinearMap f f (LinearMap.ext hf_invol) (LinearMap.ext hf_invol)
    refine ⟨LinearIsometryEquiv.mk e hf_norm, ?_⟩
    change f u = v
    rw [hf_apply]
    have hin : 2 * inner ℝ w u = ‖w‖ ^ 2:= by
      dsimp [w]
      rw [norm_sub_sq_real,hu,hv,inner_sub_left,real_inner_self_eq_norm_sq,hu,
        real_inner_comm v u]
      ring
    rw [hin,div_self hwn,one_smul]
    simp [w]
noncomputable def q_62 (m : ℕ) : ℝ × Space m ≃ᵐ Space (m + 1) :=
  ((MeasurableEquiv.refl ℝ).prodCongr (MeasurableEquiv.toLp 2 (Fin m → ℝ)).symm).trans
    ((MeasurableEquiv.piFinSuccAbove (fun _ : Fin (m + 1) => ℝ) (0 : Fin (m + 1))).symm.trans
      (MeasurableEquiv.toLp 2 (Fin (m + 1) → ℝ)))
lemma q_63 (m : ℕ) :
    MeasurePreserving (q_62 m) (volume.prod volume) volume:= by
  have h1 : MeasurePreserving ((MeasurableEquiv.refl ℝ).prodCongr (MeasurableEquiv.toLp 2 (Fin m → ℝ)).symm)
      (volume.prod volume) (volume.prod volume) :=
    (MeasurePreserving.id volume).prod (PiLp.volume_preserving_toLp (Fin m)).symm
  have h2 : MeasurePreserving
      (MeasurableEquiv.piFinSuccAbove (fun _ : Fin (m + 1) => ℝ) (0 : Fin (m + 1))).symm
      (volume.prod volume) volume:= by
    simpa [Measure.volume_eq_prod] using
      (volume_preserving_piFinSuccAbove (fun _ : Fin (m + 1) => ℝ) (0 : Fin (m + 1))).symm
  exact ((PiLp.volume_preserving_toLp (Fin (m + 1))).comp h2).comp h1
lemma q_64 (m : ℕ) (s : ℝ) (w : Space m) :
    (q_62 m (s,w)) 0 = s:= by
  simp [q_62,MeasurableEquiv.piFinSuccAbove_symm_apply]; rfl
lemma q_65 (m : ℕ) (s : ℝ) (w : Space m) (j : Fin m) :
    (q_62 m (s,w)) j.succ = w j:= by
  simp [q_62,MeasurableEquiv.piFinSuccAbove_symm_apply]; rfl
lemma q_66 (m : ℕ) (p : ℝ × Space m) :
    ‖q_62 m p‖ ^ 2 = p.1 ^ 2 + ‖p.2‖ ^ 2:= by
  rcases p with ⟨s,w⟩
  rw [EuclideanSpace.norm_sq_eq,EuclideanSpace.norm_sq_eq,Fin.sum_univ_succ]
  simp only [q_64,q_65,norm_eq_abs,sq_abs]
lemma q_67 (n : ℕ) {α : ℂ} (hα : 1 < α.re) :
    Integrable ((ball (0 : Space n) 1).indicator
      (fun y : Space n => ((1 - ‖y‖ ^ 2 : ℝ) : ℂ) ^ (α - 1))) volume:= by
  have hmeas : AEStronglyMeasurable ((ball (0 : Space n) 1).indicator
      (fun y : Space n => ((1 - ‖y‖ ^ 2 : ℝ) : ℂ) ^ (α - 1))) volume :=
    (((continuous_ofReal.comp (continuous_const.sub (continuous_norm.pow 2))).measurable.pow_const _).indicator
      isOpen_ball.measurableSet).aestronglyMeasurable
  have hconst : Integrable ((ball (0 : Space n) 1).indicator (fun _ : Space n => (1 : ℝ))) volume :=
    (integrable_indicator_iff isOpen_ball.measurableSet).mpr (integrableOn_const (measure_ball_lt_top).ne)
  refine hconst.mono' hmeas (Eventually.of_forall fun y => ?_)
  by_cases hy : y ∈ ball (0 : Space n) 1
  · rw [indicator_of_mem hy,indicator_of_mem hy]
    have hy1 : 0 < 1 - ‖y‖ ^ 2:= by
      rw [mem_ball,dist_zero_right] at hy; nlinarith [norm_nonneg y]
    rw [norm_cpow_eq_rpow_re_of_pos hy1,show (α - 1).re = α.re - 1 by simp]
    exact rpow_le_one hy1.le (by linarith [sq_nonneg ‖y‖]) (by linarith)
  · rw [indicator_of_notMem hy,indicator_of_notMem hy,norm_zero]
lemma q_68 (n : ℕ) (hn : 1 ≤ n) {α : ℂ} (hα : 1 < α.re) :
    ∫ y in ball (0 : Space n) 1,((1 - ‖y‖ ^ 2 : ℝ) : ℂ) ^ (α - 1) =
      (π : ℂ) ^ ((n : ℂ) / 2) * Complex.Gamma α / Complex.Gamma (α + (n : ℂ) / 2):= by
  induction n with
  | zero => omega
  | succ m ih =>
    cases m with
    | zero =>
      let e1 : Space 1 ≃ₗᵢ[ℝ] ℝ :=
        { toFun:= fun x => x 0
          invFun:= fun s => WithLp.toLp 2 (fun _ => s)
          map_add' := fun _ _ => rfl
          map_smul' := fun _ _ => rfl
          left_inv:= fun x => by ext i; fin_cases i; rfl
          right_inv:= fun _ => rfl
          norm_map' := fun x => by
            rw [← sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _),EuclideanSpace.norm_sq_eq]
            simp; rfl }
      have hmp : MeasurePreserving e1 volume volume:= e1.measurePreserving
      have hpre : e1 ⁻¹' ball (0 : ℝ) 1 = ball (0 : Space 1) 1:= by
        ext x; simp [mem_ball,dist_zero_right]
      have h1 : ∫ y in ball (0 : Space 1) 1,((1 - ‖y‖ ^ 2 : ℝ) : ℂ) ^ (α - 1) =
          ∫ s in ball (0 : ℝ) 1,((1 - s ^ 2 : ℝ) : ℂ) ^ (α - 1):= by
        rw [← hpre]
        have hch:= hmp.setIntegral_preimage_emb e1.toHomeomorph.measurableEmbedding
          (fun s : ℝ => ((1 - s ^ 2 : ℝ) : ℂ) ^ (α - 1)) (ball (0 : ℝ) 1)
        rw [← hch]
        refine setIntegral_congr_fun (by rw [hpre]; exact isOpen_ball.measurableSet) fun y _ => ?_
        have hny : ‖y‖ ^ 2 = (e1 y) ^ 2:= by rw [← e1.norm_map y,norm_eq_abs,sq_abs]
        rw [hny]
      have hball_eq : ball (0 : ℝ) 1 = Ioo (-1 : ℝ) 1:= by
        ext s; simp [mem_ball,dist_zero_right,abs_lt]
      rw [h1,hball_eq, ← integral_Ioc_eq_integral_Ioo,
        ← intervalIntegral.integral_of_le (by norm_num : (-1 : ℝ) ≤ 1)]
      have h0:= P1.q_16 (a:= α + 1 / 2)
        (by simp; linarith) 0
      simp only [mul_zero,pow_zero,mul_one,Nat.cast_zero,zero_add,add_zero,Complex.Gamma_one_half_eq] at h0
      rw [show α + 1 / 2 - 3 / 2 = α - 1 by ring,show α + 1 / 2 - 1 / 2 = α by ring] at h0
      rw [h0]
      simp; ring
    | succ k =>
      have hm1 : 1 ≤ k + 1:= Nat.succ_le_succ (Nat.zero_le k)
      let eProd:= q_62 (k + 1)
      have hmp_prod:= q_63 (k + 1)
      let f : Space (k + 2) → ℂ :=
        (ball (0 : Space (k + 2)) 1).indicator (fun y => ((1 - ‖y‖ ^ 2 : ℝ) : ℂ) ^ (α - 1))
      rw [← integral_indicator isOpen_ball.measurableSet]
      change ∫ y : Space (k + 2),f y = _
      rw [← hmp_prod.integral_comp eProd.measurableEmbedding f]
      have hf_int : Integrable (fun p : ℝ × Space (k + 1) => f (eProd p)) (volume.prod volume) :=
        (hmp_prod.integrable_comp_emb eProd.measurableEmbedding).mpr (q_67 (k + 2) hα)
      rw [integral_prod _ hf_int]
      have hslice : ∀ s : ℝ, ∫ w : Space (k + 1),f (eProd (s,w)) =
          (Ioo (-1 : ℝ) 1).indicator (fun s =>
            ((π : ℂ) ^ (((k + 1 : ℕ) : ℂ) / 2) * Complex.Gamma α / Complex.Gamma (α + ((k + 1 : ℕ) : ℂ) / 2)) *
            ((1 - s ^ 2 : ℝ) : ℂ) ^ (α + ((k + 1 : ℕ) : ℂ) / 2 - 1)) s:= by
        intro s
        by_cases hs : s ∈ Ioo (-1 : ℝ) 1
        · rw [indicator_of_mem hs]
          have h1s : 0 < 1 - s ^ 2:= by nlinarith [hs.1,hs.2]
          let r : ℝ:= √(1 - s ^ 2)
          have hr : 0 < r:= sqrt_pos.mpr h1s
          have hrsq : r ^ 2 = 1 - s ^ 2:= Real.sq_sqrt h1s.le
          have hsc:= Measure.integral_comp_smul_of_nonneg volume
            (fun w : Space (k + 1) => f (eProd (s,w))) r (hR:= hr.le)
          rw [finrank_euclideanSpace_fin,Complex.real_smul] at hsc
          have hpull : ∫ w : Space (k + 1),f (eProd (s,w)) =
              ((r ^ (k + 1) : ℝ) : ℂ) * ∫ v : Space (k + 1),f (eProd (s,r • v)):= by
            rw [hsc, ← mul_assoc, ← Complex.ofReal_mul,mul_inv_cancel₀ (pow_pos hr (k + 1)).ne',
              Complex.ofReal_one,one_mul]
          rw [hpull]
          have hpt : ∀ v : Space (k + 1),f (eProd (s,r • v)) =
              ((1 - s ^ 2 : ℝ) : ℂ) ^ (α - 1) *
                (ball (0 : Space (k + 1)) 1).indicator (fun v => ((1 - ‖v‖ ^ 2 : ℝ) : ℂ) ^ (α - 1)) v:= by
            intro v
            have hnorm_eq : ‖eProd (s,r • v)‖ ^ 2 = s ^ 2 + (1 - s ^ 2) * ‖v‖ ^ 2:= by
              rw [q_66,norm_smul,norm_eq_abs,abs_of_pos hr,mul_pow,hrsq]
            have hiff : eProd (s,r • v) ∈ ball (0 : Space (k + 2)) 1 ↔ v ∈ ball (0 : Space (k + 1)) 1:= by
              simp only [mem_ball,dist_zero_right]
              constructor <;> intro hv
              · have h1 : ‖eProd (s,r • v)‖ ^ 2 < 1:= by nlinarith [norm_nonneg (eProd (s,r • v))]
                rw [hnorm_eq] at h1
                have h2 : ‖v‖ ^ 2 < 1:= by nlinarith
                nlinarith [norm_nonneg v]
              · have h1 : ‖v‖ ^ 2 < 1:= by nlinarith [norm_nonneg v]
                have h2 : ‖eProd (s,r • v)‖ ^ 2 < 1:= by rw [hnorm_eq]; nlinarith
                nlinarith [norm_nonneg (eProd (s,r • v))]
            by_cases hv : v ∈ ball (0 : Space (k + 1)) 1
            · rw [indicator_of_mem hv]; dsimp only [f]; rw [indicator_of_mem (hiff.mpr hv)]
              have hv1 : 0 < 1 - ‖v‖ ^ 2:= by rw [mem_ball,dist_zero_right] at hv; nlinarith [norm_nonneg v]
              rw [hnorm_eq,show 1 - (s ^ 2 + (1 - s ^ 2) * ‖v‖ ^ 2) = (1 - s ^ 2) * (1 - ‖v‖ ^ 2) by ring,
                Complex.ofReal_mul,Complex.mul_cpow_ofReal_nonneg h1s.le hv1.le]
            · rw [indicator_of_notMem hv,mul_zero]; dsimp only [f]; rw [indicator_of_notMem (mt hiff.mp hv)]
          simp_rw [hpt]
          rw [integral_const_mul,integral_indicator isOpen_ball.measurableSet,ih hm1]
          have hr_cpow : ((r ^ (k + 1) : ℝ) : ℂ) = ((1 - s ^ 2 : ℝ) : ℂ) ^ (((k + 1 : ℕ) : ℂ) / 2):= by
            dsimp [r]
            rw [sqrt_eq_rpow, ← rpow_natCast _ (k + 1), ← rpow_mul h1s.le,
              Complex.ofReal_cpow h1s.le]
            congr 1; push_cast; ring
          rw [hr_cpow, ← mul_assoc, ← Complex.cpow_add _ _ (ofReal_ne_zero.mpr h1s.ne')]
          rw [show (((k + 1 : ℕ) : ℂ) / 2) + (α - 1) = α + ((k + 1 : ℕ) : ℂ) / 2 - 1 by ring]; ring
        · rw [indicator_of_notMem hs]
          refine integral_eq_zero_of_ae (Eventually.of_forall fun w => ?_)
          have hnot : eProd (s,w) ∉ ball (0 : Space (k + 2)) 1:= by
            rw [mem_ball,dist_zero_right,not_lt]
            have hs1 : 1 ≤ s ^ 2:= by
              rw [mem_Ioo,not_and_or,not_lt,not_lt] at hs; rcases hs with h1 | h2 <;> nlinarith
            have h2 : 1 ≤ ‖eProd (s,w)‖ ^ 2:= by rw [q_66]; linarith [sq_nonneg ‖w‖]
            nlinarith [norm_nonneg (eProd (s,w))]
          simp [f,indicator_of_notMem hnot]
      simp_rw [hslice]
      rw [integral_indicator measurableSet_Ioo, ← integral_Ioc_eq_integral_Ioo,
        ← intervalIntegral.integral_of_le (by norm_num : (-1 : ℝ) ≤ 1),intervalIntegral.integral_const_mul]
      have h0:= P1.q_16
        (a:= α + ((k + 1 : ℕ) : ℂ) / 2 + 1 / 2) (by simp; positivity) 0
      simp only [mul_zero,pow_zero,mul_one,Nat.cast_zero,zero_add,add_zero,Complex.Gamma_one_half_eq] at h0
      rw [show α + ((k + 1 : ℕ) : ℂ) / 2 + 1 / 2 - 3 / 2 = α + ((k + 1 : ℕ) : ℂ) / 2 - 1 by ring,
        show α + ((k + 1 : ℕ) : ℂ) / 2 + 1 / 2 - 1 / 2 = α + ((k + 1 : ℕ) : ℂ) / 2 by ring,
        show α + ((k + 1 : ℕ) : ℂ) / 2 + 1 / 2 = α + ((k + 2 : ℕ) : ℂ) / 2 by push_cast; ring] at h0
      rw [h0]
      have hGne : Complex.Gamma (α + ((k + 1 : ℕ) : ℂ) / 2) ≠ 0 :=
        Complex.Gamma_ne_zero_of_re_pos (by simp; linarith [Nat.cast_nonneg (α := ℝ) k])
      have hpi_add : (π : ℂ) ^ (((k + 1 : ℕ) : ℂ) / 2) * (π : ℂ) ^ ((1 : ℂ) / 2) = (π : ℂ) ^ (((k + 2 : ℕ) : ℂ) / 2):= by
        rw [← Complex.cpow_add _ _ (ofReal_ne_zero.mpr pi_pos.ne')]
        congr 1; push_cast; ring
      calc (π : ℂ) ^ (((k + 1 : ℕ) : ℂ) / 2) * Complex.Gamma α / Complex.Gamma (α + ((k + 1 : ℕ) : ℂ) / 2) *
            (Complex.Gamma (α + ((k + 1 : ℕ) : ℂ) / 2) * (π : ℂ) ^ ((1 : ℂ) / 2) /
              Complex.Gamma (α + ((k + 2 : ℕ) : ℂ) / 2))
          = ((π : ℂ) ^ (((k + 1 : ℕ) : ℂ) / 2) * (π : ℂ) ^ ((1 : ℂ) / 2) * Complex.Gamma α) *
              Complex.Gamma (α + ((k + 1 : ℕ) : ℂ) / 2) /
            (Complex.Gamma (α + ((k + 2 : ℕ) : ℂ) / 2) * Complex.Gamma (α + ((k + 1 : ℕ) : ℂ) / 2)):= by ring
        _ = (π : ℂ) ^ (((k + 1 : ℕ) : ℂ) / 2) * (π : ℂ) ^ ((1 : ℂ) / 2) * Complex.Gamma α /
            Complex.Gamma (α + ((k + 2 : ℕ) : ℂ) / 2):= mul_div_mul_right _ _ hGne
        _ = _:= by rw [hpi_add]
lemma q_69 (n : ℕ) (hn : 2 ≤ n) {α : ℂ} (hα : 1 < α.re) (ξ : Space n) :
    𝓕 ((ball (0 : Space n) 1).indicator
        (fun y : Space n => ((1 - ‖y‖ ^ 2 : ℝ) : ℂ) ^ (α - 1))) ξ =
      ((π : ℂ) ^ ((n : ℂ) / 2) * Complex.Gamma α / Complex.Gamma (α + (n : ℂ) / 2)) *
        P1.q_9 (α + (n : ℂ) / 2) ‖ξ‖ := by
  by_cases hξ : ξ = 0
  · subst hξ
    rw [norm_zero,P1.q_11,mul_one,fourier_eq]
    simp only [inner_zero_right,neg_zero,AddChar.map_zero_eq_one,one_smul,integral_indicator isOpen_ball.measurableSet]
    exact q_68 n (by omega) hα
  · obtain ⟨m,rfl⟩ : ∃ m : ℕ,n = m + 1:= ⟨n - 1,by omega⟩
    have hm1 : 1 ≤ m:= by omega
    have hξpos : 0 < ‖ξ‖ := norm_pos_iff.mpr hξ
    let e₀ : Space (m + 1):= EuclideanSpace.single (0 : Fin (m + 1)) (1 : ℝ)
    have he₀ : ‖e₀‖ = 1:= by
      rw [← sq_eq_sq₀ (norm_nonneg _) zero_le_one,EuclideanSpace.norm_sq_eq]
      simp [e₀,PiLp.single_apply]
    let u : Space (m + 1):= ‖ξ‖⁻¹ • ξ
    have hu : ‖u‖ = 1:= by
      dsimp [u]; rw [norm_smul,norm_eq_abs,abs_of_pos (inv_pos.mpr hξpos),inv_mul_cancel₀ hξpos.ne']
    obtain ⟨U,hU⟩:= q_61 e₀ u he₀ hu
    have hUξ : U (‖ξ‖ • e₀) = ξ := by
      rw [map_smul,hU]; dsimp [u]; rw [smul_smul,mul_inv_cancel₀ hξpos.ne',one_smul]
    rw [fourier_eq]
    have hmpU : MeasurePreserving U volume volume:= U.measurePreserving
    rw [← hmpU.integral_comp U.toHomeomorph.measurableEmbedding]
    have hrot_eq : ∀ z : Space (m + 1),
        𝐞 (-inner ℝ (U z) ξ) • (ball (0 : Space (m + 1)) 1).indicator
          (fun y : Space (m + 1) => ((1 - ‖y‖ ^ 2 : ℝ) : ℂ) ^ (α - 1)) (U z) =
        𝐞 (-(‖ξ‖ * z 0)) • (ball (0 : Space (m + 1)) 1).indicator
          (fun y : Space (m + 1) => ((1 - ‖y‖ ^ 2 : ℝ) : ℂ) ^ (α - 1)) z:= by
      intro z
      have hin : inner ℝ (U z) ξ = ‖ξ‖ * z 0:= by
        calc inner ℝ (U z) ξ = inner ℝ (U z) (U (‖ξ‖ • e₀)):= by rw [hUξ]
          _ = inner ℝ z (‖ξ‖ • e₀):= U.inner_map_map z (‖ξ‖ • e₀)
          _ = ‖ξ‖ * inner ℝ z e₀ := inner_smul_right _ _ _
          _ = ‖ξ‖ * z 0:= by
              congr 1
              rw [PiLp.inner_apply]
              simp only [e₀,PiLp.single_apply,RCLike.inner_apply,conj_trivial]
              rw [Finset.sum_eq_single (0 : Fin (m + 1))]
              · simp
              · intro b _ hb; simp [hb]
              · intro h; exact absurd (Finset.mem_univ _) h
      have hmem : U z ∈ ball (0 : Space (m + 1)) 1 ↔ z ∈ ball (0 : Space (m + 1)) 1:= by
        simp [mem_ball,dist_zero_right,U.norm_map]
      rw [hin]
      by_cases hz : z ∈ ball (0 : Space (m + 1)) 1
      · rw [indicator_of_mem (hmem.mpr hz),indicator_of_mem hz,U.norm_map]
      · rw [indicator_of_notMem (mt hmem.mp hz),indicator_of_notMem hz]
    simp_rw [hrot_eq]
    let eProd:= q_62 m
    have hmp_prod:= q_63 m
    let F : Space (m + 1) → ℂ:= fun z =>
      𝐞 (-(‖ξ‖ * z 0)) • (ball (0 : Space (m + 1)) 1).indicator
        (fun y : Space (m + 1) => ((1 - ‖y‖ ^ 2 : ℝ) : ℂ) ^ (α - 1)) z
    change ∫ z : Space (m + 1),F z = _
    rw [← hmp_prod.integral_comp eProd.measurableEmbedding F]
    have hF_int : Integrable F volume:= by
      refine (q_67 (m + 1) hα).norm.mono' ?_ ?_
      · exact ((continuous_fourierChar.comp (continuous_neg.comp
          (continuous_const.mul (EuclideanSpace.proj (0 : Fin (m + 1))).continuous))).aestronglyMeasurable).smul
          (q_67 (m + 1) hα).aestronglyMeasurable
      · exact Eventually.of_forall fun z => by
          dsimp only [F]; rw [smul_def,smul_eq_mul,norm_mul,norm_coe,one_mul]
    have hF_prod : Integrable (fun p : ℝ × Space m => F (eProd p)) (volume.prod volume) :=
      (hmp_prod.integrable_comp_emb eProd.measurableEmbedding).mpr hF_int
    rw [integral_prod _ hF_prod]
    have hslice : ∀ s : ℝ, ∫ w : Space m,F (eProd (s,w)) =
        (Ioo (-1 : ℝ) 1).indicator (fun s =>
          ((π : ℂ) ^ ((m : ℂ) / 2) * Complex.Gamma α / Complex.Gamma (α + (m : ℂ) / 2)) *
          ((1 - s ^ 2 : ℝ) : ℂ) ^ (α + (m : ℂ) / 2 - 1) *
          (𝐞 (-(‖ξ‖ * s)) : ℂ)) s:= by
      intro s
      by_cases hs : s ∈ Ioo (-1 : ℝ) 1
      · rw [indicator_of_mem hs]
        have h1s : 0 < 1 - s ^ 2:= by nlinarith [hs.1,hs.2]
        let r : ℝ:= √(1 - s ^ 2)
        have hr : 0 < r:= sqrt_pos.mpr h1s
        have hrsq : r ^ 2 = 1 - s ^ 2:= Real.sq_sqrt h1s.le
        have hsc:= Measure.integral_comp_smul_of_nonneg volume
          (fun w : Space m => F (eProd (s,w))) r (hR:= hr.le)
        rw [finrank_euclideanSpace_fin,Complex.real_smul] at hsc
        have hpull : ∫ w : Space m,F (eProd (s,w)) =
            ((r ^ m : ℝ) : ℂ) * ∫ v : Space m,F (eProd (s,r • v)):= by
          rw [hsc, ← mul_assoc, ← Complex.ofReal_mul,mul_inv_cancel₀ (pow_pos hr m).ne',
            Complex.ofReal_one,one_mul]
        rw [hpull]
        have hpt : ∀ v : Space m,F (eProd (s,r • v)) =
            ((𝐞 (-(‖ξ‖ * s)) : ℂ) * ((1 - s ^ 2 : ℝ) : ℂ) ^ (α - 1)) *
              (ball (0 : Space m) 1).indicator (fun v => ((1 - ‖v‖ ^ 2 : ℝ) : ℂ) ^ (α - 1)) v:= by
          intro v
          have hnorm_eq : ‖eProd (s,r • v)‖ ^ 2 = s ^ 2 + (1 - s ^ 2) * ‖v‖ ^ 2:= by
            rw [q_66,norm_smul,norm_eq_abs,abs_of_pos hr,mul_pow,hrsq]
          have hiff : eProd (s,r • v) ∈ ball (0 : Space (m + 1)) 1 ↔ v ∈ ball (0 : Space m) 1:= by
            simp only [mem_ball,dist_zero_right]
            constructor <;> intro hv
            · have h1 : ‖eProd (s,r • v)‖ ^ 2 < 1:= by nlinarith [norm_nonneg (eProd (s,r • v))]
              rw [hnorm_eq] at h1
              have h2 : ‖v‖ ^ 2 < 1:= by nlinarith
              nlinarith [norm_nonneg v]
            · have h1 : ‖v‖ ^ 2 < 1:= by nlinarith [norm_nonneg v]
              have h2 : ‖eProd (s,r • v)‖ ^ 2 < 1:= by rw [hnorm_eq]; nlinarith
              nlinarith [norm_nonneg (eProd (s,r • v))]
          dsimp only [F]
          rw [q_64,smul_def,smul_eq_mul]
          by_cases hv : v ∈ ball (0 : Space m) 1
          · rw [indicator_of_mem hv,indicator_of_mem (hiff.mpr hv)]
            have hv1 : 0 < 1 - ‖v‖ ^ 2:= by rw [mem_ball,dist_zero_right] at hv; nlinarith [norm_nonneg v]
            rw [hnorm_eq,show 1 - (s ^ 2 + (1 - s ^ 2) * ‖v‖ ^ 2) = (1 - s ^ 2) * (1 - ‖v‖ ^ 2) by ring,
              Complex.ofReal_mul,Complex.mul_cpow_ofReal_nonneg h1s.le hv1.le]; ring
          · rw [indicator_of_notMem hv,indicator_of_notMem (mt hiff.mp hv),mul_zero,mul_zero]
        simp_rw [hpt]
        rw [integral_const_mul,integral_indicator isOpen_ball.measurableSet,
          q_68 m hm1 hα]
        have hr_cpow : ((r ^ m : ℝ) : ℂ) = ((1 - s ^ 2 : ℝ) : ℂ) ^ ((m : ℂ) / 2):= by
          dsimp [r]
          rw [sqrt_eq_rpow, ← rpow_natCast _ m, ← rpow_mul h1s.le,
            Complex.ofReal_cpow h1s.le]
          congr 1; push_cast; ring
        rw [hr_cpow]
        have hcombine : ((1 - s ^ 2 : ℝ) : ℂ) ^ ((m : ℂ) / 2) * ((1 - s ^ 2 : ℝ) : ℂ) ^ (α - 1) =
            ((1 - s ^ 2 : ℝ) : ℂ) ^ (α + (m : ℂ) / 2 - 1):= by
          rw [← Complex.cpow_add _ _ (ofReal_ne_zero.mpr h1s.ne')]
          congr 1; ring
        calc ((1 - s ^ 2 : ℝ) : ℂ) ^ ((m : ℂ) / 2) *
              (((𝐞 (-(‖ξ‖ * s)) : ℂ) * ((1 - s ^ 2 : ℝ) : ℂ) ^ (α - 1)) *
                ((π : ℂ) ^ ((m : ℂ) / 2) * Complex.Gamma α / Complex.Gamma (α + (m : ℂ) / 2)))
            = ((π : ℂ) ^ ((m : ℂ) / 2) * Complex.Gamma α / Complex.Gamma (α + (m : ℂ) / 2)) *
              (((1 - s ^ 2 : ℝ) : ℂ) ^ ((m : ℂ) / 2) * ((1 - s ^ 2 : ℝ) : ℂ) ^ (α - 1)) *
              (𝐞 (-(‖ξ‖ * s)) : ℂ):= by ring
          _ = _:= by rw [hcombine]
      · rw [indicator_of_notMem hs]
        refine integral_eq_zero_of_ae (Eventually.of_forall fun w => ?_)
        have hnot : eProd (s,w) ∉ ball (0 : Space (m + 1)) 1:= by
          rw [mem_ball,dist_zero_right,not_lt]
          have hs1 : 1 ≤ s ^ 2:= by
            rw [mem_Ioo,not_and_or,not_lt,not_lt] at hs; rcases hs with h1 | h2 <;> nlinarith
          have h2 : 1 ≤ ‖eProd (s,w)‖ ^ 2:= by rw [q_66]; linarith [sq_nonneg ‖w‖]
          nlinarith [norm_nonneg (eProd (s,w))]
        simp [F,indicator_of_notMem hnot]
    simp_rw [hslice]
    rw [integral_indicator measurableSet_Ioo, ← integral_Ioc_eq_integral_Ioo,
      ← intervalIntegral.integral_of_le (by norm_num : (-1 : ℝ) ≤ 1)]
    have hpull_c : ∫ s : ℝ in (-1 : ℝ)..1,
        ((π : ℂ) ^ ((m : ℂ) / 2) * Complex.Gamma α / Complex.Gamma (α + (m : ℂ) / 2)) *
          ((1 - s ^ 2 : ℝ) : ℂ) ^ (α + (m : ℂ) / 2 - 1) * (𝐞 (-(‖ξ‖ * s)) : ℂ) =
        ((π : ℂ) ^ ((m : ℂ) / 2) * Complex.Gamma α / Complex.Gamma (α + (m : ℂ) / 2)) *
        ∫ s : ℝ in (-1 : ℝ)..1,
          ((1 - s ^ 2 : ℝ) : ℂ) ^ (α + (m : ℂ) / 2 - 1) * (Real.cos (2 * π * ‖ξ‖ * s) : ℂ):= by
      have hfactor : ∀ s : ℝ,
          ((π : ℂ) ^ ((m : ℂ) / 2) * Complex.Gamma α / Complex.Gamma (α + (m : ℂ) / 2)) *
            ((1 - s ^ 2 : ℝ) : ℂ) ^ (α + (m : ℂ) / 2 - 1) * (𝐞 (-(‖ξ‖ * s)) : ℂ) =
          ((π : ℂ) ^ ((m : ℂ) / 2) * Complex.Gamma α / Complex.Gamma (α + (m : ℂ) / 2)) *
            (((1 - s ^ 2 : ℝ) : ℂ) ^ (α + (m : ℂ) / 2 - 1) * (𝐞 (-(‖ξ‖ * s)) : ℂ)):= fun _ => by ring
      simp_rw [hfactor]
      rw [intervalIntegral.integral_const_mul]
      congr 1
      have hcos_int : IntervalIntegrable (fun s : ℝ =>
          ((1 - s ^ 2 : ℝ) : ℂ) ^ (α + (m : ℂ) / 2 - 1) * (Real.cos (2 * π * ‖ξ‖ * s) : ℂ)) volume (-1) 1:= by
        have hbdd : IntervalIntegrable (fun _ : ℝ => (1 : ℝ)) volume (-1) 1:= intervalIntegrable_const
        refine hbdd.mono_fun' ?_ ?_
        · exact (((continuous_ofReal.comp (continuous_const.sub (continuous_id.pow 2))).measurable.pow_const _).mul
            (continuous_ofReal.comp (Real.continuous_cos.comp (continuous_const.mul continuous_id))).measurable).aestronglyMeasurable
        · rw [uIoc_of_le (by norm_num : (-1 : ℝ) ≤ 1)]
          filter_upwards [ae_restrict_mem measurableSet_Ioc] with s hs
          by_cases hs1 : s = 1
          · subst hs1
            have hne : α + (m : ℂ) / 2 - 1 ≠ 0:= fun h0 => by
              have:= congrArg Complex.re h0; simp at this; linarith [Nat.cast_nonneg (α := ℝ) m]
            simp [Complex.zero_cpow hne]
          · have h1s2 : 0 < 1 - s ^ 2:= by nlinarith [hs.1,lt_of_le_of_ne hs.2 hs1]
            rw [norm_mul,norm_cpow_eq_rpow_re_of_pos h1s2,norm_real,norm_eq_abs,
              show (α + (m : ℂ) / 2 - 1).re = α.re + (m : ℝ) / 2 - 1 by simp]
            exact mul_le_one₀ (rpow_le_one h1s2.le (by linarith [sq_nonneg s]) (by linarith [Nat.cast_nonneg (α := ℝ) m]))
              (abs_nonneg _) (Real.abs_cos_le_one _)
      have hsin_int : IntervalIntegrable (fun s : ℝ =>
          ((1 - s ^ 2 : ℝ) : ℂ) ^ (α + (m : ℂ) / 2 - 1) * (Complex.I * (sin (2 * π * ‖ξ‖ * s) : ℂ))) volume (-1) 1:= by
        have hbdd : IntervalIntegrable (fun _ : ℝ => (1 : ℝ)) volume (-1) 1:= intervalIntegrable_const
        refine hbdd.mono_fun' ?_ ?_
        · exact (((continuous_ofReal.comp (continuous_const.sub (continuous_id.pow 2))).measurable.pow_const _).mul
            (measurable_const.mul (continuous_ofReal.comp
              (Real.continuous_sin.comp (continuous_const.mul continuous_id))).measurable)).aestronglyMeasurable
        · rw [uIoc_of_le (by norm_num : (-1 : ℝ) ≤ 1)]
          filter_upwards [ae_restrict_mem measurableSet_Ioc] with s hs
          by_cases hs1 : s = 1
          · subst hs1
            have hne : α + (m : ℂ) / 2 - 1 ≠ 0:= fun h0 => by
              have:= congrArg Complex.re h0; simp at this; linarith [Nat.cast_nonneg (α := ℝ) m]
            simp [Complex.zero_cpow hne]
          · have h1s2 : 0 < 1 - s ^ 2:= by nlinarith [hs.1,lt_of_le_of_ne hs.2 hs1]
            rw [norm_mul,norm_mul,Complex.norm_I,one_mul,norm_cpow_eq_rpow_re_of_pos h1s2,
              norm_real,norm_eq_abs,show (α + (m : ℂ) / 2 - 1).re = α.re + (m : ℝ) / 2 - 1 by simp]
            exact mul_le_one₀ (rpow_le_one h1s2.le (by linarith [sq_nonneg s]) (by linarith [Nat.cast_nonneg (α := ℝ) m]))
              (abs_nonneg _) (Real.abs_sin_le_one _)
      have hsin_zero : ∫ s : ℝ in (-1 : ℝ)..1,
          ((1 - s ^ 2 : ℝ) : ℂ) ^ (α + (m : ℂ) / 2 - 1) * (Complex.I * (sin (2 * π * ‖ξ‖ * s) : ℂ)) = 0:= by
        have hneg:= intervalIntegral.integral_comp_neg (a:= (-1 : ℝ)) (b:= 1)
          (fun s : ℝ => ((1 - s ^ 2 : ℝ) : ℂ) ^ (α + (m : ℂ) / 2 - 1) * (Complex.I * (sin (2 * π * ‖ξ‖ * s) : ℂ)))
        rw [neg_neg] at hneg
        have heq_neg : (∫ s : ℝ in (-1 : ℝ)..1,
            ((1 - (-s) ^ 2 : ℝ) : ℂ) ^ (α + (m : ℂ) / 2 - 1) * (Complex.I * (sin (2 * π * ‖ξ‖ * -s) : ℂ))) =
            -(∫ s : ℝ in (-1 : ℝ)..1,
            ((1 - s ^ 2 : ℝ) : ℂ) ^ (α + (m : ℂ) / 2 - 1) * (Complex.I * (sin (2 * π * ‖ξ‖ * s) : ℂ))):= by
          rw [← intervalIntegral.integral_neg]
          refine intervalIntegral.integral_congr fun s _ => ?_
          rw [neg_sq,mul_neg,sin_neg,Complex.ofReal_neg]; ring
        rw [heq_neg] at hneg
        have h2 : (2 : ℂ) * (∫ s : ℝ in (-1 : ℝ)..1,
            ((1 - s ^ 2 : ℝ) : ℂ) ^ (α + (m : ℂ) / 2 - 1) * (Complex.I * (sin (2 * π * ‖ξ‖ * s) : ℂ))) = 0:= by
          linear_combination -hneg
        exact (mul_eq_zero.mp h2).resolve_left two_ne_zero
      have hexp_split : ∀ s : ℝ,(𝐞 (-(‖ξ‖ * s)) : ℂ) =
          (Real.cos (2 * π * ‖ξ‖ * s) : ℂ) - Complex.I * (sin (2 * π * ‖ξ‖ * s) : ℂ):= fun s => by
        rw [Real.fourierChar_apply,
          show ((2 * π * -(‖ξ‖ * s) : ℝ) : ℂ) * Complex.I = ((-(2 * π * ‖ξ‖ * s) : ℝ) : ℂ) * Complex.I by push_cast; ring,
          Complex.exp_mul_I, ← Complex.ofReal_cos, ← Complex.ofReal_sin,cos_neg,sin_neg]
        push_cast; ring
      have hrew : ∀ s : ℝ,
          ((1 - s ^ 2 : ℝ) : ℂ) ^ (α + (m : ℂ) / 2 - 1) * (𝐞 (-(‖ξ‖ * s)) : ℂ) =
          ((1 - s ^ 2 : ℝ) : ℂ) ^ (α + (m : ℂ) / 2 - 1) * (Real.cos (2 * π * ‖ξ‖ * s) : ℂ) -
          ((1 - s ^ 2 : ℝ) : ℂ) ^ (α + (m : ℂ) / 2 - 1) * (Complex.I * (sin (2 * π * ‖ξ‖ * s) : ℂ)):= fun s => by
        rw [hexp_split s]; ring
      simp_rw [hrew]
      rw [intervalIntegral.integral_sub hcos_int hsin_int,hsin_zero,sub_zero]
    rw [hpull_c]
    have ha12 : 1 / 2 < (α + ((m + 1 : ℕ) : ℂ) / 2).re:= by simp; linarith [Nat.cast_nonneg (α := ℝ) m]
    rw [P1.q_17 ha12 ‖ξ‖]
    have hexp_eq : α + ((m + 1 : ℕ) : ℂ) / 2 - 3 / 2 = α + (m : ℂ) / 2 - 1:= by push_cast; ring
    have hsub_eq : α + ((m + 1 : ℕ) : ℂ) / 2 - 1 / 2 = α + (m : ℂ) / 2:= by push_cast; ring
    rw [hexp_eq,hsub_eq]
    have hG1 : Complex.Gamma (α + ((m + 1 : ℕ) : ℂ) / 2) ≠ 0 :=
      Complex.Gamma_ne_zero_of_re_pos (by simp; linarith [Nat.cast_nonneg (α := ℝ) m])
    have hpi_sqrt : (√π : ℂ) ≠ 0:= ofReal_ne_zero.mpr (sqrt_pos.mpr pi_pos).ne'
    have hpi_add : (π : ℂ) ^ ((m : ℂ) / 2) * (√π : ℂ) = (π : ℂ) ^ (((m + 1 : ℕ) : ℂ) / 2):= by
      rw [sqrt_eq_rpow,Complex.ofReal_cpow pi_pos.le,
        ← Complex.cpow_add _ _ (ofReal_ne_zero.mpr pi_pos.ne')]
      congr 1; push_cast; ring
    rw [← mul_assoc]; congr 1
    rw [div_mul_div_comm,mul_comm (Complex.Gamma (α + ((m + 1 : ℕ) : ℂ) / 2)),
      mul_div_mul_right _ _ hG1, ← hpi_add,mul_right_comm ((π : ℂ) ^ ((m : ℂ) / 2)),
      mul_comm ((π : ℂ) ^ ((m : ℂ) / 2) * Complex.Gamma α),mul_div_mul_left _ _ hpi_sqrt]
lemma q_70 {n : ℕ} (hn : 2 ≤ n) {α : ℂ} (hα : 1 < α.re)
    {δ t : ℝ} (hδ : 0 < δ) (ht : 0 < t) {f : Space n → ℂ} (hf : Integrable f volume) (x : Space n) :
    q_60 n α δ t f x =
      (Complex.Gamma (α + (n : ℂ) / 2) / ((π : ℂ) ^ ((n : ℂ) / 2) * Complex.Gamma α)) *
        ∫ y in ball (0 : Space n) 1,
          ((1 - ‖y‖ ^ 2 : ℝ) : ℂ) ^ (α - 1) * P3A.q_54 n δ f (x - t • y):= by
  let cα : ℂ:= Complex.Gamma (α + (n : ℂ) / 2) / ((π : ℂ) ^ ((n : ℂ) / 2) * Complex.Gamma α)
  let k : Space n → ℂ:= fun y =>
    cα * ((t ^ (-(n : ℤ)) : ℝ) : ℂ) *
      (ball (0 : Space n) t).indicator (fun y => ((1 - ‖t⁻¹ • y‖ ^ 2 : ℝ) : ℂ) ^ (α - 1)) y
  let h : Space n → ℂ:= P3A.q_54 n δ f
  have hh_int : Integrable h volume:= P3A.q_55 hδ hf
  have hk_int : Integrable k volume:= by
    have h1:= (q_67 n hα).comp_smul (inv_pos.mpr ht).ne'
    refine (h1.const_mul (cα * ((t ^ (-(n : ℤ)) : ℝ) : ℂ))).congr (Eventually.of_forall fun y => ?_)
    dsimp only [k]
    congr 1
    have hmem : t⁻¹ • y ∈ ball (0 : Space n) 1 ↔ y ∈ ball (0 : Space n) t:= by
      simp only [mem_ball,dist_zero_right,norm_smul,norm_eq_abs,abs_of_pos (inv_pos.mpr ht),
        inv_mul_lt_iff₀ ht,mul_one]
    by_cases hy : y ∈ ball (0 : Space n) t
    · rw [indicator_of_mem (hmem.mpr hy),indicator_of_mem hy]
    · rw [indicator_of_notMem (mt hmem.mp hy),indicator_of_notMem hy]
  have hk_fourier : ∀ ξ : Space n, 𝓕 k ξ = P1.q_9 (α + (n : ℂ) / 2) (t * ‖ξ‖):= by
    intro ξ
    rw [fourier_eq]
    have hsc:= Measure.integral_comp_smul_of_nonneg volume (fun y : Space n => 𝐞 (-inner ℝ y ξ) • k y) t (hR:= ht.le)
    rw [finrank_euclideanSpace_fin,Complex.real_smul] at hsc
    have hpull : ∫ y : Space n, 𝐞 (-inner ℝ y ξ) • k y =
        ((t ^ n : ℝ) : ℂ) * ∫ z : Space n, 𝐞 (-inner ℝ (t • z) ξ) • k (t • z):= by
      rw [hsc, ← mul_assoc, ← Complex.ofReal_mul,mul_inv_cancel₀ (pow_pos ht n).ne',
        Complex.ofReal_one,one_mul]
    rw [hpull]
    have hpt : ∀ z : Space n, 𝐞 (-inner ℝ (t • z) ξ) • k (t • z) =
        (cα * ((t ^ (-(n : ℤ)) : ℝ) : ℂ)) *
          (𝐞 (-inner ℝ z (t • ξ)) • (ball (0 : Space n) 1).indicator
            (fun y : Space n => ((1 - ‖y‖ ^ 2 : ℝ) : ℂ) ^ (α - 1)) z):= by
      intro z
      dsimp only [k]
      rw [real_inner_smul_left, ← real_inner_smul_right]
      have hmem : t • z ∈ ball (0 : Space n) t ↔ z ∈ ball (0 : Space n) 1:= by
        simp only [mem_ball,dist_zero_right,norm_smul,norm_eq_abs,abs_of_pos ht,
          mul_lt_iff_lt_one_right ht]
      simp only [smul_def,smul_eq_mul]
      by_cases hz : z ∈ ball (0 : Space n) 1
      · rw [indicator_of_mem (hmem.mpr hz),indicator_of_mem hz,inv_smul_smul₀ ht.ne']; ring
      · rw [indicator_of_notMem (mt hmem.mp hz),indicator_of_notMem hz]; ring
    simp_rw [hpt]
    rw [integral_const_mul, ← fourier_eq,q_69 n hn hα (t • ξ),
      norm_smul,norm_eq_abs,abs_of_pos ht]
    have ht_cancel : ((t ^ n : ℝ) : ℂ) * (cα * ((t ^ (-(n : ℤ)) : ℝ) : ℂ)) = cα := by
      rw [mul_left_comm, ← Complex.ofReal_mul,
        show (t ^ n : ℝ) * t ^ (-(n : ℤ)) = 1 by rw [← zpow_natCast t n, ← zpow_add₀ ht.ne',add_neg_cancel,zpow_zero],
        Complex.ofReal_one,mul_one]
    rw [← mul_assoc,ht_cancel]
    have hG1 : Complex.Gamma (α + (n : ℂ) / 2) ≠ 0 :=
      Complex.Gamma_ne_zero_of_re_pos (by simp; linarith [Nat.cast_nonneg (α := ℝ) n])
    have hG2 : Complex.Gamma α ≠ 0:= Complex.Gamma_ne_zero_of_re_pos (by linarith)
    have hpi : (π : ℂ) ^ ((n : ℂ) / 2) ≠ 0:= by
      rw [Complex.cpow_def_of_ne_zero (ofReal_ne_zero.mpr pi_pos.ne')]
      exact Complex.exp_ne_zero _
    dsimp [cα]
    rw [← mul_assoc,div_mul_div_cancel₀ (mul_ne_zero hpi hG2),div_self hG1,one_mul]
  let g : Space n → ℂ:= fun u => ∫ y : Space n,k y * h (u - y)
  have hprod_int : Integrable (Function.uncurry fun (u y : Space n) => k y * h (u - y)) (volume.prod volume):= by
    have hmeas : AEStronglyMeasurable (Function.uncurry fun (u y : Space n) => k y * h (u - y)) (volume.prod volume) :=
      (hk_int.aestronglyMeasurable.comp_snd).mul
        (hh_int.aestronglyMeasurable.comp_quasiMeasurePreserving (quasiMeasurePreserving_sub (μ := volume) (ν := volume)))
    refine ⟨hmeas, ?_⟩
    unfold HasFiniteIntegral
    rw [lintegral_prod_symm _ hmeas.enorm]
    simp only [Function.uncurry_apply_pair]
    have hinner : ∀ y : Space n, ∫⁻ u : Space n, ‖k y * h (u - y)‖ₑ = ‖k y‖ₑ * ∫⁻ w : Space n, ‖h w‖ₑ := fun y => by
      simp_rw [enorm_mul]
      rw [lintegral_const_mul' _ _ enorm_ne_top,
        lintegral_sub_right_eq_self (fun w : Space n => ‖h w‖ₑ) y]
    simp_rw [hinner]
    rw [lintegral_mul_const'' _ hk_int.aestronglyMeasurable.enorm]
    exact ENNReal.mul_lt_top hk_int.2 hh_int.2
  have hg_int : Integrable g volume:= hprod_int.integral_prod_left
  have hh_cont : Continuous h:= by
    have heq : h = fun u => ∫ y : Space n,(P3A.q_46 n δ (u - y) : ℂ) * f y:= by
      ext u; unfold h P3A.q_54
      have hmp : MeasurePreserving (fun y : Space n => u - y) volume volume :=
        Measure.measurePreserving_sub_left volume u
      rw [← hmp.integral_comp (MeasurableEquiv.subLeft u).measurableEmbedding
        (fun w => (P3A.q_46 n δ w : ℂ) * f (u - w))]
      refine integral_congr_ae (Eventually.of_forall fun y => by simp)
    rw [heq]
    refine continuous_of_dominated
      (bound:= fun y => δ ^ (-(n : ℤ)) * ‖f y‖) ?_ ?_ (hf.norm.const_mul _) ?_
    · intro u
      exact ((continuous_ofReal.comp ((P3A.q_48 δ).comp
        (continuous_const.sub continuous_id))).aestronglyMeasurable).mul hf.aestronglyMeasurable
    · intro u
      refine Eventually.of_forall fun y => ?_
      rw [norm_mul,norm_real,norm_eq_abs,abs_of_pos (P3A.q_47 hδ _)]
      refine mul_le_mul_of_nonneg_right ?_ (norm_nonneg _)
      unfold P3A.q_46
      exact mul_le_of_le_one_right (by positivity) (exp_le_one_iff.mpr (neg_nonpos.mpr (by positivity)))
    · refine Eventually.of_forall fun y => ?_
      exact (continuous_ofReal.comp ((P3A.q_48 δ).comp
        (continuous_id.sub continuous_const))).mul continuous_const
  have hh_bdd : ∀ w : Space n, ‖h w‖ ≤ δ ^ (-(n : ℤ)) * ∫ z : Space n, ‖f z‖ := by
    intro w
    calc ‖h w‖ ≤ ∫ y : Space n, ‖(P3A.q_46 n δ y : ℂ) * f (w - y)‖ :=
          norm_integral_le_integral_norm _
      _ ≤ ∫ y : Space n, δ ^ (-(n : ℤ)) * ‖f (w - y)‖ := by
          refine integral_mono_of_nonneg (Eventually.of_forall fun _ => norm_nonneg _)
            ((hf.norm.comp_sub_left w).const_mul _) (Eventually.of_forall fun y => ?_)
          dsimp only
          rw [norm_mul,norm_real,norm_eq_abs,abs_of_pos (P3A.q_47 hδ y)]
          refine mul_le_mul_of_nonneg_right ?_ (norm_nonneg _)
          unfold P3A.q_46
          exact mul_le_of_le_one_right (by positivity) (exp_le_one_iff.mpr (neg_nonpos.mpr (by positivity)))
      _ = δ ^ (-(n : ℤ)) * ∫ z : Space n, ‖f z‖ := by
          rw [integral_const_mul,integral_sub_left_eq_self (fun z => ‖f z‖) volume w]
  have hg_cont : Continuous g:= by
    refine continuous_of_dominated
      (bound:= fun y => ‖k y‖ * (δ ^ (-(n : ℤ)) * ∫ z : Space n, ‖f z‖)) ?_ ?_ (hk_int.norm.mul_const _) ?_
    · intro u
      exact hk_int.aestronglyMeasurable.mul (hh_cont.comp (continuous_const.sub continuous_id)).aestronglyMeasurable
    · intro u
      exact Eventually.of_forall fun y => by
        rw [norm_mul]; exact mul_le_mul_of_nonneg_left (hh_bdd _) (norm_nonneg _)
    · exact Eventually.of_forall fun y => continuous_const.mul (hh_cont.comp (continuous_id.sub continuous_const))
  have hg_fourier : ∀ ξ : Space n, 𝓕 g ξ =
      P1.q_9 (α + (n : ℂ) / 2) (t * ‖ξ‖) *
        (exp (-(π * δ ^ 2 * ‖ξ‖ ^ 2)) : ℂ) * 𝓕 f ξ := by
    intro ξ
    rw [mul_assoc, ← hk_fourier ξ, ← P3A.q_56 hδ hf ξ]
    rw [fourier_eq,fourier_eq,fourier_eq]
    have hprod2 : Integrable (Function.uncurry fun (u y : Space n) => 𝐞 (-inner ℝ u ξ) • (k y * h (u - y)))
        (volume.prod volume):= by
      refine hprod_int.norm.mono' ?_ (Eventually.of_forall fun ⟨u,y⟩ => by
        dsimp only [Function.uncurry]; rw [smul_def,smul_eq_mul,norm_mul,norm_coe,one_mul])
      exact ((continuous_fourierChar.comp (continuous_neg.comp
        ((continuous_fst : Continuous (Prod.fst : Space n × Space n → Space n)).inner continuous_const))).aestronglyMeasurable).smul
        hprod_int.aestronglyMeasurable
    have h1 : ∫ u : Space n, 𝐞 (-inner ℝ u ξ) • g u =
        ∫ u : Space n, ∫ y : Space n, 𝐞 (-inner ℝ u ξ) • (k y * h (u - y)):= by
      refine integral_congr_ae (Eventually.of_forall fun u => ?_)
      dsimp only [g]; rw [smul_def,smul_eq_mul, ← integral_const_mul]
      refine integral_congr_ae (Eventually.of_forall fun y => by dsimp only; rw [smul_def,smul_eq_mul])
    rw [h1,integral_integral_swap hprod2]
    have hshift : ∀ y : Space n,
        ∫ u : Space n, 𝐞 (-inner ℝ u ξ) • (k y * h (u - y)) =
        (𝐞 (-inner ℝ y ξ) • k y) * ∫ w : Space n, 𝐞 (-inner ℝ w ξ) • h w:= by
      intro y
      rw [← integral_add_right_eq_self
        (fun u : Space n => 𝐞 (-inner ℝ u ξ) • (k y * h (u - y))) y]
      simp only [add_sub_cancel_right]
      rw [← integral_const_mul]
      refine integral_congr_ae (Eventually.of_forall fun w => ?_)
      simp only [smul_def,smul_eq_mul,Real.fourierChar_apply,inner_add_left,neg_add]
      have hexp : Complex.exp (((2 * π * (-inner ℝ w ξ + -inner ℝ y ξ) : ℝ) : ℂ) * Complex.I) =
          Complex.exp (((2 * π * -inner ℝ y ξ : ℝ) : ℂ) * Complex.I) *
          Complex.exp (((2 * π * -inner ℝ w ξ : ℝ) : ℂ) * Complex.I):= by
        rw [← Complex.exp_add]; congr 1; push_cast; ring
      rw [hexp]; ring
    simp_rw [hshift]
    rw [integral_mul_const]
  have hFg_int : Integrable (𝓕 g) volume:= by
    have ha12 : 1 / 2 < (α + (n : ℂ) / 2).re:= by simp; linarith [Nat.cast_nonneg (α := ℝ) n]
    have hgauss_int : Integrable (fun ξ : Space n => exp (-(π * δ ^ 2 * ‖ξ‖ ^ 2))) volume:= by
      have h1:= (P3A.q_50 n).comp_smul hδ.ne'
      refine h1.congr (Eventually.of_forall fun ξ => ?_)
      dsimp only
      rw [norm_smul,norm_eq_abs,abs_of_pos hδ,mul_pow]; congr 1; ring
    let M : ℝ:= (‖(α + (n : ℂ) / 2) - 1 / 2‖ / ((α + (n : ℂ) / 2).re - 1 / 2)) * (∫ z : Space n, ‖f z‖)
    refine (hgauss_int.const_mul M).mono' ?_ (Eventually.of_forall fun ξ => ?_)
    · exact (VectorFourier.fourierIntegral_continuous continuous_fourierChar
        (continuous_inner (𝕜 := ℝ)) hg_int).aestronglyMeasurable
    · rw [hg_fourier ξ,norm_mul,norm_mul,norm_real,norm_eq_abs,abs_of_pos (exp_pos _)]
      have hc:= P1.q_18 ha12 (t * ‖ξ‖)
      have hf_bd : ‖𝓕 f ξ‖ ≤ ∫ z : Space n, ‖f z‖ := by
        rw [fourier_eq]
        refine (norm_integral_le_integral_norm _).trans_eq (integral_congr_ae (Eventually.of_forall fun z => ?_))
        dsimp only
        rw [smul_def,smul_eq_mul,norm_mul,norm_coe,one_mul]
      calc ‖P1.q_9 (α + (n : ℂ) / 2) (t * ‖ξ‖)‖ *
            exp (-(π * δ ^ 2 * ‖ξ‖ ^ 2)) * ‖𝓕 f ξ‖
          ≤ (‖(α + (n : ℂ) / 2) - 1 / 2‖ / ((α + (n : ℂ) / 2).re - 1 / 2)) *
              exp (-(π * δ ^ 2 * ‖ξ‖ ^ 2)) * (∫ z : Space n, ‖f z‖):= by
            have:= exp_pos (-(π * δ ^ 2 * ‖ξ‖ ^ 2))
            have : 0 ≤ ‖(α + (n : ℂ) / 2) - 1 / 2‖ / ((α + (n : ℂ) / 2).re - 1 / 2):= by
              exact div_nonneg (norm_nonneg _) (by linarith)
            gcongr
        _ = M * exp (-(π * δ ^ 2 * ‖ξ‖ ^ 2)):= by dsimp [M]; ring
  have hinv:= congrFun (hg_cont.fourierInv_fourier_eq hg_int hFg_int) x
  have hmoll_eq : q_60 n α δ t f x = 𝓕⁻ (𝓕 g) x:= by
    unfold q_60
    rw [Real.fourierInv_eq]
    refine integral_congr_ae (Eventually.of_forall fun ξ => ?_)
    dsimp only
    rw [hg_fourier ξ]
  rw [hmoll_eq,hinv]
  dsimp only [g]
  have hsc:= Measure.integral_comp_smul_of_nonneg volume (fun y : Space n => k y * h (x - y)) t (hR:= ht.le)
  rw [finrank_euclideanSpace_fin,Complex.real_smul] at hsc
  have hpull : ∫ y : Space n,k y * h (x - y) =
      ((t ^ n : ℝ) : ℂ) * ∫ z : Space n,k (t • z) * h (x - t • z):= by
    rw [hsc, ← mul_assoc, ← Complex.ofReal_mul,mul_inv_cancel₀ (pow_pos ht n).ne',
      Complex.ofReal_one,one_mul]
  rw [hpull]
  have hpt : ∀ z : Space n,k (t • z) * h (x - t • z) =
      (cα * ((t ^ (-(n : ℤ)) : ℝ) : ℂ)) *
        (ball (0 : Space n) 1).indicator (fun z => ((1 - ‖z‖ ^ 2 : ℝ) : ℂ) ^ (α - 1) * h (x - t • z)) z:= by
    intro z
    dsimp only [k]
    have hmem : t • z ∈ ball (0 : Space n) t ↔ z ∈ ball (0 : Space n) 1:= by
      simp only [mem_ball,dist_zero_right,norm_smul,norm_eq_abs,abs_of_pos ht,
        mul_lt_iff_lt_one_right ht]
    by_cases hz : z ∈ ball (0 : Space n) 1
    · rw [indicator_of_mem (hmem.mpr hz),indicator_of_mem hz,inv_smul_smul₀ ht.ne']; ring
    · rw [indicator_of_notMem (mt hmem.mp hz),indicator_of_notMem hz]; ring
  simp_rw [hpt]
  rw [integral_const_mul,integral_indicator isOpen_ball.measurableSet, ← mul_assoc,
    mul_left_comm ((t ^ n : ℝ) : ℂ), ← Complex.ofReal_mul,
    show (t ^ n : ℝ) * t ^ (-(n : ℤ)) = 1 by rw [← zpow_natCast t n, ← zpow_add₀ ht.ne',add_neg_cancel,zpow_zero],
    Complex.ofReal_one,mul_one]
lemma q_71 (n : ℕ) (hn : 2 ≤ n) {σ p₀ : ℝ} (hσ : 1 < σ) (hp₀ : 1 < p₀) :
    ∃ C : ℝ,0 < C ∧ ∀ (α : ℂ), α.re = σ → ∀ (δ : ℝ),0 < δ →
      ∀ (f : Space n → ℂ),Integrable f volume →
        ∫⁻ x : Space n,(⨆ t : {t : ℝ // 0 < t},ofReal ‖q_60 n α δ t.val f x‖) ^ p₀ ≤
          ofReal ((C * (1 + |α.im|) ^ n) ^ p₀) * ∫⁻ x : Space n,ofReal (‖f x‖ ^ p₀):= by
  obtain ⟨Cg,hCg,hGam⟩:= P1.q_15 n (α := (σ : ℂ)) (by simpa using (by linarith : 0 < σ))
  let Chl : ℝ:= (2 : ℝ) ^ p₀ * (4 : ℝ) ^ n * p₀ / (p₀ - 1)
  have hChl : 0 < Chl:= div_pos (mul_pos (mul_pos (rpow_pos_of_pos two_pos p₀) (pow_pos (by norm_num) n)) (by linarith)) (by linarith)
  let v1 : ℝ:= (volume (ball (0 : Space n) 1)).toReal
  have hv1_pos : 0 < v1:= ENNReal.toReal_pos (Metric.measure_ball_pos volume 0 one_pos).ne' (measure_ball_lt_top).ne
  have hp₀_pos : 0 < p₀ := by linarith
  let C : ℝ:= (Cg * v1 / π ^ ((n : ℝ) / 2)) * Chl ^ (1 / p₀)
  have hC_pos : 0 < C:= by dsimp [C]; positivity
  refine ⟨C,hC_pos,fun α hre δ hδ f hf => ?_⟩
  have hα : 1 < α.re:= by linarith
  let A : ℝ:= Cg * v1 / π ^ ((n : ℝ) / 2) * (1 + |α.im|) ^ n
  have hA_pos : 0 < A:= by dsimp [A]; positivity
  have hpt : ∀ x : Space n,
      ⨆ t : {t : ℝ // 0 < t},ofReal ‖q_60 n α δ t.val f x‖ ≤
        ofReal A * P2.q_31 (fun w => ofReal ‖P3A.q_54 n δ f w‖) x:= by
    intro x
    refine iSup_le fun ⟨t,ht⟩ => ?_
    rw [q_70 hn hα hδ ht hf x,norm_mul,norm_div,norm_mul]
    have hpi_norm : ‖(π : ℂ) ^ ((n : ℂ) / 2)‖ = π ^ ((n : ℝ) / 2):= by
      rw [norm_cpow_eq_rpow_re_of_pos pi_pos]; simp
    have hgam_le : ‖Complex.Gamma (α + (n : ℂ) / 2)‖ / (‖(π : ℂ) ^ ((n : ℂ) / 2)‖ * ‖Complex.Gamma α‖) ≤
        Cg * (1 + |α.im|) ^ n / π ^ ((n : ℝ) / 2):= by
      rw [hpi_norm,div_mul_eq_div_div,div_right_comm]
      have hα_eq : α = (((σ : ℂ)).re : ℂ) + (α.im : ℂ) * Complex.I:= by
        apply Complex.ext <;> simp [hre]
      have h1:= hGam α.im
      rw [← hα_eq,norm_div] at h1
      push_cast at h1
      exact div_le_div_of_nonneg_right h1 (by positivity)
    have hball_le : ofReal ‖∫ y in ball (0 : Space n) 1,
          ((1 - ‖y‖ ^ 2 : ℝ) : ℂ) ^ (α - 1) * P3A.q_54 n δ f (x - t • y)‖ ≤
        ofReal v1 * P2.q_29 (fun w => ofReal ‖P3A.q_54 n δ f w‖) x t:= by
      have hInt : IntegrableOn (fun y : Space n =>
          ‖P3A.q_54 n δ f (x - t • y)‖) (ball (0 : Space n) 1) volume:= by
        have hg:= (P3A.q_55 hδ hf).norm
        have hcomp : Integrable (fun y : Space n => ‖P3A.q_54 n δ f (x - t • y)‖) volume:= by
          refine (hg.comp_sub_left x).comp_smul ht.ne'
        exact hcomp.integrableOn
      have hnorm_le : ‖∫ y in ball (0 : Space n) 1,
            ((1 - ‖y‖ ^ 2 : ℝ) : ℂ) ^ (α - 1) * P3A.q_54 n δ f (x - t • y)‖ ≤
          ∫ y in ball (0 : Space n) 1, ‖P3A.q_54 n δ f (x - t • y)‖ := by
        refine (norm_integral_le_integral_norm _).trans ?_
        refine setIntegral_mono_on ?_ hInt isOpen_ball.measurableSet fun y hy => ?_
        · refine hInt.mono' ?_ ?_
          · exact ((((continuous_ofReal.comp (continuous_const.sub (continuous_norm.pow 2))).measurable.pow_const (α - 1)).aestronglyMeasurable.mul
              ((((P3A.q_55 hδ hf).comp_sub_left x).comp_smul ht.ne').aestronglyMeasurable)).norm).restrict
          · filter_upwards [ae_restrict_mem isOpen_ball.measurableSet] with y hy
            rw [norm_norm,norm_mul]
            have hy1 : 0 < 1 - ‖y‖ ^ 2:= by rw [mem_ball,dist_zero_right] at hy; nlinarith [norm_nonneg y]
            rw [norm_cpow_eq_rpow_re_of_pos hy1,show (α - 1).re = α.re - 1 by simp]
            exact mul_le_of_le_one_left (norm_nonneg _) (rpow_le_one hy1.le (by linarith [sq_nonneg ‖y‖]) (by linarith))
        · rw [norm_mul]
          have hy1 : 0 < 1 - ‖y‖ ^ 2:= by rw [mem_ball,dist_zero_right] at hy; nlinarith [norm_nonneg y]
          rw [norm_cpow_eq_rpow_re_of_pos hy1,show (α - 1).re = α.re - 1 by simp]
          exact mul_le_of_le_one_left (norm_nonneg _) (rpow_le_one hy1.le (by linarith [sq_nonneg ‖y‖]) (by linarith))
      have hlin_eq : ofReal (∫ y in ball (0 : Space n) 1, ‖P3A.q_54 n δ f (x - t • y)‖) =
          ∫⁻ y in ball (0 : Space n) 1,ofReal ‖P3A.q_54 n δ f (x - t • y)‖ :=
        ofReal_integral_eq_lintegral_ofReal hInt (Eventually.of_forall fun _ => norm_nonneg _)
      have hsc_ball : ∫⁻ y in ball (0 : Space n) 1,ofReal ‖P3A.q_54 n δ f (x - t • y)‖ =
          ofReal (t ^ (-(n : ℤ))) * ∫⁻ w in ball x t,ofReal ‖P3A.q_54 n δ f w‖ := by
        have hmap:= Measure.map_addHaar_smul (μ := (volume : Measure (Space n))) ht.ne'
        rw [finrank_euclideanSpace_fin,abs_of_pos (inv_pos.mpr (pow_pos ht n))] at hmap
        have hch1 : ∫⁻ u in ball (0 : Space n) t,ofReal ‖P3A.q_54 n δ f (x - u)‖ =
            ofReal (t ^ n) * ∫⁻ y in ball (0 : Space n) 1,
              ofReal ‖P3A.q_54 n δ f (x - t • y)‖ := by
          have h1 : ∫⁻ u,(ball (0 : Space n) t).indicator
              (fun u => ofReal ‖P3A.q_54 n δ f (x - u)‖) u
              ∂(Measure.map (fun y : Space n => t • y) volume) =
              ∫⁻ y,(ball (0 : Space n) 1).indicator
                (fun y => ofReal ‖P3A.q_54 n δ f (x - t • y)‖) y:= by
            change ∫⁻ u,(ball (0 : Space n) t).indicator
                (fun u => ofReal ‖P3A.q_54 n δ f (x - u)‖) u
                ∂(Measure.map (MeasurableEquiv.smul₀ t ht.ne') volume) = _
            rw [lintegral_map_equiv _ (MeasurableEquiv.smul₀ t ht.ne')]
            refine lintegral_congr fun y => ?_
            simp only [MeasurableEquiv.coe_smul₀]
            have hmem : t • y ∈ ball (0 : Space n) t ↔ y ∈ ball (0 : Space n) 1:= by
              simp only [mem_ball,dist_zero_right,norm_smul,norm_eq_abs,abs_of_pos ht,
                mul_lt_iff_lt_one_right ht]
            by_cases hy : y ∈ ball (0 : Space n) 1
            · rw [indicator_of_mem (hmem.mpr hy),indicator_of_mem hy]
            · rw [indicator_of_notMem (mt hmem.mp hy),indicator_of_notMem hy]
          rw [hmap,lintegral_smul_measure,smul_eq_mul,
            lintegral_indicator isOpen_ball.measurableSet,
            lintegral_indicator isOpen_ball.measurableSet] at h1
          rw [← h1, ← mul_assoc, ← ofReal_mul (pow_pos ht n).le,
            mul_inv_cancel₀ (pow_pos ht n).ne',ofReal_one,one_mul]
        have hmp_sub : MeasurePreserving (fun u : Space n => x - u) volume volume :=
          Measure.measurePreserving_sub_left volume x
        have hpre : (fun u : Space n => x - u) ⁻¹' ball x t = ball 0 t:= by
          ext u; simp [mem_ball,dist_eq_norm]
        have hch2 : ∫⁻ u in ball (0 : Space n) t,ofReal ‖P3A.q_54 n δ f (x - u)‖ =
            ∫⁻ w in ball x t,ofReal ‖P3A.q_54 n δ f w‖ := by
          rw [← hpre]
          exact hmp_sub.setLIntegral_comp_preimage_emb (MeasurableEquiv.subLeft x).measurableEmbedding
            (fun w => ofReal ‖P3A.q_54 n δ f w‖) (ball x t)
        rw [← hch2,hch1, ← mul_assoc, ← ofReal_mul (by positivity),
          show t ^ (-(n : ℤ)) * t ^ n = 1 by rw [← zpow_natCast t n, ← zpow_add₀ ht.ne',neg_add_cancel,zpow_zero],
          ofReal_one,one_mul]
      have hvol : volume (ball x t) = ofReal (t ^ n * v1):= by
        have hsc:= P2.q_26 (0 : Space n) (r:= 1) ht
        rw [mul_one] at hsc
        rw [Measure.addHaar_ball_center volume x t,hsc,
          ofReal_mul (by positivity),ENNReal.ofReal_toReal (measure_ball_lt_top).ne]
      have hne0 : volume (ball x t) ≠ 0:= (Metric.measure_ball_pos volume x ht).ne'
      have hnetop : volume (ball x t) ≠ ⊤ := (measure_ball_lt_top).ne
      have havg_eq : ∫⁻ w in ball x t,ofReal ‖P3A.q_54 n δ f w‖ =
          volume (ball x t) * P2.q_29 (fun w => ofReal ‖P3A.q_54 n δ f w‖) x t:= by
        unfold P2.q_29
        rw [← mul_assoc,ENNReal.mul_inv_cancel hne0 hnetop,one_mul]
      calc ofReal ‖∫ y in ball (0 : Space n) 1,
              ((1 - ‖y‖ ^ 2 : ℝ) : ℂ) ^ (α - 1) * P3A.q_54 n δ f (x - t • y)‖
          ≤ ofReal (∫ y in ball (0 : Space n) 1, ‖P3A.q_54 n δ f (x - t • y)‖) :=
            ofReal_le_ofReal hnorm_le
        _ = ofReal (t ^ (-(n : ℤ))) *
              (volume (ball x t) * P2.q_29 (fun w => ofReal ‖P3A.q_54 n δ f w‖) x t):= by
            rw [hlin_eq,hsc_ball,havg_eq]
        _ = ofReal v1 * P2.q_29 (fun w => ofReal ‖P3A.q_54 n δ f w‖) x t:= by
            rw [hvol, ← mul_assoc, ← ofReal_mul (by positivity)]
            congr 2
            rw [← mul_assoc, ← zpow_natCast t n, ← zpow_add₀ ht.ne',neg_add_cancel,zpow_zero,one_mul]
    calc ofReal (‖Complex.Gamma (α + (n : ℂ) / 2)‖ / (‖(π : ℂ) ^ ((n : ℂ) / 2)‖ * ‖Complex.Gamma α‖) *
            ‖∫ y in ball (0 : Space n) 1,((1 - ‖y‖ ^ 2 : ℝ) : ℂ) ^ (α - 1) * P3A.q_54 n δ f (x - t • y)‖)
        = ofReal (‖Complex.Gamma (α + (n : ℂ) / 2)‖ / (‖(π : ℂ) ^ ((n : ℂ) / 2)‖ * ‖Complex.Gamma α‖)) *
          ofReal ‖∫ y in ball (0 : Space n) 1,((1 - ‖y‖ ^ 2 : ℝ) : ℂ) ^ (α - 1) * P3A.q_54 n δ f (x - t • y)‖ :=
          ofReal_mul (by positivity)
      _ ≤ ofReal (Cg * (1 + |α.im|) ^ n / π ^ ((n : ℝ) / 2)) *
          (ofReal v1 * P2.q_29 (fun w => ofReal ‖P3A.q_54 n δ f w‖) x t) :=
          mul_le_mul (ofReal_le_ofReal hgam_le) hball_le zero_le zero_le
      _ ≤ ofReal A * P2.q_31 (fun w => ofReal ‖P3A.q_54 n δ f w‖) x:= by
          rw [← mul_assoc, ← ofReal_mul (by positivity),
            show Cg * (1 + |α.im|) ^ n / π ^ ((n : ℝ) / 2) * v1 = A by dsimp [A]; ring]
          exact mul_le_mul_of_nonneg_left
            (le_iSup (fun ρ : {ρ : ℝ // 0 < ρ} =>
              P2.q_29 (fun w => ofReal ‖P3A.q_54 n δ f w‖) x ρ.val) ⟨t,ht⟩) zero_le
  have hpow : ∀ x : Space n,
      (⨆ t : {t : ℝ // 0 < t},ofReal ‖q_60 n α δ t.val f x‖) ^ p₀ ≤
        ofReal (A ^ p₀) *
          (P2.q_31 (fun w => ofReal ‖P3A.q_54 n δ f w‖) x) ^ p₀ := fun x => by
    calc _ ≤ (ofReal A * P2.q_31 (fun w => ofReal ‖P3A.q_54 n δ f w‖) x) ^ p₀ :=
          rpow_le_rpow (hpt x) hp₀_pos.le
      _ = (ofReal A) ^ p₀ * (P2.q_31 (fun w => ofReal ‖P3A.q_54 n δ f w‖) x) ^ p₀ :=
          ENNReal.mul_rpow_of_nonneg _ _ hp₀_pos.le
      _ = ofReal (A ^ p₀) * (P2.q_31 (fun w => ofReal ‖P3A.q_54 n δ f w‖) x) ^ p₀ := by
          rw [ofReal_rpow_of_nonneg hA_pos.le hp₀_pos.le]
  have hgc_am : AEMeasurable (fun w : Space n => ofReal ‖P3A.q_54 n δ f w‖) volume :=
    (ENNReal.continuous_ofReal.comp continuous_norm).measurable.comp_aemeasurable
      (P3A.q_55 hδ hf).aestronglyMeasurable.aemeasurable
  have hHL:= P2.q_42 (n:= n) hp₀ hgc_am
  have hHL_rhs : ∫⁻ x : Space n,(ofReal ‖P3A.q_54 n δ f x‖) ^ p₀ =
      ∫⁻ x : Space n,ofReal (‖P3A.q_54 n δ f x‖ ^ p₀) :=
    lintegral_congr fun x => ofReal_rpow_of_nonneg (norm_nonneg _) hp₀_pos.le
  rw [hHL_rhs] at hHL
  calc ∫⁻ x : Space n,(⨆ t : {t : ℝ // 0 < t},ofReal ‖q_60 n α δ t.val f x‖) ^ p₀
      ≤ ∫⁻ x : Space n,ofReal (A ^ p₀) *
          (P2.q_31 (fun w => ofReal ‖P3A.q_54 n δ f w‖) x) ^ p₀ :=
        lintegral_mono hpow
    _ = ofReal (A ^ p₀) *
          ∫⁻ x : Space n,(P2.q_31 (fun w => ofReal ‖P3A.q_54 n δ f w‖) x) ^ p₀ :=
        lintegral_const_mul' _ _ ofReal_ne_top
    _ ≤ ofReal (A ^ p₀) * (ofReal Chl *
          ∫⁻ x : Space n,ofReal (‖P3A.q_54 n δ f x‖ ^ p₀)) :=
        mul_le_mul_of_nonneg_left hHL zero_le
    _ ≤ ofReal (A ^ p₀) * (ofReal Chl * ∫⁻ x : Space n,ofReal (‖f x‖ ^ p₀)) :=
        mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left
          (P3A.q_57 hδ hp₀.le hf.aestronglyMeasurable) zero_le) zero_le
    _ = ofReal ((C * (1 + |α.im|) ^ n) ^ p₀) * ∫⁻ x : Space n,ofReal (‖f x‖ ^ p₀):= by
        rw [← mul_assoc, ← ofReal_mul (rpow_pos_of_pos hA_pos _).le]
        congr 2
        have hChl_eq : Chl = (Chl ^ (1 / p₀)) ^ p₀ := by
          rw [← rpow_mul hChl.le,one_div_mul_cancel hp₀_pos.ne',rpow_one]
        rw [hChl_eq, ← Real.mul_rpow hA_pos.le (rpow_pos_of_pos hChl _).le]
        congr 1; dsimp [A,C]; ring
end P3B
namespace P3C
abbrev Space (n : ℕ):= EuclideanSpace ℝ (Fin n)
lemma q_72 : (2 : ℝ).HolderConjugate 2:= by
  refine Real.holderConjugate_iff.mpr ⟨one_lt_two,by norm_num⟩
lemma q_73 {α : Type*} [MeasurableSpace α] {μ : Measure α}
    {f g : α → ℝ≥0∞} (hf : AEMeasurable f μ) (hg : AEMeasurable g μ) :
    (∫⁻ x,(f x + g x) ^ (2 : ℝ) ∂μ) ^ (1 / 2 : ℝ) ≤
      (∫⁻ x,(f x) ^ (2 : ℝ) ∂μ) ^ (1 / 2 : ℝ) + (∫⁻ x,(g x) ^ (2 : ℝ) ∂μ) ^ (1 / 2 : ℝ):= by
  have hsq : ∀ x,(f x + g x) ^ (2 : ℝ) = (f x) ^ (2 : ℝ) + 2 * (f x * g x) + (g x) ^ (2 : ℝ):= fun x => by
    have h2 : ∀ a : ℝ≥0∞,a ^ (2 : ℝ) = a * a:= fun a => by
      rw [show (2 : ℝ) = ((2 : ℕ) : ℝ) by norm_num,ENNReal.rpow_natCast,sq]
    rw [h2,h2,h2]; ring
  have hcs : ∫⁻ x,f x * g x ∂μ ≤
      (∫⁻ x,(f x) ^ (2 : ℝ) ∂μ) ^ (1 / 2 : ℝ) * (∫⁻ x,(g x) ^ (2 : ℝ) ∂μ) ^ (1 / 2 : ℝ) :=
    ENNReal.lintegral_mul_le_Lp_mul_Lq μ q_72 hf hg
  have hexp : ∫⁻ x,(f x + g x) ^ (2 : ℝ) ∂μ ≤
      ((∫⁻ x,(f x) ^ (2 : ℝ) ∂μ) ^ (1 / 2 : ℝ) + (∫⁻ x,(g x) ^ (2 : ℝ) ∂μ) ^ (1 / 2 : ℝ)) ^ (2 : ℝ):= by
    simp_rw [hsq]
    have h1_am : AEMeasurable (fun x => (f x) ^ (2 : ℝ) + 2 * (f x * g x)) μ :=
      (hf.pow_const 2).add ((hf.mul hg).const_mul 2)
    have h2_am : AEMeasurable (fun x => (f x) ^ (2 : ℝ)) μ := hf.pow_const 2
    rw [lintegral_add_left' h1_am,lintegral_add_left' h2_am,
      lintegral_const_mul' 2 _ (by norm_num)]
    set A:= (∫⁻ x,(f x) ^ (2 : ℝ) ∂μ) ^ (1 / 2 : ℝ)
    set B:= (∫⁻ x,(g x) ^ (2 : ℝ) ∂μ) ^ (1 / 2 : ℝ)
    have hA : A ^ (2 : ℝ) = ∫⁻ x,(f x) ^ (2 : ℝ) ∂μ := by
      dsimp [A]; rw [← ENNReal.rpow_mul,one_div_mul_cancel (by norm_num : (2 : ℝ) ≠ 0),ENNReal.rpow_one]
    have hB : B ^ (2 : ℝ) = ∫⁻ x,(g x) ^ (2 : ℝ) ∂μ := by
      dsimp [B]; rw [← ENNReal.rpow_mul,one_div_mul_cancel (by norm_num : (2 : ℝ) ≠ 0),ENNReal.rpow_one]
    have hAB : (A + B) ^ (2 : ℝ) = A ^ (2 : ℝ) + 2 * (A * B) + B ^ (2 : ℝ):= by
      have h2 : ∀ a : ℝ≥0∞,a ^ (2 : ℝ) = a * a:= fun a => by
        rw [show (2 : ℝ) = ((2 : ℕ) : ℝ) by norm_num,ENNReal.rpow_natCast,sq]
      rw [h2,h2,h2]; ring
    rw [hAB,hA,hB]
    exact add_le_add (add_le_add le_rfl (mul_le_mul_of_nonneg_left hcs zero_le)) le_rfl
  calc (∫⁻ x,(f x + g x) ^ (2 : ℝ) ∂μ) ^ (1 / 2 : ℝ)
      ≤ (((∫⁻ x,(f x) ^ (2 : ℝ) ∂μ) ^ (1 / 2 : ℝ) + (∫⁻ x,(g x) ^ (2 : ℝ) ∂μ) ^ (1 / 2 : ℝ)) ^ (2 : ℝ)) ^ (1 / 2 : ℝ) :=
        rpow_le_rpow hexp (by norm_num)
    _ = (∫⁻ x,(f x) ^ (2 : ℝ) ∂μ) ^ (1 / 2 : ℝ) + (∫⁻ x,(g x) ^ (2 : ℝ) ∂μ) ^ (1 / 2 : ℝ):= by
        rw [← ENNReal.rpow_mul,mul_one_div_cancel (by norm_num : (2 : ℝ) ≠ 0),ENNReal.rpow_one]
lemma q_74 {α : Type*} [MeasurableSpace α] {μ : Measure α}
    (F : ℕ → α → ℝ≥0∞) (hF : ∀ j,AEMeasurable (F j) μ) :
    (∫⁻ x,(∑' j : ℕ,F j x) ^ (2 : ℝ) ∂μ) ^ (1 / 2 : ℝ) ≤
      ∑' j : ℕ,(∫⁻ x,(F j x) ^ (2 : ℝ) ∂μ) ^ (1 / 2 : ℝ):= by
  have hfin : ∀ N : ℕ,(∫⁻ x,(∑ j ∈ Finset.range N,F j x) ^ (2 : ℝ) ∂μ) ^ (1 / 2 : ℝ) ≤
      ∑ j ∈ Finset.range N,(∫⁻ x,(F j x) ^ (2 : ℝ) ∂μ) ^ (1 / 2 : ℝ):= by
    intro N
    induction N with
    | zero => simp
    | succ k ih =>
      simp_rw [Finset.sum_range_succ]
      have hsum_m : AEMeasurable (fun x => ∑ j ∈ Finset.range k,F j x) μ :=
        Finset.aemeasurable_fun_sum _ fun j _ => hF j
      exact (q_73 hsum_m (hF k)).trans (add_le_add ih le_rfl)
  have hsup_eq : ∀ x,(∑' j : ℕ,F j x) ^ (2 : ℝ) = ⨆ N : ℕ,(∑ j ∈ Finset.range N,F j x) ^ (2 : ℝ):= by
    intro x
    rw [ENNReal.tsum_eq_iSup_nat]
    exact (ENNReal.continuous_rpow_const (y:= 2)).continuousAt.tendsto.comp
      (tendsto_atTop_iSup fun m n hmn => Finset.sum_le_sum_of_subset (Finset.range_mono hmn)) |> fun ht =>
      tendsto_nhds_unique ht (tendsto_atTop_iSup fun m n hmn =>
        rpow_le_rpow (Finset.sum_le_sum_of_subset (Finset.range_mono hmn)) (by norm_num))
  have hmon : Monotone (fun N : ℕ => fun x => (∑ j ∈ Finset.range N,F j x) ^ (2 : ℝ)) :=
    fun m n hmn x => rpow_le_rpow (Finset.sum_le_sum_of_subset (Finset.range_mono hmn)) (by norm_num)
  have hlim : ∫⁻ x,(∑' j : ℕ,F j x) ^ (2 : ℝ) ∂μ =
      ⨆ N : ℕ, ∫⁻ x,(∑ j ∈ Finset.range N,F j x) ^ (2 : ℝ) ∂μ := by
    simp_rw [hsup_eq]
    exact lintegral_iSup' (fun N => (Finset.aemeasurable_fun_sum _ fun j _ => hF j).pow_const 2)
      (Eventually.of_forall fun x m n hmn => hmon hmn x)
  rw [hlim]
  have hrpow_sup : (⨆ N : ℕ, ∫⁻ x,(∑ j ∈ Finset.range N,F j x) ^ (2 : ℝ) ∂μ) ^ (1 / 2 : ℝ) =
      ⨆ N : ℕ,(∫⁻ x,(∑ j ∈ Finset.range N,F j x) ^ (2 : ℝ) ∂μ) ^ (1 / 2 : ℝ):= by
    have hmonI : Monotone (fun N : ℕ => ∫⁻ x,(∑ j ∈ Finset.range N,F j x) ^ (2 : ℝ) ∂μ) :=
      fun m n hmn => lintegral_mono (hmon hmn)
    exact tendsto_nhds_unique
      ((ENNReal.continuous_rpow_const (y:= 1 / 2)).continuousAt.tendsto.comp (tendsto_atTop_iSup hmonI))
      (tendsto_atTop_iSup fun m n hmn => rpow_le_rpow (hmonI hmn) (by norm_num))
  rw [hrpow_sup]
  refine iSup_le fun N => (hfin N).trans ?_
  rw [ENNReal.tsum_eq_iSup_nat]
  exact le_iSup (fun K : ℕ => ∑ j ∈ Finset.range K,(∫⁻ x,(F j x) ^ (2 : ℝ) ∂μ) ^ (1 / 2 : ℝ)) N
lemma q_75 {n : ℕ} {m m' : ℝ → ℂ}
    (hm0 : m 0 = 0)
    (hm_deriv : ∀ r : ℝ,0 ≤ r → HasDerivAt m (m' r) r)
    (hm'_cont : ContinuousOn m' (Ici 0))
    {M0 M1 A B : ℝ} (hM0 : 0 ≤ M0) (hM1 : 0 ≤ M1) (hA : 0 ≤ A) (hB : 0 ≤ B)
    (hm_bd : ∀ r : ℝ,0 ≤ r → ‖m r‖ ≤ M0 ∧ ‖m' r‖ ≤ M1)
    (hA_int : ∫⁻ r in Ioi (0 : ℝ),ofReal (‖m r‖ ^ 2 / r) ≤ ofReal A)
    (hB_int : ∫⁻ r in Ioi (0 : ℝ),ofReal (r * ‖m' r‖ ^ 2) ≤ ofReal B)
    {δ : ℝ} (hδ : 0 < δ) {f : Space n → ℂ} (hf1 : Integrable f volume) (hf2 : MemLp f 2 volume) :
    let u : ℝ → Space n → ℂ:= fun t x =>
      𝓕⁻ (fun ξ : Space n => m (t * ‖ξ‖) * (exp (-(π * δ ^ 2 * ‖ξ‖ ^ 2)) : ℂ) * 𝓕 f ξ) x
    ∫⁻ x : Space n,(⨆ t : {t : ℝ // 0 < t},ofReal ‖u t.val x‖) ^ (2 : ℝ) ≤
      ofReal (2 * √(A * B)) * ∫⁻ x : Space n,ofReal (‖f x‖ ^ (2 : ℝ)):= by
  intro u
  let v : ℝ → Space n → ℂ:= fun t x =>
    𝓕⁻ (fun ξ : Space n => (‖ξ‖ : ℂ) * m' (t * ‖ξ‖) * (exp (-(π * δ ^ 2 * ‖ξ‖ ^ 2)) : ℂ) * 𝓕 f ξ) x
  have hFf_cont : Continuous (𝓕 f) :=
    VectorFourier.fourierIntegral_continuous continuous_fourierChar (continuous_inner (𝕜 := ℝ)) hf1
  have hFf_bd : ∀ ξ : Space n, ‖𝓕 f ξ‖ ≤ ∫ z : Space n, ‖f z‖ := fun ξ => by
    rw [fourier_eq]
    refine (norm_integral_le_integral_norm _).trans_eq (integral_congr_ae (Eventually.of_forall fun z => ?_))
    dsimp only
    rw [smul_def,smul_eq_mul,norm_mul,norm_coe,one_mul]
  let Ff_inf : ℝ:= ∫ z : Space n, ‖f z‖
  have hFf_inf_nn : 0 ≤ Ff_inf:= integral_nonneg fun _ => norm_nonneg _
  have hm_cont : ContinuousOn m (Ici 0):= fun r hr => (hm_deriv r hr).continuousAt.continuousWithinAt
  have hgauss_int : Integrable (fun ξ : Space n => exp (-(π * δ ^ 2 * ‖ξ‖ ^ 2))) volume:= by
    have h1:= (P3A.q_50 n).comp_smul hδ.ne'
    refine h1.congr (Eventually.of_forall fun ξ => ?_)
    dsimp only
    rw [norm_smul,norm_eq_abs,abs_of_pos hδ,mul_pow]; congr 1; ring
  have hgauss_norm_int : Integrable (fun ξ : Space n => ‖ξ‖ * exp (-(π * δ ^ 2 * ‖ξ‖ ^ 2))) volume:= by
    have hhalf_int : Integrable (fun ξ : Space n => exp (-(π * (δ / √2) ^ 2 * ‖ξ‖ ^ 2))) volume:= by
      have hδ2 : 0 < δ / √2:= by positivity
      have h1:= (P3A.q_50 n).comp_smul hδ2.ne'
      refine h1.congr (Eventually.of_forall fun ξ => ?_)
      dsimp only
      rw [norm_smul,norm_eq_abs,abs_of_pos hδ2,mul_pow]; congr 1; ring
    let C1 : ℝ:= (π * δ ^ 2 / 2)⁻¹ + 1
    refine (hhalf_int.const_mul C1).mono' (by fun_prop) (Eventually.of_forall fun ξ => ?_)
    rw [norm_eq_abs,abs_of_nonneg (by positivity)]
    have hsplit : exp (-(π * δ ^ 2 * ‖ξ‖ ^ 2)) =
        exp (-(π * (δ / √2) ^ 2 * ‖ξ‖ ^ 2)) * exp (-(π * (δ / √2) ^ 2 * ‖ξ‖ ^ 2)):= by
      rw [← exp_add]; congr 1; rw [div_pow,Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 2)]; ring
    have hlin_le : ‖ξ‖ * exp (-(π * (δ / √2) ^ 2 * ‖ξ‖ ^ 2)) ≤ C1:= by
      by_cases h1 : ‖ξ‖ ≤ 1
      · calc ‖ξ‖ * exp (-(π * (δ / √2) ^ 2 * ‖ξ‖ ^ 2)) ≤ 1 * 1 :=
              mul_le_mul h1 (exp_le_one_iff.mpr (neg_nonpos.mpr (by positivity))) (by positivity) zero_le_one
          _ ≤ C1:= by dsimp [C1]; linarith [inv_pos.mpr (by positivity : 0 < π * δ ^ 2 / 2)]
      · push Not at h1
        have hsq_ge : ‖ξ‖ ≤ ‖ξ‖ ^ 2:= by nlinarith
        have h1exp:= Real.add_one_le_exp (π * (δ / √2) ^ 2 * ‖ξ‖ ^ 2)
        have hc_eq : π * (δ / √2) ^ 2 = π * δ ^ 2 / 2:= by
          rw [div_pow,Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 2)]; ring
        rw [hc_eq] at h1exp ⊢
        have hinv : exp (-(π * δ ^ 2 / 2 * ‖ξ‖ ^ 2)) ≤ (π * δ ^ 2 / 2 * ‖ξ‖ ^ 2)⁻¹ := by
          rw [exp_neg]; exact inv_anti₀ (by positivity) (by linarith)
        calc ‖ξ‖ * exp (-(π * δ ^ 2 / 2 * ‖ξ‖ ^ 2))
            ≤ ‖ξ‖ ^ 2 * (π * δ ^ 2 / 2 * ‖ξ‖ ^ 2)⁻¹ :=
              mul_le_mul hsq_ge hinv (exp_pos _).le (sq_nonneg _)
          _ = (π * δ ^ 2 / 2)⁻¹ := by
              rw [mul_inv, ← mul_assoc,mul_comm (‖ξ‖ ^ 2),mul_assoc,mul_inv_cancel₀ (by positivity),mul_one]
          _ ≤ C1:= by dsimp [C1]; linarith
    rw [hsplit, ← mul_assoc,mul_comm (‖ξ‖),mul_assoc]
    calc exp (-(π * (δ / √2) ^ 2 * ‖ξ‖ ^ 2)) * (‖ξ‖ * exp (-(π * (δ / √2) ^ 2 * ‖ξ‖ ^ 2)))
        ≤ exp (-(π * (δ / √2) ^ 2 * ‖ξ‖ ^ 2)) * C1 :=
          mul_le_mul_of_nonneg_left hlin_le (exp_pos _).le
      _ = C1 * exp (-(π * (δ / √2) ^ 2 * ‖ξ‖ ^ 2)):= mul_comm _ _
  have hu0 : ∀ x : Space n,u 0 x = 0:= fun x => by
    dsimp only [u]; rw [Real.fourierInv_eq]; simp [hm0]
  have hu_cont : ∀ x : Space n,ContinuousOn (fun s : ℝ => u s x) (Ici 0):= by
    intro x
    have hcont_sub : Continuous (fun s : Ici (0 : ℝ) => u s.val x):= by
      dsimp only [u]
      simp_rw [Real.fourierInv_eq]
      refine continuous_of_dominated
        (bound:= fun ξ => M0 * Ff_inf * exp (-(π * δ ^ 2 * ‖ξ‖ ^ 2))) ?_ ?_ (hgauss_int.const_mul _) ?_
      · intro ⟨s,hs⟩
        have hcomp : Continuous (fun ξ : Space n => m (s * ‖ξ‖)) :=
          hm_cont.comp_continuous (continuous_const.mul continuous_norm) (fun ξ => mul_nonneg hs (norm_nonneg ξ))
        exact ((continuous_fourierChar.comp (continuous_id.inner continuous_const)).smul
          ((hcomp.mul (continuous_ofReal.comp (by fun_prop))).mul hFf_cont)).aestronglyMeasurable
      · intro ⟨s,hs⟩
        refine Eventually.of_forall fun ξ => ?_
        rw [smul_def,smul_eq_mul,norm_mul,norm_coe,one_mul,norm_mul,norm_mul,
          norm_real,norm_eq_abs,abs_of_pos (exp_pos _)]
        have h1:= (hm_bd (s * ‖ξ‖) (mul_nonneg hs (norm_nonneg ξ))).1
        have h2:= hFf_bd ξ
        calc ‖m (s * ‖ξ‖)‖ * exp (-(π * δ ^ 2 * ‖ξ‖ ^ 2)) * ‖𝓕 f ξ‖
            ≤ M0 * exp (-(π * δ ^ 2 * ‖ξ‖ ^ 2)) * Ff_inf:= by
              have:= exp_pos (-(π * δ ^ 2 * ‖ξ‖ ^ 2)); gcongr
          _ = M0 * Ff_inf * exp (-(π * δ ^ 2 * ‖ξ‖ ^ 2)):= by ring
      · refine Eventually.of_forall fun ξ => ?_
        have hcomp : Continuous (fun s : Ici (0 : ℝ) => m (s.val * ‖ξ‖)) :=
          hm_cont.comp_continuous (continuous_subtype_val.mul continuous_const) (fun s => mul_nonneg s.2 (norm_nonneg ξ))
        exact continuous_const.smul ((hcomp.mul continuous_const).mul continuous_const)
    exact continuousOn_iff_continuous_domRestrict.mpr hcont_sub
  have hu_deriv : ∀ x : Space n, ∀ s : ℝ,0 < s → HasDerivAt (fun τ : ℝ => u τ x) (v s x) s:= by
    intro x s hs
    dsimp only [u,v]
    simp_rw [Real.fourierInv_eq]
    let F : ℝ → Space n → ℂ:= fun τ ξ =>
      𝐞 (inner ℝ ξ x) • (m (τ * ‖ξ‖) * (exp (-(π * δ ^ 2 * ‖ξ‖ ^ 2)) : ℂ) * 𝓕 f ξ)
    let F' : ℝ → Space n → ℂ:= fun τ ξ =>
      𝐞 (inner ℝ ξ x) • ((‖ξ‖ : ℂ) * m' (τ * ‖ξ‖) * (exp (-(π * δ ^ 2 * ‖ξ‖ ^ 2)) : ℂ) * 𝓕 f ξ)
    refine (hasDerivAt_integral_of_dominated_loc_of_deriv_le (F:= F) (F' := F') (s:= Ioi (0 : ℝ))
      (isOpen_Ioi.mem_nhds hs) ?_ ?_ ?_ ?_ (hgauss_norm_int.const_mul (M1 * Ff_inf)) ?_).2
    · filter_upwards [isOpen_Ioi.mem_nhds hs] with τ hτ
      have hcomp : Continuous (fun ξ : Space n => m (τ * ‖ξ‖)) :=
        hm_cont.comp_continuous (continuous_const.mul continuous_norm) (fun ξ => mul_nonneg hτ.le (norm_nonneg ξ))
      exact ((continuous_fourierChar.comp (continuous_id.inner continuous_const)).smul
        ((hcomp.mul (continuous_ofReal.comp (by fun_prop))).mul hFf_cont)).aestronglyMeasurable
    · refine (hgauss_int.const_mul (M0 * Ff_inf)).mono' ?_ (Eventually.of_forall fun ξ => ?_)
      · have hcomp : Continuous (fun ξ : Space n => m (s * ‖ξ‖)) :=
          hm_cont.comp_continuous (continuous_const.mul continuous_norm) (fun ξ => mul_nonneg hs.le (norm_nonneg ξ))
        exact ((continuous_fourierChar.comp (continuous_id.inner continuous_const)).smul
          ((hcomp.mul (continuous_ofReal.comp (by fun_prop))).mul hFf_cont)).aestronglyMeasurable
      · dsimp only [F]
        rw [smul_def,smul_eq_mul,norm_mul,norm_coe,one_mul,norm_mul,norm_mul,
          norm_real,norm_eq_abs,abs_of_pos (exp_pos _)]
        have h1:= (hm_bd (s * ‖ξ‖) (mul_nonneg hs.le (norm_nonneg ξ))).1
        have h2:= hFf_bd ξ
        calc ‖m (s * ‖ξ‖)‖ * exp (-(π * δ ^ 2 * ‖ξ‖ ^ 2)) * ‖𝓕 f ξ‖
            ≤ M0 * exp (-(π * δ ^ 2 * ‖ξ‖ ^ 2)) * Ff_inf:= by
              have:= exp_pos (-(π * δ ^ 2 * ‖ξ‖ ^ 2)); gcongr
          _ = M0 * Ff_inf * exp (-(π * δ ^ 2 * ‖ξ‖ ^ 2)):= by ring
    · have hcomp : Continuous (fun ξ : Space n => m' (s * ‖ξ‖)) :=
        hm'_cont.comp_continuous (continuous_const.mul continuous_norm) (fun ξ => mul_nonneg hs.le (norm_nonneg ξ))
      exact ((continuous_fourierChar.comp (continuous_id.inner continuous_const)).smul
        ((((continuous_ofReal.comp continuous_norm).mul hcomp).mul
          (continuous_ofReal.comp (by fun_prop))).mul hFf_cont)).aestronglyMeasurable
    · refine Eventually.of_forall fun ξ τ hτ => ?_
      dsimp only [F']
      rw [smul_def,smul_eq_mul,norm_mul,norm_coe,one_mul,norm_mul,norm_mul,norm_mul,
        norm_real,norm_real,norm_eq_abs,norm_eq_abs,
        abs_of_nonneg (norm_nonneg ξ),abs_of_pos (exp_pos _)]
      have h1:= (hm_bd (τ * ‖ξ‖) (mul_nonneg hτ.le (norm_nonneg ξ))).2
      have h2:= hFf_bd ξ
      calc ‖ξ‖ * ‖m' (τ * ‖ξ‖)‖ * exp (-(π * δ ^ 2 * ‖ξ‖ ^ 2)) * ‖𝓕 f ξ‖
          ≤ ‖ξ‖ * M1 * exp (-(π * δ ^ 2 * ‖ξ‖ ^ 2)) * Ff_inf:= by
            have:= exp_pos (-(π * δ ^ 2 * ‖ξ‖ ^ 2)); gcongr
        _ = M1 * Ff_inf * (‖ξ‖ * exp (-(π * δ ^ 2 * ‖ξ‖ ^ 2))):= by ring
    · refine Eventually.of_forall fun ξ τ hτ => ?_
      have hlin : HasDerivAt (fun y : ℝ => y * ‖ξ‖) ‖ξ‖ τ := by simpa using (hasDerivAt_id τ).mul_const ‖ξ‖
      have hm_d : HasDerivAt (fun y : ℝ => m (y * ‖ξ‖)) ((‖ξ‖ : ℂ) * m' (τ * ‖ξ‖)) τ := by
        have h1:= HasDerivAt.scomp τ (hm_deriv (τ * ‖ξ‖) (mul_nonneg hτ.le (norm_nonneg ξ))) hlin
        exact h1.congr_deriv (by rw [Complex.real_smul])
      have hprod:= (hm_d.mul_const ((exp (-(π * δ ^ 2 * ‖ξ‖ ^ 2)) : ℂ))).mul_const (𝓕 f ξ)
      dsimp only [F,F']
      simp only [smul_def,smul_eq_mul]
      exact hprod.const_mul (𝐞 (inner ℝ ξ x) : ℂ)
  have hv_cont : ∀ x : Space n,ContinuousOn (fun s : ℝ => v s x) (Ici 0):= by
    intro x
    have hcont_sub : Continuous (fun s : Ici (0 : ℝ) => v s.val x):= by
      dsimp only [v]
      simp_rw [Real.fourierInv_eq]
      refine continuous_of_dominated
        (bound:= fun ξ => M1 * Ff_inf * (‖ξ‖ * exp (-(π * δ ^ 2 * ‖ξ‖ ^ 2)))) ?_ ?_
        (hgauss_norm_int.const_mul _) ?_
      · intro ⟨s,hs⟩
        have hcomp : Continuous (fun ξ : Space n => m' (s * ‖ξ‖)) :=
          hm'_cont.comp_continuous (continuous_const.mul continuous_norm) (fun ξ => mul_nonneg hs (norm_nonneg ξ))
        exact ((continuous_fourierChar.comp (continuous_id.inner continuous_const)).smul
          ((((continuous_ofReal.comp continuous_norm).mul hcomp).mul
            (continuous_ofReal.comp (by fun_prop))).mul hFf_cont)).aestronglyMeasurable
      · intro ⟨s,hs⟩
        refine Eventually.of_forall fun ξ => ?_
        rw [smul_def,smul_eq_mul,norm_mul,norm_coe,one_mul,norm_mul,norm_mul,norm_mul,
          norm_real,norm_real,norm_eq_abs,norm_eq_abs,
          abs_of_nonneg (norm_nonneg ξ),abs_of_pos (exp_pos _)]
        have h1:= (hm_bd (s * ‖ξ‖) (mul_nonneg hs (norm_nonneg ξ))).2
        have h2:= hFf_bd ξ
        calc ‖ξ‖ * ‖m' (s * ‖ξ‖)‖ * exp (-(π * δ ^ 2 * ‖ξ‖ ^ 2)) * ‖𝓕 f ξ‖
            ≤ ‖ξ‖ * M1 * exp (-(π * δ ^ 2 * ‖ξ‖ ^ 2)) * Ff_inf:= by
              have:= exp_pos (-(π * δ ^ 2 * ‖ξ‖ ^ 2)); gcongr
          _ = M1 * Ff_inf * (‖ξ‖ * exp (-(π * δ ^ 2 * ‖ξ‖ ^ 2))):= by ring
      · refine Eventually.of_forall fun ξ => ?_
        have hcomp : Continuous (fun s : Ici (0 : ℝ) => m' (s.val * ‖ξ‖)) :=
          hm'_cont.comp_continuous (continuous_subtype_val.mul continuous_const) (fun s => mul_nonneg s.2 (norm_nonneg ξ))
        exact continuous_const.smul (((continuous_const.mul hcomp).mul continuous_const).mul continuous_const)
    exact continuousOn_iff_continuous_domRestrict.mpr hcont_sub
  have hpt_ftc : ∀ x : Space n,
      (⨆ t : {t : ℝ // 0 < t},ofReal ‖u t.val x‖) ^ (2 : ℝ) ≤
        ofReal 2 * ∫⁻ s in Ioi (0 : ℝ),ofReal (‖u s x‖ * ‖v s x‖):= by
    intro x
    have hsup_sq : (⨆ t : {t : ℝ // 0 < t},ofReal ‖u t.val x‖) ^ (2 : ℝ) =
        ⨆ t : {t : ℝ // 0 < t},ofReal (‖u t.val x‖ ^ 2):= by
      have h1 : ∀ t : {t : ℝ // 0 < t},(ofReal ‖u t.val x‖) ^ (2 : ℝ) = ofReal (‖u t.val x‖ ^ 2):= fun t => by
        rw [ofReal_rpow_of_nonneg (norm_nonneg _) (by norm_num),rpow_two]
      simp_rw [← h1]
      exact le_antisymm
        (by
          have hle : ∀ t : {t : ℝ // 0 < t},ofReal ‖u t.val x‖ ≤
              (⨆ s : {s : ℝ // 0 < s},(ofReal ‖u s.val x‖) ^ (2 : ℝ)) ^ (1 / 2 : ℝ):= fun t => by
            calc ofReal ‖u t.val x‖
                = ((ofReal ‖u t.val x‖) ^ (2 : ℝ)) ^ (1 / 2 : ℝ):= by
                  rw [← ENNReal.rpow_mul,mul_one_div_cancel (by norm_num : (2 : ℝ) ≠ 0),ENNReal.rpow_one]
              _ ≤ _:= rpow_le_rpow (le_iSup (fun s : {s : ℝ // 0 < s} => (ofReal ‖u s.val x‖) ^ (2 : ℝ)) t) (by norm_num)
          have h2:= rpow_le_rpow (iSup_le hle) (by norm_num : (0 : ℝ) ≤ 2)
          rw [← ENNReal.rpow_mul,one_div_mul_cancel (by norm_num : (2 : ℝ) ≠ 0),ENNReal.rpow_one] at h2
          exact h2)
        (iSup_le fun t => rpow_le_rpow (le_iSup (fun s : {s : ℝ // 0 < s} => ofReal ‖u s.val x‖) t) (by norm_num))
    rw [hsup_sq]
    refine iSup_le fun ⟨t,ht⟩ => ?_
    have hftc_eps : ∀ ε : ℝ,0 < ε → ε ≤ t →
        ‖u t x‖ ^ 2 - ‖u ε x‖ ^ 2 ≤ 2 * ∫ s in ε..t, ‖u s x‖ * ‖v s x‖ := by
      intro ε hε hεt
      have hderiv_sq : ∀ s ∈ uIcc ε t,
          HasDerivAt (fun τ : ℝ => ‖u τ x‖ ^ 2) (2 * (star (u s x) * v s x).re) s:= by
        intro s hs
        rw [uIcc_of_le hεt] at hs
        have hs0 : 0 < s:= lt_of_lt_of_le hε hs.1
        have hd:= hu_deriv x s hs0
        have hre_eq : (fun τ : ℝ => ‖u τ x‖ ^ 2) = fun τ => (star (u τ x) * u τ x).re:= by
          ext τ; simp [Complex.conj_mul', ← Complex.ofReal_pow]
        rw [hre_eq]
        have hconj_d : HasDerivAt (fun τ : ℝ => star (u τ x)) (star (v s x)) s :=
          Complex.conjCLE.hasFDerivAt.comp_hasDerivAt s hd
        have hprod_d:= hconj_d.mul hd
        have hre_d:= Complex.reCLM.hasFDerivAt.comp_hasDerivAt s hprod_d
        refine hre_d.congr_deriv ?_
        simp only [Complex.reCLM_apply,Complex.add_re,Complex.star_def]
        have hsym : (starRingEnd ℂ (v s x) * u s x).re = (starRingEnd ℂ (u s x) * v s x).re:= by
          rw [← Complex.conj_re (starRingEnd ℂ (u s x) * v s x),map_mul,RingHomCompTriple.comp_apply,
            RingHom.id_apply,mul_comm]
        rw [hsym]; ring
      have hint_d : IntervalIntegrable (fun s : ℝ => 2 * (star (u s x) * v s x).re) volume ε t:= by
        have hsub : uIcc ε t ⊆ Ici 0:= by rw [uIcc_of_le hεt]; intro s hs; exact le_trans hε.le hs.1
        have hc : ContinuousOn (fun s : ℝ => 2 * (star (u s x) * v s x).re) (uIcc ε t) :=
          continuousOn_const.mul (Complex.continuous_re.comp_continuousOn
            ((Complex.conjCLE.continuous.comp_continuousOn ((hu_cont x).mono hsub)).mul ((hv_cont x).mono hsub)))
        exact hc.intervalIntegrable
      have hftc:= intervalIntegral.integral_eq_sub_of_hasDerivAt hderiv_sq hint_d
      rw [← hftc, ← intervalIntegral.integral_const_mul]
      have hsub : uIcc ε t ⊆ Ici 0:= by rw [uIcc_of_le hεt]; intro s hs; exact le_trans hε.le hs.1
      have hint_rhs : IntervalIntegrable (fun s : ℝ => 2 * (‖u s x‖ * ‖v s x‖)) volume ε t :=
        (continuousOn_const.mul ((continuous_norm.comp_continuousOn ((hu_cont x).mono hsub)).mul
          (continuous_norm.comp_continuousOn ((hv_cont x).mono hsub)))).intervalIntegrable
      refine intervalIntegral.integral_mono_on hεt hint_d hint_rhs fun s _ => ?_
      have h1 : (star (u s x) * v s x).re ≤ ‖u s x‖ * ‖v s x‖ := by
        calc (star (u s x) * v s x).re ≤ ‖star (u s x) * v s x‖ := Complex.re_le_norm _
          _ = ‖u s x‖ * ‖v s x‖ := by rw [norm_mul,norm_star]
      linarith
    have h0t_int : IntervalIntegrable (fun s : ℝ => ‖u s x‖ * ‖v s x‖) volume 0 t:= by
      have hsub : uIcc (0 : ℝ) t ⊆ Ici 0:= by rw [uIcc_of_le ht.le]; intro s hs; exact hs.1
      exact ((continuous_norm.comp_continuousOn ((hu_cont x).mono hsub)).mul
        (continuous_norm.comp_continuousOn ((hv_cont x).mono hsub))).intervalIntegrable
    have hbd_0t : ‖u t x‖ ^ 2 ≤ 2 * ∫ s in (0 : ℝ)..t, ‖u s x‖ * ‖v s x‖ := by
      have hlim : Tendsto (fun ε : ℝ => ‖u t x‖ ^ 2 - ‖u ε x‖ ^ 2) (𝓝[>] 0) (𝓝 (‖u t x‖ ^ 2 - 0)):= by
        have h1 : Tendsto (fun ε : ℝ => u ε x) (𝓝[>] 0) (𝓝 (u 0 x)) :=
          ((hu_cont x 0 (Set.mem_Ici.mpr le_rfl)).tendsto).mono_left (nhdsWithin_mono 0 Ioi_subset_Ici_self)
        have h2 : Tendsto (fun ε : ℝ => ‖u ε x‖ ^ 2) (𝓝[>] 0) (𝓝 (‖u 0 x‖ ^ 2)) :=
          ((continuous_norm.pow 2).tendsto _).comp h1
        rw [hu0 x,norm_zero,zero_pow two_ne_zero] at h2
        exact tendsto_const_nhds.sub h2
      have hev : ∀ᶠ ε in 𝓝[>] (0 : ℝ), ‖u t x‖ ^ 2 - ‖u ε x‖ ^ 2 ≤ 2 * ∫ s in (0 : ℝ)..t, ‖u s x‖ * ‖v s x‖ := by
        filter_upwards [Ioo_mem_nhdsGT ht] with ε hε
        have h1:= hftc_eps ε hε.1 hε.2.le
        have hmono : ∫ s in ε..t, ‖u s x‖ * ‖v s x‖ ≤ ∫ s in (0 : ℝ)..t, ‖u s x‖ * ‖v s x‖ := by
          rw [intervalIntegral.integral_of_le hε.2.le,intervalIntegral.integral_of_le ht.le]
          exact setIntegral_mono_set ((intervalIntegrable_iff_integrableOn_Ioc_of_le ht.le).mp h0t_int)
            (Eventually.of_forall fun _ => by positivity)
            (Eventually.of_forall fun s hs => ⟨lt_trans hε.1 hs.1,hs.2⟩)
        linarith
      simpa using le_of_tendsto hlim hev
    have hlin0t : ofReal (∫ s in (0 : ℝ)..t, ‖u s x‖ * ‖v s x‖) ≤
        ∫⁻ s in Ioi (0 : ℝ),ofReal (‖u s x‖ * ‖v s x‖):= by
      rw [intervalIntegral.integral_of_le ht.le,
        ofReal_integral_eq_lintegral_ofReal ((intervalIntegrable_iff_integrableOn_Ioc_of_le ht.le).mp h0t_int)
          (Eventually.of_forall fun _ => by positivity)]
      exact lintegral_mono_set Ioc_subset_Ioi_self
    calc ofReal (‖u t x‖ ^ 2)
        ≤ ofReal (2 * ∫ s in (0 : ℝ)..t, ‖u s x‖ * ‖v s x‖):= ofReal_le_ofReal hbd_0t
      _ = ofReal 2 * ofReal (∫ s in (0 : ℝ)..t, ‖u s x‖ * ‖v s x‖):= ofReal_mul two_pos.le
      _ ≤ ofReal 2 * ∫⁻ s in Ioi (0 : ℝ),ofReal (‖u s x‖ * ‖v s x‖) :=
          mul_le_mul_of_nonneg_left hlin0t zero_le
  have hu_joint_cont : ContinuousOn (fun p : Space n × ℝ => u p.2 p.1) ((Set.univ : Set (Space n)) ×ˢ Ici 0):= by
    have hcont_sub : Continuous (fun p : ↥((Set.univ : Set (Space n)) ×ˢ Ici (0 : ℝ)) => u p.1.2 p.1.1):= by
      dsimp only [u]; simp_rw [Real.fourierInv_eq]
      refine continuous_of_dominated
        (bound:= fun ξ => M0 * Ff_inf * exp (-(π * δ ^ 2 * ‖ξ‖ ^ 2))) ?_ ?_ (hgauss_int.const_mul _) ?_
      · intro p
        have hs : 0 ≤ p.1.2:= p.2.2
        have hcomp : Continuous (fun ξ : Space n => m (p.1.2 * ‖ξ‖)) :=
          hm_cont.comp_continuous (continuous_const.mul continuous_norm) (fun ξ => mul_nonneg hs (norm_nonneg ξ))
        exact ((continuous_fourierChar.comp (continuous_id.inner continuous_const)).smul
          ((hcomp.mul (continuous_ofReal.comp (by fun_prop))).mul hFf_cont)).aestronglyMeasurable
      · intro p
        have hs : 0 ≤ p.1.2:= p.2.2
        refine Eventually.of_forall fun ξ => ?_
        rw [smul_def,smul_eq_mul,norm_mul,norm_coe,one_mul,norm_mul,norm_mul,
          norm_real,norm_eq_abs,abs_of_pos (exp_pos _)]
        have h1:= (hm_bd (p.1.2 * ‖ξ‖) (mul_nonneg hs (norm_nonneg ξ))).1
        have h2:= hFf_bd ξ
        calc ‖m (p.1.2 * ‖ξ‖)‖ * exp (-(π * δ ^ 2 * ‖ξ‖ ^ 2)) * ‖𝓕 f ξ‖
            ≤ M0 * exp (-(π * δ ^ 2 * ‖ξ‖ ^ 2)) * Ff_inf:= by
              have:= exp_pos (-(π * δ ^ 2 * ‖ξ‖ ^ 2)); gcongr
          _ = M0 * Ff_inf * exp (-(π * δ ^ 2 * ‖ξ‖ ^ 2)):= by ring
      · refine Eventually.of_forall fun ξ => ?_
        have h1 : Continuous (fun p : ↥((Set.univ : Set (Space n)) ×ˢ Ici (0 : ℝ)) => 𝐞 (inner ℝ ξ p.1.1)) :=
          continuous_fourierChar.comp (continuous_const.inner (continuous_fst.comp continuous_subtype_val))
        have h2 : Continuous (fun p : ↥((Set.univ : Set (Space n)) ×ˢ Ici (0 : ℝ)) => m (p.1.2 * ‖ξ‖)) :=
          hm_cont.comp_continuous ((continuous_snd.comp continuous_subtype_val).mul continuous_const)
            (fun p => mul_nonneg p.2.2 (norm_nonneg ξ))
        exact h1.smul ((h2.mul continuous_const).mul continuous_const)
    exact continuousOn_iff_continuous_domRestrict.mpr hcont_sub
  have hv_joint_cont : ContinuousOn (fun p : Space n × ℝ => v p.2 p.1) ((Set.univ : Set (Space n)) ×ˢ Ici 0):= by
    have hcont_sub : Continuous (fun p : ↥((Set.univ : Set (Space n)) ×ˢ Ici (0 : ℝ)) => v p.1.2 p.1.1):= by
      dsimp only [v]; simp_rw [Real.fourierInv_eq]
      refine continuous_of_dominated
        (bound:= fun ξ => M1 * Ff_inf * (‖ξ‖ * exp (-(π * δ ^ 2 * ‖ξ‖ ^ 2)))) ?_ ?_
        (hgauss_norm_int.const_mul _) ?_
      · intro p
        have hs : 0 ≤ p.1.2:= p.2.2
        have hcomp : Continuous (fun ξ : Space n => m' (p.1.2 * ‖ξ‖)) :=
          hm'_cont.comp_continuous (continuous_const.mul continuous_norm) (fun ξ => mul_nonneg hs (norm_nonneg ξ))
        exact ((continuous_fourierChar.comp (continuous_id.inner continuous_const)).smul
          ((((continuous_ofReal.comp continuous_norm).mul hcomp).mul
            (continuous_ofReal.comp (by fun_prop))).mul hFf_cont)).aestronglyMeasurable
      · intro p
        have hs : 0 ≤ p.1.2:= p.2.2
        refine Eventually.of_forall fun ξ => ?_
        rw [smul_def,smul_eq_mul,norm_mul,norm_coe,one_mul,norm_mul,norm_mul,norm_mul,
          norm_real,norm_real,norm_eq_abs,norm_eq_abs,
          abs_of_nonneg (norm_nonneg ξ),abs_of_pos (exp_pos _)]
        have h1:= (hm_bd (p.1.2 * ‖ξ‖) (mul_nonneg hs (norm_nonneg ξ))).2
        have h2:= hFf_bd ξ
        calc ‖ξ‖ * ‖m' (p.1.2 * ‖ξ‖)‖ * exp (-(π * δ ^ 2 * ‖ξ‖ ^ 2)) * ‖𝓕 f ξ‖
            ≤ ‖ξ‖ * M1 * exp (-(π * δ ^ 2 * ‖ξ‖ ^ 2)) * Ff_inf:= by
              have:= exp_pos (-(π * δ ^ 2 * ‖ξ‖ ^ 2)); gcongr
          _ = M1 * Ff_inf * (‖ξ‖ * exp (-(π * δ ^ 2 * ‖ξ‖ ^ 2))):= by ring
      · refine Eventually.of_forall fun ξ => ?_
        have h1 : Continuous (fun p : ↥((Set.univ : Set (Space n)) ×ˢ Ici (0 : ℝ)) => 𝐞 (inner ℝ ξ p.1.1)) :=
          continuous_fourierChar.comp (continuous_const.inner (continuous_fst.comp continuous_subtype_val))
        have h2 : Continuous (fun p : ↥((Set.univ : Set (Space n)) ×ˢ Ici (0 : ℝ)) => m' (p.1.2 * ‖ξ‖)) :=
          hm'_cont.comp_continuous ((continuous_snd.comp continuous_subtype_val).mul continuous_const)
            (fun p => mul_nonneg p.2.2 (norm_nonneg ξ))
        exact h1.smul (((continuous_const.mul h2).mul continuous_const).mul continuous_const)
    exact continuousOn_iff_continuous_domRestrict.mpr hcont_sub
  let μs : Measure ℝ:= volume.restrict (Ioi (0 : ℝ))
  have hprod_eq : (volume : Measure (Space n)).prod μs =
      ((volume : Measure (Space n)).prod volume).restrict (Set.univ ×ˢ Ioi (0 : ℝ)):= by
    rw [← Measure.prod_restrict,Measure.restrict_univ]
  have hu_am : AEMeasurable (fun p : Space n × ℝ => ofReal (‖u p.2 p.1‖ / √p.2)) (volume.prod μs):= by
    have hc : ContinuousOn (fun p : Space n × ℝ => ofReal (‖u p.2 p.1‖ / √p.2)) (Set.univ ×ˢ Ioi 0) :=
      ENNReal.continuous_ofReal.comp_continuousOn
        ((continuous_norm.comp_continuousOn (hu_joint_cont.mono (Set.prod_mono_right Ioi_subset_Ici_self))).div
          ((Real.continuous_sqrt.comp continuous_snd).continuousOn)
          fun p hp => (sqrt_pos.mpr hp.2).ne')
    rw [hprod_eq]
    exact hc.aemeasurable (MeasurableSet.univ.prod measurableSet_Ioi)
  have hv_am : AEMeasurable (fun p : Space n × ℝ => ofReal (√p.2 * ‖v p.2 p.1‖)) (volume.prod μs):= by
    have hc : ContinuousOn (fun p : Space n × ℝ => ofReal (√p.2 * ‖v p.2 p.1‖)) (Set.univ ×ˢ Ioi 0) :=
      ENNReal.continuous_ofReal.comp_continuousOn
        (((Real.continuous_sqrt.comp continuous_snd).continuousOn).mul
          (continuous_norm.comp_continuousOn (hv_joint_cont.mono (Set.prod_mono_right Ioi_subset_Ici_self))))
    rw [hprod_eq]
    exact hc.aemeasurable (MeasurableSet.univ.prod measurableSet_Ioi)
  have hplanch_u : ∫⁻ p : Space n × ℝ,(ofReal (‖u p.2 p.1‖ / √p.2)) ^ (2 : ℝ) ∂(volume.prod μs) ≤
      ofReal A * ∫⁻ x : Space n,ofReal (‖f x‖ ^ (2 : ℝ)):= by
    rw [lintegral_prod_symm _ (hu_am.pow_const 2)]
    have hslice : ∀ s : ℝ,0 < s →
        ∫⁻ x : Space n,(ofReal (‖u s x‖ / √s)) ^ (2 : ℝ) ≤
          ∫⁻ ξ : Space n,ofReal (‖m (s * ‖ξ‖)‖ ^ 2 / s) * ofReal (‖𝓕 f ξ‖ ^ 2):= by
      intro s hs
      have hsq : ∀ x : Space n,(ofReal (‖u s x‖ / √s)) ^ (2 : ℝ) =
          ofReal s⁻¹ * ofReal (‖u s x‖ ^ 2):= fun x => by
        rw [ofReal_rpow_of_nonneg (by positivity) (by norm_num),rpow_two,div_pow,
          Real.sq_sqrt hs.le,div_eq_inv_mul,ofReal_mul (inv_pos.mpr hs).le]
      simp_rw [hsq]
      rw [lintegral_const_mul' _ _ ofReal_ne_top]
      let hξ : Space n → ℂ:= fun ξ => m (s * ‖ξ‖) * (exp (-(π * δ ^ 2 * ‖ξ‖ ^ 2)) : ℂ) * 𝓕 f ξ
      have hh1 : Integrable hξ volume:= by
        refine (hgauss_int.const_mul (M0 * Ff_inf)).mono' ?_ (Eventually.of_forall fun ξ => ?_)
        · have hcomp : Continuous (fun ξ : Space n => m (s * ‖ξ‖)) :=
            hm_cont.comp_continuous (continuous_const.mul continuous_norm) (fun ξ => mul_nonneg hs.le (norm_nonneg ξ))
          exact ((hcomp.mul (continuous_ofReal.comp (by fun_prop))).mul hFf_cont).aestronglyMeasurable
        · dsimp only [hξ]; rw [norm_mul,norm_mul,norm_real,norm_eq_abs,abs_of_pos (exp_pos _)]
          have h1:= (hm_bd (s * ‖ξ‖) (mul_nonneg hs.le (norm_nonneg ξ))).1
          have h2:= hFf_bd ξ
          calc ‖m (s * ‖ξ‖)‖ * exp (-(π * δ ^ 2 * ‖ξ‖ ^ 2)) * ‖𝓕 f ξ‖
              ≤ M0 * exp (-(π * δ ^ 2 * ‖ξ‖ ^ 2)) * Ff_inf:= by
                have:= exp_pos (-(π * δ ^ 2 * ‖ξ‖ ^ 2)); gcongr
            _ = M0 * Ff_inf * exp (-(π * δ ^ 2 * ‖ξ‖ ^ 2)):= by ring
      have hh2 : MemLp hξ 2 volume:= by
        refine ⟨hh1.aestronglyMeasurable, ?_⟩
        rw [eLpNorm_eq_lintegral_rpow_enorm_toReal (by norm_num) ENNReal.ofNat_ne_top]
        simp only [ENNReal.toReal_ofNat]
        refine ENNReal.rpow_lt_top_of_nonneg (by norm_num) (ne_of_lt ?_)
        have hpt2 : ∀ ξ : Space n, ‖hξ ξ‖ₑ ^ (2 : ℝ) ≤ ofReal (M0 * Ff_inf) * ‖hξ ξ‖ₑ := fun ξ => by
          have hb : ‖hξ ξ‖ ≤ M0 * Ff_inf:= by
            dsimp only [hξ]; rw [norm_mul,norm_mul,norm_real,norm_eq_abs,abs_of_pos (exp_pos _)]
            have h1:= (hm_bd (s * ‖ξ‖) (mul_nonneg hs.le (norm_nonneg ξ))).1
            have h2:= hFf_bd ξ
            have h3 : exp (-(π * δ ^ 2 * ‖ξ‖ ^ 2)) ≤ 1:= exp_le_one_iff.mpr (neg_nonpos.mpr (by positivity))
            calc ‖m (s * ‖ξ‖)‖ * exp (-(π * δ ^ 2 * ‖ξ‖ ^ 2)) * ‖𝓕 f ξ‖
                ≤ M0 * 1 * Ff_inf:= by gcongr
              _ = M0 * Ff_inf:= by ring
          rw [show (2 : ℝ) = ((2 : ℕ) : ℝ) by norm_num,ENNReal.rpow_natCast,sq, ← ofReal_norm]
          exact mul_le_mul_of_nonneg_right (ofReal_le_ofReal hb) zero_le
        calc ∫⁻ ξ, ‖hξ ξ‖ₑ ^ (2 : ℝ) ≤ ∫⁻ ξ,ofReal (M0 * Ff_inf) * ‖hξ ξ‖ₑ := lintegral_mono hpt2
          _ = ofReal (M0 * Ff_inf) * ∫⁻ ξ, ‖hξ ξ‖ₑ := lintegral_const_mul' _ _ ofReal_ne_top
          _ < ⊤ := ENNReal.mul_lt_top ENNReal.ofReal_lt_top hh1.2
      change ofReal s⁻¹ * ∫⁻ x,ofReal (‖𝓕⁻ hξ x‖ ^ 2) ≤ _
      rw [P3A.q_44 hh1 hh2, ← lintegral_const_mul' _ _ ofReal_ne_top]
      refine lintegral_mono fun ξ => ?_
      rw [← ofReal_mul (inv_pos.mpr hs).le, ← ofReal_mul (by positivity)]
      refine ofReal_le_ofReal ?_
      dsimp only [hξ]
      rw [norm_mul,norm_mul,norm_real,norm_eq_abs,abs_of_pos (exp_pos _),mul_pow,mul_pow]
      have hexp1 : exp (-(π * δ ^ 2 * ‖ξ‖ ^ 2)) ^ 2 ≤ 1:= by
        have h1 : exp (-(π * δ ^ 2 * ‖ξ‖ ^ 2)) ≤ 1:= exp_le_one_iff.mpr (neg_nonpos.mpr (by positivity))
        nlinarith [exp_pos (-(π * δ ^ 2 * ‖ξ‖ ^ 2))]
      calc s⁻¹ * (‖m (s * ‖ξ‖)‖ ^ 2 * exp (-(π * δ ^ 2 * ‖ξ‖ ^ 2)) ^ 2 * ‖𝓕 f ξ‖ ^ 2)
          ≤ s⁻¹ * (‖m (s * ‖ξ‖)‖ ^ 2 * 1 * ‖𝓕 f ξ‖ ^ 2):= by gcongr
        _ = ‖m (s * ‖ξ‖)‖ ^ 2 / s * ‖𝓕 f ξ‖ ^ 2:= by ring
    have hstep1 : ∫⁻ s in Ioi (0 : ℝ), ∫⁻ x : Space n,(ofReal (‖u s x‖ / √s)) ^ (2 : ℝ) ≤
        ∫⁻ s in Ioi (0 : ℝ), ∫⁻ ξ : Space n,ofReal (‖m (s * ‖ξ‖)‖ ^ 2 / s) * ofReal (‖𝓕 f ξ‖ ^ 2) :=
      setLIntegral_mono_ae' measurableSet_Ioi (Eventually.of_forall hslice)
    refine hstep1.trans ?_
    have hm_sξ : AEMeasurable (Function.uncurry fun (s : ℝ) (ξ : Space n) =>
        ofReal (‖m (s * ‖ξ‖)‖ ^ 2 / s) * ofReal (‖𝓕 f ξ‖ ^ 2)) (μs.prod volume):= by
      have hpeq : μs.prod (volume : Measure (Space n)) =
          (volume.prod (volume : Measure (Space n))).restrict (Ioi (0 : ℝ) ×ˢ Set.univ):= by
        rw [Measure.restrict_prod_eq_prod_univ]
      rw [hpeq]
      have h1 : ContinuousOn (fun p : ℝ × Space n =>
          ofReal (‖m (p.1 * ‖p.2‖)‖ ^ 2 / p.1)) (Ioi (0 : ℝ) ×ˢ Set.univ) :=
        ENNReal.continuous_ofReal.comp_continuousOn
          (((continuous_norm.pow 2).comp_continuousOn
            (hm_cont.comp (continuous_fst.mul (continuous_norm.comp continuous_snd)).continuousOn
              fun p hp => mul_nonneg hp.1.le (norm_nonneg p.2))).div
            continuousOn_fst fun p hp => hp.1.ne')
      have h2 : ContinuousOn (fun p : ℝ × Space n =>
          ofReal (‖𝓕 f p.2‖ ^ 2)) (Ioi (0 : ℝ) ×ˢ Set.univ) :=
        ((ENNReal.continuous_ofReal.comp ((continuous_norm.comp hFf_cont).pow 2)).comp continuous_snd).continuousOn
      exact (h1.aemeasurable (measurableSet_Ioi.prod MeasurableSet.univ)).mul
        (h2.aemeasurable (measurableSet_Ioi.prod MeasurableSet.univ))
    rw [lintegral_lintegral_swap hm_sξ]
    have hinner_ξ : ∀ ξ : Space n,
        ∫⁻ s in Ioi (0 : ℝ),ofReal (‖m (s * ‖ξ‖)‖ ^ 2 / s) * ofReal (‖𝓕 f ξ‖ ^ 2) ≤
          ofReal A * ofReal (‖𝓕 f ξ‖ ^ 2):= by
      intro ξ
      rw [lintegral_mul_const' _ _ ofReal_ne_top]
      refine mul_le_mul_of_nonneg_right ?_ zero_le
      by_cases hξ : ξ = 0
      · subst hξ; simp [hm0]
      · have hξpos : 0 < ‖ξ‖ := norm_pos_iff.mpr hξ
        have hmap:= Measure.map_addHaar_smul (μ := (volume : Measure ℝ)) hξpos.ne'
        rw [Module.finrank_self,pow_one,abs_of_pos (inv_pos.mpr hξpos)] at hmap
        have hch : ∫⁻ s in Ioi (0 : ℝ),ofReal (‖m (s * ‖ξ‖)‖ ^ 2 / s) =
            ∫⁻ r in Ioi (0 : ℝ),ofReal (‖m r‖ ^ 2 / r):= by
          have h1 : ∫⁻ r,(Ioi (0 : ℝ)).indicator (fun r => ofReal (‖m r‖ ^ 2 / r)) r
              ∂(Measure.map (fun s : ℝ => ‖ξ‖ • s) volume) =
              ∫⁻ s,(Ioi (0 : ℝ)).indicator (fun s => ofReal (‖m (‖ξ‖ * s)‖ ^ 2 / (‖ξ‖ * s))) s:= by
            change ∫⁻ r,(Ioi (0 : ℝ)).indicator (fun r => ofReal (‖m r‖ ^ 2 / r)) r
                ∂(Measure.map (MeasurableEquiv.smul₀ ‖ξ‖ hξpos.ne') volume) = _
            rw [lintegral_map_equiv]
            refine lintegral_congr fun s => ?_
            rw [MeasurableEquiv.coe_smul₀]
            have hmem : ‖ξ‖ • s ∈ Ioi (0 : ℝ) ↔ s ∈ Ioi (0 : ℝ):= by
              simp [smul_eq_mul,mul_pos_iff_of_pos_left hξpos]
            by_cases hs : s ∈ Ioi (0 : ℝ)
            · rw [indicator_of_mem (hmem.mpr hs),indicator_of_mem hs,smul_eq_mul]
            · rw [indicator_of_notMem (mt hmem.mp hs),indicator_of_notMem hs]
          rw [hmap,lintegral_smul_measure,smul_eq_mul,
            lintegral_indicator measurableSet_Ioi,lintegral_indicator measurableSet_Ioi] at h1
          have hrew : ∀ s : ℝ,ofReal (‖m (‖ξ‖ * s)‖ ^ 2 / (‖ξ‖ * s)) =
              ofReal ‖ξ‖⁻¹ * ofReal (‖m (s * ‖ξ‖)‖ ^ 2 / s):= fun s => by
            rw [← ofReal_mul (inv_pos.mpr hξpos).le,mul_comm ‖ξ‖ s]; congr 1; ring
          simp_rw [hrew] at h1
          rw [lintegral_const_mul' _ _ ofReal_ne_top] at h1
          have hcancel:= congrArg (fun z => ofReal ‖ξ‖ * z) h1
          rw [← mul_assoc, ← ofReal_mul hξpos.le,mul_inv_cancel₀ hξpos.ne',ofReal_one,one_mul,
            ← mul_assoc, ← ofReal_mul hξpos.le,mul_inv_cancel₀ hξpos.ne',ofReal_one,one_mul] at hcancel
          exact hcancel.symm
        rw [hch]; exact hA_int
    calc ∫⁻ ξ : Space n, ∫⁻ s in Ioi (0 : ℝ),ofReal (‖m (s * ‖ξ‖)‖ ^ 2 / s) * ofReal (‖𝓕 f ξ‖ ^ 2)
        ≤ ∫⁻ ξ : Space n,ofReal A * ofReal (‖𝓕 f ξ‖ ^ 2):= lintegral_mono hinner_ξ
      _ = ofReal A * ∫⁻ ξ : Space n,ofReal (‖𝓕 f ξ‖ ^ 2) :=
          lintegral_const_mul' _ _ ofReal_ne_top
      _ = ofReal A * ∫⁻ x : Space n,ofReal (‖f x‖ ^ (2 : ℝ)):= by
          rw [P3A.q_45 hf1 hf2]
          congr 1; refine lintegral_congr fun x => by rw [rpow_two]
  have hplanch_v : ∫⁻ p : Space n × ℝ,(ofReal (√p.2 * ‖v p.2 p.1‖)) ^ (2 : ℝ) ∂(volume.prod μs) ≤
      ofReal B * ∫⁻ x : Space n,ofReal (‖f x‖ ^ (2 : ℝ)):= by
    rw [lintegral_prod_symm _ (hv_am.pow_const 2)]
    have hslice : ∀ s : ℝ,0 < s →
        ∫⁻ x : Space n,(ofReal (√s * ‖v s x‖)) ^ (2 : ℝ) ≤
          ∫⁻ ξ : Space n,ofReal (s * ‖ξ‖ ^ 2 * ‖m' (s * ‖ξ‖)‖ ^ 2) * ofReal (‖𝓕 f ξ‖ ^ 2):= by
      intro s hs
      have hsq : ∀ x : Space n,(ofReal (√s * ‖v s x‖)) ^ (2 : ℝ) =
          ofReal s * ofReal (‖v s x‖ ^ 2):= fun x => by
        rw [ofReal_rpow_of_nonneg (by positivity) (by norm_num),rpow_two,mul_pow,
          Real.sq_sqrt hs.le,ofReal_mul hs.le]
      simp_rw [hsq]
      rw [lintegral_const_mul' _ _ ofReal_ne_top]
      let hξ : Space n → ℂ:= fun ξ => (‖ξ‖ : ℂ) * m' (s * ‖ξ‖) * (exp (-(π * δ ^ 2 * ‖ξ‖ ^ 2)) : ℂ) * 𝓕 f ξ
      have hh1 : Integrable hξ volume:= by
        refine (hgauss_norm_int.const_mul (M1 * Ff_inf)).mono' ?_ (Eventually.of_forall fun ξ => ?_)
        · have hcomp : Continuous (fun ξ : Space n => m' (s * ‖ξ‖)) :=
            hm'_cont.comp_continuous (continuous_const.mul continuous_norm) (fun ξ => mul_nonneg hs.le (norm_nonneg ξ))
          exact ((((continuous_ofReal.comp continuous_norm).mul hcomp).mul
            (continuous_ofReal.comp (by fun_prop))).mul hFf_cont).aestronglyMeasurable
        · dsimp only [hξ]; rw [norm_mul,norm_mul,norm_mul,norm_real,norm_real,
            norm_eq_abs,norm_eq_abs,abs_of_nonneg (norm_nonneg ξ),abs_of_pos (exp_pos _)]
          have h1:= (hm_bd (s * ‖ξ‖) (mul_nonneg hs.le (norm_nonneg ξ))).2
          have h2:= hFf_bd ξ
          calc ‖ξ‖ * ‖m' (s * ‖ξ‖)‖ * exp (-(π * δ ^ 2 * ‖ξ‖ ^ 2)) * ‖𝓕 f ξ‖
              ≤ ‖ξ‖ * M1 * exp (-(π * δ ^ 2 * ‖ξ‖ ^ 2)) * Ff_inf:= by
                have:= exp_pos (-(π * δ ^ 2 * ‖ξ‖ ^ 2)); gcongr
            _ = M1 * Ff_inf * (‖ξ‖ * exp (-(π * δ ^ 2 * ‖ξ‖ ^ 2))):= by ring
      have hh2 : MemLp hξ 2 volume:= by
        let Cb : ℝ:= ((π * δ ^ 2)⁻¹ + 1) * M1 * Ff_inf
        refine ⟨hh1.aestronglyMeasurable, ?_⟩
        rw [eLpNorm_eq_lintegral_rpow_enorm_toReal (by norm_num) ENNReal.ofNat_ne_top]
        simp only [ENNReal.toReal_ofNat]
        refine ENNReal.rpow_lt_top_of_nonneg (by norm_num) (ne_of_lt ?_)
        have hpt2 : ∀ ξ : Space n, ‖hξ ξ‖ₑ ^ (2 : ℝ) ≤ ofReal Cb * ‖hξ ξ‖ₑ := fun ξ => by
          have hb : ‖hξ ξ‖ ≤ Cb:= by
            dsimp only [hξ]; rw [norm_mul,norm_mul,norm_mul,norm_real,norm_real,
              norm_eq_abs,norm_eq_abs,abs_of_nonneg (norm_nonneg ξ),abs_of_pos (exp_pos _)]
            have h1:= (hm_bd (s * ‖ξ‖) (mul_nonneg hs.le (norm_nonneg ξ))).2
            have h2:= hFf_bd ξ
            have hxe : ‖ξ‖ * exp (-(π * δ ^ 2 * ‖ξ‖ ^ 2)) ≤ (π * δ ^ 2)⁻¹ + 1:= by
              by_cases h1' : ‖ξ‖ ≤ 1
              · calc ‖ξ‖ * exp (-(π * δ ^ 2 * ‖ξ‖ ^ 2)) ≤ 1 * 1 :=
                      mul_le_mul h1' (exp_le_one_iff.mpr (neg_nonpos.mpr (by positivity))) (by positivity) zero_le_one
                  _ ≤ (π * δ ^ 2)⁻¹ + 1:= by linarith [inv_pos.mpr (by positivity : 0 < π * δ ^ 2)]
              · push Not at h1'
                have hinv : exp (-(π * δ ^ 2 * ‖ξ‖ ^ 2)) ≤ (π * δ ^ 2 * ‖ξ‖ ^ 2)⁻¹ := by
                  rw [exp_neg]; exact inv_anti₀ (by positivity) (by linarith [Real.add_one_le_exp (π * δ ^ 2 * ‖ξ‖ ^ 2)])
                calc ‖ξ‖ * exp (-(π * δ ^ 2 * ‖ξ‖ ^ 2))
                    ≤ ‖ξ‖ ^ 2 * (π * δ ^ 2 * ‖ξ‖ ^ 2)⁻¹ := mul_le_mul (by nlinarith) hinv (exp_pos _).le (sq_nonneg _)
                  _ = (π * δ ^ 2)⁻¹ := by
                      rw [mul_inv, ← mul_assoc,mul_comm (‖ξ‖ ^ 2),mul_assoc,mul_inv_cancel₀ (by positivity),mul_one]
                  _ ≤ (π * δ ^ 2)⁻¹ + 1:= by linarith
            calc ‖ξ‖ * ‖m' (s * ‖ξ‖)‖ * exp (-(π * δ ^ 2 * ‖ξ‖ ^ 2)) * ‖𝓕 f ξ‖
                = (‖ξ‖ * exp (-(π * δ ^ 2 * ‖ξ‖ ^ 2))) * ‖m' (s * ‖ξ‖)‖ * ‖𝓕 f ξ‖ := by ring
              _ ≤ ((π * δ ^ 2)⁻¹ + 1) * M1 * Ff_inf:= by gcongr
          rw [show (2 : ℝ) = ((2 : ℕ) : ℝ) by norm_num,ENNReal.rpow_natCast,sq, ← ofReal_norm]
          exact mul_le_mul_of_nonneg_right (ofReal_le_ofReal hb) zero_le
        calc ∫⁻ ξ, ‖hξ ξ‖ₑ ^ (2 : ℝ) ≤ ∫⁻ ξ,ofReal Cb * ‖hξ ξ‖ₑ := lintegral_mono hpt2
          _ = ofReal Cb * ∫⁻ ξ, ‖hξ ξ‖ₑ := lintegral_const_mul' _ _ ofReal_ne_top
          _ < ⊤ := ENNReal.mul_lt_top ENNReal.ofReal_lt_top hh1.2
      change ofReal s * ∫⁻ x,ofReal (‖𝓕⁻ hξ x‖ ^ 2) ≤ _
      rw [P3A.q_44 hh1 hh2, ← lintegral_const_mul' _ _ ofReal_ne_top]
      refine lintegral_mono fun ξ => ?_
      rw [← ofReal_mul hs.le, ← ofReal_mul (by positivity)]
      refine ofReal_le_ofReal ?_
      dsimp only [hξ]
      rw [norm_mul,norm_mul,norm_mul,norm_real,norm_real,
        norm_eq_abs,norm_eq_abs,abs_of_nonneg (norm_nonneg ξ),abs_of_pos (exp_pos _),
        mul_pow,mul_pow,mul_pow]
      have hexp1 : exp (-(π * δ ^ 2 * ‖ξ‖ ^ 2)) ^ 2 ≤ 1:= by
        have h1 : exp (-(π * δ ^ 2 * ‖ξ‖ ^ 2)) ≤ 1:= exp_le_one_iff.mpr (neg_nonpos.mpr (by positivity))
        nlinarith [exp_pos (-(π * δ ^ 2 * ‖ξ‖ ^ 2))]
      calc s * (‖ξ‖ ^ 2 * ‖m' (s * ‖ξ‖)‖ ^ 2 * exp (-(π * δ ^ 2 * ‖ξ‖ ^ 2)) ^ 2 * ‖𝓕 f ξ‖ ^ 2)
          ≤ s * (‖ξ‖ ^ 2 * ‖m' (s * ‖ξ‖)‖ ^ 2 * 1 * ‖𝓕 f ξ‖ ^ 2):= by gcongr
        _ = s * ‖ξ‖ ^ 2 * ‖m' (s * ‖ξ‖)‖ ^ 2 * ‖𝓕 f ξ‖ ^ 2:= by ring
    have hstep1 : ∫⁻ s in Ioi (0 : ℝ), ∫⁻ x : Space n,(ofReal (√s * ‖v s x‖)) ^ (2 : ℝ) ≤
        ∫⁻ s in Ioi (0 : ℝ), ∫⁻ ξ : Space n,ofReal (s * ‖ξ‖ ^ 2 * ‖m' (s * ‖ξ‖)‖ ^ 2) * ofReal (‖𝓕 f ξ‖ ^ 2) :=
      setLIntegral_mono_ae' measurableSet_Ioi (Eventually.of_forall hslice)
    refine hstep1.trans ?_
    have hm_sξ : AEMeasurable (Function.uncurry fun (s : ℝ) (ξ : Space n) =>
        ofReal (s * ‖ξ‖ ^ 2 * ‖m' (s * ‖ξ‖)‖ ^ 2) * ofReal (‖𝓕 f ξ‖ ^ 2)) (μs.prod volume):= by
      have hpeq : μs.prod (volume : Measure (Space n)) =
          (volume.prod (volume : Measure (Space n))).restrict (Ioi (0 : ℝ) ×ˢ Set.univ):= by
        rw [Measure.restrict_prod_eq_prod_univ]
      rw [hpeq]
      have h1 : ContinuousOn (fun p : ℝ × Space n =>
          ofReal (p.1 * ‖p.2‖ ^ 2 * ‖m' (p.1 * ‖p.2‖)‖ ^ 2)) (Ioi (0 : ℝ) ×ˢ Set.univ) :=
        ENNReal.continuous_ofReal.comp_continuousOn
          (((continuousOn_fst.mul ((continuous_norm.pow 2).comp continuous_snd).continuousOn).mul
            ((continuous_norm.pow 2).comp_continuousOn
              (hm'_cont.comp (continuous_fst.mul (continuous_norm.comp continuous_snd)).continuousOn
                fun p hp => mul_nonneg hp.1.le (norm_nonneg p.2)))))
      have h2 : ContinuousOn (fun p : ℝ × Space n =>
          ofReal (‖𝓕 f p.2‖ ^ 2)) (Ioi (0 : ℝ) ×ˢ Set.univ) :=
        ((ENNReal.continuous_ofReal.comp ((continuous_norm.comp hFf_cont).pow 2)).comp continuous_snd).continuousOn
      exact (h1.aemeasurable (measurableSet_Ioi.prod MeasurableSet.univ)).mul
        (h2.aemeasurable (measurableSet_Ioi.prod MeasurableSet.univ))
    rw [lintegral_lintegral_swap hm_sξ]
    have hinner_ξ : ∀ ξ : Space n,
        ∫⁻ s in Ioi (0 : ℝ),ofReal (s * ‖ξ‖ ^ 2 * ‖m' (s * ‖ξ‖)‖ ^ 2) * ofReal (‖𝓕 f ξ‖ ^ 2) ≤
          ofReal B * ofReal (‖𝓕 f ξ‖ ^ 2):= by
      intro ξ
      rw [lintegral_mul_const' _ _ ofReal_ne_top]
      refine mul_le_mul_of_nonneg_right ?_ zero_le
      by_cases hξ : ξ = 0
      · subst hξ; simp
      · have hξpos : 0 < ‖ξ‖ := norm_pos_iff.mpr hξ
        have hmap:= Measure.map_addHaar_smul (μ := (volume : Measure ℝ)) hξpos.ne'
        rw [Module.finrank_self,pow_one,abs_of_pos (inv_pos.mpr hξpos)] at hmap
        have hch : ∫⁻ s in Ioi (0 : ℝ),ofReal (s * ‖ξ‖ ^ 2 * ‖m' (s * ‖ξ‖)‖ ^ 2) =
            ∫⁻ r in Ioi (0 : ℝ),ofReal (r * ‖m' r‖ ^ 2):= by
          have h1 : ∫⁻ r,(Ioi (0 : ℝ)).indicator (fun r => ofReal (r * ‖m' r‖ ^ 2)) r
              ∂(Measure.map (fun s : ℝ => ‖ξ‖ • s) volume) =
              ∫⁻ s,(Ioi (0 : ℝ)).indicator (fun s => ofReal (‖ξ‖ * s * ‖m' (‖ξ‖ * s)‖ ^ 2)) s:= by
            change ∫⁻ r,(Ioi (0 : ℝ)).indicator (fun r => ofReal (r * ‖m' r‖ ^ 2)) r
                ∂(Measure.map (MeasurableEquiv.smul₀ ‖ξ‖ hξpos.ne') volume) = _
            rw [lintegral_map_equiv]
            refine lintegral_congr fun s => ?_
            rw [MeasurableEquiv.coe_smul₀]
            have hmem : ‖ξ‖ • s ∈ Ioi (0 : ℝ) ↔ s ∈ Ioi (0 : ℝ):= by
              simp [smul_eq_mul,mul_pos_iff_of_pos_left hξpos]
            by_cases hs : s ∈ Ioi (0 : ℝ)
            · rw [indicator_of_mem (hmem.mpr hs),indicator_of_mem hs,smul_eq_mul]
            · rw [indicator_of_notMem (mt hmem.mp hs),indicator_of_notMem hs]
          rw [hmap,lintegral_smul_measure,smul_eq_mul,
            lintegral_indicator measurableSet_Ioi,lintegral_indicator measurableSet_Ioi] at h1
          have hrew : ∀ s : ℝ,ofReal (‖ξ‖ * s * ‖m' (‖ξ‖ * s)‖ ^ 2) =
              ofReal ‖ξ‖⁻¹ * ofReal (s * ‖ξ‖ ^ 2 * ‖m' (s * ‖ξ‖)‖ ^ 2):= fun s => by
            rw [← ofReal_mul (inv_pos.mpr hξpos).le,mul_comm ‖ξ‖ s]; congr 1; field_simp [hξpos.ne']
          simp_rw [hrew] at h1
          rw [lintegral_const_mul' _ _ ofReal_ne_top] at h1
          have hcancel:= congrArg (fun z => ofReal ‖ξ‖ * z) h1
          rw [← mul_assoc, ← ofReal_mul hξpos.le,mul_inv_cancel₀ hξpos.ne',ofReal_one,one_mul,
            ← mul_assoc, ← ofReal_mul hξpos.le,mul_inv_cancel₀ hξpos.ne',ofReal_one,one_mul] at hcancel
          exact hcancel.symm
        rw [hch]; exact hB_int
    calc ∫⁻ ξ : Space n, ∫⁻ s in Ioi (0 : ℝ),ofReal (s * ‖ξ‖ ^ 2 * ‖m' (s * ‖ξ‖)‖ ^ 2) * ofReal (‖𝓕 f ξ‖ ^ 2)
        ≤ ∫⁻ ξ : Space n,ofReal B * ofReal (‖𝓕 f ξ‖ ^ 2):= lintegral_mono hinner_ξ
      _ = ofReal B * ∫⁻ ξ : Space n,ofReal (‖𝓕 f ξ‖ ^ 2) :=
          lintegral_const_mul' _ _ ofReal_ne_top
      _ = ofReal B * ∫⁻ x : Space n,ofReal (‖f x‖ ^ (2 : ℝ)):= by
          rw [P3A.q_45 hf1 hf2]
          congr 1; refine lintegral_congr fun x => by rw [rpow_two]
  have hprod_eq_uv : ∀ x : Space n, ∫⁻ s in Ioi (0 : ℝ),ofReal (‖u s x‖ * ‖v s x‖) =
      ∫⁻ s,ofReal (‖u s x‖ / √s) * ofReal (√s * ‖v s x‖) ∂μs:= by
    intro x
    refine setLIntegral_congr_fun measurableSet_Ioi fun s hs => ?_
    rw [← ofReal_mul (by positivity)]
    congr 1; field_simp [(sqrt_pos.mpr hs).ne']
  calc ∫⁻ x : Space n,(⨆ t : {t : ℝ // 0 < t},ofReal ‖u t.val x‖) ^ (2 : ℝ)
      ≤ ∫⁻ x : Space n,ofReal 2 * ∫⁻ s in Ioi (0 : ℝ),ofReal (‖u s x‖ * ‖v s x‖) :=
        lintegral_mono hpt_ftc
    _ = ofReal 2 * ∫⁻ x : Space n, ∫⁻ s,ofReal (‖u s x‖ / √s) * ofReal (√s * ‖v s x‖) ∂μs:= by
        rw [lintegral_const_mul' _ _ ofReal_ne_top]; congr 1; exact lintegral_congr hprod_eq_uv
    _ = ofReal 2 * ∫⁻ p : Space n × ℝ,
          ofReal (‖u p.2 p.1‖ / √p.2) * ofReal (√p.2 * ‖v p.2 p.1‖) ∂(volume.prod μs):= by
        have huv_am : AEMeasurable (fun p : Space n × ℝ =>
            ofReal (‖u p.2 p.1‖ / √p.2) * ofReal (√p.2 * ‖v p.2 p.1‖)) (volume.prod μs) :=
          hu_am.mul hv_am
        rw [lintegral_prod _ huv_am]
    _ ≤ ofReal 2 *
          ((∫⁻ p,(ofReal (‖u p.2 p.1‖ / √p.2)) ^ (2 : ℝ) ∂(volume.prod μs)) ^ (1 / 2 : ℝ) *
           (∫⁻ p,(ofReal (√p.2 * ‖v p.2 p.1‖)) ^ (2 : ℝ) ∂(volume.prod μs)) ^ (1 / 2 : ℝ)) :=
        mul_le_mul_of_nonneg_left (ENNReal.lintegral_mul_le_Lp_mul_Lq (volume.prod μs) q_72 hu_am hv_am) zero_le
    _ ≤ ofReal 2 *
          ((ofReal A * ∫⁻ x,ofReal (‖f x‖ ^ (2 : ℝ))) ^ (1 / 2 : ℝ) *
           (ofReal B * ∫⁻ x,ofReal (‖f x‖ ^ (2 : ℝ))) ^ (1 / 2 : ℝ)) :=
        mul_le_mul_of_nonneg_left (mul_le_mul (rpow_le_rpow hplanch_u (by norm_num))
          (rpow_le_rpow hplanch_v (by norm_num)) zero_le zero_le) zero_le
    _ = ofReal (2 * √(A * B)) * ∫⁻ x : Space n,ofReal (‖f x‖ ^ (2 : ℝ)):= by
        set I:= ∫⁻ x : Space n,ofReal (‖f x‖ ^ (2 : ℝ))
        rw [ENNReal.mul_rpow_of_nonneg _ _ (by norm_num),ENNReal.mul_rpow_of_nonneg _ _ (by norm_num)]
        have hI : I ^ (1 / 2 : ℝ) * I ^ (1 / 2 : ℝ) = I:= by
          rw [← ENNReal.rpow_add_of_nonneg (1 / 2) (1 / 2) (by norm_num) (by norm_num)]; norm_num
        have hAB : (ofReal A) ^ (1 / 2 : ℝ) * (ofReal B) ^ (1 / 2 : ℝ) = ofReal √(A * B):= by
          rw [← ENNReal.mul_rpow_of_nonneg _ _ (by norm_num), ← ofReal_mul hA,
            ofReal_rpow_of_nonneg (mul_nonneg hA hB) (by norm_num), ← sqrt_eq_rpow]
        calc ofReal 2 * ((ofReal A ^ (1 / 2 : ℝ) * I ^ (1 / 2 : ℝ)) *
              (ofReal B ^ (1 / 2 : ℝ) * I ^ (1 / 2 : ℝ)))
            = ofReal 2 * ((ofReal A ^ (1 / 2 : ℝ) * ofReal B ^ (1 / 2 : ℝ)) *
                (I ^ (1 / 2 : ℝ) * I ^ (1 / 2 : ℝ))):= by ring
          _ = ofReal 2 * (ofReal √(A * B) * I):= by rw [hAB,hI]
          _ = ofReal (2 * √(A * B)) * I:= by
              rw [← mul_assoc, ← ofReal_mul two_pos.le]
noncomputable def q_76 (r : ℝ) : ℝ:= Real.smoothTransition (2 - r)
lemma q_77 : ContDiff ℝ (⊤ : ℕ∞) q_76 :=
  Real.smoothTransition.contDiff.comp (by fun_prop)
lemma q_78 (r : ℝ) : 0 ≤ q_76 r:= Real.smoothTransition.nonneg _
lemma q_79 (r : ℝ) : q_76 r ≤ 1:= Real.smoothTransition.le_one _
lemma q_80 {r : ℝ} (hr : r ≤ 1) : q_76 r = 1 :=
  Real.smoothTransition.one_of_one_le (by linarith)
lemma q_81 {r : ℝ} (hr : 2 ≤ r) : q_76 r = 0 :=
  Real.smoothTransition.zero_of_nonpos (by linarith)
lemma q_82 {r : ℝ} (hr : r < 1) : deriv q_76 r = 0:= by
  have hev : q_76 =ᶠ[𝓝 r] fun _ => (1 : ℝ):= by
    filter_upwards [Iio_mem_nhds hr] with s hs
    exact q_80 hs.le
  rw [hev.deriv_eq,deriv_const]
lemma q_83 {r : ℝ} (hr : 2 < r) : deriv q_76 r = 0:= by
  have hev : q_76 =ᶠ[𝓝 r] fun _ => (0 : ℝ):= by
    filter_upwards [Ioi_mem_nhds hr] with s hs
    exact q_81 hs.le
  rw [hev.deriv_eq,deriv_const]
lemma q_84 : ∃ Mη : ℝ,0 < Mη ∧ ∀ r : ℝ, |deriv q_76 r| ≤ Mη := by
  have hd_cont : Continuous (deriv q_76) :=
    contDiff_zero.mp (contDiff_succ_iff_deriv.mp (q_77.of_le (WithTop.coe_le_coe.mpr le_top))).2.2
  obtain ⟨M,hM⟩:= (isCompact_Icc (a:= (1 : ℝ)) (b:= 2)).exists_bound_of_continuousOn hd_cont.continuousOn
  refine ⟨max M 1,lt_of_lt_of_le zero_lt_one (le_max_right _ _),fun r => ?_⟩
  by_cases h1 : r < 1
  · rw [q_82 h1,abs_zero]; exact le_trans zero_le_one (le_max_right _ _)
  · by_cases h2 : 2 < r
    · rw [q_83 h2,abs_zero]; exact le_trans zero_le_one (le_max_right _ _)
    · push Not at h1 h2
      have hb:= hM r ⟨h1,h2⟩
      rw [norm_eq_abs] at hb
      exact hb.trans (le_max_left _ _)
lemma q_85 {n : ℕ} {δ t : ℝ} (hδ : 0 < δ) (ht : 0 < t)
    {f : Space n → ℂ} (hf1 : Integrable f volume) (x : Space n) :
    P3A.q_54 n t (P3A.q_54 n δ f) x =
      𝓕⁻ (fun ξ : Space n =>
        (exp (-(π * (t * ‖ξ‖) ^ 2)) : ℂ) * (exp (-(π * δ ^ 2 * ‖ξ‖ ^ 2)) : ℂ) * 𝓕 f ξ) x:= by
  let h:= P3A.q_54 n δ f
  have hh_int : Integrable h volume:= P3A.q_55 hδ hf1
  have huG_int : Integrable (P3A.q_54 n t h) volume :=
    P3A.q_55 ht hh_int
  have huG_cont : Continuous (P3A.q_54 n t h):= by
    have heq : P3A.q_54 n t h =
        fun u => ∫ y : Space n,(P3A.q_46 n t (u - y) : ℂ) * h y:= by
      ext u
      change ∫ y : Space n,(P3A.q_46 n t y : ℂ) * h (u - y) = _
      have hmp : MeasurePreserving (fun y : Space n => u - y) volume volume :=
        Measure.measurePreserving_sub_left volume u
      rw [← hmp.integral_comp (MeasurableEquiv.subLeft u).measurableEmbedding
        (fun w => (P3A.q_46 n t w : ℂ) * h (u - w))]
      refine integral_congr_ae (Eventually.of_forall fun y => by simp)
    rw [heq]
    refine continuous_of_dominated
      (bound:= fun y => t ^ (-(n : ℤ)) * ‖h y‖) ?_ ?_ (hh_int.norm.const_mul _) ?_
    · intro u
      exact ((continuous_ofReal.comp ((P3A.q_48 t).comp
        (continuous_const.sub continuous_id))).aestronglyMeasurable).mul hh_int.aestronglyMeasurable
    · intro u
      refine Eventually.of_forall fun y => ?_
      rw [norm_mul,norm_real,norm_eq_abs,abs_of_pos (P3A.q_47 ht _)]
      refine mul_le_mul_of_nonneg_right ?_ (norm_nonneg _)
      unfold P3A.q_46
      exact mul_le_of_le_one_right (by positivity) (exp_le_one_iff.mpr (neg_nonpos.mpr (by positivity)))
    · refine Eventually.of_forall fun y => ?_
      exact (continuous_ofReal.comp ((P3A.q_48 t).comp
        (continuous_id.sub continuous_const))).mul continuous_const
  have hFuG : ∀ ξ : Space n, 𝓕 (P3A.q_54 n t h) ξ =
      (exp (-(π * (t * ‖ξ‖) ^ 2)) : ℂ) * (exp (-(π * δ ^ 2 * ‖ξ‖ ^ 2)) : ℂ) * 𝓕 f ξ := fun ξ => by
    rw [P3A.q_56 ht hh_int ξ,P3A.q_56 hδ hf1 ξ, ← mul_assoc]
    congr 2; congr 1; congr 1; ring
  have hFuG_int : Integrable (𝓕 (P3A.q_54 n t h)) volume:= by
    have hgauss_int : Integrable (fun ξ : Space n => exp (-(π * δ ^ 2 * ‖ξ‖ ^ 2))) volume:= by
      have h1:= (P3A.q_50 n).comp_smul hδ.ne'
      refine h1.congr (Eventually.of_forall fun ξ => ?_)
      dsimp only
      rw [norm_smul,norm_eq_abs,abs_of_pos hδ,mul_pow]; congr 1; ring
    refine (hgauss_int.const_mul (∫ z : Space n, ‖f z‖)).mono'
      (VectorFourier.fourierIntegral_continuous continuous_fourierChar (continuous_inner (𝕜 := ℝ)) huG_int).aestronglyMeasurable
      (Eventually.of_forall fun ξ => ?_)
    rw [hFuG ξ,norm_mul,norm_mul,norm_real,norm_real,norm_eq_abs,norm_eq_abs,
      abs_of_pos (exp_pos _),abs_of_pos (exp_pos _)]
    have h1 : exp (-(π * (t * ‖ξ‖) ^ 2)) ≤ 1:= exp_le_one_iff.mpr (neg_nonpos.mpr (by positivity))
    have h2 : ‖𝓕 f ξ‖ ≤ ∫ z : Space n, ‖f z‖ := by
      rw [fourier_eq]
      refine (norm_integral_le_integral_norm _).trans_eq (integral_congr_ae (Eventually.of_forall fun z => ?_))
      dsimp only
      rw [smul_def,smul_eq_mul,norm_mul,norm_coe,one_mul]
    calc exp (-(π * (t * ‖ξ‖) ^ 2)) * exp (-(π * δ ^ 2 * ‖ξ‖ ^ 2)) * ‖𝓕 f ξ‖
        ≤ 1 * exp (-(π * δ ^ 2 * ‖ξ‖ ^ 2)) * (∫ z : Space n, ‖f z‖):= by
          have:= exp_pos (-(π * δ ^ 2 * ‖ξ‖ ^ 2)); gcongr
      _ = (∫ z : Space n, ‖f z‖) * exp (-(π * δ ^ 2 * ‖ξ‖ ^ 2)):= by ring
  have hinv:= congrFun (huG_cont.fourierInv_fourier_eq huG_int hFuG_int) x
  rw [← hinv,Real.fourierInv_eq,Real.fourierInv_eq]
  exact integral_congr_ae (Eventually.of_forall fun ξ => by dsimp only; rw [hFuG ξ])
lemma q_86 {n : ℕ} (α : ℂ) {δ t : ℝ} (hδ : 0 < δ) (ht : 0 < t)
    {f : Space n → ℂ} (hf1 : Integrable f volume) {cGP : ℝ} (hcGP : 0 ≤ cGP)
    (hg_cont : Continuous (fun r : ℝ => P1.q_9 (α + (n : ℂ) / 2) r - (exp (-(π * r ^ 2)) : ℂ)))
    (hg_b : ∀ r : ℝ,0 ≤ r → ‖P1.q_9 (α + (n : ℂ) / 2) r - (exp (-(π * r ^ 2)) : ℂ)‖ ≤ cGP)
    (x : Space n) :
    let g : ℝ → ℂ:= fun r => P1.q_9 (α + (n : ℂ) / 2) r - (exp (-(π * r ^ 2)) : ℂ)
    let uG:= P3A.q_54 n t (P3A.q_54 n δ f) x
    let uLow:= 𝓕⁻ (fun ξ : Space n => ((q_76 (t * ‖ξ‖) : ℂ) * g (t * ‖ξ‖)) *
      (exp (-(π * δ ^ 2 * ‖ξ‖ ^ 2)) : ℂ) * 𝓕 f ξ) x
    let uDya : ℕ → ℂ:= fun j => 𝓕⁻ (fun ξ : Space n =>
      (((q_76 (t * ‖ξ‖ / (2 : ℝ) ^ (j + 1)) - q_76 (t * ‖ξ‖ / (2 : ℝ) ^ j) : ℝ) : ℂ) * g (t * ‖ξ‖)) *
        (exp (-(π * δ ^ 2 * ‖ξ‖ ^ 2)) : ℂ) * 𝓕 f ξ) x
    ofReal ‖P3B.q_60 n α δ t f x‖ ≤
      ofReal ‖uG‖ + ofReal ‖uLow‖ + ∑' j : ℕ,ofReal ‖uDya j‖ := by
  intro g uG uLow uDya
  have hgauss_int : Integrable (fun ξ : Space n => exp (-(π * δ ^ 2 * ‖ξ‖ ^ 2))) volume:= by
    have h1:= (P3A.q_50 n).comp_smul hδ.ne'
    refine h1.congr (Eventually.of_forall fun ξ => ?_)
    dsimp only
    rw [norm_smul,norm_eq_abs,abs_of_pos hδ,mul_pow]; congr 1; ring
  have hFf_cont : Continuous (𝓕 f) :=
    VectorFourier.fourierIntegral_continuous continuous_fourierChar (continuous_inner (𝕜 := ℝ)) hf1
  have hFf_bd : ∀ ξ : Space n, ‖𝓕 f ξ‖ ≤ ∫ z : Space n, ‖f z‖ := fun ξ => by
    rw [fourier_eq]
    refine (norm_integral_le_integral_norm _).trans_eq (integral_congr_ae (Eventually.of_forall fun z => ?_))
    dsimp only
    rw [smul_def,smul_eq_mul,norm_mul,norm_coe,one_mul]
  have hint_piece : ∀ (φ : ℝ → ℂ),Continuous φ → (∀ r ≥ 0, ‖φ r‖ ≤ 2 * (cGP + 1)) →
      Integrable (fun ξ : Space n => 𝐞 (inner ℝ ξ x) •
        (φ (t * ‖ξ‖) * (exp (-(π * δ ^ 2 * ‖ξ‖ ^ 2)) : ℂ) * 𝓕 f ξ)) volume:= by
    intro φ hφc hφb
    refine (hgauss_int.const_mul (2 * (cGP + 1) * ∫ z : Space n, ‖f z‖)).mono' ?_ (Eventually.of_forall fun ξ => ?_)
    · exact ((continuous_fourierChar.comp (continuous_id.inner continuous_const)).smul
        (((hφc.comp (continuous_const.mul continuous_norm)).mul
          (continuous_ofReal.comp (by fun_prop))).mul hFf_cont)).aestronglyMeasurable
    · rw [smul_def,smul_eq_mul,norm_mul,norm_coe,one_mul,norm_mul,norm_mul,
        norm_real,norm_eq_abs,abs_of_pos (exp_pos _)]
      have h1:= hφb (t * ‖ξ‖) (mul_nonneg ht.le (norm_nonneg ξ))
      have h2:= hFf_bd ξ
      calc ‖φ (t * ‖ξ‖)‖ * exp (-(π * δ ^ 2 * ‖ξ‖ ^ 2)) * ‖𝓕 f ξ‖
          ≤ (2 * (cGP + 1)) * exp (-(π * δ ^ 2 * ‖ξ‖ ^ 2)) * (∫ z : Space n, ‖f z‖):= by
            have:= exp_pos (-(π * δ ^ 2 * ‖ξ‖ ^ 2)); gcongr
        _ = 2 * (cGP + 1) * (∫ z : Space n, ‖f z‖) * exp (-(π * δ ^ 2 * ‖ξ‖ ^ 2)):= by ring
  have hiG : Integrable (fun ξ : Space n => 𝐞 (inner ℝ ξ x) •
      ((exp (-(π * (t * ‖ξ‖) ^ 2)) : ℂ) * (exp (-(π * δ ^ 2 * ‖ξ‖ ^ 2)) : ℂ) * 𝓕 f ξ)) volume :=
    hint_piece (fun r => (exp (-(π * r ^ 2)) : ℂ)) (continuous_ofReal.comp (by fun_prop))
      (fun r _ => by
        rw [norm_real,norm_eq_abs,abs_of_pos (exp_pos _)]
        exact (exp_le_one_iff.mpr (neg_nonpos.mpr (by positivity))).trans (by linarith))
  have hiLow : Integrable (fun ξ : Space n => 𝐞 (inner ℝ ξ x) •
      (((q_76 (t * ‖ξ‖) : ℂ) * g (t * ‖ξ‖)) * (exp (-(π * δ ^ 2 * ‖ξ‖ ^ 2)) : ℂ) * 𝓕 f ξ)) volume :=
    hint_piece (fun r => (q_76 r : ℂ) * g r) ((continuous_ofReal.comp q_77.continuous).mul hg_cont)
      (fun r hr => by
        rw [norm_mul,norm_real,norm_eq_abs,abs_of_nonneg (q_78 _)]
        exact (mul_le_of_le_one_left (norm_nonneg _) (q_79 _)).trans ((hg_b r hr).trans (by linarith)))
  have hiDya : ∀ j : ℕ,Integrable (fun ξ : Space n => 𝐞 (inner ℝ ξ x) •
      ((((q_76 (t * ‖ξ‖ / (2 : ℝ) ^ (j + 1)) - q_76 (t * ‖ξ‖ / (2 : ℝ) ^ j) : ℝ) : ℂ) * g (t * ‖ξ‖)) *
        (exp (-(π * δ ^ 2 * ‖ξ‖ ^ 2)) : ℂ) * 𝓕 f ξ)) volume:= fun j =>
    hint_piece (fun r => ((q_76 (r / (2 : ℝ) ^ (j + 1)) - q_76 (r / (2 : ℝ) ^ j) : ℝ) : ℂ) * g r)
      ((continuous_ofReal.comp ((q_77.continuous.comp (continuous_id.div_const _)).sub
        (q_77.continuous.comp (continuous_id.div_const _)))).mul hg_cont)
      (fun r hr => by
        rw [norm_mul,norm_real,norm_eq_abs]
        have hdiff : |q_76 (r / (2 : ℝ) ^ (j + 1)) - q_76 (r / (2 : ℝ) ^ j)| ≤ 2:= by
          have h1:= q_78 (r / (2 : ℝ) ^ (j + 1)); have h2:= q_79 (r / (2 : ℝ) ^ (j + 1))
          have h3:= q_78 (r / (2 : ℝ) ^ j); have h4:= q_79 (r / (2 : ℝ) ^ j)
          exact abs_le.mpr ⟨by linarith,by linarith⟩
        calc |q_76 (r / (2 : ℝ) ^ (j + 1)) - q_76 (r / (2 : ℝ) ^ j)| * ‖g r‖
            ≤ 2 * cGP:= mul_le_mul hdiff (hg_b r hr) (norm_nonneg _) zero_le_two
          _ ≤ 2 * (cGP + 1):= by linarith)
  have hsum_eq : ∀ N : ℕ,uG + uLow + ∑ j ∈ Finset.range N,uDya j =
      ∫ ξ : Space n, 𝐞 (inner ℝ ξ x) •
        (((exp (-(π * (t * ‖ξ‖) ^ 2)) : ℂ) + (q_76 (t * ‖ξ‖ / (2 : ℝ) ^ N) : ℂ) * g (t * ‖ξ‖)) *
          (exp (-(π * δ ^ 2 * ‖ξ‖ ^ 2)) : ℂ) * 𝓕 f ξ):= by
    intro N
    dsimp only [uG,uLow,uDya]
    rw [q_85 hδ ht hf1 x]
    simp_rw [Real.fourierInv_eq]
    have hiGL : Integrable (fun ξ : Space n =>
        𝐞 (inner ℝ ξ x) • ((exp (-(π * (t * ‖ξ‖) ^ 2)) : ℂ) * (exp (-(π * δ ^ 2 * ‖ξ‖ ^ 2)) : ℂ) * 𝓕 f ξ) +
        𝐞 (inner ℝ ξ x) • (((q_76 (t * ‖ξ‖) : ℂ) * g (t * ‖ξ‖)) * (exp (-(π * δ ^ 2 * ‖ξ‖ ^ 2)) : ℂ) * 𝓕 f ξ)) volume :=
      hiG.add hiLow
    rw [← integral_finsetSum _ (fun j _ => hiDya j),
      ← integral_add hiG hiLow,
      ← integral_add hiGL (integrable_finsetSum _ fun j _ => hiDya j)]
    refine integral_congr_ae (Eventually.of_forall fun ξ => ?_)
    have htele : q_76 (t * ‖ξ‖) + ∑ j ∈ Finset.range N,
        (q_76 (t * ‖ξ‖ / (2 : ℝ) ^ (j + 1)) - q_76 (t * ‖ξ‖ / (2 : ℝ) ^ j)) =
        q_76 (t * ‖ξ‖ / (2 : ℝ) ^ N):= by
      induction N with
      | zero => simp
      | succ k ihk => rw [Finset.sum_range_succ]; linarith
    dsimp only
    simp only [smul_def,smul_eq_mul]
    rw [← Finset.mul_sum, ← Finset.sum_mul, ← Finset.sum_mul, ← Finset.sum_mul, ← Complex.ofReal_sum]
    have hteleC : (q_76 (t * ‖ξ‖) : ℂ) +
        ((∑ j ∈ Finset.range N,(q_76 (t * ‖ξ‖ / (2 : ℝ) ^ (j + 1)) - q_76 (t * ‖ξ‖ / (2 : ℝ) ^ j)) : ℝ) : ℂ) =
        (q_76 (t * ‖ξ‖ / (2 : ℝ) ^ N) : ℂ):= by
      rw [← Complex.ofReal_add,htele]
    linear_combination (𝐞 (inner ℝ ξ x) : ℂ) * g (t * ‖ξ‖) *
      (exp (-(π * δ ^ 2 * ‖ξ‖ ^ 2)) : ℂ) * 𝓕 f ξ * hteleC
  have hlim : Tendsto (fun N : ℕ => uG + uLow + ∑ j ∈ Finset.range N,uDya j)
      atTop (𝓝 (P3B.q_60 n α δ t f x)):= by
    simp_rw [hsum_eq]
    unfold P3B.q_60
    refine tendsto_integral_of_dominated_convergence
      (fun ξ => (1 + cGP) * (∫ z : Space n, ‖f z‖) * exp (-(π * δ ^ 2 * ‖ξ‖ ^ 2)))
      ?_ (hgauss_int.const_mul _) ?_ ?_
    · intro N
      exact ((continuous_fourierChar.comp (continuous_id.inner continuous_const)).smul
        ((((continuous_ofReal.comp (by fun_prop)).add
          ((continuous_ofReal.comp (q_77.continuous.comp
            ((continuous_const.mul continuous_norm).div_const _))).mul
            (hg_cont.comp (continuous_const.mul continuous_norm)))).mul
          (continuous_ofReal.comp (by fun_prop))).mul hFf_cont)).aestronglyMeasurable
    · intro N
      refine Eventually.of_forall fun ξ => ?_
      rw [smul_def,smul_eq_mul,norm_mul,norm_coe,one_mul,norm_mul,norm_mul,
        norm_real,norm_eq_abs,abs_of_pos (exp_pos _)]
      have hsum_le : ‖(exp (-(π * (t * ‖ξ‖) ^ 2)) : ℂ) + (q_76 (t * ‖ξ‖ / (2 : ℝ) ^ N) : ℂ) * g (t * ‖ξ‖)‖ ≤ 1 + cGP:= by
        refine (norm_add_le _ _).trans (add_le_add ?_ ?_)
        · rw [norm_real,norm_eq_abs,abs_of_pos (exp_pos _)]
          exact exp_le_one_iff.mpr (neg_nonpos.mpr (by positivity))
        · rw [norm_mul,norm_real,norm_eq_abs,abs_of_nonneg (q_78 _)]
          exact (mul_le_of_le_one_left (norm_nonneg _) (q_79 _)).trans
            (hg_b (t * ‖ξ‖) (mul_nonneg ht.le (norm_nonneg ξ)))
      have h2:= hFf_bd ξ
      calc _ ≤ (1 + cGP) * exp (-(π * δ ^ 2 * ‖ξ‖ ^ 2)) * (∫ z : Space n, ‖f z‖):= by
            have:= exp_pos (-(π * δ ^ 2 * ‖ξ‖ ^ 2)); gcongr
        _ = (1 + cGP) * (∫ z : Space n, ‖f z‖) * exp (-(π * δ ^ 2 * ‖ξ‖ ^ 2)):= by ring
    · refine Eventually.of_forall fun ξ => ?_
      refine tendsto_const_nhds.congr' ?_
      obtain ⟨N0,hN0⟩:= exists_nat_gt (t * ‖ξ‖)
      filter_upwards [Filter.eventually_ge_atTop N0] with N hN
      have hle1 : t * ‖ξ‖ / (2 : ℝ) ^ N ≤ 1:= by
        rw [div_le_one (by positivity)]
        have h1 : (N0 : ℝ) ≤ (2 : ℝ) ^ N:= by
          have h2 : N0 < 2 ^ N:= lt_of_le_of_lt hN Nat.lt_two_pow_self
          exact_mod_cast h2.le
        linarith
      rw [q_80 hle1,Complex.ofReal_one,one_mul]
      congr 1; dsimp only [g]; ring
  have hnorm_lim : Tendsto (fun N : ℕ => ofReal ‖uG + uLow + ∑ j ∈ Finset.range N,uDya j‖)
      atTop (𝓝 (ofReal ‖P3B.q_60 n α δ t f x‖)) :=
    (ENNReal.continuous_ofReal.comp continuous_norm).continuousAt.tendsto.comp hlim
  refine le_of_tendsto hnorm_lim (Eventually.of_forall fun N => ?_)
  have htri : ‖uG + uLow + ∑ j ∈ Finset.range N,uDya j‖ ≤
      ‖uG‖ + ‖uLow‖ + ∑ j ∈ Finset.range N, ‖uDya j‖ :=
    (norm_add_le _ _).trans (add_le_add (norm_add_le _ _) (norm_sum_le _ _))
  calc ofReal ‖uG + uLow + ∑ j ∈ Finset.range N,uDya j‖
      ≤ ofReal (‖uG‖ + ‖uLow‖ + ∑ j ∈ Finset.range N, ‖uDya j‖):= ofReal_le_ofReal htri
    _ = ofReal ‖uG‖ + ofReal ‖uLow‖ + ∑ j ∈ Finset.range N,ofReal ‖uDya j‖ := by
        rw [ofReal_add (by positivity) (Finset.sum_nonneg fun _ _ => norm_nonneg _),
          ofReal_add (norm_nonneg _) (norm_nonneg _),
          ENNReal.ofReal_sum_of_nonneg fun _ _ => norm_nonneg _]
    _ ≤ ofReal ‖uG‖ + ofReal ‖uLow‖ + ∑' j : ℕ,ofReal ‖uDya j‖ :=
        add_le_add le_rfl (ENNReal.sum_le_tsum _)
lemma q_87 {n : ℕ} {g g' : ℝ → ℂ} {Mη cG cG' P δ : ℝ}
    (hMη : 0 < Mη) (hcG : 0 < cG) (hcG' : 0 < cG') (hP : 0 < P) (hδ : 0 < δ)
    (hη' : ∀ r : ℝ, |deriv q_76 r| ≤ Mη)
    (hg0 : g 0 = 0) (hg_deriv : ∀ r : ℝ,HasDerivAt g (g' r) r) (hg'_cont : Continuous g')
    (hg_b : ∀ r : ℝ,0 ≤ r → ‖g r‖ ≤ cG * P) (hg'_b : ∀ r : ℝ,0 ≤ r → ‖g' r‖ ≤ cG' * P)
    (hg_near : ∀ r : ℝ,0 ≤ r → r ≤ 2 → ‖g r‖ ≤ cG' * P * r)
    {f : Space n → ℂ} (hf1 : Integrable f volume) (hf2 : MemLp f 2 volume) :
    let uLow : ℝ → Space n → ℂ:= fun t x =>
      𝓕⁻ (fun ξ : Space n => ((q_76 (t * ‖ξ‖) : ℂ) * g (t * ‖ξ‖)) *
        (exp (-(π * δ ^ 2 * ‖ξ‖ ^ 2)) : ℂ) * 𝓕 f ξ) x
    let cLow : ℝ:= √(2 * √((4 * cG' ^ 2) * (4 * (Mη * cG + cG') ^ 2)))
    ∫⁻ x : Space n,(⨆ t : {t : ℝ // 0 < t},ofReal ‖uLow t.val x‖) ^ (2 : ℝ) ≤
      ofReal ((cLow * P) ^ 2) * ∫⁻ x : Space n,ofReal (‖f x‖ ^ (2 : ℝ)):= by
  intro uLow cLow
  let mLow : ℝ → ℂ:= fun r => (q_76 r : ℂ) * g r
  let mLow' : ℝ → ℂ:= fun r => ((deriv q_76 r : ℝ) : ℂ) * g r + (q_76 r : ℂ) * g' r
  have hm_deriv : ∀ r : ℝ,0 ≤ r → HasDerivAt mLow (mLow' r) r:= fun r _ => by
    have h1 : HasDerivAt (fun x : ℝ => (q_76 x : ℂ)) ((deriv q_76 r : ℝ) : ℂ) r :=
      ((q_77.differentiable (by simp) r).hasDerivAt).ofReal_comp
    exact h1.mul (hg_deriv r)
  have hm'_cont : ContinuousOn mLow' (Ici 0):= by
    have hd_cont : Continuous (deriv q_76) :=
      contDiff_zero.mp (contDiff_succ_iff_deriv.mp (q_77.of_le (WithTop.coe_le_coe.mpr le_top))).2.2
    have hg_cont : Continuous g:= continuous_iff_continuousAt.mpr fun r => (hg_deriv r).continuousAt
    exact (((continuous_ofReal.comp hd_cont).mul hg_cont).add
      ((continuous_ofReal.comp q_77.continuous).mul hg'_cont)).continuousOn
  have hm_bd : ∀ r : ℝ,0 ≤ r → ‖mLow r‖ ≤ cG * P ∧ ‖mLow' r‖ ≤ (Mη * cG + cG') * P:= fun r hr => by
    refine ⟨?_, ?_⟩
    · dsimp [mLow]; rw [norm_mul,norm_real,norm_eq_abs,abs_of_nonneg (q_78 _)]
      exact (mul_le_of_le_one_left (norm_nonneg _) (q_79 _)).trans (hg_b r hr)
    · dsimp [mLow']
      refine (norm_add_le _ _).trans ?_
      rw [norm_mul,norm_mul,norm_real,norm_real,norm_eq_abs,norm_eq_abs,
        abs_of_nonneg (q_78 _)]
      have ha1:= mul_le_mul (hη' r) (hg_b r hr) (norm_nonneg _) hMη.le
      have ha2:= (mul_le_of_le_one_left (norm_nonneg _) (q_79 r)).trans (hg'_b r hr)
      exact (add_le_add ha1 ha2).trans_eq (by ring)
  have hA_low : ∫⁻ r in Ioi (0 : ℝ),ofReal (‖mLow r‖ ^ 2 / r) ≤ ofReal (4 * (cG' * P) ^ 2):= by
    have hpt : ∀ r ∈ Ioi (0 : ℝ),ofReal (‖mLow r‖ ^ 2 / r) ≤
        (Ioc (0 : ℝ) 2).indicator (fun _ => ofReal (2 * (cG' * P) ^ 2)) r:= by
      intro r hr
      by_cases hr2 : r ≤ 2
      · rw [indicator_of_mem (Set.mem_Ioc.mpr ⟨hr,hr2⟩)]
        refine ofReal_le_ofReal ?_
        have hmle : ‖mLow r‖ ≤ cG' * P * r:= by
          dsimp [mLow]; rw [norm_mul,norm_real,norm_eq_abs,abs_of_nonneg (q_78 _)]
          exact (mul_le_of_le_one_left (norm_nonneg _) (q_79 r)).trans (hg_near r hr.le hr2)
        calc ‖mLow r‖ ^ 2 / r ≤ (cG' * P * r) ^ 2 / r :=
              div_le_div_of_nonneg_right (pow_le_pow_left₀ (norm_nonneg _) hmle 2) hr.le
          _ = (cG' * P) ^ 2 * r:= by field_simp [(Set.mem_Ioi.mp hr).ne']
          _ ≤ (cG' * P) ^ 2 * 2:= mul_le_mul_of_nonneg_left hr2 (sq_nonneg _)
          _ = 2 * (cG' * P) ^ 2:= by ring
      · push Not at hr2
        rw [indicator_of_notMem (fun h => by linarith [h.2])]
        simp [mLow,q_81 hr2.le]
    calc ∫⁻ r in Ioi (0 : ℝ),ofReal (‖mLow r‖ ^ 2 / r)
        ≤ ∫⁻ r in Ioi (0 : ℝ),(Ioc (0 : ℝ) 2).indicator (fun _ => ofReal (2 * (cG' * P) ^ 2)) r :=
          setLIntegral_mono_ae' measurableSet_Ioi (Eventually.of_forall hpt)
      _ = ∫⁻ _r in Ioc (0 : ℝ) 2,ofReal (2 * (cG' * P) ^ 2):= by
          rw [← lintegral_indicator measurableSet_Ioi, ← lintegral_indicator measurableSet_Ioc]
          refine lintegral_congr fun r => ?_
          by_cases hr : r ∈ Ioc (0 : ℝ) 2
          · rw [indicator_of_mem (Set.mem_Ioi.mpr hr.1),indicator_of_mem hr]
          · by_cases hr1 : r ∈ Ioi (0 : ℝ)
            · rw [indicator_of_mem hr1,indicator_of_notMem hr]
            · rw [indicator_of_notMem hr1,indicator_of_notMem hr]
      _ = ofReal (4 * (cG' * P) ^ 2):= by
          rw [setLIntegral_const,Real.volume_Ioc,sub_zero, ← ofReal_mul (by positivity)]
          congr 1; ring
  have hB_low : ∫⁻ r in Ioi (0 : ℝ),ofReal (r * ‖mLow' r‖ ^ 2) ≤
      ofReal (4 * ((Mη * cG + cG') * P) ^ 2):= by
    have hpt : ∀ r ∈ Ioi (0 : ℝ),ofReal (r * ‖mLow' r‖ ^ 2) ≤
        (Ioc (0 : ℝ) 2).indicator (fun _ => ofReal (2 * ((Mη * cG + cG') * P) ^ 2)) r:= by
      intro r hr
      by_cases hr2 : r ≤ 2
      · rw [indicator_of_mem (Set.mem_Ioc.mpr ⟨hr,hr2⟩)]
        refine ofReal_le_ofReal ?_
        have h1:= (hm_bd r hr.le).2
        exact mul_le_mul hr2 (pow_le_pow_left₀ (norm_nonneg _) h1 2) (sq_nonneg _) zero_le_two
      · push Not at hr2
        rw [indicator_of_notMem (fun h => by linarith [h.2])]
        simp [mLow',q_81 hr2.le,q_83 hr2]
    calc ∫⁻ r in Ioi (0 : ℝ),ofReal (r * ‖mLow' r‖ ^ 2)
        ≤ ∫⁻ r in Ioi (0 : ℝ),(Ioc (0 : ℝ) 2).indicator (fun _ => ofReal (2 * ((Mη * cG + cG') * P) ^ 2)) r :=
          setLIntegral_mono_ae' measurableSet_Ioi (Eventually.of_forall hpt)
      _ = ∫⁻ _r in Ioc (0 : ℝ) 2,ofReal (2 * ((Mη * cG + cG') * P) ^ 2):= by
          rw [← lintegral_indicator measurableSet_Ioi, ← lintegral_indicator measurableSet_Ioc]
          refine lintegral_congr fun r => ?_
          by_cases hr : r ∈ Ioc (0 : ℝ) 2
          · rw [indicator_of_mem (Set.mem_Ioi.mpr hr.1),indicator_of_mem hr]
          · by_cases hr1 : r ∈ Ioi (0 : ℝ)
            · rw [indicator_of_mem hr1,indicator_of_notMem hr]
            · rw [indicator_of_notMem hr1,indicator_of_notMem hr]
      _ = ofReal (4 * ((Mη * cG + cG') * P) ^ 2):= by
          rw [setLIntegral_const,Real.volume_Ioc,sub_zero, ← ofReal_mul (by positivity)]
          congr 1; ring
  have hrad:= q_75 (m:= mLow) (m' := mLow')
    (by simp [mLow,hg0]) hm_deriv hm'_cont (by positivity) (by positivity) (by positivity) (by positivity)
    hm_bd hA_low hB_low hδ hf1 hf2
  refine hrad.trans_eq ?_
  congr 2
  have hprod_eq : (4 * (cG' * P) ^ 2) * (4 * ((Mη * cG + cG') * P) ^ 2) =
      ((4 * cG' ^ 2) * (4 * (Mη * cG + cG') ^ 2)) * (P ^ 2) ^ 2:= by ring
  dsimp only [cLow]
  rw [hprod_eq,sqrt_mul (by positivity),sqrt_sq (sq_nonneg P),
    show 2 * (√((4 * cG' ^ 2) * (4 * (Mη * cG + cG') ^ 2)) * P ^ 2) =
      (2 * √((4 * cG' ^ 2) * (4 * (Mη * cG + cG') ^ 2))) * P ^ 2 by ring,
    mul_pow,Real.sq_sqrt (by positivity)]
lemma q_88 {n : ℕ} {g g' : ℝ → ℂ} {ε Mη cG cG' P δ : ℝ}
    (hε0 : 0 < ε) (hMη : 0 < Mη) (hcG : 0 < cG) (hcG' : 0 < cG') (hP : 0 < P) (hδ : 0 < δ)
    (hη' : ∀ r : ℝ, |deriv q_76 r| ≤ Mη)
    (hg0 : g 0 = 0) (hg_deriv : ∀ r : ℝ,HasDerivAt g (g' r) r) (hg'_cont : Continuous g')
    (hg_bd : ∀ r : ℝ,0 ≤ r → ‖g r‖ ≤ cG * P * (1 + r) ^ (-(1 / 2 + ε)))
    (hg'_bd : ∀ r : ℝ,0 ≤ r → ‖g' r‖ ≤ cG' * P * (1 + r) ^ (-(1 / 2 + ε)))
    {f : Space n → ℂ} (hf1 : Integrable f volume) (hf2 : MemLp f 2 volume) (j : ℕ) :
    let uDya : ℝ → Space n → ℂ:= fun t x =>
      𝓕⁻ (fun ξ : Space n =>
        (((q_76 (t * ‖ξ‖ / (2 : ℝ) ^ (j + 1)) - q_76 (t * ‖ξ‖ / (2 : ℝ) ^ j) : ℝ) : ℂ) * g (t * ‖ξ‖)) *
          (exp (-(π * δ ^ 2 * ‖ξ‖ ^ 2)) : ℂ) * 𝓕 f ξ) x
    let cDya : ℝ:= √(2 * √((16 * cG ^ 2) * (16 * (3 * Mη * cG + 2 * cG') ^ 2)))
    ∫⁻ x : Space n,(⨆ t : {t : ℝ // 0 < t},ofReal ‖uDya t.val x‖) ^ (2 : ℝ) ≤
      ofReal ((cDya * P * ((2 : ℝ) ^ (-ε)) ^ j) ^ 2) * ∫⁻ x : Space n,ofReal (‖f x‖ ^ (2 : ℝ)):= by
  intro uDya cDya
  let mDya : ℝ → ℂ:= fun r =>
    ((q_76 (r / (2 : ℝ) ^ (j + 1)) - q_76 (r / (2 : ℝ) ^ j) : ℝ) : ℂ) * g r
  let mDya' : ℝ → ℂ:= fun r =>
    (((deriv q_76 (r / (2 : ℝ) ^ (j + 1)) / (2 : ℝ) ^ (j + 1) -
       deriv q_76 (r / (2 : ℝ) ^ j) / (2 : ℝ) ^ j : ℝ) : ℂ) * g r) +
    (((q_76 (r / (2 : ℝ) ^ (j + 1)) - q_76 (r / (2 : ℝ) ^ j) : ℝ) : ℂ) * g' r)
  have h2j_pos : (0 : ℝ) < (2 : ℝ) ^ j:= by positivity
  have h2j_ge1 : (1 : ℝ) ≤ (2 : ℝ) ^ j:= one_le_pow₀ (by norm_num)
  have h2j1_pos : (0 : ℝ) < (2 : ℝ) ^ (j + 1):= by positivity
  have hm_deriv : ∀ r : ℝ,0 ≤ r → HasDerivAt mDya (mDya' r) r:= fun r _ => by
    have hd1 : HasDerivAt (fun x : ℝ => q_76 (x / (2 : ℝ) ^ (j + 1)))
        (deriv q_76 (r / (2 : ℝ) ^ (j + 1)) / (2 : ℝ) ^ (j + 1)) r:= by
      have hlin : HasDerivAt (fun x : ℝ => x / (2 : ℝ) ^ (j + 1)) ((2 : ℝ) ^ (j + 1))⁻¹ r:= by
        simpa [one_div] using (hasDerivAt_id r).div_const ((2 : ℝ) ^ (j + 1))
      exact (HasDerivAt.comp (h₂ := q_76) r ((q_77.differentiable (by simp) _).hasDerivAt) hlin).congr_deriv
        (by ring)
    have hd2 : HasDerivAt (fun x : ℝ => q_76 (x / (2 : ℝ) ^ j))
        (deriv q_76 (r / (2 : ℝ) ^ j) / (2 : ℝ) ^ j) r:= by
      have hlin : HasDerivAt (fun x : ℝ => x / (2 : ℝ) ^ j) ((2 : ℝ) ^ j)⁻¹ r:= by
        simpa [one_div] using (hasDerivAt_id r).div_const ((2 : ℝ) ^ j)
      exact (HasDerivAt.comp (h₂ := q_76) r ((q_77.differentiable (by simp) _).hasDerivAt) hlin).congr_deriv
        (by ring)
    exact (hd1.sub hd2).ofReal_comp.mul (hg_deriv r)
  have hm'_cont : ContinuousOn mDya' (Ici 0):= by
    have hd_cont : Continuous (deriv q_76) :=
      contDiff_zero.mp (contDiff_succ_iff_deriv.mp (q_77.of_le (WithTop.coe_le_coe.mpr le_top))).2.2
    have hg_cont : Continuous g:= continuous_iff_continuousAt.mpr fun r => (hg_deriv r).continuousAt
    exact (((continuous_ofReal.comp
      (((hd_cont.comp (continuous_id.div_const _)).div_const _).sub
        ((hd_cont.comp (continuous_id.div_const _)).div_const _))).mul hg_cont).add
      ((continuous_ofReal.comp
        ((q_77.continuous.comp (continuous_id.div_const _)).sub
          (q_77.continuous.comp (continuous_id.div_const _)))).mul hg'_cont)).continuousOn
  have hm_bd : ∀ r : ℝ,0 ≤ r →
      ‖mDya r‖ ≤ 2 * cG * P ∧ ‖mDya' r‖ ≤ (3 * Mη * cG + 2 * cG') * P:= fun r hr => by
    have h1r : (1 + r) ^ (-(1 / 2 + ε)) ≤ 1:= rpow_le_one_of_one_le_of_nonpos (by linarith) (by linarith)
    have hgr : ‖g r‖ ≤ cG * P:= (hg_bd r hr).trans (mul_le_of_le_one_right (by positivity) h1r)
    have hg'r : ‖g' r‖ ≤ cG' * P:= (hg'_bd r hr).trans (mul_le_of_le_one_right (by positivity) h1r)
    have hdiff : |q_76 (r / (2 : ℝ) ^ (j + 1)) - q_76 (r / (2 : ℝ) ^ j)| ≤ 2:= by
      have h1:= q_78 (r / (2 : ℝ) ^ (j + 1)); have h2:= q_79 (r / (2 : ℝ) ^ (j + 1))
      have h3:= q_78 (r / (2 : ℝ) ^ j); have h4:= q_79 (r / (2 : ℝ) ^ j)
      exact abs_le.mpr ⟨by linarith,by linarith⟩
    have hddiff : |deriv q_76 (r / (2 : ℝ) ^ (j + 1)) / (2 : ℝ) ^ (j + 1) -
        deriv q_76 (r / (2 : ℝ) ^ j) / (2 : ℝ) ^ j| ≤ 3 * Mη := by
      have h1 : |deriv q_76 (r / (2 : ℝ) ^ (j + 1)) / (2 : ℝ) ^ (j + 1)| ≤ Mη := by
        rw [abs_div,abs_of_pos h2j1_pos]
        exact (div_le_self (abs_nonneg _) (one_le_pow₀ (by norm_num))).trans (hη' _)
      have h2 : |deriv q_76 (r / (2 : ℝ) ^ j) / (2 : ℝ) ^ j| ≤ Mη := by
        rw [abs_div,abs_of_pos h2j_pos]
        exact (div_le_self (abs_nonneg _) h2j_ge1).trans (hη' _)
      exact (abs_sub _ _).trans (by linarith)
    refine ⟨?_, ?_⟩
    · dsimp [mDya]; rw [norm_mul,norm_real,norm_eq_abs]
      calc _ ≤ 2 * (cG * P):= mul_le_mul hdiff hgr (norm_nonneg _) zero_le_two
        _ = 2 * cG * P:= by ring
    · dsimp [mDya']
      refine (norm_add_le _ _).trans ?_
      rw [norm_mul,norm_mul,norm_real,norm_real,norm_eq_abs,norm_eq_abs]
      have ha1:= mul_le_mul hddiff hgr (norm_nonneg _) (by positivity)
      have ha2:= mul_le_mul hdiff hg'r (norm_nonneg _) zero_le_two
      exact (add_le_add ha1 ha2).trans_eq (by ring)
  have hsupp_zero : ∀ r : ℝ,r ∉ Ioc ((2 : ℝ) ^ j) ((2 : ℝ) ^ (j + 2)) → mDya r = 0 ∧ mDya' r = 0:= by
    intro r hr
    simp only [mem_Ioc,not_and_or,not_lt,not_le] at hr
    rcases hr with hlo | hhi
    · have h1 : r / (2 : ℝ) ^ j ≤ 1:= (div_le_one h2j_pos).mpr hlo
      have h2 : r / (2 : ℝ) ^ (j + 1) ≤ 1:= (div_le_one h2j1_pos).mpr (by rw [pow_succ]; linarith)
      have hlt2 : r / (2 : ℝ) ^ (j + 1) < 1:= (div_lt_one h2j1_pos).mpr (by rw [pow_succ]; linarith)
      by_cases hlt1 : r < (2 : ℝ) ^ j
      · have hd1:= q_82 hlt2
        have hd2:= q_82 ((div_lt_one h2j_pos).mpr hlt1)
        simp [mDya,mDya',q_80 h1,q_80 h2,hd1,hd2]
      · have heq : r = (2 : ℝ) ^ j:= le_antisymm hlo (not_lt.mp hlt1)
        have hd_at_1 : deriv q_76 1 = 0:= by
          have hd_cont : Continuous (deriv q_76) :=
            contDiff_zero.mp (contDiff_succ_iff_deriv.mp (q_77.of_le (WithTop.coe_le_coe.mpr le_top))).2.2
          have hlim : Tendsto (deriv q_76) (𝓝[<] 1) (𝓝 (deriv q_76 1)) :=
            (hd_cont.continuousAt.tendsto).mono_left nhdsWithin_le_nhds
          have h0 : Tendsto (deriv q_76) (𝓝[<] 1) (𝓝 0) :=
            tendsto_const_nhds.congr' (by filter_upwards [self_mem_nhdsWithin] with s hs; exact (q_82 hs).symm)
          exact tendsto_nhds_unique hlim h0
        have hd1:= q_82 hlt2
        dsimp only [mDya,mDya']
        rw [q_80 h1,q_80 h2,hd1,heq,div_self h2j_pos.ne',hd_at_1]
        simp
    · have h1 : 2 < r / (2 : ℝ) ^ (j + 1):= by
        rw [lt_div_iff₀ h2j1_pos]; rw [pow_succ] at hhi; linarith
      have h2 : 2 < r / (2 : ℝ) ^ j:= by
        rw [lt_div_iff₀ h2j_pos]; rw [pow_succ,pow_succ] at hhi; linarith
      simp [mDya,mDya',q_81 h1.le,q_81 h2.le,
        q_83 h1,q_83 h2]
  let Aj : ℝ:= 16 * cG ^ 2 * P ^ 2 * ((2 : ℝ) ^ j) ^ (-(1 + 2 * ε))
  let Bj : ℝ:= 16 * (3 * Mη * cG + 2 * cG') ^ 2 * P ^ 2 * ((2 : ℝ) ^ j) ^ (1 - 2 * ε)
  have hAj_int : ∫⁻ r in Ioi (0 : ℝ),ofReal (‖mDya r‖ ^ 2 / r) ≤ ofReal Aj:= by
    have hpt : ∀ r ∈ Ioi (0 : ℝ),ofReal (‖mDya r‖ ^ 2 / r) ≤
        (Ioc ((2 : ℝ) ^ j) ((2 : ℝ) ^ (j + 2))).indicator
          (fun _ => ofReal ((4 * cG ^ 2 * P ^ 2 * ((2 : ℝ) ^ j) ^ (-(1 + 2 * ε))) / (2 : ℝ) ^ j)) r:= by
      intro r hr
      by_cases hmem : r ∈ Ioc ((2 : ℝ) ^ j) ((2 : ℝ) ^ (j + 2))
      · rw [indicator_of_mem hmem]
        refine ofReal_le_ofReal ?_
        have h1r : (1 + r) ^ (-(1 / 2 + ε)) ≤ ((2 : ℝ) ^ j) ^ (-(1 / 2 + ε)) :=
          rpow_le_rpow_of_nonpos h2j_pos (by linarith [hmem.1]) (by linarith)
        have hgr : ‖g r‖ ≤ cG * P * ((2 : ℝ) ^ j) ^ (-(1 / 2 + ε)) :=
          (hg_bd r hr.le).trans (mul_le_mul_of_nonneg_left h1r (by positivity))
        have hdiff : |q_76 (r / (2 : ℝ) ^ (j + 1)) - q_76 (r / (2 : ℝ) ^ j)| ≤ 2:= by
          have h1:= q_78 (r / (2 : ℝ) ^ (j + 1)); have h2:= q_79 (r / (2 : ℝ) ^ (j + 1))
          have h3:= q_78 (r / (2 : ℝ) ^ j); have h4:= q_79 (r / (2 : ℝ) ^ j)
          exact abs_le.mpr ⟨by linarith,by linarith⟩
        have hmle : ‖mDya r‖ ≤ 2 * cG * P * ((2 : ℝ) ^ j) ^ (-(1 / 2 + ε)):= by
          dsimp [mDya]; rw [norm_mul,norm_real,norm_eq_abs]
          calc _ ≤ 2 * (cG * P * ((2 : ℝ) ^ j) ^ (-(1 / 2 + ε))):= mul_le_mul hdiff hgr (norm_nonneg _) zero_le_two
            _ = 2 * cG * P * ((2 : ℝ) ^ j) ^ (-(1 / 2 + ε)):= by ring
        have hsq : ‖mDya r‖ ^ 2 ≤ 4 * cG ^ 2 * P ^ 2 * ((2 : ℝ) ^ j) ^ (-(1 + 2 * ε)):= by
          calc ‖mDya r‖ ^ 2 ≤ (2 * cG * P * ((2 : ℝ) ^ j) ^ (-(1 / 2 + ε))) ^ 2 :=
                pow_le_pow_left₀ (norm_nonneg _) hmle 2
            _ = 4 * cG ^ 2 * P ^ 2 * (((2 : ℝ) ^ j) ^ (-(1 / 2 + ε))) ^ 2:= by ring
            _ = 4 * cG ^ 2 * P ^ 2 * ((2 : ℝ) ^ j) ^ (-(1 + 2 * ε)):= by
                congr 1; rw [← rpow_two, ← rpow_mul h2j_pos.le]; congr 1; ring
        exact (div_le_div_of_nonneg_right hsq hr.le).trans
          (div_le_div_of_nonneg_left (by positivity) h2j_pos hmem.1.le)
      · rw [indicator_of_notMem hmem,(hsupp_zero r hmem).1]; simp
    calc ∫⁻ r in Ioi (0 : ℝ),ofReal (‖mDya r‖ ^ 2 / r)
        ≤ ∫⁻ r in Ioi (0 : ℝ),(Ioc ((2 : ℝ) ^ j) ((2 : ℝ) ^ (j + 2))).indicator
            (fun _ => ofReal ((4 * cG ^ 2 * P ^ 2 * ((2 : ℝ) ^ j) ^ (-(1 + 2 * ε))) / (2 : ℝ) ^ j)) r :=
          setLIntegral_mono_ae' measurableSet_Ioi (Eventually.of_forall hpt)
      _ = ∫⁻ _r in Ioc ((2 : ℝ) ^ j) ((2 : ℝ) ^ (j + 2)),
            ofReal ((4 * cG ^ 2 * P ^ 2 * ((2 : ℝ) ^ j) ^ (-(1 + 2 * ε))) / (2 : ℝ) ^ j):= by
          rw [← lintegral_indicator measurableSet_Ioi, ← lintegral_indicator measurableSet_Ioc]
          refine lintegral_congr fun r => ?_
          by_cases hr : r ∈ Ioc ((2 : ℝ) ^ j) ((2 : ℝ) ^ (j + 2))
          · have hr0 : r ∈ Ioi (0 : ℝ):= lt_trans h2j_pos hr.1
            rw [indicator_of_mem hr0,indicator_of_mem hr]
          · by_cases hr0 : r ∈ Ioi (0 : ℝ)
            · rw [indicator_of_mem hr0,indicator_of_notMem hr]
            · rw [indicator_of_notMem hr0,indicator_of_notMem hr]
      _ ≤ ofReal Aj:= by
          rw [setLIntegral_const,Real.volume_Ioc, ← ofReal_mul (by positivity)]
          refine ofReal_le_ofReal ?_
          have hlen : (2 : ℝ) ^ (j + 2) - (2 : ℝ) ^ j ≤ 4 * (2 : ℝ) ^ j:= by rw [pow_succ,pow_succ]; linarith
          calc (4 * cG ^ 2 * P ^ 2 * ((2 : ℝ) ^ j) ^ (-(1 + 2 * ε))) / (2 : ℝ) ^ j * ((2 : ℝ) ^ (j + 2) - (2 : ℝ) ^ j)
              ≤ (4 * cG ^ 2 * P ^ 2 * ((2 : ℝ) ^ j) ^ (-(1 + 2 * ε))) / (2 : ℝ) ^ j * (4 * (2 : ℝ) ^ j) :=
                mul_le_mul_of_nonneg_left hlen (by positivity)
            _ = Aj:= by dsimp [Aj]; field_simp [h2j_pos.ne']; ring
  have hBj_int : ∫⁻ r in Ioi (0 : ℝ),ofReal (r * ‖mDya' r‖ ^ 2) ≤ ofReal Bj:= by
    have hpt : ∀ r ∈ Ioi (0 : ℝ),ofReal (r * ‖mDya' r‖ ^ 2) ≤
        (Ioc ((2 : ℝ) ^ j) ((2 : ℝ) ^ (j + 2))).indicator
          (fun _ => ofReal ((2 : ℝ) ^ (j + 2) * ((3 * Mη * cG + 2 * cG') * P) ^ 2 * ((2 : ℝ) ^ j) ^ (-(1 + 2 * ε)))) r:= by
      intro r hr
      by_cases hmem : r ∈ Ioc ((2 : ℝ) ^ j) ((2 : ℝ) ^ (j + 2))
      · rw [indicator_of_mem hmem]
        refine ofReal_le_ofReal ?_
        have h1r : (1 + r) ^ (-(1 / 2 + ε)) ≤ ((2 : ℝ) ^ j) ^ (-(1 / 2 + ε)) :=
          rpow_le_rpow_of_nonpos h2j_pos (by linarith [hmem.1]) (by linarith)
        have hgr : ‖g r‖ ≤ cG * P * ((2 : ℝ) ^ j) ^ (-(1 / 2 + ε)) :=
          (hg_bd r hr.le).trans (mul_le_mul_of_nonneg_left h1r (by positivity))
        have hg'r : ‖g' r‖ ≤ cG' * P * ((2 : ℝ) ^ j) ^ (-(1 / 2 + ε)) :=
          (hg'_bd r hr.le).trans (mul_le_mul_of_nonneg_left h1r (by positivity))
        have hdiff : |q_76 (r / (2 : ℝ) ^ (j + 1)) - q_76 (r / (2 : ℝ) ^ j)| ≤ 2:= by
          have h1:= q_78 (r / (2 : ℝ) ^ (j + 1)); have h2:= q_79 (r / (2 : ℝ) ^ (j + 1))
          have h3:= q_78 (r / (2 : ℝ) ^ j); have h4:= q_79 (r / (2 : ℝ) ^ j)
          exact abs_le.mpr ⟨by linarith,by linarith⟩
        have hddiff : |deriv q_76 (r / (2 : ℝ) ^ (j + 1)) / (2 : ℝ) ^ (j + 1) -
            deriv q_76 (r / (2 : ℝ) ^ j) / (2 : ℝ) ^ j| ≤ 3 * Mη := by
          have h1 : |deriv q_76 (r / (2 : ℝ) ^ (j + 1)) / (2 : ℝ) ^ (j + 1)| ≤ Mη := by
            rw [abs_div,abs_of_pos h2j1_pos]
            exact (div_le_self (abs_nonneg _) (one_le_pow₀ (by norm_num))).trans (hη' _)
          have h2 : |deriv q_76 (r / (2 : ℝ) ^ j) / (2 : ℝ) ^ j| ≤ Mη := by
            rw [abs_div,abs_of_pos h2j_pos]
            exact (div_le_self (abs_nonneg _) h2j_ge1).trans (hη' _)
          exact (abs_sub _ _).trans (by linarith)
        have hm'le : ‖mDya' r‖ ≤ (3 * Mη * cG + 2 * cG') * P * ((2 : ℝ) ^ j) ^ (-(1 / 2 + ε)):= by
          dsimp [mDya']
          refine (norm_add_le _ _).trans ?_
          rw [norm_mul,norm_mul,norm_real,norm_real,norm_eq_abs,norm_eq_abs]
          have ha1:= mul_le_mul hddiff hgr (norm_nonneg _) (by positivity)
          have ha2:= mul_le_mul hdiff hg'r (norm_nonneg _) zero_le_two
          exact (add_le_add ha1 ha2).trans_eq (by ring)
        have hsq : ‖mDya' r‖ ^ 2 ≤ ((3 * Mη * cG + 2 * cG') * P) ^ 2 * ((2 : ℝ) ^ j) ^ (-(1 + 2 * ε)):= by
          calc ‖mDya' r‖ ^ 2 ≤ ((3 * Mη * cG + 2 * cG') * P * ((2 : ℝ) ^ j) ^ (-(1 / 2 + ε))) ^ 2 :=
                pow_le_pow_left₀ (norm_nonneg _) hm'le 2
            _ = ((3 * Mη * cG + 2 * cG') * P) ^ 2 * (((2 : ℝ) ^ j) ^ (-(1 / 2 + ε))) ^ 2:= by ring
            _ = ((3 * Mη * cG + 2 * cG') * P) ^ 2 * ((2 : ℝ) ^ j) ^ (-(1 + 2 * ε)):= by
                congr 1; rw [← rpow_two, ← rpow_mul h2j_pos.le]; congr 1; ring
        calc r * ‖mDya' r‖ ^ 2 ≤ (2 : ℝ) ^ (j + 2) * (((3 * Mη * cG + 2 * cG') * P) ^ 2 * ((2 : ℝ) ^ j) ^ (-(1 + 2 * ε))) :=
              mul_le_mul hmem.2 hsq (sq_nonneg _) (by positivity)
          _ = (2 : ℝ) ^ (j + 2) * ((3 * Mη * cG + 2 * cG') * P) ^ 2 * ((2 : ℝ) ^ j) ^ (-(1 + 2 * ε)):= by ring
      · rw [indicator_of_notMem hmem,(hsupp_zero r hmem).2]; simp
    calc ∫⁻ r in Ioi (0 : ℝ),ofReal (r * ‖mDya' r‖ ^ 2)
        ≤ ∫⁻ r in Ioi (0 : ℝ),(Ioc ((2 : ℝ) ^ j) ((2 : ℝ) ^ (j + 2))).indicator
            (fun _ => ofReal ((2 : ℝ) ^ (j + 2) * ((3 * Mη * cG + 2 * cG') * P) ^ 2 * ((2 : ℝ) ^ j) ^ (-(1 + 2 * ε)))) r :=
          setLIntegral_mono_ae' measurableSet_Ioi (Eventually.of_forall hpt)
      _ = ∫⁻ _r in Ioc ((2 : ℝ) ^ j) ((2 : ℝ) ^ (j + 2)),
            ofReal ((2 : ℝ) ^ (j + 2) * ((3 * Mη * cG + 2 * cG') * P) ^ 2 * ((2 : ℝ) ^ j) ^ (-(1 + 2 * ε))):= by
          rw [← lintegral_indicator measurableSet_Ioi, ← lintegral_indicator measurableSet_Ioc]
          refine lintegral_congr fun r => ?_
          by_cases hr : r ∈ Ioc ((2 : ℝ) ^ j) ((2 : ℝ) ^ (j + 2))
          · have hr0 : r ∈ Ioi (0 : ℝ):= lt_trans h2j_pos hr.1
            rw [indicator_of_mem hr0,indicator_of_mem hr]
          · by_cases hr0 : r ∈ Ioi (0 : ℝ)
            · rw [indicator_of_mem hr0,indicator_of_notMem hr]
            · rw [indicator_of_notMem hr0,indicator_of_notMem hr]
      _ ≤ ofReal Bj:= by
          rw [setLIntegral_const,Real.volume_Ioc, ← ofReal_mul (by positivity)]
          refine ofReal_le_ofReal ?_
          have hlen : (2 : ℝ) ^ (j + 2) - (2 : ℝ) ^ j ≤ 4 * (2 : ℝ) ^ j:= by rw [pow_succ,pow_succ]; linarith
          have h2pow : (2 : ℝ) ^ (j + 2) * (4 * (2 : ℝ) ^ j) * ((2 : ℝ) ^ j) ^ (-(1 + 2 * ε)) =
              16 * ((2 : ℝ) ^ j) ^ (1 - 2 * ε):= by
            have h1 : (2 : ℝ) ^ (j + 2) * (4 * (2 : ℝ) ^ j) = 16 * ((2 : ℝ) ^ j) ^ (2 : ℝ):= by
              rw [rpow_two,pow_succ,pow_succ]; ring
            rw [h1,mul_assoc, ← rpow_add h2j_pos]; congr 2; ring
          calc (2 : ℝ) ^ (j + 2) * ((3 * Mη * cG + 2 * cG') * P) ^ 2 * ((2 : ℝ) ^ j) ^ (-(1 + 2 * ε)) *
                ((2 : ℝ) ^ (j + 2) - (2 : ℝ) ^ j)
              ≤ (2 : ℝ) ^ (j + 2) * ((3 * Mη * cG + 2 * cG') * P) ^ 2 * ((2 : ℝ) ^ j) ^ (-(1 + 2 * ε)) *
                (4 * (2 : ℝ) ^ j):= mul_le_mul_of_nonneg_left hlen (by positivity)
            _ = ((2 : ℝ) ^ (j + 2) * (4 * (2 : ℝ) ^ j) * ((2 : ℝ) ^ j) ^ (-(1 + 2 * ε))) *
                ((3 * Mη * cG + 2 * cG') * P) ^ 2:= by ring
            _ = Bj:= by rw [h2pow]; dsimp [Bj]; ring
  have hrad:= q_75 (m:= mDya) (m' := mDya')
    (by simp [mDya,hg0]) hm_deriv hm'_cont (by positivity) (by positivity) (by positivity) (by positivity)
    hm_bd hAj_int hBj_int hδ hf1 hf2
  refine hrad.trans_eq ?_
  congr 2
  have h2eps_eq : ((2 : ℝ) ^ j) ^ (-(1 + 2 * ε)) * ((2 : ℝ) ^ j) ^ (1 - 2 * ε) = (((2 : ℝ) ^ (-ε)) ^ j) ^ 4:= by
    rw [← rpow_add h2j_pos,show -(1 + 2 * ε) + (1 - 2 * ε) = -4 * ε by ring,
      ← rpow_natCast (2 : ℝ) j, ← rpow_mul two_pos.le,
      ← rpow_natCast ((2 : ℝ) ^ (-ε)) j, ← rpow_mul two_pos.le,
      ← rpow_natCast _ 4, ← rpow_mul two_pos.le]
    congr 1; ring
  have hprod_eq : Aj * Bj =
      ((16 * cG ^ 2) * (16 * (3 * Mη * cG + 2 * cG') ^ 2)) * (P ^ 2 * (((2 : ℝ) ^ (-ε)) ^ j) ^ 2) ^ 2:= by
    dsimp [Aj,Bj]
    calc 16 * cG ^ 2 * P ^ 2 * ((2 : ℝ) ^ j) ^ (-(1 + 2 * ε)) *
          (16 * (3 * Mη * cG + 2 * cG') ^ 2 * P ^ 2 * ((2 : ℝ) ^ j) ^ (1 - 2 * ε))
        = ((16 * cG ^ 2) * (16 * (3 * Mη * cG + 2 * cG') ^ 2)) * P ^ 4 *
          (((2 : ℝ) ^ j) ^ (-(1 + 2 * ε)) * ((2 : ℝ) ^ j) ^ (1 - 2 * ε)):= by ring
      _ = _:= by rw [h2eps_eq]; ring
  dsimp only [cDya]
  rw [hprod_eq,sqrt_mul (by positivity),sqrt_sq (by positivity),
    show 2 * (√((16 * cG ^ 2) * (16 * (3 * Mη * cG + 2 * cG') ^ 2)) * (P ^ 2 * (((2 : ℝ) ^ (-ε)) ^ j) ^ 2)) =
      (2 * √((16 * cG ^ 2) * (16 * (3 * Mη * cG + 2 * cG') ^ 2))) * (P * ((2 : ℝ) ^ (-ε)) ^ j) ^ 2 by ring,
    mul_pow,mul_pow,mul_pow,Real.sq_sqrt (by positivity)]
  ring
lemma q_89 {a : ℂ} {ε : ℝ} (hε0 : 0 < ε) (hε1 : ε < 1 / 2)
    (hare : a.re = 1 + ε) :
    let Kε : ℝ:= max (3 / (1 / 2 + ε))
      ((Gamma (1 + ε) / (√π * Gamma (3 / 2 + ε))) *
        (2 / (1 / 2 + ε) + 3 / (π * (1 / 2 - ε)) + 2 / π) * 3)
    let cG : ℝ:= Kε + 2
    let cG' : ℝ:= 2 * π * Kε + 4 * π
    let P : ℝ:= (1 + ‖a‖) ^ 2
    let g : ℝ → ℂ:= fun r => P1.q_9 a r - (exp (-(π * r ^ 2)) : ℂ)
    let g' : ℝ → ℂ:= fun r => deriv (fun x : ℝ => P1.q_9 a x) r -
      ((-(2 * π * r) * exp (-(π * r ^ 2)) : ℝ) : ℂ)
    g 0 = 0 ∧
    (∀ r : ℝ,HasDerivAt g (g' r) r) ∧
    Continuous g ∧
    Continuous g' ∧
    (∀ r : ℝ,0 ≤ r → ‖g r‖ ≤ cG * P * (1 + r) ^ (-(1 / 2 + ε))) ∧
    (∀ r : ℝ,0 ≤ r → ‖g' r‖ ≤ cG' * P * (1 + r) ^ (-(1 / 2 + ε))) ∧
    (∀ r : ℝ,0 ≤ r → r ≤ 2 → ‖g r‖ ≤ cG' * P * r):= by
  intro Kε cG cG' P g g'
  have hKε_pos : 0 < Kε := lt_of_lt_of_le (div_pos (by norm_num) (by positivity)) (le_max_left _ _)
  have hP_ge1 : 1 ≤ P:= by dsimp [P]; nlinarith [norm_nonneg a]
  have hP_pos : 0 < P:= by linarith
  have hg0 : g 0 = 0:= by simp [g,P1.q_11]
  have hg_deriv : ∀ r : ℝ,HasDerivAt g (g' r) r:= fun r => by
    have h1:= P1.q_23 (by linarith : 1 / 2 < a.re) r
    have h1' : HasDerivAt (fun x : ℝ => P1.q_9 a x)
        (deriv (fun x : ℝ => P1.q_9 a x) r) r:= by
      rw [h1.deriv]; exact h1
    have h2 : HasDerivAt (fun x : ℝ => exp (-(π * x ^ 2))) (-(2 * π * r) * exp (-(π * r ^ 2))) r:= by
      have hsq : HasDerivAt (fun x : ℝ => -(π * x ^ 2)) (-(2 * π * r)) r :=
        (((hasDerivAt_pow 2 r).const_mul π).neg).congr_deriv (by ring)
      exact ((Real.hasDerivAt_exp _).comp r hsq).congr_deriv (by ring)
    exact h1'.sub h2.ofReal_comp
  have hg_cont : Continuous g:= continuous_iff_continuousAt.mpr fun r => (hg_deriv r).continuousAt
  have hg'_cont : Continuous g' := by
    have hderiv_eq : (fun r : ℝ => deriv (fun x : ℝ => P1.q_9 a x) r) =
        fun r : ℝ => (-2 * (π : ℂ) ^ 2 * (r : ℂ) / a) * P1.q_9 (a + 1) r:= by
      ext r; exact (P1.q_19 (by linarith : 0 < a.re) r).deriv
    have hc1 : Continuous (fun r : ℝ => deriv (fun x : ℝ => P1.q_9 a x) r):= by
      rw [hderiv_eq]
      have hcp : Continuous (fun r : ℝ => P1.q_9 (a + 1) r):= continuous_iff_continuousAt.mpr fun r =>
        (P1.q_19 (by simp; linarith : 0 < (a + 1).re) r).continuousAt
      exact ((continuous_const.mul continuous_ofReal).div_const a).mul hcp
    exact hc1.sub (continuous_ofReal.comp (by fun_prop))
  have hg_bd : ∀ r : ℝ,0 ≤ r → ‖g r‖ ≤ cG * P * (1 + r) ^ (-(1 / 2 + ε)):= by
    intro r hr
    have h1:= P1.q_22 hε0 hε1 hare hr
    have hinv_le : (1 + r) ^ (-(1 : ℝ)) ≤ (1 + r) ^ (-(1 / 2 + ε)) :=
      rpow_le_rpow_of_exponent_le (by linarith) (by linarith)
    have hexp_le : exp (-(π * r ^ 2)) ≤ 2 * (1 + r) ^ (-(1 / 2 + ε)):= by
      have h1r : 1 + r ≤ 2 * exp (π * r ^ 2):= by
        have he:= Real.add_one_le_exp (π * r ^ 2)
        by_cases hr1 : r ≤ 1
        · nlinarith [pi_pos,sq_nonneg r]
        · push Not at hr1
          have hr2 : r ≤ r ^ 2:= by nlinarith
          nlinarith [Real.two_le_pi,hr2,he]
      have h2 : exp (-(π * r ^ 2)) ≤ 2 * (1 + r) ^ (-(1 : ℝ)):= by
        rw [exp_neg,rpow_neg_one, ← one_div, ← div_eq_mul_inv,
          div_le_div_iff₀ (exp_pos _) (by linarith)]
        linarith
      exact h2.trans (mul_le_mul_of_nonneg_left hinv_le (by norm_num))
    calc ‖g r‖ ≤ ‖P1.q_9 a r‖ + ‖(exp (-(π * r ^ 2)) : ℂ)‖ := norm_sub_le _ _
      _ ≤ Kε * P * (1 + r) ^ (-(1 / 2 + ε)) + 2 * (1 + r) ^ (-(1 / 2 + ε)):= by
          rw [norm_real,norm_eq_abs,abs_of_pos (exp_pos _)]
          exact add_le_add h1 hexp_le
      _ ≤ Kε * P * (1 + r) ^ (-(1 / 2 + ε)) + 2 * P * (1 + r) ^ (-(1 / 2 + ε)):= by
          have : 0 ≤ (1 + r) ^ (-(1 / 2 + ε)):= by positivity
          nlinarith
      _ = cG * P * (1 + r) ^ (-(1 / 2 + ε)):= by dsimp [cG]; ring
  have hg'_bd : ∀ r : ℝ,0 ≤ r → ‖g' r‖ ≤ cG' * P * (1 + r) ^ (-(1 / 2 + ε)):= by
    intro r hr
    have h1:= P1.q_24 hε0 hε1 hare hr
    have hinv_le : (1 + r) ^ (-(1 : ℝ)) ≤ (1 + r) ^ (-(1 / 2 + ε)) :=
      rpow_le_rpow_of_exponent_le (by linarith) (by linarith)
    have hexp_le : 2 * π * r * exp (-(π * r ^ 2)) ≤ 4 * π * (1 + r) ^ (-(1 / 2 + ε)):= by
      have h1r : 2 * π * r * (1 + r) ≤ 4 * π * exp (π * r ^ 2):= by
        have he:= Real.add_one_le_exp (π * r ^ 2)
        by_cases hr1 : r ≤ 1
        · have hr1r : r * (1 + r) ≤ 2:= by nlinarith
          have h1e : 1 ≤ exp (π * r ^ 2):= by nlinarith [pi_pos,sq_nonneg r,he]
          nlinarith [pi_pos,hr1r,h1e]
        · push Not at hr1
          have hr2 : 1 + r ≤ 2 * r:= by linarith
          have hsq : r * (1 + r) ≤ 2 * r ^ 2:= by nlinarith
          have hpi2 : 2 * r ^ 2 ≤ π * r ^ 2:= mul_le_mul_of_nonneg_right Real.two_le_pi (sq_nonneg r)
          have hcore : r * (1 + r) ≤ 2 * exp (π * r ^ 2):= by linarith [exp_pos (π * r ^ 2)]
          nlinarith [pi_pos,hcore]
      have h2 : 2 * π * r * exp (-(π * r ^ 2)) ≤ 4 * π * (1 + r) ^ (-(1 : ℝ)):= by
        rw [exp_neg,rpow_neg_one, ← div_eq_mul_inv, ← div_eq_mul_inv,
          div_le_div_iff₀ (exp_pos _) (by linarith)]
        linarith
      exact h2.trans (mul_le_mul_of_nonneg_left hinv_le (by positivity))
    calc ‖g' r‖ ≤ ‖deriv (fun x : ℝ => P1.q_9 a x) r‖ +
          ‖((-(2 * π * r) * exp (-(π * r ^ 2)) : ℝ) : ℂ)‖ := norm_sub_le _ _
      _ ≤ (2 * π * Kε) * P * (1 + r) ^ (-(1 / 2 + ε)) + 4 * π * (1 + r) ^ (-(1 / 2 + ε)):= by
          rw [norm_real,norm_eq_abs,abs_mul,abs_neg,abs_mul,abs_of_pos (by positivity : 0 < 2 * π),
            abs_of_nonneg hr,abs_of_pos (exp_pos _)]
          exact add_le_add h1 hexp_le
      _ ≤ (2 * π * Kε) * P * (1 + r) ^ (-(1 / 2 + ε)) + 4 * π * P * (1 + r) ^ (-(1 / 2 + ε)):= by
          have h4P : 4 * π ≤ 4 * π * P:= le_mul_of_one_le_right (by positivity) hP_ge1
          have : 0 ≤ (1 + r) ^ (-(1 / 2 + ε)):= by positivity
          nlinarith
      _ = cG' * P * (1 + r) ^ (-(1 / 2 + ε)):= by dsimp [cG']; ring
  have hg_near : ∀ r : ℝ,0 ≤ r → r ≤ 2 → ‖g r‖ ≤ cG' * P * r:= fun r hr0 hr2 => by
    have hgr:= P1.q_25 hε0 hε1 hare hr0 hr2
    refine hgr.trans (mul_le_mul_of_nonneg_right ?_ hr0)
    have h4P : 4 * π ≤ 4 * π * P:= le_mul_of_one_le_right (by positivity) hP_ge1
    change 2 * π * Kε * P + 4 * π ≤ (2 * π * Kε + 4 * π) * P
    linarith
  exact ⟨hg0,hg_deriv,hg_cont,hg'_cont,hg_bd,hg'_bd,hg_near⟩
lemma q_90 (n : ℕ) {ε : ℝ} (hε0 : 0 < ε) (hε1 : ε < 1 / 2) :
    ∃ C : ℝ,0 < C ∧ ∀ (α : ℂ),(α + (n : ℂ) / 2).re = 1 + ε → ∀ (δ : ℝ),0 < δ →
      ∀ (f : Space n → ℂ),Integrable f volume → MemLp f 2 volume →
        ∫⁻ x : Space n,(⨆ t : {t : ℝ // 0 < t},ofReal ‖P3B.q_60 n α δ t.val f x‖) ^ (2 : ℝ) ≤
          ofReal ((C * (1 + ‖α + (n : ℂ) / 2‖) ^ 2) ^ 2) * ∫⁻ x : Space n,ofReal (‖f x‖ ^ (2 : ℝ)):= by
  obtain ⟨Cg2,hCg2,hGaussMax⟩:= P3A.q_59 n
  obtain ⟨Mη,hMη,hη'⟩:= q_84
  let Kε : ℝ:= max (3 / (1 / 2 + ε))
    ((Gamma (1 + ε) / (√π * Gamma (3 / 2 + ε))) *
      (2 / (1 / 2 + ε) + 3 / (π * (1 / 2 - ε)) + 2 / π) * 3)
  have hKε_pos : 0 < Kε := lt_of_lt_of_le (div_pos (by norm_num) (by positivity)) (le_max_left _ _)
  have h2eps_lt : (2 : ℝ) ^ (-ε) < 1:= rpow_lt_one_of_one_lt_of_neg one_lt_two (by linarith)
  have h2eps_pos : 0 < (2 : ℝ) ^ (-ε):= rpow_pos_of_pos two_pos _
  let cG : ℝ:= Kε + 2
  let cG' : ℝ:= 2 * π * Kε + 4 * π
  have hcG_pos : 0 < cG:= by dsimp [cG]; positivity
  have hcG'_pos : 0 < cG' := by dsimp [cG']; positivity
  let cLow : ℝ:= √(2 * √((4 * cG' ^ 2) * (4 * (Mη * cG + cG') ^ 2)))
  let cDya : ℝ:= √(2 * √((16 * cG ^ 2) * (16 * (3 * Mη * cG + 2 * cG') ^ 2)))
  let Ctot : ℝ:= √Cg2 + cLow + cDya / (1 - (2 : ℝ) ^ (-ε)) + 1
  have hCtot_pos : 0 < Ctot:= by dsimp [Ctot]; positivity
  refine ⟨Ctot,hCtot_pos,fun α hare δ hδ f hf1 hf2 => ?_⟩
  set a : ℂ:= α + (n : ℂ) / 2 with ha_def
  let P : ℝ:= (1 + ‖a‖) ^ 2
  have hP_ge1 : 1 ≤ P:= by dsimp [P]; nlinarith [norm_nonneg a]
  have hP_pos : 0 < P:= by linarith
  let g : ℝ → ℂ:= fun r => P1.q_9 a r - (exp (-(π * r ^ 2)) : ℂ)
  let g' : ℝ → ℂ:= fun r => deriv (fun x : ℝ => P1.q_9 a x) r -
    ((-(2 * π * r) * exp (-(π * r ^ 2)) : ℝ) : ℂ)
  obtain ⟨hg0,hg_deriv,hg_cont,hg'_cont,hg_bd,hg'_bd,hg_near⟩ :=
    q_89 hε0 hε1 hare
  have hg_b : ∀ r : ℝ,0 ≤ r → ‖g r‖ ≤ cG * P:= fun r hr =>
    (hg_bd r hr).trans (mul_le_of_le_one_right (mul_nonneg hcG_pos.le hP_pos.le)
      (rpow_le_one_of_one_le_of_nonpos (by linarith) (by linarith)))
  have hg'_b : ∀ r : ℝ,0 ≤ r → ‖g' r‖ ≤ cG' * P:= fun r hr =>
    (hg'_bd r hr).trans (mul_le_of_le_one_right (mul_nonneg hcG'_pos.le hP_pos.le)
      (rpow_le_one_of_one_le_of_nonpos (by linarith) (by linarith)))
  let uG : ℝ → Space n → ℂ:= fun t x =>
    P3A.q_54 n t (P3A.q_54 n δ f) x
  let uLow : ℝ → Space n → ℂ:= fun t x =>
    𝓕⁻ (fun ξ : Space n => ((q_76 (t * ‖ξ‖) : ℂ) * g (t * ‖ξ‖)) *
      (exp (-(π * δ ^ 2 * ‖ξ‖ ^ 2)) : ℂ) * 𝓕 f ξ) x
  let uDya : ℕ → ℝ → Space n → ℂ:= fun j t x =>
    𝓕⁻ (fun ξ : Space n =>
      (((q_76 (t * ‖ξ‖ / (2 : ℝ) ^ (j + 1)) - q_76 (t * ‖ξ‖ / (2 : ℝ) ^ j) : ℝ) : ℂ) * g (t * ‖ξ‖)) *
        (exp (-(π * δ ^ 2 * ‖ξ‖ ^ 2)) : ℂ) * 𝓕 f ξ) x
  let MG : Space n → ℝ≥0∞ := fun x => ⨆ t : {t : ℝ // 0 < t},ofReal ‖uG t.val x‖
  let MLow : Space n → ℝ≥0∞ := fun x => ⨆ t : {t : ℝ // 0 < t},ofReal ‖uLow t.val x‖
  let MDya : ℕ → Space n → ℝ≥0∞ := fun j x => ⨆ t : {t : ℝ // 0 < t},ofReal ‖uDya j t.val x‖
  have hLow_L2 : ∫⁻ x : Space n,(MLow x) ^ (2 : ℝ) ≤
      ofReal ((cLow * P) ^ 2) * ∫⁻ x : Space n,ofReal (‖f x‖ ^ (2 : ℝ)) :=
    q_87 hMη hcG_pos hcG'_pos hP_pos hδ hη' hg0 hg_deriv hg'_cont hg_b hg'_b hg_near hf1 hf2
  have hDya_L2 : ∀ j : ℕ, ∫⁻ x : Space n,(MDya j x) ^ (2 : ℝ) ≤
      ofReal ((cDya * P * ((2 : ℝ) ^ (-ε)) ^ j) ^ 2) * ∫⁻ x : Space n,ofReal (‖f x‖ ^ (2 : ℝ)) :=
    fun j => q_88 hε0 hMη hcG_pos hcG'_pos hP_pos hδ hη' hg0 hg_deriv hg'_cont hg_bd hg'_bd hf1 hf2 j
  have hmeas_sup_fourier : ∀ (H : {t : ℝ // 0 < t} → Space n → ℂ),
      (∀ t,Continuous (H t)) → Measurable (fun x : Space n => ⨆ t : {t : ℝ // 0 < t},ofReal ‖H t x‖):= by
    intro H hHc
    exact (lowerSemicontinuous_iSup fun t =>
      (ENNReal.continuous_ofReal.comp (continuous_norm.comp (hHc t))).lowerSemicontinuous).measurable
  have hFf_cont : Continuous (𝓕 f) :=
    VectorFourier.fourierIntegral_continuous continuous_fourierChar (continuous_inner (𝕜 := ℝ)) hf1
  have hFf_bd : ∀ ξ : Space n, ‖𝓕 f ξ‖ ≤ ∫ z : Space n, ‖f z‖ := fun ξ => by
    rw [fourier_eq]
    refine (norm_integral_le_integral_norm _).trans_eq (integral_congr_ae (Eventually.of_forall fun z => ?_))
    dsimp only
    rw [smul_def,smul_eq_mul,norm_mul,norm_coe,one_mul]
  have hgauss_int : Integrable (fun ξ : Space n => exp (-(π * δ ^ 2 * ‖ξ‖ ^ 2))) volume:= by
    have h1:= (P3A.q_50 n).comp_smul hδ.ne'
    refine h1.congr (Eventually.of_forall fun ξ => ?_)
    dsimp only
    rw [norm_smul,norm_eq_abs,abs_of_pos hδ,mul_pow]; congr 1; ring
  have hcont_fourierInv_piece : ∀ (φ : ℝ → ℂ),Continuous φ → (∀ r ≥ 0, ‖φ r‖ ≤ 2 * (cG * P + 1)) →
      ∀ (t : ℝ),0 < t → Continuous (fun x : Space n =>
        𝓕⁻ (fun ξ : Space n => φ (t * ‖ξ‖) * (exp (-(π * δ ^ 2 * ‖ξ‖ ^ 2)) : ℂ) * 𝓕 f ξ) x):= by
    intro φ hφc hφb t ht
    have hint : Integrable (fun ξ : Space n => φ (t * ‖ξ‖) * (exp (-(π * δ ^ 2 * ‖ξ‖ ^ 2)) : ℂ) * 𝓕 f ξ) volume:= by
      refine (hgauss_int.const_mul (2 * (cG * P + 1) * ∫ z : Space n, ‖f z‖)).mono' ?_ (Eventually.of_forall fun ξ => ?_)
      · exact (((hφc.comp (continuous_const.mul continuous_norm)).mul
          (continuous_ofReal.comp (by fun_prop))).mul hFf_cont).aestronglyMeasurable
      · rw [norm_mul,norm_mul,norm_real,norm_eq_abs,abs_of_pos (exp_pos _)]
        have h1:= hφb (t * ‖ξ‖) (mul_nonneg ht.le (norm_nonneg ξ))
        have h2:= hFf_bd ξ
        calc ‖φ (t * ‖ξ‖)‖ * exp (-(π * δ ^ 2 * ‖ξ‖ ^ 2)) * ‖𝓕 f ξ‖
            ≤ (2 * (cG * P + 1)) * exp (-(π * δ ^ 2 * ‖ξ‖ ^ 2)) * (∫ z : Space n, ‖f z‖):= by
              have:= exp_pos (-(π * δ ^ 2 * ‖ξ‖ ^ 2)); gcongr
          _ = 2 * (cG * P + 1) * (∫ z : Space n, ‖f z‖) * exp (-(π * δ ^ 2 * ‖ξ‖ ^ 2)):= by ring
    have heq : (fun x : Space n => 𝓕⁻ (fun ξ => φ (t * ‖ξ‖) * (exp (-(π * δ ^ 2 * ‖ξ‖ ^ 2)) : ℂ) * 𝓕 f ξ) x) =
        fun x => 𝓕 (fun ξ => φ (t * ‖ξ‖) * (exp (-(π * δ ^ 2 * ‖ξ‖ ^ 2)) : ℂ) * 𝓕 f ξ) (-x):= by
      ext x; exact Real.fourierInv_eq_fourier_neg _ x
    rw [heq]
    exact (VectorFourier.fourierIntegral_continuous continuous_fourierChar (continuous_inner (𝕜 := ℝ)) hint).comp continuous_neg
  have hMG_meas : Measurable MG:= hmeas_sup_fourier (fun t => uG t.val) fun ⟨t,ht⟩ => by
    have heq : uG t = fun x => 𝓕⁻ (fun ξ => (exp (-(π * (t * ‖ξ‖) ^ 2)) : ℂ) *
        (exp (-(π * δ ^ 2 * ‖ξ‖ ^ 2)) : ℂ) * 𝓕 f ξ) x:= funext (q_85 hδ ht hf1)
    rw [heq]
    exact hcont_fourierInv_piece (fun r => (exp (-(π * r ^ 2)) : ℂ)) (continuous_ofReal.comp (by fun_prop))
      (fun r _ => by
        rw [norm_real,norm_eq_abs,abs_of_pos (exp_pos _)]
        have : 0 ≤ cG * P:= by positivity
        exact (exp_le_one_iff.mpr (neg_nonpos.mpr (by positivity))).trans (by linarith)) t ht
  have hMLow_meas : Measurable MLow:= hmeas_sup_fourier (fun t => uLow t.val) fun ⟨t,ht⟩ =>
    hcont_fourierInv_piece (fun r => (q_76 r : ℂ) * g r) ((continuous_ofReal.comp q_77.continuous).mul hg_cont)
      (fun r hr => by
        rw [norm_mul,norm_real,norm_eq_abs,abs_of_nonneg (q_78 _)]
        have : 0 ≤ cG * P:= by positivity
        exact (mul_le_of_le_one_left (norm_nonneg _) (q_79 _)).trans ((hg_b r hr).trans (by linarith))) t ht
  have hMDya_meas : ∀ j : ℕ,Measurable (MDya j):= fun j =>
    hmeas_sup_fourier (fun t => uDya j t.val) fun ⟨t,ht⟩ =>
      hcont_fourierInv_piece (fun r => ((q_76 (r / (2 : ℝ) ^ (j + 1)) - q_76 (r / (2 : ℝ) ^ j) : ℝ) : ℂ) * g r)
        ((continuous_ofReal.comp ((q_77.continuous.comp (continuous_id.div_const _)).sub
          (q_77.continuous.comp (continuous_id.div_const _)))).mul hg_cont)
        (fun r hr => by
          rw [norm_mul,norm_real,norm_eq_abs]
          have hdiff : |q_76 (r / (2 : ℝ) ^ (j + 1)) - q_76 (r / (2 : ℝ) ^ j)| ≤ 2:= by
            have h1:= q_78 (r / (2 : ℝ) ^ (j + 1)); have h2:= q_79 (r / (2 : ℝ) ^ (j + 1))
            have h3:= q_78 (r / (2 : ℝ) ^ j); have h4:= q_79 (r / (2 : ℝ) ^ j)
            exact abs_le.mpr ⟨by linarith,by linarith⟩
          calc |q_76 (r / (2 : ℝ) ^ (j + 1)) - q_76 (r / (2 : ℝ) ^ j)| * ‖g r‖
              ≤ 2 * (cG * P):= mul_le_mul hdiff (hg_b r hr) (norm_nonneg _) zero_le_two
            _ ≤ 2 * (cG * P + 1):= by linarith) t ht
  have hpt_sup : ∀ x : Space n,
      (⨆ t : {t : ℝ // 0 < t},ofReal ‖P3B.q_60 n α δ t.val f x‖) ≤
        MG x + MLow x + ∑' j : ℕ,MDya j x:= fun x =>
    iSup_le fun t => (q_86 α hδ t.2 hf1 (by positivity) hg_cont hg_b x).trans
      (add_le_add (add_le_add
        (le_iSup (fun s : {s : ℝ // 0 < s} => ofReal ‖uG s.val x‖) t)
        (le_iSup (fun s : {s : ℝ // 0 < s} => ofReal ‖uLow s.val x‖) t))
        (ENNReal.tsum_le_tsum fun j => le_iSup (fun s : {s : ℝ // 0 < s} => ofReal ‖uDya j s.val x‖) t))
  set I:= ∫⁻ x : Space n,ofReal (‖f x‖ ^ (2 : ℝ))
  have hcLow_nn : 0 ≤ cLow:= sqrt_nonneg _
  have hcDya_nn : 0 ≤ cDya:= sqrt_nonneg _
  have h1m2_pos : 0 < 1 - (2 : ℝ) ^ (-ε):= sub_pos.mpr h2eps_lt
  have hMG_L2 : (∫⁻ x : Space n,(MG x) ^ (2 : ℝ)) ^ (1 / 2 : ℝ) ≤ ofReal (√Cg2) * I ^ (1 / 2 : ℝ):= by
    have h1 : ∫⁻ x : Space n,(MG x) ^ (2 : ℝ) ≤ ofReal Cg2 * I :=
      (hGaussMax (P3A.q_54 n δ f) (P3A.q_55 hδ hf1).aestronglyMeasurable).trans
        (mul_le_mul_of_nonneg_left (P3A.q_57 hδ one_le_two hf1.aestronglyMeasurable) zero_le)
    calc (∫⁻ x : Space n,(MG x) ^ (2 : ℝ)) ^ (1 / 2 : ℝ)
        ≤ (ofReal Cg2 * I) ^ (1 / 2 : ℝ):= rpow_le_rpow h1 (by norm_num)
      _ = (ofReal Cg2) ^ (1 / 2 : ℝ) * I ^ (1 / 2 : ℝ):= ENNReal.mul_rpow_of_nonneg _ _ (by norm_num)
      _ = ofReal √Cg2 * I ^ (1 / 2 : ℝ):= by
          rw [ofReal_rpow_of_nonneg hCg2.le (by norm_num), ← sqrt_eq_rpow]
  have hMLow_L2' : (∫⁻ x : Space n,(MLow x) ^ (2 : ℝ)) ^ (1 / 2 : ℝ) ≤ ofReal (cLow * P) * I ^ (1 / 2 : ℝ):= by
    calc (∫⁻ x : Space n,(MLow x) ^ (2 : ℝ)) ^ (1 / 2 : ℝ)
        ≤ (ofReal ((cLow * P) ^ 2) * I) ^ (1 / 2 : ℝ):= rpow_le_rpow hLow_L2 (by norm_num)
      _ = (ofReal ((cLow * P) ^ 2)) ^ (1 / 2 : ℝ) * I ^ (1 / 2 : ℝ):= ENNReal.mul_rpow_of_nonneg _ _ (by norm_num)
      _ = ofReal (cLow * P) * I ^ (1 / 2 : ℝ):= by
          rw [ofReal_rpow_of_nonneg (sq_nonneg _) (by norm_num), ← sqrt_eq_rpow,
            sqrt_sq (mul_nonneg hcLow_nn hP_pos.le)]
  have hMDya_sum_L2 : (∫⁻ x : Space n,(∑' j : ℕ,MDya j x) ^ (2 : ℝ)) ^ (1 / 2 : ℝ) ≤
      ofReal (cDya / (1 - (2 : ℝ) ^ (-ε)) * P) * I ^ (1 / 2 : ℝ):= by
    have hterm : ∀ j : ℕ,(∫⁻ x : Space n,(MDya j x) ^ (2 : ℝ)) ^ (1 / 2 : ℝ) ≤
        ofReal (cDya * P * ((2 : ℝ) ^ (-ε)) ^ j) * I ^ (1 / 2 : ℝ):= fun j => by
      calc (∫⁻ x : Space n,(MDya j x) ^ (2 : ℝ)) ^ (1 / 2 : ℝ)
          ≤ (ofReal ((cDya * P * ((2 : ℝ) ^ (-ε)) ^ j) ^ 2) * I) ^ (1 / 2 : ℝ) :=
            rpow_le_rpow (hDya_L2 j) (by norm_num)
        _ = (ofReal ((cDya * P * ((2 : ℝ) ^ (-ε)) ^ j) ^ 2)) ^ (1 / 2 : ℝ) * I ^ (1 / 2 : ℝ) :=
            ENNReal.mul_rpow_of_nonneg _ _ (by norm_num)
        _ = ofReal (cDya * P * ((2 : ℝ) ^ (-ε)) ^ j) * I ^ (1 / 2 : ℝ):= by
            rw [ofReal_rpow_of_nonneg (sq_nonneg _) (by norm_num), ← sqrt_eq_rpow,
              sqrt_sq (mul_nonneg (mul_nonneg hcDya_nn hP_pos.le) (pow_nonneg h2eps_pos.le j))]
    calc (∫⁻ x : Space n,(∑' j : ℕ,MDya j x) ^ (2 : ℝ)) ^ (1 / 2 : ℝ)
        ≤ ∑' j : ℕ,(∫⁻ x : Space n,(MDya j x) ^ (2 : ℝ)) ^ (1 / 2 : ℝ) :=
          q_74 MDya (fun j => (hMDya_meas j).aemeasurable)
      _ ≤ ∑' j : ℕ,ofReal (cDya * P * ((2 : ℝ) ^ (-ε)) ^ j) * I ^ (1 / 2 : ℝ) :=
          ENNReal.tsum_le_tsum hterm
      _ = (∑' j : ℕ,ofReal (cDya * P * ((2 : ℝ) ^ (-ε)) ^ j)) * I ^ (1 / 2 : ℝ):= ENNReal.tsum_mul_right
      _ = ofReal (cDya / (1 - (2 : ℝ) ^ (-ε)) * P) * I ^ (1 / 2 : ℝ):= by
          refine congrArg (· * I ^ (1 / 2 : ℝ)) ?_
          rw [← ofReal_tsum_of_nonneg
              (fun j => mul_nonneg (mul_nonneg hcDya_nn hP_pos.le) (pow_nonneg h2eps_pos.le j))
              ((summable_geometric_of_lt_one h2eps_pos.le h2eps_lt).mul_left (cDya * P)),
            tsum_mul_left,tsum_geometric_of_lt_one h2eps_pos.le h2eps_lt]
          exact congrArg ofReal (by ring)
  have hhalf_tot : (∫⁻ x : Space n,(⨆ t : {t : ℝ // 0 < t},
        ofReal ‖P3B.q_60 n α δ t.val f x‖) ^ (2 : ℝ)) ^ (1 / 2 : ℝ) ≤
      ofReal (Ctot * P) * I ^ (1 / 2 : ℝ):= by
    have hmono : ∫⁻ x : Space n,(⨆ t : {t : ℝ // 0 < t},
          ofReal ‖P3B.q_60 n α δ t.val f x‖) ^ (2 : ℝ) ≤
        ∫⁻ x : Space n,(MG x + MLow x + ∑' j : ℕ,MDya j x) ^ (2 : ℝ) :=
      lintegral_mono fun x => rpow_le_rpow (hpt_sup x) (by norm_num)
    have htsum_m : Measurable (fun x : Space n => ∑' j : ℕ,MDya j x) :=
      Measurable.tsum hMDya_meas
    calc _ ≤ (∫⁻ x : Space n,(MG x + MLow x + ∑' j : ℕ,MDya j x) ^ (2 : ℝ)) ^ (1 / 2 : ℝ) :=
          rpow_le_rpow hmono (by norm_num)
      _ ≤ (∫⁻ x : Space n,(MG x + MLow x) ^ (2 : ℝ)) ^ (1 / 2 : ℝ) +
            (∫⁻ x : Space n,(∑' j : ℕ,MDya j x) ^ (2 : ℝ)) ^ (1 / 2 : ℝ) :=
          q_73 (hMG_meas.add hMLow_meas).aemeasurable htsum_m.aemeasurable
      _ ≤ ((∫⁻ x : Space n,(MG x) ^ (2 : ℝ)) ^ (1 / 2 : ℝ) + (∫⁻ x : Space n,(MLow x) ^ (2 : ℝ)) ^ (1 / 2 : ℝ)) +
            (∫⁻ x : Space n,(∑' j : ℕ,MDya j x) ^ (2 : ℝ)) ^ (1 / 2 : ℝ) :=
          add_le_add (q_73 hMG_meas.aemeasurable hMLow_meas.aemeasurable) le_rfl
      _ ≤ (ofReal √Cg2 * I ^ (1 / 2 : ℝ) + ofReal (cLow * P) * I ^ (1 / 2 : ℝ)) +
            ofReal (cDya / (1 - (2 : ℝ) ^ (-ε)) * P) * I ^ (1 / 2 : ℝ) :=
          add_le_add (add_le_add hMG_L2 hMLow_L2') hMDya_sum_L2
      _ = (ofReal √Cg2 + ofReal (cLow * P) + ofReal (cDya / (1 - (2 : ℝ) ^ (-ε)) * P)) *
            I ^ (1 / 2 : ℝ):= by ring
      _ ≤ ofReal (Ctot * P) * I ^ (1 / 2 : ℝ):= by
          refine mul_le_mul_of_nonneg_right ?_ zero_le
          rw [← ofReal_add (sqrt_nonneg _) (mul_nonneg hcLow_nn hP_pos.le),
            ← ofReal_add (add_nonneg (sqrt_nonneg _) (mul_nonneg hcLow_nn hP_pos.le))
              (mul_nonneg (div_nonneg hcDya_nn h1m2_pos.le) hP_pos.le)]
          refine ofReal_le_ofReal ?_
          dsimp [Ctot]
          have h1 : √Cg2 ≤ √Cg2 * P:= le_mul_of_one_le_right (sqrt_nonneg _) hP_ge1
          calc √Cg2 + cLow * P + cDya / (1 - (2 : ℝ) ^ (-ε)) * P
              ≤ √Cg2 * P + cLow * P + cDya / (1 - (2 : ℝ) ^ (-ε)) * P + 1 * P:= by linarith
            _ = (√Cg2 + cLow + cDya / (1 - (2 : ℝ) ^ (-ε)) + 1) * P:= by ring
  have hsq_tot:= rpow_le_rpow hhalf_tot (by norm_num : (0 : ℝ) ≤ 2)
  rw [← ENNReal.rpow_mul,one_div_mul_cancel (by norm_num : (2 : ℝ) ≠ 0),ENNReal.rpow_one,
    ENNReal.mul_rpow_of_nonneg _ _ (by norm_num), ← ENNReal.rpow_mul,
    one_div_mul_cancel (by norm_num : (2 : ℝ) ≠ 0),ENNReal.rpow_one,
    ofReal_rpow_of_nonneg (mul_nonneg hCtot_pos.le hP_pos.le) (by norm_num),rpow_two] at hsq_tot
  exact hsq_tot
end P3C
namespace P4A
abbrev Space (n : ℕ):= EuclideanSpace ℝ (Fin n)
lemma q_91 {n : ℕ} (g : Space n → ℂ) :
    Continuous (𝓕⁻ g : Space n → ℂ):= by
  by_cases hInt : Integrable g volume
  · have h1 : (𝓕⁻ g : Space n → ℂ) = fun x => 𝓕 g (-x) :=
      funext fun x => Real.fourierInv_eq_fourier_neg g x
    rw [h1]
    exact (VectorFourier.fourierIntegral_continuous continuous_fourierChar
      (continuous_inner (𝕜 := ℝ)) hInt).comp continuous_neg
  · have hzero : (𝓕⁻ g : Space n → ℂ) = 0:= by
      ext x
      rw [Real.fourierInv_eq]
      apply integral_undef
      intro h
      apply hInt
      have h1 : Integrable (fun ξ : Space n => (𝐞 (-inner ℝ ξ x) : ℂ) * (𝐞 (inner ℝ ξ x) • g ξ)) volume :=
        h.bdd_mul (c:= 1)
          (continuous_subtype_val.comp (continuous_fourierChar.comp
            (continuous_id.inner continuous_const).neg)).aestronglyMeasurable
          (Eventually.of_forall fun ξ => by simp [norm_coe])
      refine h1.congr (Eventually.of_forall fun ξ => ?_)
      dsimp only
      rw [smul_def,smul_eq_mul, ← mul_assoc,Real.fourierChar_apply,Real.fourierChar_apply,
        ← Complex.exp_add]
      have h0 : ((2 * π * -inner ℝ ξ x : ℝ) : ℂ) * Complex.I + ((2 * π * inner ℝ ξ x : ℝ) : ℂ) * Complex.I = 0:= by
        push_cast; ring
      rw [h0,Complex.exp_zero,one_mul]
    rw [hzero]
    exact continuous_const
lemma q_92 {n : ℕ} (α : ℂ) (δ t : ℝ) (f : Space n → ℂ) :
    Continuous (fun x : Space n => P3B.q_60 n α δ t f x):= by
  have heq : (fun x : Space n => P3B.q_60 n α δ t f x) =
      𝓕⁻ (fun ξ : Space n => P1.q_9 (α + (n : ℂ) / 2) (t * ‖ξ‖) *
        (exp (-(π * δ ^ 2 * ‖ξ‖ ^ 2)) : ℂ) * 𝓕 f ξ):= by
    ext x; exact (Real.fourierInv_eq _ x).symm
  rw [heq]
  exact q_91 _
lemma q_93 {n : ℕ} {F : Set (Space n)} (hFfin : volume F < ⊤) (c : ℝ) :
    Integrable (fun _ : Space n => c) (volume.restrict F) :=
  integrableOn_const hFfin.ne
lemma q_94 (n : ℕ) {δ : ℝ} (hδ : 0 < δ) :
    Integrable (fun ξ : Space n => exp (-(π * δ ^ 2 * ‖ξ‖ ^ 2))) volume:= by
  have h1:= (P3A.q_50 n).comp_smul hδ.ne'
  refine h1.congr (Eventually.of_forall fun ξ => ?_)
  dsimp only
  rw [norm_smul,norm_eq_abs,abs_of_pos hδ,mul_pow]; congr 1; ring
lemma q_95 {n : ℕ} {E : Set (Space n)} (hEm : MeasurableSet E)
    (ξ : Space n) :
    ‖𝓕 (E.indicator (fun _ => (1 : ℂ))) ξ‖ ≤ (volume E).toReal:= by
  rw [fourier_eq]
  calc ‖∫ y : Space n, 𝐞 (-inner ℝ y ξ) • E.indicator (fun _ => (1 : ℂ)) y‖
      ≤ ∫ y : Space n, ‖𝐞 (-inner ℝ y ξ) • E.indicator (fun _ => (1 : ℂ)) y‖ :=
        norm_integral_le_integral_norm _
    _ = ∫ y : Space n,E.indicator (1 : Space n → ℝ) y:= by
        refine integral_congr_ae (Eventually.of_forall fun y => ?_)
        dsimp only
        rw [smul_def,smul_eq_mul,norm_mul,norm_coe,one_mul]
        by_cases hy : y ∈ E <;> simp [hy]
    _ = (volume E).toReal:= by
        rw [integral_indicator_one hEm,Measure.real]
lemma q_96 {n : ℕ} {α_idx : Type*} [Fintype α_idx]
    (a : α_idx → ℂ) (S : α_idx → Set (Space n))
    (hSm : ∀ k,MeasurableSet (S k)) (hSfin : ∀ k,volume (S k) < ⊤)
    (hSdisj : Pairwise (Function.onFun Disjoint S)) {r : ℝ} (hr : 0 < r) :
    ∫⁻ x : Space n,ofReal (‖∑ k : α_idx,a k * (S k).indicator (fun _ => (1 : ℂ)) x‖ ^ r) =
      ofReal (∑ k : α_idx, ‖a k‖ ^ r * (volume (S k)).toReal):= by
  have hpt : ∀ x : Space n,
      ofReal (‖∑ k : α_idx,a k * (S k).indicator (fun _ => (1 : ℂ)) x‖ ^ r) =
        ∑ k : α_idx,(S k).indicator (fun _ => ofReal (‖a k‖ ^ r)) x:= fun x => by
    by_cases hex : ∃ k : α_idx,x ∈ S k
    · obtain ⟨k₀,hk₀⟩:= hex
      have hother : ∀ k : α_idx,k ≠ k₀ → x ∉ S k:= fun k hne hxk =>
        Set.disjoint_left.mp (hSdisj hne) hxk hk₀
      have hL : ∑ k : α_idx,a k * (S k).indicator (fun _ => (1 : ℂ)) x = a k₀ := by
        rw [Finset.sum_eq_single k₀]
        · simp [indicator_of_mem hk₀]
        · intro k _ hne; simp [indicator_of_notMem (hother k hne)]
        · intro h; exact (h (Finset.mem_univ k₀)).elim
      have hR : ∑ k : α_idx,(S k).indicator (fun _ => ofReal (‖a k‖ ^ r)) x =
          ofReal (‖a k₀‖ ^ r):= by
        rw [Finset.sum_eq_single k₀]
        · simp [indicator_of_mem hk₀]
        · intro k _ hne; simp [indicator_of_notMem (hother k hne)]
        · intro h; exact (h (Finset.mem_univ k₀)).elim
      rw [hL,hR]
    · push Not at hex
      have hL : ∑ k : α_idx,a k * (S k).indicator (fun _ => (1 : ℂ)) x = 0 :=
        Finset.sum_eq_zero fun k _ => by simp [indicator_of_notMem (hex k)]
      have hR : ∑ k : α_idx,(S k).indicator (fun _ => ofReal (‖a k‖ ^ r)) x = 0 :=
        Finset.sum_eq_zero fun k _ => by simp [indicator_of_notMem (hex k)]
      rw [hL,hR,norm_zero,zero_rpow hr.ne',ofReal_zero]
  simp_rw [hpt]
  rw [lintegral_finsetSum _ fun k _ => measurable_const.indicator (hSm k)]
  rw [ENNReal.ofReal_sum_of_nonneg fun k _ => mul_nonneg (rpow_nonneg (norm_nonneg _) _) ENNReal.toReal_nonneg]
  refine Finset.sum_congr rfl fun k _ => ?_
  rw [lintegral_indicator_const (hSm k),ofReal_mul (rpow_nonneg (norm_nonneg _) _),
    ENNReal.ofReal_toReal (hSfin k).ne]
lemma q_97 {η : ℝ} (hη : 0 < η) :
    ∃ M : ℝ,0 < M ∧ ∀ (a₀ : ℂ),1 / 2 + η < a₀.re → ∀ (r : ℝ),
      ∃ D : ℂ, ‖D‖ ≤ M ∧
        HasDerivAt (fun a : ℂ => ∫ s : ℝ in (-1 : ℝ)..1,
          ((1 - s ^ 2 : ℝ) : ℂ) ^ (a - 3 / 2) * (Real.cos (2 * π * r * s) : ℂ)) D a₀ := by
  let δe : ℝ:= min (η / 2) (1 / 2)
  have hδe0 : 0 < δe:= lt_min (by positivity) (by norm_num)
  have hδe_le : δe ≤ η / 2:= min_le_left _ _
  have hδe_half : δe ≤ 1 / 2:= min_le_right _ _
  let bound : ℝ → ℝ:= fun s => (2 / δe) * (1 - s ^ 2) ^ (δe / 2 - 1)
  have hbound_int : IntegrableOn bound (Ioc (-1 : ℝ) 1) volume:= by
    rw [← intervalIntegrable_iff_integrableOn_Ioc_of_le (by norm_num : (-1 : ℝ) ≤ 1)]
    have h01 : IntervalIntegrable (fun s : ℝ => (1 - s ^ 2) ^ (δe / 2 - 1)) volume 0 1:= by
      have h1' : IntervalIntegrable (fun s : ℝ => (1 - s) ^ (δe / 2 - 1)) volume 0 1:= by
        simpa using ((intervalIntegral.intervalIntegrable_rpow' (a:= (0 : ℝ)) (b:= 1) (r:= δe / 2 - 1) (by linarith)).comp_sub_left 1).symm
      refine h1'.mono_fun' ((continuous_const.sub (continuous_id.pow 2)).measurable.pow_const _).aestronglyMeasurable ?_
      rw [uIoc_of_le zero_le_one]
      have hae_Ioo01 : ∀ᵐ s ∂(volume.restrict (Ioc (0 : ℝ) 1)),s ∈ Ioo (0 : ℝ) 1:= by
        rw [← Measure.restrict_congr_set Ioo_ae_eq_Ioc]
        exact ae_restrict_mem measurableSet_Ioo
      filter_upwards [hae_Ioo01] with s hs
      have h1s : 0 < 1 - s:= sub_pos.mpr hs.2
      have h1s2 : 0 < 1 - s ^ 2:= by nlinarith [hs.1,h1s]
      rw [norm_eq_abs,abs_of_pos (rpow_pos_of_pos h1s2 _)]
      exact rpow_le_rpow_of_nonpos h1s (by nlinarith [hs.1]) (by linarith)
    exact (IntervalIntegrable.trans (by simpa [zero_sub,neg_sq] using (h01.comp_sub_left 0).symm) h01).const_mul (2 / δe)
  let M : ℝ:= (∫ s in Ioc (-1 : ℝ) 1,bound s) + 1
  have hM_pos : 0 < M:= by
    have hnn : 0 ≤ ∫ s in Ioc (-1 : ℝ) 1,bound s:= setIntegral_nonneg measurableSet_Ioc fun s hs => by
      dsimp [bound]
      have h1s2 : 0 ≤ 1 - s ^ 2:= by nlinarith [hs.1,hs.2]
      exact mul_nonneg (by positivity) (rpow_nonneg h1s2 _)
    dsimp [M]; linarith
  refine ⟨M,hM_pos,fun a₀ ha₀ r => ?_⟩
  let S : Set ℂ:= {a : ℂ | 1 / 2 + δe < a.re}
  have hS_open : IsOpen S:= isOpen_lt continuous_const Complex.continuous_re
  have ha₀S : a₀ ∈ S:= by dsimp [S]; linarith
  let F : ℂ → ℝ → ℂ:= fun a s => ((1 - s ^ 2 : ℝ) : ℂ) ^ (a - 3 / 2) * (Real.cos (2 * π * r * s) : ℂ)
  let F' : ℂ → ℝ → ℂ:= fun a s =>
    ((1 - s ^ 2 : ℝ) : ℂ) ^ (a - 3 / 2) * Complex.log ((1 - s ^ 2 : ℝ) : ℂ) * (Real.cos (2 * π * r * s) : ℂ)
  have hF_meas : ∀ a : ℂ,AEStronglyMeasurable (F a) (volume.restrict (Ioc (-1 : ℝ) 1)):= fun a =>
    (((continuous_ofReal.comp (continuous_const.sub (continuous_id.pow 2))).measurable.pow_const _).mul
      (continuous_ofReal.comp (Real.continuous_cos.comp (continuous_const.mul continuous_id))).measurable).aestronglyMeasurable
  have hF'_meas : AEStronglyMeasurable (F' a₀) (volume.restrict (Ioc (-1 : ℝ) 1)):= by
    have hlog : Measurable (fun s : ℝ => Complex.log ((1 - s ^ 2 : ℝ) : ℂ)) :=
      Complex.measurable_log.comp (continuous_ofReal.comp (continuous_const.sub (continuous_id.pow 2))).measurable
    exact ((((continuous_ofReal.comp (continuous_const.sub (continuous_id.pow 2))).measurable.pow_const _).mul hlog).mul
      (continuous_ofReal.comp (Real.continuous_cos.comp (continuous_const.mul continuous_id))).measurable).aestronglyMeasurable
  have hae_Ioo : ∀ᵐ s ∂(volume.restrict (Ioc (-1 : ℝ) 1)),s ∈ Ioo (-1 : ℝ) 1:= by
    rw [← Measure.restrict_congr_set Ioo_ae_eq_Ioc]
    exact ae_restrict_mem measurableSet_Ioo
  have hF_int : Integrable (F a₀) (volume.restrict (Ioc (-1 : ℝ) 1)):= by
    have hbase : IntegrableOn (fun s : ℝ => (1 - s ^ 2) ^ (δe / 2 - 1)) (Ioc (-1 : ℝ) 1) volume:= by
      refine (hbound_int.const_mul (δe / 2)).congr (Eventually.of_forall fun s => ?_)
      dsimp only [bound]
      rw [← mul_assoc]
      have hc : (δe / 2) * (2 / δe) = 1:= by field_simp [hδe0.ne']
      rw [hc,one_mul]
    refine hbase.mono' (hF_meas a₀) ?_
    filter_upwards [hae_Ioo] with s hs
    have h1s2 : 0 < 1 - s ^ 2:= by nlinarith [hs.1,hs.2]
    dsimp only [F]
    rw [norm_mul,norm_cpow_eq_rpow_re_of_pos h1s2,norm_real,norm_eq_abs,
      show (a₀ - 3 / 2).re = a₀.re - 3 / 2 by simp]
    have h1 : (1 - s ^ 2) ^ (a₀.re - 3 / 2) ≤ (1 - s ^ 2) ^ (δe / 2 - 1) :=
      rpow_le_rpow_of_exponent_ge h1s2 (by linarith [sq_nonneg s]) (by linarith)
    exact (mul_le_of_le_one_right (rpow_pos_of_pos h1s2 _).le (Real.abs_cos_le_one _)).trans h1
  have h_bound : ∀ᵐ s ∂(volume.restrict (Ioc (-1 : ℝ) 1)), ∀ a ∈ S, ‖F' a s‖ ≤ bound s:= by
    filter_upwards [hae_Ioo] with s hs a ha
    have h1s2 : 0 < 1 - s ^ 2:= by nlinarith [hs.1,hs.2]
    have h1s2_le1 : 1 - s ^ 2 ≤ 1:= by linarith [sq_nonneg s]
    dsimp only [F',bound]
    rw [norm_mul,norm_mul,norm_cpow_eq_rpow_re_of_pos h1s2, ← Complex.ofReal_log h1s2.le,
      norm_real,norm_real,norm_eq_abs,norm_eq_abs,
      show (a - 3 / 2).re = a.re - 3 / 2 by simp]
    have hlog_le : |Real.log (1 - s ^ 2)| ≤ (2 / δe) * (1 - s ^ 2) ^ (-(δe / 2)):= by
      have hlog_neg : Real.log (1 - s ^ 2) ≤ 0:= Real.log_nonpos h1s2.le h1s2_le1
      rw [abs_of_nonpos hlog_neg]
      have h1 : (δe / 2) * (-Real.log (1 - s ^ 2)) = Real.log ((1 - s ^ 2) ^ (-(δe / 2))):= by
        rw [Real.log_rpow h1s2]; ring
      have h2 : Real.log ((1 - s ^ 2) ^ (-(δe / 2))) ≤ (1 - s ^ 2) ^ (-(δe / 2)) :=
        (Real.log_le_sub_one_of_pos (rpow_pos_of_pos h1s2 _)).trans (by linarith)
      rw [← h1] at h2
      calc -Real.log (1 - s ^ 2) = (2 / δe) * ((δe / 2) * (-Real.log (1 - s ^ 2))):= by field_simp [hδe0.ne']
        _ ≤ (2 / δe) * (1 - s ^ 2) ^ (-(δe / 2)):= mul_le_mul_of_nonneg_left h2 (by positivity)
    have hpow_le : (1 - s ^ 2) ^ (a.re - 3 / 2) ≤ (1 - s ^ 2) ^ (δe - 1) :=
      rpow_le_rpow_of_exponent_ge h1s2 h1s2_le1 (by dsimp [S] at ha; linarith)
    calc (1 - s ^ 2) ^ (a.re - 3 / 2) * |Real.log (1 - s ^ 2)| * |Real.cos (2 * π * r * s)|
        ≤ (1 - s ^ 2) ^ (δe - 1) * ((2 / δe) * (1 - s ^ 2) ^ (-(δe / 2))) * 1:= by
          have:= Real.abs_cos_le_one (2 * π * r * s); gcongr
      _ = (2 / δe) * ((1 - s ^ 2) ^ (δe - 1) * (1 - s ^ 2) ^ (-(δe / 2))):= by ring
      _ = (2 / δe) * (1 - s ^ 2) ^ (δe / 2 - 1):= by
          rw [← rpow_add h1s2]; congr 2; ring
  have h_diff : ∀ᵐ s ∂(volume.restrict (Ioc (-1 : ℝ) 1)), ∀ a ∈ S,
      HasDerivAt (fun w : ℂ => F w s) (F' a s) a:= by
    filter_upwards [hae_Ioo] with s hs a _
    have h1s2 : 0 < 1 - s ^ 2:= by nlinarith [hs.1,hs.2]
    have hne : ((1 - s ^ 2 : ℝ) : ℂ) ≠ 0:= ofReal_ne_zero.mpr h1s2.ne'
    have h1 : HasDerivAt (fun w : ℂ => ((1 - s ^ 2 : ℝ) : ℂ) ^ (w - 3 / 2))
        (((1 - s ^ 2 : ℝ) : ℂ) ^ (a - 3 / 2) * Complex.log ((1 - s ^ 2 : ℝ) : ℂ)) a:= by
      have hlin : HasDerivAt (fun w : ℂ => w - (3 / 2 : ℂ)) 1 a:= (hasDerivAt_id a).sub_const _
      simpa using (HasDerivAt.const_cpow (c:= ((1 - s ^ 2 : ℝ) : ℂ)) hlin (Or.inl hne))
    exact h1.mul_const _
  have hmain:= hasDerivAt_integral_of_dominated_loc_of_deriv_le (F:= F) (F' := F')
    (μ := volume.restrict (Ioc (-1 : ℝ) 1))
    (hS_open.mem_nhds ha₀S) (Eventually.of_forall hF_meas) hF_int hF'_meas h_bound hbound_int h_diff
  refine ⟨∫ s in Ioc (-1 : ℝ) 1,F' a₀ s, ?_, ?_⟩
  · have h1 : ‖∫ s in Ioc (-1 : ℝ) 1,F' a₀ s‖ ≤ ∫ s in Ioc (-1 : ℝ) 1,bound s:= by
      refine (norm_integral_le_integral_norm _).trans ?_
      refine integral_mono_ae hmain.1.norm hbound_int ?_
      filter_upwards [h_bound] with s hs
      exact hs a₀ ha₀S
    dsimp [M]; linarith
  · have hfun_eq : (fun a : ℂ => ∫ s : ℝ in (-1 : ℝ)..1,
        ((1 - s ^ 2 : ℝ) : ℂ) ^ (a - 3 / 2) * (Real.cos (2 * π * r * s) : ℂ)) =
        fun a : ℂ => ∫ s,F a s ∂(volume.restrict (Ioc (-1 : ℝ) 1)):= by
      ext a; exact intervalIntegral.integral_of_le (by norm_num : (-1 : ℝ) ≤ 1)
    rw [hfun_eq]
    exact hmain.2
lemma q_98 {a : ℂ} (ha : 1 / 2 < a.re) (r : ℝ) :
    (∫ s : ℝ in (-1 : ℝ)..1,((1 - s ^ 2 : ℝ) : ℂ) ^ (a - 3 / 2) * (Real.cos (2 * π * r * s) : ℂ)) =
      (((√π : ℂ) * Complex.Gamma (a - 1 / 2)) / Complex.Gamma a) * P1.q_9 a r:= by
  have hG1 : Complex.Gamma a ≠ 0:= Complex.Gamma_ne_zero_of_re_pos (by linarith)
  have hG2 : Complex.Gamma (a - 1 / 2) ≠ 0:= Complex.Gamma_ne_zero_of_re_pos (by simp; linarith)
  have hpi : (√π : ℂ) ≠ 0:= ofReal_ne_zero.mpr (sqrt_pos.mpr pi_pos).ne'
  have hmul : (((√π : ℂ) * Complex.Gamma (a - 1 / 2)) / Complex.Gamma a) *
      (Complex.Gamma a / ((√π : ℂ) * Complex.Gamma (a - 1 / 2))) = 1:= by
    rw [div_mul_div_comm,mul_comm,div_self (mul_ne_zero hG1 (mul_ne_zero hpi hG2))]
  rw [P1.q_17 ha r, ← mul_assoc,hmul,one_mul]
lemma q_99 {n : ℕ}
    {α0 α1 : ℝ} {δ t : ℝ} (hδ : 0 < δ) {E F : Set (Space n)}
    (hEm : MeasurableSet E) (hEfin : volume E < ⊤) (_hFm : MeasurableSet F) (hFfin : volume F < ⊤) :
    let αz : ℂ → ℂ:= fun z => (1 - z) * (α0 : ℂ) + z * (α1 : ℂ)
    DifferentiableOn ℂ
      (fun z : ℂ => ∫ x in F,P3B.q_60 n (αz z) δ t (E.indicator (fun _ => (1 : ℂ))) x)
      {z : ℂ | 1 / 2 < (αz z + (n : ℂ) / 2).re}:= by
  intro αz z₀ hz₀
  set a₀ : ℂ:= αz z₀ + (n : ℂ) / 2
  have ha₀_re : 1 / 2 < a₀.re:= hz₀
  let η : ℝ:= (a₀.re - 1 / 2) / 4
  have hη : 0 < η := by dsimp [η]; linarith
  obtain ⟨M,_,hPderiv⟩:= q_97 hη
  let gE : Space n → ℂ:= E.indicator (fun _ => (1 : ℂ))
  have hgE_int : Integrable gE volume:= (integrable_indicator_iff hEm).mpr (integrableOn_const hEfin.ne)
  have hFgE_cont : Continuous (𝓕 gE) :=
    VectorFourier.fourierIntegral_continuous continuous_fourierChar (continuous_inner (𝕜 := ℝ)) hgE_int
  have hFgE_bd : ∀ ξ : Space n, ‖𝓕 gE ξ‖ ≤ (volume E).toReal:= fun ξ =>
    q_95 hEm ξ
  let WF : Space n → ℂ:= fun ξ => ∫ x in F,(𝐞 (inner ℝ ξ x) : ℂ)
  have hWF_cont : Continuous WF:= by
    refine continuous_of_dominated (μ := volume.restrict F)
      (bound:= fun _ => (1 : ℝ)) ?_ ?_ (integrableOn_const hFfin.ne) ?_
    · intro ξ
      exact (continuous_subtype_val.comp
        (continuous_fourierChar.comp (continuous_const.inner continuous_id))).aestronglyMeasurable
    · intro ξ; exact Eventually.of_forall fun x => by rw [norm_coe]
    · exact Eventually.of_forall fun x =>
        continuous_subtype_val.comp (continuous_fourierChar.comp (continuous_id.inner continuous_const))
  have hWF_bd : ∀ ξ : Space n, ‖WF ξ‖ ≤ (volume F).toReal:= fun ξ => by
    have h1:= norm_setIntegral_le_of_norm_le_const hFfin (f:= fun x : Space n => (𝐞 (inner ℝ ξ x) : ℂ))
      (fun x _ => by rw [norm_coe])
    simpa [WF,Measure.real] using h1
  let W : Space n → ℂ:= fun ξ => (exp (-(π * δ ^ 2 * ‖ξ‖ ^ 2)) : ℂ) * 𝓕 gE ξ * WF ξ
  have hgauss_int : Integrable (fun ξ : Space n => exp (-(π * δ ^ 2 * ‖ξ‖ ^ 2))) volume :=
    q_94 n hδ
  have hW_int : Integrable W volume:= by
    refine (hgauss_int.const_mul ((volume E).toReal * (volume F).toReal)).mono' ?_ (Eventually.of_forall fun ξ => ?_)
    · exact (((continuous_ofReal.comp (by fun_prop)).mul hFgE_cont).mul hWF_cont).aestronglyMeasurable
    · dsimp only [W]; rw [norm_mul,norm_mul,norm_real,norm_eq_abs,abs_of_pos (exp_pos _)]
      have h1:= hFgE_bd ξ; have h2:= hWF_bd ξ
      calc exp (-(π * δ ^ 2 * ‖ξ‖ ^ 2)) * ‖𝓕 gE ξ‖ * ‖WF ξ‖
          ≤ exp (-(π * δ ^ 2 * ‖ξ‖ ^ 2)) * (volume E).toReal * (volume F).toReal:= by
            have:= exp_pos (-(π * δ ^ 2 * ‖ξ‖ ^ 2)); gcongr
        _ = (volume E).toReal * (volume F).toReal * exp (-(π * δ ^ 2 * ‖ξ‖ ^ 2)):= by ring
  let P_int : ℂ → ℝ → ℂ:= fun a r =>
    ∫ s : ℝ in (-1 : ℝ)..1,((1 - s ^ 2 : ℝ) : ℂ) ^ (a - 3 / 2) * (Real.cos (2 * π * r * s) : ℂ)
  have hfub : ∀ z : ℂ,1 / 2 < (αz z + (n : ℂ) / 2).re →
      ∫ x in F,P3B.q_60 n (αz z) δ t gE x =
        (Complex.Gamma (αz z + (n : ℂ) / 2) / ((√π : ℂ) * Complex.Gamma (αz z + (n : ℂ) / 2 - 1 / 2))) *
          ∫ ξ : Space n,P_int (αz z + (n : ℂ) / 2) (t * ‖ξ‖) * W ξ := by
    intro z hz
    set a:= αz z + (n : ℂ) / 2
    have hca : ∀ ξ : Space n,P1.q_9 a (t * ‖ξ‖) =
        (Complex.Gamma a / ((√π : ℂ) * Complex.Gamma (a - 1 / 2))) * P_int a (t * ‖ξ‖):= fun ξ =>
      P1.q_17 hz (t * ‖ξ‖)
    have hprod_int : Integrable (Function.uncurry fun (x ξ : Space n) =>
        𝐞 (inner ℝ ξ x) • (P1.q_9 a (t * ‖ξ‖) *
          (exp (-(π * δ ^ 2 * ‖ξ‖ ^ 2)) : ℂ) * 𝓕 gE ξ)) ((volume.restrict F).prod volume):= by
      let B : ℝ:= (‖a - 1 / 2‖ / (a.re - 1 / 2)) * (volume E).toReal
      have hconst1 : Integrable (fun _ : Space n => (1 : ℝ)) (volume.restrict F) :=
        q_93 hFfin 1
      have hdom : Integrable (Function.uncurry fun (_x ξ : Space n) =>
          (1 : ℝ) * (B * exp (-(π * δ ^ 2 * ‖ξ‖ ^ 2)))) ((volume.restrict F).prod volume) :=
        hconst1.mul_prod (hgauss_int.const_mul B)
      refine hdom.mono' ?_ (Eventually.of_forall fun ⟨x, ξ⟩ => ?_)
      · have hc : Continuous (fun r : ℝ => P1.q_9 a r):= continuous_iff_continuousAt.mpr fun r =>
          (P1.q_19 (by linarith) r).continuousAt
        have hexp_c : Continuous (fun p : Space n × Space n =>
            (exp (-(π * δ ^ 2 * ‖p.2‖ ^ 2)) : ℂ)) :=
          continuous_ofReal.comp
            (Real.continuous_exp.comp (continuous_neg.comp (continuous_const.mul ((continuous_norm.comp continuous_snd).pow 2))))
        have hcont : Continuous (fun p : Space n × Space n =>
            𝐞 (inner ℝ p.2 p.1) • (P1.q_9 a (t * ‖p.2‖) *
              (exp (-(π * δ ^ 2 * ‖p.2‖ ^ 2)) : ℂ) * 𝓕 gE p.2)) :=
          (continuous_fourierChar.comp (continuous_snd.inner continuous_fst)).smul
            (((hc.comp (continuous_const.mul (continuous_norm.comp continuous_snd))).mul hexp_c).mul
              (hFgE_cont.comp continuous_snd))
        exact hcont.aestronglyMeasurable
      · dsimp only [Function.uncurry]
        rw [one_mul,smul_def,smul_eq_mul,norm_mul,norm_coe,one_mul,
          norm_mul,norm_mul,norm_real,norm_eq_abs,abs_of_pos (exp_pos _)]
        have h1:= P1.q_18 hz (t * ‖ξ‖)
        have h2:= hFgE_bd ξ
        calc _ ≤ (‖a - 1 / 2‖ / (a.re - 1 / 2)) * exp (-(π * δ ^ 2 * ‖ξ‖ ^ 2)) * (volume E).toReal:= by
              have:= exp_pos (-(π * δ ^ 2 * ‖ξ‖ ^ 2))
              have : 0 ≤ ‖a - 1 / 2‖ / (a.re - 1 / 2):= div_nonneg (norm_nonneg _) (by linarith)
              gcongr
          _ = B * exp (-(π * δ ^ 2 * ‖ξ‖ ^ 2)):= by dsimp [B]; ring
    unfold P3B.q_60
    rw [integral_integral_swap hprod_int, ← integral_const_mul]
    refine integral_congr_ae (Eventually.of_forall fun ξ => ?_)
    have hpull : ∫ x in F, 𝐞 (inner ℝ ξ x) • (P1.q_9 a (t * ‖ξ‖) *
        (exp (-(π * δ ^ 2 * ‖ξ‖ ^ 2)) : ℂ) * 𝓕 gE ξ) =
        WF ξ * (P1.q_9 a (t * ‖ξ‖) *
          (exp (-(π * δ ^ 2 * ‖ξ‖ ^ 2)) : ℂ) * 𝓕 gE ξ):= by
      simp only [smul_def,smul_eq_mul,WF]
      exact integral_mul_const _ _
    dsimp only
    rw [hpull,hca ξ]; dsimp [W]; ring
  let U : Set ℂ:= {z : ℂ | 1 / 2 + η < (αz z + (n : ℂ) / 2).re}
  have hU_open : IsOpen U:= isOpen_lt continuous_const
    (Complex.continuous_re.comp ((((continuous_const.sub continuous_id).mul continuous_const).add
      (continuous_id.mul continuous_const)).add continuous_const))
  have hz₀U : z₀ ∈ U:= by
    change 1 / 2 + (a₀.re - 1 / 2) / 4 < a₀.re
    linarith
  let V : Set ℂ:= {a : ℂ | 1 / 2 + η < a.re}
  have hV_open : IsOpen V:= isOpen_lt continuous_const Complex.continuous_re
  have ha₀V : a₀ ∈ V:= by dsimp [V, η]; linarith
  have hInt_diff : DifferentiableAt ℂ (fun a : ℂ => ∫ ξ : Space n,P_int a (t * ‖ξ‖) * W ξ) a₀ := by
    let D_fun : ℂ → Space n → ℂ:= fun a ξ => deriv (fun w : ℂ => P_int w (t * ‖ξ‖)) a * W ξ
    have hP_cont_r : ∀ a ∈ V,Continuous (fun ξ : Space n => P_int a (t * ‖ξ‖)):= fun a ha => by
      have ha12 : 1 / 2 < a.re:= by dsimp [V] at ha; linarith
      have hc : Continuous (fun r : ℝ => P1.q_9 a r):= continuous_iff_continuousAt.mpr fun r =>
        (P1.q_19 (by linarith) r).continuousAt
      have heq : (fun ξ : Space n => P_int a (t * ‖ξ‖)) = fun ξ =>
          (((√π : ℂ) * Complex.Gamma (a - 1 / 2)) / Complex.Gamma a) * P1.q_9 a (t * ‖ξ‖) :=
        funext fun ξ => q_98 ha12 (t * ‖ξ‖)
      rw [heq]; exact continuous_const.mul (hc.comp (continuous_const.mul continuous_norm))
    have hD_meas : AEStronglyMeasurable (D_fun a₀) volume:= by
      have hseq : ∀ ξ : Space n,Tendsto (fun k : ℕ =>
          ((k + 1 : ℕ) : ℂ) * (P_int (a₀ + ((k + 1 : ℕ) : ℂ)⁻¹) (t * ‖ξ‖) - P_int a₀ (t * ‖ξ‖)) * W ξ)
          atTop (𝓝 (D_fun a₀ ξ)):= by
        intro ξ
        obtain ⟨D,_,hD⟩:= hPderiv a₀ ha₀V (t * ‖ξ‖)
        have hd_eq : D_fun a₀ ξ = D * W ξ := by dsimp [D_fun]; rw [hD.deriv]
        rw [hd_eq]
        have hinv : Tendsto (fun k : ℕ => ((k + 1 : ℕ) : ℝ)⁻¹) atTop (𝓝 (0 : ℝ)) :=
          tendsto_inv_atTop_zero.comp (tendsto_natCast_atTop_atTop.comp (tendsto_add_atTop_nat 1))
        have hcinv : Tendsto (fun k : ℕ => ((k + 1 : ℕ) : ℂ)⁻¹) atTop (𝓝 (0 : ℂ)):= by
          have h1:= continuous_ofReal.continuousAt.tendsto.comp hinv
          refine h1.congr fun k => ?_
          simp only [Function.comp_apply,Complex.ofReal_inv,Complex.ofReal_natCast]
        have ht0 : Tendsto (fun k : ℕ => a₀ + ((k + 1 : ℕ) : ℂ)⁻¹) atTop (𝓝 a₀):= by
          simpa using (tendsto_const_nhds (x:= a₀)).add hcinv
        have hwithin : Tendsto (fun k : ℕ => a₀ + ((k + 1 : ℕ) : ℂ)⁻¹) atTop (𝓝[≠] a₀) :=
          tendsto_nhdsWithin_of_tendsto_nhds_of_eventually_within _ ht0
            (Eventually.of_forall fun k => by
              simp only [mem_compl_iff,mem_singleton_iff,add_eq_left,inv_eq_zero,Nat.cast_eq_zero]
              omega)
        have hslope:= (hasDerivAt_iff_tendsto_slope.mp hD).comp hwithin
        have hmul:= hslope.mul_const (W ξ)
        refine hmul.congr fun k => ?_
        dsimp only [Function.comp_apply,P_int]
        rw [slope_def_field,add_sub_cancel_left,div_inv_eq_mul,mul_comm _ ((k + 1 : ℕ) : ℂ)]
      refine aestronglyMeasurable_of_tendsto_ae atTop (fun k => ?_) (Eventually.of_forall hseq)
      have hak : a₀ + ((k + 1 : ℕ) : ℂ)⁻¹ ∈ V:= by
        dsimp [V]; simp only [Complex.inv_re,Complex.natCast_re,Complex.normSq_natCast]
        have : 0 ≤ ((k + 1 : ℕ) : ℝ) / (((k + 1 : ℕ) : ℝ) * ((k + 1 : ℕ) : ℝ)):= by positivity
        dsimp [V] at ha₀V; linarith
      exact ((continuous_const.mul ((hP_cont_r _ hak).sub (hP_cont_r _ ha₀V))).aestronglyMeasurable).mul
        hW_int.aestronglyMeasurable
    have hP_int_a0 : Integrable (fun ξ : Space n => P_int a₀ (t * ‖ξ‖) * W ξ) volume:= by
      have ha12 : 1 / 2 < a₀.re:= ha₀_re
      let K0 : ℝ:= ‖((√π : ℂ) * Complex.Gamma (a₀ - 1 / 2)) / Complex.Gamma a₀‖ * (‖a₀ - 1 / 2‖ / (a₀.re - 1 / 2))
      refine (hW_int.norm.const_mul K0).mono' ((hP_cont_r a₀ ha₀V).aestronglyMeasurable.mul hW_int.aestronglyMeasurable)
        (Eventually.of_forall fun ξ => ?_)
      rw [norm_mul]
      have hPe : P_int a₀ (t * ‖ξ‖) =
          (((√π : ℂ) * Complex.Gamma (a₀ - 1 / 2)) / Complex.Gamma a₀) * P1.q_9 a₀ (t * ‖ξ‖) :=
        q_98 ha12 (t * ‖ξ‖)
      have hle : ‖P_int a₀ (t * ‖ξ‖)‖ ≤ K0:= by
        rw [hPe,norm_mul]
        exact mul_le_mul_of_nonneg_left (P1.q_18 ha12 (t * ‖ξ‖)) (norm_nonneg _)
      exact mul_le_mul_of_nonneg_right hle (norm_nonneg _)
    have hmain:= hasDerivAt_integral_of_dominated_loc_of_deriv_le
      (F:= fun a ξ => P_int a (t * ‖ξ‖) * W ξ) (F' := D_fun) (s:= V) (hV_open.mem_nhds ha₀V)
      (by filter_upwards [hV_open.mem_nhds ha₀V] with a ha; exact (hP_cont_r a ha).aestronglyMeasurable.mul hW_int.aestronglyMeasurable)
      hP_int_a0 hD_meas
      (Eventually.of_forall fun ξ a ha => by
        obtain ⟨D,hDle,hD⟩:= hPderiv a ha (t * ‖ξ‖)
        dsimp [D_fun]; rw [hD.deriv,norm_mul]
        exact mul_le_mul_of_nonneg_right hDle (norm_nonneg _))
      (hW_int.norm.const_mul M)
      (Eventually.of_forall fun ξ a ha => by
        obtain ⟨D,_,hD⟩:= hPderiv a ha (t * ‖ξ‖)
        dsimp [D_fun]; rw [hD.deriv]; exact hD.mul_const (W ξ))
    exact hmain.2.differentiableAt
  have hαz_diff : DifferentiableAt ℂ (fun z : ℂ => αz z + (n : ℂ) / 2) z₀ := by
    dsimp [αz]; fun_prop
  have hgam_diff : DifferentiableAt ℂ
      (fun a : ℂ => Complex.Gamma a / ((√π : ℂ) * Complex.Gamma (a - 1 / 2))) a₀ := by
    have h1 : DifferentiableAt ℂ Complex.Gamma a₀ :=
      Complex.differentiableAt_Gamma a₀ (fun m => by
        intro h0; have:= congrArg Complex.re h0; simp at this; linarith [Nat.cast_nonneg (α := ℝ) m])
    have h2 : DifferentiableAt ℂ (fun a : ℂ => Complex.Gamma (a - 1 / 2)) a₀ :=
      (Complex.differentiableAt_Gamma (a₀ - 1 / 2) (fun m => by
        intro h0; have:= congrArg Complex.re h0; simp at this; linarith [Nat.cast_nonneg (α := ℝ) m])).comp a₀
        (differentiableAt_id.sub (differentiableAt_const _))
    have hden : (√π : ℂ) * Complex.Gamma (a₀ - 1 / 2) ≠ 0 :=
      mul_ne_zero (ofReal_ne_zero.mpr (sqrt_pos.mpr pi_pos).ne')
        (Complex.Gamma_ne_zero_of_re_pos (by simp; linarith))
    exact h1.div (h2.const_mul _) hden
  have hInt_comp : DifferentiableAt ℂ (fun z : ℂ =>
      ∫ ξ : Space n,P_int (αz z + (n : ℂ) / 2) (t * ‖ξ‖) * W ξ) z₀ :=
    DifferentiableAt.comp (f:= fun z : ℂ => αz z + (n : ℂ) / 2)
      (g:= fun a : ℂ => ∫ ξ : Space n,P_int a (t * ‖ξ‖) * W ξ) z₀ hInt_diff hαz_diff
  have htot : DifferentiableAt ℂ (fun z : ℂ =>
      (Complex.Gamma (αz z + (n : ℂ) / 2) / ((√π : ℂ) * Complex.Gamma (αz z + (n : ℂ) / 2 - 1 / 2))) *
        ∫ ξ : Space n,P_int (αz z + (n : ℂ) / 2) (t * ‖ξ‖) * W ξ) z₀ :=
    (hgam_diff.comp z₀ hαz_diff).mul hInt_comp
  have hev : (fun z : ℂ => ∫ x in F,P3B.q_60 n (αz z) δ t gE x) =ᶠ[𝓝 z₀]
      fun z : ℂ => (Complex.Gamma (αz z + (n : ℂ) / 2) / ((√π : ℂ) * Complex.Gamma (αz z + (n : ℂ) / 2 - 1 / 2))) *
        ∫ ξ : Space n,P_int (αz z + (n : ℂ) / 2) (t * ‖ξ‖) * W ξ := by
    filter_upwards [hU_open.mem_nhds hz₀U] with z hz
    exact hfub z (by dsimp [U] at hz; rw [Complex.add_re]; linarith only [hz,hη])
  exact (htot.congr_of_eventuallyEq hev).differentiableWithinAt
lemma q_100 (C : ℝ) (hC : 0 ≤ C) (k : ℕ) (y : ℝ) :
    (1 + C * |y|) ^ k * exp (-(y ^ 2)) ≤ (2 * max 1 C) ^ k * (k.factorial : ℝ) * exp 1:= by
  have hy_le : |y| ≤ 1 + y ^ 2:= by
    have : 0 ≤ (|y| - 1) ^ 2:= sq_nonneg _
    have hsq : |y| ^ 2 = y ^ 2:= sq_abs y
    nlinarith
  have h1 : 1 + C * |y| ≤ (2 * max 1 C) * (1 + y ^ 2):= by
    have hM1 : 1 ≤ max 1 C:= le_max_left _ _
    have hMC : C ≤ max 1 C:= le_max_right _ _
    have h1a : 1 ≤ max 1 C * (1 + y ^ 2):= by nlinarith [sq_nonneg y]
    have h1b : C * |y| ≤ max 1 C * (1 + y ^ 2) :=
      mul_le_mul hMC hy_le (abs_nonneg y) (by positivity)
    linarith
  have hpow : (1 + C * |y|) ^ k ≤ (2 * max 1 C) ^ k * (1 + y ^ 2) ^ k:= by
    rw [← mul_pow]; exact pow_le_pow_left₀ (by positivity) h1 k
  have hexp : (1 + y ^ 2) ^ k * exp (-(y ^ 2)) ≤ (k.factorial : ℝ) * exp 1:= by
    have h2:= Real.pow_div_factorial_le_exp (1 + y ^ 2) (by positivity) k
    have h3 : (1 + y ^ 2) ^ k ≤ (k.factorial : ℝ) * exp (1 + y ^ 2) :=
      (div_le_iff₀ (by positivity : (0 : ℝ) < (k.factorial : ℝ))).mp h2 |> fun h => by linarith
    rw [exp_add] at h3
    calc (1 + y ^ 2) ^ k * exp (-(y ^ 2))
        ≤ ((k.factorial : ℝ) * (exp 1 * exp (y ^ 2))) * exp (-(y ^ 2)) :=
          mul_le_mul_of_nonneg_right h3 (exp_pos _).le
      _ = (k.factorial : ℝ) * exp 1 * (exp (y ^ 2) * exp (-(y ^ 2))):= by ring
      _ = (k.factorial : ℝ) * exp 1:= by rw [← exp_add,add_neg_cancel,exp_zero,mul_one]
  calc (1 + C * |y|) ^ k * exp (-(y ^ 2))
      ≤ ((2 * max 1 C) ^ k * (1 + y ^ 2) ^ k) * exp (-(y ^ 2)) :=
        mul_le_mul_of_nonneg_right hpow (exp_pos _).le
    _ = (2 * max 1 C) ^ k * ((1 + y ^ 2) ^ k * exp (-(y ^ 2))):= by ring
    _ ≤ (2 * max 1 C) ^ k * ((k.factorial : ℝ) * exp 1) :=
        mul_le_mul_of_nonneg_left hexp (by positivity)
    _ = (2 * max 1 C) ^ k * (k.factorial : ℝ) * exp 1:= by ring
lemma q_101 {n : ℕ} {ι : Type*} (s : Finset ι)
    (α : ℂ) {δ : ℝ} (hδ : 0 < δ) (hre : 1 / 2 < (α + (n : ℂ) / 2).re) (t : ℝ)
    (c : ι → ℂ) (g : ι → Space n → ℂ) (hg : ∀ k ∈ s,Integrable (g k) volume) (x : Space n) :
    P3B.q_60 n α δ t (fun y => ∑ k ∈ s,c k * g k y) x =
      ∑ k ∈ s,c k * P3B.q_60 n α δ t (g k) x:= by
  have hgauss_int:= q_94 n hδ
  have hterm_int : ∀ k ∈ s,Integrable (fun ξ : Space n => 𝐞 (inner ℝ ξ x) •
      (P1.q_9 (α + (n : ℂ) / 2) (t * ‖ξ‖) *
        (exp (-(π * δ ^ 2 * ‖ξ‖ ^ 2)) : ℂ) * 𝓕 (g k) ξ)) volume:= by
    intro k hk
    have hc : Continuous (fun r : ℝ => P1.q_9 (α + (n : ℂ) / 2) r):= continuous_iff_continuousAt.mpr fun r =>
      (P1.q_19 (by linarith) r).continuousAt
    have hFg_cont : Continuous (𝓕 (g k)) :=
      VectorFourier.fourierIntegral_continuous continuous_fourierChar (continuous_inner (𝕜 := ℝ)) (hg k hk)
    let M : ℝ:= (‖(α + (n : ℂ) / 2) - 1 / 2‖ / ((α + (n : ℂ) / 2).re - 1 / 2)) * (∫ z, ‖g k z‖)
    refine (hgauss_int.const_mul M).mono' ?_ (Eventually.of_forall fun ξ => ?_)
    · exact ((continuous_fourierChar.comp (continuous_id.inner continuous_const)).smul
        (((hc.comp (continuous_const.mul continuous_norm)).mul
          (continuous_ofReal.comp (by fun_prop))).mul hFg_cont)).aestronglyMeasurable
    · rw [smul_def,smul_eq_mul,norm_mul,norm_coe,one_mul,norm_mul,norm_mul,
        norm_real,norm_eq_abs,abs_of_pos (exp_pos _)]
      have h1:= P1.q_18 hre (t * ‖ξ‖)
      have h2 : ‖𝓕 (g k) ξ‖ ≤ ∫ z, ‖g k z‖ := by
        rw [fourier_eq]
        refine (norm_integral_le_integral_norm _).trans_eq (integral_congr_ae (Eventually.of_forall fun z => ?_))
        dsimp only
        rw [smul_def,smul_eq_mul,norm_mul,norm_coe,one_mul]
      calc _ ≤ (‖(α + (n : ℂ) / 2) - 1 / 2‖ / ((α + (n : ℂ) / 2).re - 1 / 2)) *
            exp (-(π * δ ^ 2 * ‖ξ‖ ^ 2)) * (∫ z, ‖g k z‖):= by
            have:= exp_pos (-(π * δ ^ 2 * ‖ξ‖ ^ 2))
            have : 0 ≤ ‖(α + (n : ℂ) / 2) - 1 / 2‖ / ((α + (n : ℂ) / 2).re - 1 / 2):= div_nonneg (norm_nonneg _) (by linarith)
            gcongr
        _ = M * exp (-(π * δ ^ 2 * ‖ξ‖ ^ 2)):= by dsimp [M]; ring
  have hF_sum : ∀ ξ : Space n, 𝓕 (fun y => ∑ k ∈ s,c k * g k y) ξ = ∑ k ∈ s,c k * 𝓕 (g k) ξ := by
    intro ξ
    rw [fourier_eq]
    have hpt : ∀ y : Space n, 𝐞 (-inner ℝ y ξ) • (∑ k ∈ s,c k * g k y) =
        ∑ k ∈ s,c k * (𝐞 (-inner ℝ y ξ) • g k y):= fun y => by
      simp only [smul_def,smul_eq_mul,Finset.mul_sum]
      refine Finset.sum_congr rfl fun k _ => by ring
    simp_rw [hpt]
    rw [integral_finsetSum s fun k hk => ?_]
    · refine Finset.sum_congr rfl fun k _ => ?_
      rw [integral_const_mul,fourier_eq]
    · refine ((hg k hk).norm.const_mul ‖c k‖).mono' ?_ (Eventually.of_forall fun y => ?_)
      · exact continuous_const.aestronglyMeasurable.mul
          ((continuous_fourierChar.comp (continuous_neg.comp
            (continuous_id.inner continuous_const))).aestronglyMeasurable.smul (hg k hk).aestronglyMeasurable)
      · rw [norm_mul,smul_def,smul_eq_mul,norm_mul,norm_coe,one_mul]
  unfold P3B.q_60
  simp_rw [hF_sum]
  have hpt2 : ∀ ξ : Space n,
      𝐞 (inner ℝ ξ x) • (P1.q_9 (α + (n : ℂ) / 2) (t * ‖ξ‖) *
        (exp (-(π * δ ^ 2 * ‖ξ‖ ^ 2)) : ℂ) * ∑ k ∈ s,c k * 𝓕 (g k) ξ) =
      ∑ k ∈ s,c k * (𝐞 (inner ℝ ξ x) • (P1.q_9 (α + (n : ℂ) / 2) (t * ‖ξ‖) *
        (exp (-(π * δ ^ 2 * ‖ξ‖ ^ 2)) : ℂ) * 𝓕 (g k) ξ)):= fun ξ => by
    simp only [smul_def,smul_eq_mul,Finset.mul_sum]
    refine Finset.sum_congr rfl fun k _ => by ring
  simp_rw [hpt2]
  rw [integral_finsetSum s fun k hk => (hterm_int k hk).const_mul (c k)]
  refine Finset.sum_congr rfl fun k _ => integral_const_mul _ _
lemma q_102 {n : ℕ} {α : ℂ} {δ : ℝ} (hδ : 0 < δ)
    (hre : 1 / 2 < (α + (n : ℂ) / 2).re) (t : ℝ) {E : Set (Space n)} (hEm : MeasurableSet E)
    (x : Space n) :
    ‖P3B.q_60 n α δ t (E.indicator (fun _ => (1 : ℂ))) x‖ ≤
      (‖(α + (n : ℂ) / 2) - 1 / 2‖ / ((α + (n : ℂ) / 2).re - 1 / 2)) *
        (∫ ξ : Space n,exp (-(π * δ ^ 2 * ‖ξ‖ ^ 2))) * (volume E).toReal:= by
  have hgauss_int:= q_94 n hδ
  unfold P3B.q_60
  calc _ ≤ ∫ ξ : Space n, ‖𝐞 (inner ℝ ξ x) • (P1.q_9 (α + (n : ℂ) / 2) (t * ‖ξ‖) *
          (exp (-(π * δ ^ 2 * ‖ξ‖ ^ 2)) : ℂ) * 𝓕 (E.indicator (fun _ => (1 : ℂ))) ξ)‖ :=
        norm_integral_le_integral_norm _
    _ ≤ ∫ ξ : Space n,((‖(α + (n : ℂ) / 2) - 1 / 2‖ / ((α + (n : ℂ) / 2).re - 1 / 2)) * (volume E).toReal) *
          exp (-(π * δ ^ 2 * ‖ξ‖ ^ 2)):= by
        refine integral_mono_of_nonneg (Eventually.of_forall fun _ => norm_nonneg _)
          (hgauss_int.const_mul _) (Eventually.of_forall fun ξ => ?_)
        dsimp only
        rw [smul_def,smul_eq_mul,norm_mul,norm_coe,one_mul,norm_mul,norm_mul,
          norm_real,norm_eq_abs,abs_of_pos (exp_pos _)]
        have h1:= P1.q_18 hre (t * ‖ξ‖)
        have h2:= q_95 hEm ξ
        have h3 : 0 ≤ ‖(α + (n : ℂ) / 2) - 1 / 2‖ / ((α + (n : ℂ) / 2).re - 1 / 2) :=
          div_nonneg (norm_nonneg _) (by linarith)
        have h4:= exp_pos (-(π * δ ^ 2 * ‖ξ‖ ^ 2))
        calc _ ≤ (‖(α + (n : ℂ) / 2) - 1 / 2‖ / ((α + (n : ℂ) / 2).re - 1 / 2)) *
              exp (-(π * δ ^ 2 * ‖ξ‖ ^ 2)) * (volume E).toReal:= by gcongr
          _ = _:= by ring
    _ = _:= by rw [integral_const_mul]; ring
lemma q_103 {n : ℕ} {κ : Type*} [Fintype κ]
    (b : κ → ℂ) (F : κ → Set (Space n)) (hFm : ∀ l,MeasurableSet (F l)) (hFfin : ∀ l,volume (F l) < ⊤)
    (hFdisj : Pairwise (Function.onFun Disjoint F)) {q_e : ℝ} (hq_pos : 0 < q_e) :
    ∫⁻ x : Space n,(∑ l : κ,(F l).indicator (fun _ => ofReal ‖b l‖) x) ^ q_e =
      ofReal (∑ l : κ, ‖b l‖ ^ q_e * (volume (F l)).toReal):= by
  rw [← q_96 b F hFm hFfin hFdisj hq_pos]
  refine lintegral_congr fun x => ?_
  by_cases hex : ∃ l : κ,x ∈ F l
  · obtain ⟨l₀,hl₀⟩:= hex
    have hother : ∀ l : κ,l ≠ l₀ → x ∉ F l:= fun l hne hxl =>
      Set.disjoint_left.mp (hFdisj hne) hxl hl₀
    have hL : (∑ l : κ,(F l).indicator (fun _ => ofReal ‖b l‖) x) = ofReal ‖b l₀‖ := by
      rw [Finset.sum_eq_single l₀]
      · simp [indicator_of_mem hl₀]
      · intro l _ hne; simp [indicator_of_notMem (hother l hne)]
      · intro h; exact (h (Finset.mem_univ l₀)).elim
    have hR : ∑ l : κ,b l * (F l).indicator (fun _ => (1 : ℂ)) x = b l₀ := by
      rw [Finset.sum_eq_single l₀]
      · simp [indicator_of_mem hl₀]
      · intro l _ hne; simp [indicator_of_notMem (hother l hne)]
      · intro h; exact (h (Finset.mem_univ l₀)).elim
    rw [hL,hR,ofReal_rpow_of_nonneg (norm_nonneg _) hq_pos.le]
  · push Not at hex
    have hL : (∑ l : κ,(F l).indicator (fun _ => ofReal ‖b l‖) x) = 0 :=
      Finset.sum_eq_zero fun l _ => by simp [indicator_of_notMem (hex l)]
    have hR : ∑ l : κ,b l * (F l).indicator (fun _ => (1 : ℂ)) x = 0 :=
      Finset.sum_eq_zero fun l _ => by simp [indicator_of_notMem (hex l)]
    rw [hL,hR,ENNReal.zero_rpow_of_pos hq_pos,norm_zero,
      zero_rpow hq_pos.ne',ofReal_zero]
lemma q_104 {n : ℕ} {ι : Type*} (g : ι → Space n → ℝ≥0∞)
    (hg : ∀ i,Continuous (g i)) :
    Measurable (fun x : Space n => ⨆ i : ι,g i x) :=
  (lowerSemicontinuous_iSup fun i => (hg i).lowerSemicontinuous).measurable
lemma q_105 {n : ℕ} {ι κ : Type*} [Fintype ι] [Fintype κ]
    {α : ℂ} {δ : ℝ} (hδ : 0 < δ) (hre : 1 / 2 < (α + (n : ℂ) / 2).re)
    (a : ι → ℂ) (E : ι → Set (Space n)) (hEm : ∀ k,MeasurableSet (E k)) (hEfin : ∀ k,volume (E k) < ⊤)
    (b : κ → ℂ) (F : κ → Set (Space n)) (hFm : ∀ l,MeasurableSet (F l)) (hFfin : ∀ l,volume (F l) < ⊤)
    (τ : κ → {t : ℝ // 0 < t})
    (f : Space n → ℂ) (hf : f = fun x => ∑ k : ι,a k * (E k).indicator (fun _ => (1 : ℂ)) x) :
    ofReal ‖∑ l : κ,b l * ∑ k : ι,a k *
        ∫ x in F l,P3B.q_60 n α δ (τ l).val ((E k).indicator (fun _ => (1 : ℂ))) x‖ ≤
      ∫⁻ x : Space n,
        (⨆ t : {t : ℝ // 0 < t},ofReal ‖P3B.q_60 n α δ t.val f x‖) *
        (∑ l : κ,(F l).indicator (fun _ => ofReal ‖b l‖) x):= by
  have hE_int : ∀ k ∈ (Finset.univ : Finset ι),Integrable ((E k).indicator (fun _ => (1 : ℂ))) volume:= fun k _ =>
    (integrable_indicator_iff (hEm k)).mpr (integrableOn_const (hEfin k).ne)
  have hterm_int_F : ∀ (l : κ), ∀ k ∈ (Finset.univ : Finset ι),
      Integrable (fun x : Space n => a k * P3B.q_60 n α δ (τ l).val
        ((E k).indicator (fun _ => (1 : ℂ))) x) (volume.restrict (F l)):= fun l k _ => by
    have hcont_m:= q_92 α δ (τ l).val ((E k).indicator (fun _ => (1 : ℂ)))
    exact (q_93 (hFfin l) _).mono' (continuous_const.mul hcont_m).aestronglyMeasurable
      (Eventually.of_forall fun x => by
        rw [norm_mul]
        exact mul_le_mul_of_nonneg_left (q_102 hδ hre (τ l).val (hEm k) x) (norm_nonneg _))
  have hpt_f : ∀ (l : κ) (x : Space n),
      P3B.q_60 n α δ (τ l).val f x =
        ∑ k : ι,a k * P3B.q_60 n α δ (τ l).val
          ((E k).indicator (fun _ => (1 : ℂ))) x:= fun l x => by
    rw [hf]
    exact q_101 Finset.univ α hδ hre (τ l).val a
      (fun k => (E k).indicator (fun _ => (1 : ℂ))) hE_int x
  have hf_int_F : ∀ l : κ,Integrable (fun x : Space n =>
      ‖P3B.q_60 n α δ (τ l).val f x‖) (volume.restrict (F l)):= fun l => by
    simp_rw [hpt_f l]
    exact (integrable_finsetSum _ (hterm_int_F l)).norm
  have hlin : ∀ l : κ, ∑ k : ι,a k * ∫ x in F l,P3B.q_60 n α δ (τ l).val
      ((E k).indicator (fun _ => (1 : ℂ))) x =
      ∫ x in F l,P3B.q_60 n α δ (τ l).val f x:= fun l => by
    simp_rw [hpt_f l]
    rw [integral_finsetSum _ (hterm_int_F l)]
    refine Finset.sum_congr rfl fun k _ => (integral_const_mul _ _).symm
  let Mz : Space n → ℝ≥0∞ := fun x =>
    ⨆ t : {t : ℝ // 0 < t},ofReal ‖P3B.q_60 n α δ t.val f x‖
  have hMz_meas : AEMeasurable Mz volume :=
    (q_104
      (fun (t : {t : ℝ // 0 < t}) (x : Space n) => ofReal ‖P3B.q_60 n α δ t.val f x‖)
      (fun t => ENNReal.continuous_ofReal.comp (continuous_norm.comp (q_92 α δ t.val f)))).aemeasurable
  simp_rw [hlin]
  have h1 : ofReal ‖∑ l : κ,b l * ∫ x in F l,P3B.q_60 n α δ (τ l).val f x‖ ≤
      ofReal (∑ l : κ, ‖b l‖ * ∫ x in F l, ‖P3B.q_60 n α δ (τ l).val f x‖) :=
    ofReal_le_ofReal ((norm_sum_le _ _).trans (Finset.sum_le_sum fun l _ => by
      rw [norm_mul]; exact mul_le_mul_of_nonneg_left (norm_integral_le_integral_norm _) (norm_nonneg _)))
  have h2 : ofReal (∑ l : κ, ‖b l‖ * ∫ x in F l, ‖P3B.q_60 n α δ (τ l).val f x‖) =
      ∑ l : κ,ofReal ‖b l‖ *
        ofReal (∫ x in F l, ‖P3B.q_60 n α δ (τ l).val f x‖):= by
    rw [ENNReal.ofReal_sum_of_nonneg fun l _ => mul_nonneg (norm_nonneg _) (integral_nonneg fun _ => norm_nonneg _)]
    exact Finset.sum_congr rfl fun l _ => ofReal_mul (norm_nonneg _)
  have h3 : ∑ l : κ,ofReal ‖b l‖ *
        ofReal (∫ x in F l, ‖P3B.q_60 n α δ (τ l).val f x‖) ≤
      ∑ l : κ,ofReal ‖b l‖ * ∫⁻ x in F l,Mz x:= by
    refine Finset.sum_le_sum fun l _ => mul_le_mul_of_nonneg_left ?_ zero_le
    rw [ofReal_integral_eq_lintegral_ofReal (hf_int_F l) (Eventually.of_forall fun _ => norm_nonneg _)]
    exact setLIntegral_mono' (hFm l) fun x _ =>
      le_iSup (fun t : {t : ℝ // 0 < t} => ofReal ‖P3B.q_60 n α δ t.val f x‖) (τ l)
  have h4 : ∑ l : κ,ofReal ‖b l‖ * ∫⁻ x in F l,Mz x =
      ∑ l : κ, ∫⁻ x : Space n,Mz x * (F l).indicator (fun _ => ofReal ‖b l‖) x:= by
    refine Finset.sum_congr rfl fun l _ => ?_
    rw [← lintegral_const_mul' _ _ ofReal_ne_top, ← lintegral_indicator (hFm l)]
    refine lintegral_congr fun x => ?_
    by_cases hx : x ∈ F l <;> simp [hx,mul_comm]
  have h5 : ∑ l : κ, ∫⁻ x : Space n,Mz x * (F l).indicator (fun _ => ofReal ‖b l‖) x =
      ∫⁻ x : Space n,Mz x * (∑ l : κ,(F l).indicator (fun _ => ofReal ‖b l‖) x):= by
    have hsum:= (lintegral_finsetSum' (s:= (Finset.univ : Finset κ))
      (f:= fun (l : κ) (x : Space n) => Mz x * (F l).indicator (fun _ => ofReal ‖b l‖) x)
      (fun l _ => hMz_meas.mul (measurable_const.indicator (hFm l)).aemeasurable)).symm
    exact hsum.trans (lintegral_congr fun x => by rw [Finset.mul_sum])
  exact h1.trans (h2.le.trans (h3.trans (h4.le.trans h5.le)))
lemma q_106 {n : ℕ} {ι κ : Type*} [Fintype ι] [Fintype κ]
    {α : ℂ} {δ : ℝ} (hδ : 0 < δ) (hre : 1 / 2 < (α + (n : ℂ) / 2).re)
    (a : ι → ℂ) (E : ι → Set (Space n)) (hEm : ∀ k,MeasurableSet (E k)) (hEfin : ∀ k,volume (E k) < ⊤)
    (b : κ → ℂ) (F : κ → Set (Space n)) (hFm : ∀ l,MeasurableSet (F l)) (hFfin : ∀ l,volume (F l) < ⊤)
    (hFdisj : Pairwise (Function.onFun Disjoint F))
    (τ : κ → {t : ℝ // 0 < t}) {p_e q_e : ℝ} (hpq_e : p_e.HolderConjugate q_e) :
    ofReal ‖∑ l : κ,b l * ∑ k : ι,a k *
        ∫ x in F l,P3B.q_60 n α δ (τ l).val ((E k).indicator (fun _ => (1 : ℂ))) x‖ ≤
      (∫⁻ x : Space n,(⨆ t : {t : ℝ // 0 < t},
          ofReal ‖P3B.q_60 n α δ t.val
            (fun y => ∑ k : ι,a k * (E k).indicator (fun _ => (1 : ℂ)) y) x‖) ^ p_e) ^ (1 / p_e) *
        (ofReal (∑ l : κ, ‖b l‖ ^ q_e * (volume (F l)).toReal)) ^ (1 / q_e):= by
  let f : Space n → ℂ:= fun y => ∑ k : ι,a k * (E k).indicator (fun _ => (1 : ℂ)) y
  have h1:= q_105 hδ hre a E hEm hEfin b F hFm hFfin τ f rfl
  have hMz_meas : AEMeasurable (fun x : Space n =>
      ⨆ t : {t : ℝ // 0 < t},ofReal ‖P3B.q_60 n α δ t.val f x‖) volume :=
    (q_104
      (fun (t : {t : ℝ // 0 < t}) (x : Space n) => ofReal ‖P3B.q_60 n α δ t.val f x‖)
      (fun t => ENNReal.continuous_ofReal.comp (continuous_norm.comp (q_92 α δ t.val f)))).aemeasurable
  have hgz_meas : AEMeasurable (fun x : Space n =>
      ∑ l : κ,(F l).indicator (fun _ => ofReal ‖b l‖) x) volume :=
    (Finset.measurable_sum _ fun l _ => measurable_const.indicator (hFm l)).aemeasurable
  have h2:= ENNReal.lintegral_mul_le_Lp_mul_Lq volume hpq_e hMz_meas hgz_meas
  rw [q_103 b F hFm hFfin hFdisj hpq_e.symm.pos] at h2
  exact h1.trans h2
lemma q_107 {n : ℕ} {ι κ : Type*} [Fintype ι] [Fintype κ]
    {α₀ α₁ ε p p₀ q θ δ : ℝ} (hε0 : 0 < ε) (hp0 : 0 < p) (hp₀_gt1 : 1 < p₀) (hp₀_lt2 : p₀ < 2)
    (hq0 : 0 < q) (hδ : 0 < δ)
    (hre_strip : ∀ z : ℂ,z.re ∈ Icc (0 : ℝ) 1 → 1 + ε ≤ (((1 - z) * (α₀ : ℂ) + z * (α₁ : ℂ)) + (n : ℂ) / 2).re)
    (c' : ι → ℂ) (E : ι → Set (Space n)) (hEm : ∀ k,MeasurableSet (E k))
    (d' : κ → ℂ) (F : κ → Set (Space n)) (hFfin : ∀ l,volume (F l) < ⊤)
    (τ : κ → {t : ℝ // 0 < t}) :
    let αz : ℂ → ℂ:= fun z => (1 - z) * (α₀ : ℂ) + z * (α₁ : ℂ)
    let pinv : ℂ → ℂ:= fun z => (1 - z) / (p₀ : ℂ) + z / 2
    let cz : ι → ℂ → ℂ:= fun k z =>
      if c' k = 0 then 0 else (c' k / (‖c' k‖ : ℂ)) * ((‖c' k‖ : ℂ) ^ ((p : ℂ) * pinv z))
    let dz : κ → ℂ → ℂ:= fun l z =>
      if d' l = 0 then 0 else (d' l / (‖d' l‖ : ℂ)) * ((‖d' l‖ : ℂ) ^ ((q : ℂ) * (1 - pinv z)))
    let Φ : ℂ → ℂ:= fun z =>
      Complex.exp (z ^ 2 - (θ : ℂ) ^ 2) * ∑ l : κ,dz l z * ∑ k : ι,cz k z *
        ∫ x in F l,P3B.q_60 n (αz z) δ (τ l).val ((E k).indicator (fun _ => (1 : ℂ))) x
    BddAbove ((norm ∘ Φ) '' Complex.HadamardThreeLines.verticalClosedStrip 0 1):= by
  intro αz pinv cz dz Φ
  have hp₀_pos : 0 < p₀ := by linarith
  have h1p₀_gt_half : 1 / 2 < 1 / p₀ := one_div_lt_one_div_of_lt hp₀_pos hp₀_lt2
  have h1p₀_lt1 : 1 / p₀ < 1:= (div_lt_one hp₀_pos).mpr hp₀_gt1
  let IG : ℝ:= ∫ ξ : Space n,exp (-(π * δ ^ 2 * ‖ξ‖ ^ 2))
  have hIG_nn : 0 ≤ IG:= integral_nonneg fun _ => (exp_pos _).le
  let K_c : ℝ:= ∑ k : ι,max 1 (‖c' k‖ ^ (p / p₀)) * (volume (E k)).toReal
  let K_d : ℝ:= ∑ l : κ,max 1 (‖d' l‖ ^ (q * (1 - 1 / 2))) * (volume (F l)).toReal
  let Cslope : ℝ:= 1 + ‖((α₀ + (n : ℝ) / 2 : ℝ) : ℂ)‖ + ‖((α₁ + (n : ℝ) / 2 : ℝ) : ℂ)‖ + |α₁ - α₀|
  have hCslope_ge1 : 1 ≤ Cslope:= by
    dsimp [Cslope]; linarith [norm_nonneg ((α₀ + (n : ℝ) / 2 : ℝ) : ℂ),
      norm_nonneg ((α₁ + (n : ℝ) / 2 : ℝ) : ℂ),abs_nonneg (α₁ - α₀)]
  have hCslope_nn : 0 ≤ Cslope:= by linarith
  have hKc_nn : 0 ≤ K_c:= Finset.sum_nonneg fun _ _ => mul_nonneg (le_trans zero_le_one (le_max_left _ _)) ENNReal.toReal_nonneg
  have hKd_nn : 0 ≤ K_d:= Finset.sum_nonneg fun _ _ => mul_nonneg (le_trans zero_le_one (le_max_left _ _)) ENNReal.toReal_nonneg
  let Ubd : ℝ:= exp 1 * (Cslope * (2 * exp 1) / (1 / 2 + ε)) * IG * K_c * K_d
  refine ⟨Ubd, ?_⟩
  rintro _ ⟨z,hz,rfl⟩
  dsimp only [Function.comp_apply, Φ]
  have hre : 1 + ε ≤ (αz z + (n : ℂ) / 2).re:= hre_strip z hz
  have hre12 : 1 / 2 < (αz z + (n : ℂ) / 2).re:= by linarith [hre,hε0]
  have hexp_norm : ‖Complex.exp (z ^ 2 - (θ : ℂ) ^ 2)‖ ≤ exp 1 * exp (-(z.im ^ 2)):= by
    rw [Complex.norm_exp,Complex.sub_re,sq,Complex.mul_re,sq,Complex.mul_re,Complex.ofReal_re,
      Complex.ofReal_im,mul_zero,sub_zero, ← sq, ← sq, ← exp_add]
    exact exp_le_exp.mpr (by nlinarith [hz.1,hz.2,sq_nonneg θ])
  have hcz_le : ∀ k : ι, ‖cz k z‖ ≤ max 1 (‖c' k‖ ^ (p / p₀)):= fun k => by
    dsimp only [cz]; split_ifs with h0
    · rw [norm_zero]; exact le_trans zero_le_one (le_max_left _ _)
    · have hpos : 0 < ‖c' k‖ := norm_pos_iff.mpr h0
      rw [norm_mul,norm_div,norm_real,norm_eq_abs,abs_of_pos hpos,div_self hpos.ne',
        one_mul,norm_cpow_eq_rpow_re_of_pos hpos]
      have hre_e : ((p : ℂ) * pinv z).re = p * ((1 - z.re) / p₀ + z.re / 2):= by
        dsimp [pinv]; simp [Complex.div_ofReal_re]
      rw [hre_e]
      have he_ge0 : 0 ≤ p * ((1 - z.re) / p₀ + z.re / 2) :=
        mul_nonneg hp0.le (add_nonneg (div_nonneg (by linarith [hz.2]) hp₀_pos.le) (by linarith [hz.1]))
      have he_le : p * ((1 - z.re) / p₀ + z.re / 2) ≤ p / p₀ := by
        have h1 : (1 - z.re) / p₀ + z.re / 2 ≤ 1 / p₀ := by
          have hmul : z.re * (1 / 2) ≤ z.re * (1 / p₀):= mul_le_mul_of_nonneg_left h1p₀_gt_half.le hz.1
          linarith [show (1 - z.re) / p₀ + z.re / 2 = 1 / p₀ - z.re * (1 / p₀) + z.re * (1 / 2) by ring]
        calc p * ((1 - z.re) / p₀ + z.re / 2) ≤ p * (1 / p₀):= mul_le_mul_of_nonneg_left h1 hp0.le
          _ = p / p₀ := by ring
      by_cases h1 : ‖c' k‖ ≤ 1
      · exact (rpow_le_one hpos.le h1 he_ge0).trans (le_max_left _ _)
      · push Not at h1
        exact (rpow_le_rpow_of_exponent_le h1.le he_le).trans (le_max_right _ _)
  have hdz_le : ∀ l : κ, ‖dz l z‖ ≤ max 1 (‖d' l‖ ^ (q * (1 - 1 / 2))):= fun l => by
    dsimp only [dz]; split_ifs with h0
    · rw [norm_zero]; exact le_trans zero_le_one (le_max_left _ _)
    · have hpos : 0 < ‖d' l‖ := norm_pos_iff.mpr h0
      rw [norm_mul,norm_div,norm_real,norm_eq_abs,abs_of_pos hpos,div_self hpos.ne',
        one_mul,norm_cpow_eq_rpow_re_of_pos hpos]
      have hre_e : ((q : ℂ) * (1 - pinv z)).re = q * (1 - ((1 - z.re) / p₀ + z.re / 2)):= by
        dsimp [pinv]; simp [Complex.div_ofReal_re]
      rw [hre_e]
      have he_ge0 : 0 ≤ q * (1 - ((1 - z.re) / p₀ + z.re / 2)):= by
        have h1 : (1 - z.re) / p₀ + z.re / 2 ≤ 1:= by
          have : (1 - z.re) * (1 / p₀) ≤ (1 - z.re) * 1:= mul_le_mul_of_nonneg_left h1p₀_lt1.le (by linarith [hz.2])
          linarith [hz.1,show (1 - z.re) / p₀ = (1 - z.re) * (1 / p₀) by ring]
        exact mul_nonneg hq0.le (by linarith)
      have he_le : q * (1 - ((1 - z.re) / p₀ + z.re / 2)) ≤ q * (1 - 1 / 2):= by
        have h1 : 1 / 2 ≤ (1 - z.re) / p₀ + z.re / 2:= by
          have : (1 - z.re) * (1 / 2) ≤ (1 - z.re) * (1 / p₀):= mul_le_mul_of_nonneg_left h1p₀_gt_half.le (by linarith [hz.2])
          linarith [show (1 - z.re) / p₀ = (1 - z.re) * (1 / p₀) by ring]
        exact mul_le_mul_of_nonneg_left (by linarith) hq0.le
      by_cases h1 : ‖d' l‖ ≤ 1
      · exact (rpow_le_one hpos.le h1 he_ge0).trans (le_max_left _ _)
      · push Not at h1
        exact (rpow_le_rpow_of_exponent_le h1.le he_le).trans (le_max_right _ _)
  have ha_norm : ‖(αz z + (n : ℂ) / 2) - 1 / 2‖ ≤ Cslope * (1 + |z.im|):= by
    have hsplit : (αz z + (n : ℂ) / 2) - 1 / 2 =
        (((1 - z.re) * (α₀ + (n : ℝ) / 2) + z.re * (α₁ + (n : ℝ) / 2) - 1 / 2 : ℝ) : ℂ) +
        (((α₁ - α₀) * z.im : ℝ) : ℂ) * Complex.I:= by
      apply Complex.ext <;> (dsimp [αz]; simp; ring)
    rw [hsplit]
    refine (norm_add_le _ _).trans ?_
    rw [norm_real,norm_mul,norm_real,Complex.norm_I,mul_one,norm_eq_abs,norm_eq_abs,abs_mul]
    have h1 : |(1 - z.re) * (α₀ + (n : ℝ) / 2)| ≤ ‖((α₀ + (n : ℝ) / 2 : ℝ) : ℂ)‖ := by
      rw [abs_mul,abs_of_nonneg (by linarith [hz.2]),norm_real,norm_eq_abs]
      exact mul_le_of_le_one_left (abs_nonneg _) (by linarith [hz.1])
    have h2 : |z.re * (α₁ + (n : ℝ) / 2)| ≤ ‖((α₁ + (n : ℝ) / 2 : ℝ) : ℂ)‖ := by
      rw [abs_mul,abs_of_nonneg hz.1,norm_real,norm_eq_abs]
      exact mul_le_of_le_one_left (abs_nonneg _) hz.2
    have h3:= (abs_sub _ _).trans (add_le_add ((abs_add_le _ _).trans (add_le_add h1 h2)) (by norm_num : |(1 / 2 : ℝ)| ≤ 1))
    have h4 : |α₁ - α₀| ≤ Cslope:= by
      dsimp [Cslope]; linarith [norm_nonneg ((α₀ + (n : ℝ) / 2 : ℝ) : ℂ),norm_nonneg ((α₁ + (n : ℝ) / 2 : ℝ) : ℂ)]
    have h5 : |α₁ - α₀| * |z.im| ≤ Cslope * |z.im| := mul_le_mul_of_nonneg_right h4 (abs_nonneg _)
    dsimp [Cslope] at h3 h4 h5 ⊢
    linarith [abs_nonneg (α₁ - α₀)]
  have hpair_le : ∀ k : ι, ∀ l : κ,
      ‖∫ x in F l,P3B.q_60 n (αz z) δ (τ l).val ((E k).indicator (fun _ => (1 : ℂ))) x‖ ≤
        (Cslope * (1 + |z.im|) / (1 / 2 + ε)) * IG * (volume (E k)).toReal * (volume (F l)).toReal:= by
    intro k l
    have hfac : ‖(αz z + (n : ℂ) / 2) - 1 / 2‖ / ((αz z + (n : ℂ) / 2).re - 1 / 2) ≤
        Cslope * (1 + |z.im|) / (1 / 2 + ε) :=
      (div_le_div_of_nonneg_right ha_norm (by linarith)).trans
        (div_le_div_of_nonneg_left (mul_nonneg hCslope_nn (by linarith [abs_nonneg z.im])) (by linarith) (by linarith))
    have hpt : ∀ x : Space n,
        ‖P3B.q_60 n (αz z) δ (τ l).val ((E k).indicator (fun _ => (1 : ℂ))) x‖ ≤
          (Cslope * (1 + |z.im|) / (1 / 2 + ε)) * IG * (volume (E k)).toReal:= fun x =>
      (q_102 hδ hre12 (τ l).val (hEm k) x).trans
        (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right hfac hIG_nn) ENNReal.toReal_nonneg)
    calc _ ≤ ∫ x in F l, ‖P3B.q_60 n (αz z) δ (τ l).val ((E k).indicator (fun _ => (1 : ℂ))) x‖ :=
          norm_integral_le_integral_norm _
      _ ≤ ∫ _x in F l,(Cslope * (1 + |z.im|) / (1 / 2 + ε)) * IG * (volume (E k)).toReal :=
          integral_mono_of_nonneg (Eventually.of_forall fun _ => norm_nonneg _)
            (integrableOn_const (hFfin l).ne) (Eventually.of_forall hpt)
      _ = (Cslope * (1 + |z.im|) / (1 / 2 + ε)) * IG * (volume (E k)).toReal * (volume (F l)).toReal:= by
          rw [setIntegral_const,smul_eq_mul,Measure.real,mul_comm]
  have hpoly_im : (1 + |z.im|) * exp (-(z.im ^ 2)) ≤ 2 * exp 1:= by
    simpa using q_100 1 zero_le_one 1 z.im
  have hsum_le : ‖∑ l : κ,dz l z * ∑ k : ι,cz k z *
      ∫ x in F l,P3B.q_60 n (αz z) δ (τ l).val ((E k).indicator (fun _ => (1 : ℂ))) x‖ ≤
      (Cslope * (1 + |z.im|) / (1 / 2 + ε)) * IG * K_c * K_d:= by
    calc _ ≤ ∑ l : κ, ‖dz l z‖ * ‖∑ k : ι,cz k z *
          ∫ x in F l,P3B.q_60 n (αz z) δ (τ l).val ((E k).indicator (fun _ => (1 : ℂ))) x‖ :=
          (norm_sum_le _ _).trans (Finset.sum_le_sum fun l _ => by rw [norm_mul])
      _ ≤ ∑ l : κ,max 1 (‖d' l‖ ^ (q * (1 - 1 / 2))) *
            (((Cslope * (1 + |z.im|) / (1 / 2 + ε)) * IG * (volume (F l)).toReal) * K_c):= by
          refine Finset.sum_le_sum fun l _ => mul_le_mul (hdz_le l) ?_ (norm_nonneg _) (le_trans zero_le_one (le_max_left _ _))
          calc _ ≤ ∑ k : ι, ‖cz k z‖ * ‖∫ x in F l,P3B.q_60 n (αz z) δ (τ l).val
                ((E k).indicator (fun _ => (1 : ℂ))) x‖ :=
                (norm_sum_le _ _).trans (Finset.sum_le_sum fun k _ => by rw [norm_mul])
            _ ≤ ∑ k : ι,max 1 (‖c' k‖ ^ (p / p₀)) *
                  ((Cslope * (1 + |z.im|) / (1 / 2 + ε)) * IG * (volume (E k)).toReal * (volume (F l)).toReal) :=
                Finset.sum_le_sum fun k _ => mul_le_mul (hcz_le k) (hpair_le k l) (norm_nonneg _) (le_trans zero_le_one (le_max_left _ _))
            _ = ((Cslope * (1 + |z.im|) / (1 / 2 + ε)) * IG * (volume (F l)).toReal) * K_c:= by
                dsimp [K_c]; rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun k _ => by ring
      _ = (Cslope * (1 + |z.im|) / (1 / 2 + ε)) * IG * K_c * K_d:= by
          dsimp [K_d]; rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun l _ => by ring
  rw [norm_mul]
  calc _ ≤ (exp 1 * exp (-(z.im ^ 2))) * ((Cslope * (1 + |z.im|) / (1 / 2 + ε)) * IG * K_c * K_d) :=
        mul_le_mul hexp_norm hsum_le (norm_nonneg _) (mul_nonneg (exp_pos _).le (exp_pos _).le)
    _ = exp 1 * (Cslope * ((1 + |z.im|) * exp (-(z.im ^ 2))) / (1 / 2 + ε)) * IG * K_c * K_d:= by ring
    _ ≤ Ubd:= by
        dsimp [Ubd]
        gcongr
lemma q_108 {n : ℕ} {ι κ : Type*} [Fintype ι] [Fintype κ]
    {α₀ α₁ ε p p₀ q θ δ C₀ : ℝ} (hε0 : 0 < ε) (hp0 : 0 < p) (hp₀_gt1 : 1 < p₀) (hq0 : 0 < q)
    (hδ : 0 < δ) (hC₀ : 0 < C₀)
    (hre_strip : ∀ z : ℂ,z.re ∈ Icc (0 : ℝ) 1 → 1 + ε ≤ (((1 - z) * (α₀ : ℂ) + z * (α₁ : ℂ)) + (n : ℂ) / 2).re)
    (hBound0 : ∀ (α : ℂ), α.re = α₀ → ∀ (δ' : ℝ),0 < δ' → ∀ (f : Space n → ℂ),Integrable f volume →
      ∫⁻ x : Space n,(⨆ t : {t : ℝ // 0 < t},ofReal ‖P3B.q_60 n α δ' t.val f x‖) ^ p₀ ≤
        ofReal ((C₀ * (1 + |α.im|) ^ n) ^ p₀) * ∫⁻ x : Space n,ofReal (‖f x‖ ^ p₀))
    (c' : ι → ℂ) (E : ι → Set (Space n)) (hEm : ∀ k,MeasurableSet (E k)) (hEfin : ∀ k,volume (E k) < ⊤)
    (hEdisj : Pairwise (Function.onFun Disjoint E)) (hc'_sum : ∑ k : ι, ‖c' k‖ ^ p * (volume (E k)).toReal = 1)
    (d' : κ → ℂ) (F : κ → Set (Space n)) (hFm : ∀ l,MeasurableSet (F l)) (hFfin : ∀ l,volume (F l) < ⊤)
    (hFdisj : Pairwise (Function.onFun Disjoint F)) (hd'_sum : ∑ l : κ, ‖d' l‖ ^ q * (volume (F l)).toReal = 1)
    (τ : κ → {t : ℝ // 0 < t}) (z : ℂ) (hz0 : z.re = 0) :
    let αz : ℂ → ℂ:= fun w => (1 - w) * (α₀ : ℂ) + w * (α₁ : ℂ)
    let pinv : ℂ → ℂ:= fun w => (1 - w) / (p₀ : ℂ) + w / 2
    let cz : ι → ℂ → ℂ:= fun k w =>
      if c' k = 0 then 0 else (c' k / (‖c' k‖ : ℂ)) * ((‖c' k‖ : ℂ) ^ ((p : ℂ) * pinv w))
    let dz : κ → ℂ → ℂ:= fun l w =>
      if d' l = 0 then 0 else (d' l / (‖d' l‖ : ℂ)) * ((‖d' l‖ : ℂ) ^ ((q : ℂ) * (1 - pinv w)))
    ‖Complex.exp (z ^ 2 - (θ : ℂ) ^ 2) * ∑ l : κ,dz l z * ∑ k : ι,cz k z *
      ∫ x in F l,P3B.q_60 n (αz z) δ (τ l).val ((E k).indicator (fun _ => (1 : ℂ))) x‖ ≤
      C₀ * ((2 * max 1 |α₁ - α₀|) ^ n * (n.factorial : ℝ) * exp 1):= by
  intro αz pinv cz dz
  have hp₀_pos : 0 < p₀ := by linarith
  let q₀ : ℝ:= p₀ / (p₀ - 1)
  have hq₀_pos : 0 < q₀ := div_pos hp₀_pos (by linarith)
  have hpq₀ : p₀.HolderConjugate q₀ := Real.holderConjugate_iff.mpr ⟨hp₀_gt1,by
    dsimp [q₀]; field_simp [(by linarith : p₀ - 1 ≠ 0)]; ring⟩
  let fz : Space n → ℂ:= fun x => ∑ k : ι,cz k z * (E k).indicator (fun _ => (1 : ℂ)) x
  have hfz_int : Integrable fz volume :=
    integrable_finsetSum _ fun k _ => ((integrable_indicator_iff (hEm k)).mpr (integrableOn_const (hEfin k).ne)).const_mul _
  have hαz_re : (αz z).re = α₀ := by dsimp [αz]; simp [hz0]
  have hre12 : 1 / 2 < (αz z + (n : ℂ) / 2).re:= by
    have:= hre_strip z (by rw [hz0]; exact left_mem_Icc.mpr zero_le_one)
    linarith
  have hαz_im : |(αz z).im| = |α₁ - α₀| * |z.im| := by
    have him : (αz z).im = (α₁ - α₀) * z.im:= by dsimp [αz]; simp [hz0]; ring
    rw [him,abs_mul]
  have hcz_p₀ : ∀ k : ι, ‖cz k z‖ ^ p₀ = ‖c' k‖ ^ p:= fun k => by
    dsimp only [cz]; split_ifs with h0
    · rw [h0,norm_zero,zero_rpow hp₀_pos.ne',zero_rpow hp0.ne']
    · have hpos : 0 < ‖c' k‖ := norm_pos_iff.mpr h0
      rw [norm_mul,norm_div,norm_real,norm_eq_abs,abs_of_pos hpos,div_self hpos.ne',one_mul,
        norm_cpow_eq_rpow_re_of_pos hpos, ← rpow_mul hpos.le]
      congr 1; dsimp [pinv]; simp [hz0,Complex.div_ofReal_re]; field_simp [hp₀_pos.ne']
  have hdz_q₀ : ∀ l : κ, ‖dz l z‖ ^ q₀ = ‖d' l‖ ^ q:= fun l => by
    dsimp only [dz]; split_ifs with h0
    · rw [h0,norm_zero,zero_rpow hq₀_pos.ne',zero_rpow hq0.ne']
    · have hpos : 0 < ‖d' l‖ := norm_pos_iff.mpr h0
      rw [norm_mul,norm_div,norm_real,norm_eq_abs,abs_of_pos hpos,div_self hpos.ne',one_mul,
        norm_cpow_eq_rpow_re_of_pos hpos, ← rpow_mul hpos.le]
      congr 1; dsimp [pinv,q₀]; simp [hz0,Complex.div_ofReal_re]
      field_simp [hp₀_pos.ne',(by linarith : p₀ - 1 ≠ 0)]
  have hf_Lp₀ : ∫⁻ x : Space n,ofReal (‖fz x‖ ^ p₀) = 1:= by
    rw [q_96 (fun k => cz k z) E hEm hEfin hEdisj hp₀_pos]
    simp_rw [hcz_p₀,hc'_sum,ofReal_one]
  have hg_Lq₀ : ∑ l : κ, ‖dz l z‖ ^ q₀ * (volume (F l)).toReal = 1:= by
    simp_rw [hdz_q₀,hd'_sum]
  have hmax:= hBound0 (αz z) hαz_re δ hδ fz hfz_int
  rw [hf_Lp₀,mul_one] at hmax
  have hpair_e:= q_106 hδ hre12 (fun k => cz k z) E hEm hEfin (fun l => dz l z) F hFm hFfin hFdisj τ hpq₀
  rw [hg_Lq₀,ofReal_one,ENNReal.one_rpow,mul_one] at hpair_e
  have hfac_nn : 0 ≤ C₀ * (1 + |α₁ - α₀| * |z.im|) ^ n :=
    mul_nonneg hC₀.le (pow_nonneg (by linarith [mul_nonneg (abs_nonneg (α₁ - α₀)) (abs_nonneg z.im)]) _)
  have hpair_bd : ‖∑ l : κ,dz l z * ∑ k : ι,cz k z *
      ∫ x in F l,P3B.q_60 n (αz z) δ (τ l).val ((E k).indicator (fun _ => (1 : ℂ))) x‖ ≤
      C₀ * (1 + |α₁ - α₀| * |z.im|) ^ n:= by
    have h1 : ofReal ‖∑ l : κ,dz l z * ∑ k : ι,cz k z *
        ∫ x in F l,P3B.q_60 n (αz z) δ (τ l).val ((E k).indicator (fun _ => (1 : ℂ))) x‖ ≤
        ofReal (C₀ * (1 + |α₁ - α₀| * |z.im|) ^ n):= by
      calc _ ≤ (∫⁻ x : Space n,(⨆ t : {t : ℝ // 0 < t},
              ofReal ‖P3B.q_60 n (αz z) δ t.val fz x‖) ^ p₀) ^ (1 / p₀):= hpair_e
        _ ≤ (ofReal ((C₀ * (1 + |(αz z).im|) ^ n) ^ p₀)) ^ (1 / p₀) :=
            rpow_le_rpow hmax (div_nonneg zero_le_one hp₀_pos.le)
        _ = ofReal (C₀ * (1 + |α₁ - α₀| * |z.im|) ^ n):= by
            rw [hαz_im,ofReal_rpow_of_nonneg (rpow_nonneg hfac_nn _) (div_nonneg zero_le_one hp₀_pos.le),
              ← rpow_mul hfac_nn,mul_one_div_cancel hp₀_pos.ne',rpow_one]
    exact (ofReal_le_ofReal_iff hfac_nn).mp h1
  have hexp0 : ‖Complex.exp (z ^ 2 - (θ : ℂ) ^ 2)‖ ≤ exp (-(z.im ^ 2)):= by
    rw [Complex.norm_exp,Complex.sub_re,sq,Complex.mul_re,sq,Complex.mul_re,hz0,
      Complex.ofReal_re,Complex.ofReal_im]
    exact exp_le_exp.mpr (by nlinarith [sq_nonneg θ])
  rw [norm_mul]
  calc _ ≤ exp (-(z.im ^ 2)) * (C₀ * (1 + |α₁ - α₀| * |z.im|) ^ n) :=
        mul_le_mul hexp0 hpair_bd (norm_nonneg _) (exp_pos _).le
    _ = C₀ * ((1 + |α₁ - α₀| * |z.im|) ^ n * exp (-(z.im ^ 2))):= by ring
    _ ≤ C₀ * ((2 * max 1 |α₁ - α₀|) ^ n * (n.factorial : ℝ) * exp 1) :=
        mul_le_mul_of_nonneg_left (q_100 |α₁ - α₀| (abs_nonneg _) n z.im) hC₀.le
lemma q_109 {n : ℕ} {ι κ : Type*} [Fintype ι] [Fintype κ]
    {α₀ α₁ ε p p₀ q θ δ C₁ : ℝ} (hε0 : 0 < ε) (hp0 : 0 < p) (hq0 : 0 < q)
    (hδ : 0 < δ) (hC₁ : 0 < C₁) (hα₁ : α₁ = 1 - (n : ℝ) / 2 + ε)
    (hBound1 : ∀ (α : ℂ),(α + (n : ℂ) / 2).re = 1 + ε → ∀ (δ' : ℝ),0 < δ' →
      ∀ (f : Space n → ℂ),Integrable f volume → MemLp f 2 volume →
      ∫⁻ x : Space n,(⨆ t : {t : ℝ // 0 < t},ofReal ‖P3B.q_60 n α δ' t.val f x‖) ^ (2 : ℝ) ≤
        ofReal ((C₁ * (1 + ‖α + (n : ℂ) / 2‖) ^ 2) ^ 2) * ∫⁻ x : Space n,ofReal (‖f x‖ ^ (2 : ℝ)))
    (c' : ι → ℂ) (E : ι → Set (Space n)) (hEm : ∀ k,MeasurableSet (E k)) (hEfin : ∀ k,volume (E k) < ⊤)
    (hEdisj : Pairwise (Function.onFun Disjoint E)) (hc'_sum : ∑ k : ι, ‖c' k‖ ^ p * (volume (E k)).toReal = 1)
    (d' : κ → ℂ) (F : κ → Set (Space n)) (hFm : ∀ l,MeasurableSet (F l)) (hFfin : ∀ l,volume (F l) < ⊤)
    (hFdisj : Pairwise (Function.onFun Disjoint F)) (hd'_sum : ∑ l : κ, ‖d' l‖ ^ q * (volume (F l)).toReal = 1)
    (τ : κ → {t : ℝ // 0 < t}) (z : ℂ) (hz1 : z.re = 1) :
    let αz : ℂ → ℂ:= fun w => (1 - w) * (α₀ : ℂ) + w * (α₁ : ℂ)
    let pinv : ℂ → ℂ:= fun w => (1 - w) / (p₀ : ℂ) + w / 2
    let cz : ι → ℂ → ℂ:= fun k w =>
      if c' k = 0 then 0 else (c' k / (‖c' k‖ : ℂ)) * ((‖c' k‖ : ℂ) ^ ((p : ℂ) * pinv w))
    let dz : κ → ℂ → ℂ:= fun l w =>
      if d' l = 0 then 0 else (d' l / (‖d' l‖ : ℂ)) * ((‖d' l‖ : ℂ) ^ ((q : ℂ) * (1 - pinv w)))
    let K₁ : ℝ:= 1 + ‖((α₁ + (n : ℝ) / 2 : ℝ) : ℂ)‖ + |α₁ - α₀|
    ‖Complex.exp (z ^ 2 - (θ : ℂ) ^ 2) * ∑ l : κ,dz l z * ∑ k : ι,cz k z *
      ∫ x in F l,P3B.q_60 n (αz z) δ (τ l).val ((E k).indicator (fun _ => (1 : ℂ))) x‖ ≤
      C₁ * (exp 1 * K₁ ^ 2 * ((2 * max 1 (1 : ℝ)) ^ 2 * ((2 : ℕ).factorial : ℝ) * exp 1)):= by
  intro αz pinv cz dz K₁
  have hpq2 : (2 : ℝ).HolderConjugate 2:= Real.holderConjugate_iff.mpr ⟨by norm_num,by norm_num⟩
  let fz : Space n → ℂ:= fun x => ∑ k : ι,cz k z * (E k).indicator (fun _ => (1 : ℂ)) x
  have hfz_int : Integrable fz volume :=
    integrable_finsetSum _ fun k _ => ((integrable_indicator_iff (hEm k)).mpr (integrableOn_const (hEfin k).ne)).const_mul _
  have hfz_L2 : MemLp fz 2 volume :=
    memLp_finsetSum _ fun k _ =>
      ((memLp_indicator_const 2 (hEm k) (1 : ℂ) (Or.inr (hEfin k).ne)).const_smul (cz k z))
  have hαz_re : (αz z + (n : ℂ) / 2).re = 1 + ε := by dsimp [αz]; rw [hα₁]; simp [hz1]; ring
  have hre12 : 1 / 2 < (αz z + (n : ℂ) / 2).re:= by linarith
  have hcz_2 : ∀ k : ι, ‖cz k z‖ ^ (2 : ℝ) = ‖c' k‖ ^ p:= fun k => by
    dsimp only [cz]; split_ifs with h0
    · rw [h0,norm_zero,zero_rpow two_ne_zero,zero_rpow hp0.ne']
    · have hpos : 0 < ‖c' k‖ := norm_pos_iff.mpr h0
      rw [norm_mul,norm_div,norm_real,norm_eq_abs,abs_of_pos hpos,div_self hpos.ne',one_mul,
        norm_cpow_eq_rpow_re_of_pos hpos, ← rpow_mul hpos.le]
      congr 1; dsimp [pinv]; simp [hz1]
  have hdz_2 : ∀ l : κ, ‖dz l z‖ ^ (2 : ℝ) = ‖d' l‖ ^ q:= fun l => by
    dsimp only [dz]; split_ifs with h0
    · rw [h0,norm_zero,zero_rpow two_ne_zero,zero_rpow hq0.ne']
    · have hpos : 0 < ‖d' l‖ := norm_pos_iff.mpr h0
      rw [norm_mul,norm_div,norm_real,norm_eq_abs,abs_of_pos hpos,div_self hpos.ne',one_mul,
        norm_cpow_eq_rpow_re_of_pos hpos, ← rpow_mul hpos.le]
      congr 1; dsimp [pinv]; simp [hz1]; ring
  have hf_L2 : ∫⁻ x : Space n,ofReal (‖fz x‖ ^ (2 : ℝ)) = 1:= by
    rw [q_96 (fun k => cz k z) E hEm hEfin hEdisj two_pos]
    simp_rw [hcz_2,hc'_sum,ofReal_one]
  have hg_L2 : ∑ l : κ, ‖dz l z‖ ^ (2 : ℝ) * (volume (F l)).toReal = 1:= by
    simp_rw [hdz_2,hd'_sum]
  have hmax:= hBound1 (αz z) hαz_re δ hδ fz hfz_int hfz_L2
  rw [hf_L2,mul_one] at hmax
  have hpair_e:= q_106 hδ hre12 (fun k => cz k z) E hEm hEfin (fun l => dz l z) F hFm hFfin hFdisj τ hpq2
  rw [hg_L2,ofReal_one,ENNReal.one_rpow,mul_one] at hpair_e
  have hfac_nn : 0 ≤ C₁ * (1 + ‖αz z + (n : ℂ) / 2‖) ^ 2:= mul_nonneg hC₁.le (sq_nonneg _)
  have hpair_bd : ‖∑ l : κ,dz l z * ∑ k : ι,cz k z *
      ∫ x in F l,P3B.q_60 n (αz z) δ (τ l).val ((E k).indicator (fun _ => (1 : ℂ))) x‖ ≤
      C₁ * (1 + ‖αz z + (n : ℂ) / 2‖) ^ 2:= by
    have h1 : ofReal ‖∑ l : κ,dz l z * ∑ k : ι,cz k z *
        ∫ x in F l,P3B.q_60 n (αz z) δ (τ l).val ((E k).indicator (fun _ => (1 : ℂ))) x‖ ≤
        ofReal (C₁ * (1 + ‖αz z + (n : ℂ) / 2‖) ^ 2):= by
      calc _ ≤ (∫⁻ x : Space n,(⨆ t : {t : ℝ // 0 < t},
              ofReal ‖P3B.q_60 n (αz z) δ t.val fz x‖) ^ (2 : ℝ)) ^ (1 / 2 : ℝ):= hpair_e
        _ ≤ (ofReal ((C₁ * (1 + ‖αz z + (n : ℂ) / 2‖) ^ 2) ^ 2)) ^ (1 / 2 : ℝ) :=
            rpow_le_rpow hmax (by norm_num)
        _ = ofReal (C₁ * (1 + ‖αz z + (n : ℂ) / 2‖) ^ 2):= by
            rw [ofReal_rpow_of_nonneg (sq_nonneg _) (by norm_num), ← sqrt_eq_rpow,
              sqrt_sq hfac_nn]
    exact (ofReal_le_ofReal_iff hfac_nn).mp h1
  have hnorm_a1 : 1 + ‖αz z + (n : ℂ) / 2‖ ≤ K₁ * (1 + |z.im|):= by
    have hsplit : αz z + (n : ℂ) / 2 =
        ((α₁ + (n : ℝ) / 2 : ℝ) : ℂ) + (((α₁ - α₀) * z.im : ℝ) : ℂ) * Complex.I:= by
      apply Complex.ext
      · dsimp [αz]; simp [hz1]
      · dsimp [αz]; simp [hz1]; ring
    have h1 : ‖αz z + (n : ℂ) / 2‖ ≤ ‖((α₁ + (n : ℝ) / 2 : ℝ) : ℂ)‖ + |α₁ - α₀| * |z.im| := by
      rw [hsplit]
      refine (norm_add_le _ _).trans ?_
      simp only [norm_mul,norm_real,Complex.norm_I,mul_one,norm_eq_abs]
      exact le_rfl
    dsimp [K₁]
    nlinarith [norm_nonneg ((α₁ + (n : ℝ) / 2 : ℝ) : ℂ),abs_nonneg (α₁ - α₀),abs_nonneg z.im]
  have hexp1 : ‖Complex.exp (z ^ 2 - (θ : ℂ) ^ 2)‖ ≤ exp 1 * exp (-(z.im ^ 2)):= by
    rw [Complex.norm_exp,Complex.sub_re,sq,Complex.mul_re,sq,Complex.mul_re,hz1,
      Complex.ofReal_re,Complex.ofReal_im, ← exp_add]
    exact exp_le_exp.mpr (by nlinarith [sq_nonneg θ])
  have hK1_nn : 0 ≤ K₁ := by dsimp [K₁]; linarith [norm_nonneg ((α₁ + (n : ℝ) / 2 : ℝ) : ℂ),abs_nonneg (α₁ - α₀)]
  rw [norm_mul]
  calc _ ≤ (exp 1 * exp (-(z.im ^ 2))) * (C₁ * (1 + ‖αz z + (n : ℂ) / 2‖) ^ 2) :=
        mul_le_mul hexp1 hpair_bd (norm_nonneg _) (mul_nonneg (exp_pos _).le (exp_pos _).le)
    _ ≤ (exp 1 * exp (-(z.im ^ 2))) * (C₁ * (K₁ * (1 + |z.im|)) ^ 2) :=
        mul_le_mul_of_nonneg_left
          (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (by linarith [norm_nonneg (αz z + (n : ℂ) / 2)]) hnorm_a1 2) hC₁.le)
          (mul_nonneg (exp_pos _).le (exp_pos _).le)
    _ = C₁ * exp 1 * K₁ ^ 2 * ((1 + 1 * |z.im|) ^ 2 * exp (-(z.im ^ 2))):= by ring
    _ ≤ C₁ * exp 1 * K₁ ^ 2 * ((2 * max 1 (1 : ℝ)) ^ 2 * ((2 : ℕ).factorial : ℝ) * exp 1) :=
        mul_le_mul_of_nonneg_left (q_100 1 zero_le_one 2 z.im)
          (mul_nonneg (mul_nonneg hC₁.le (exp_pos _).le) (sq_nonneg _))
    _ = C₁ * (exp 1 * K₁ ^ 2 * ((2 * max 1 (1 : ℝ)) ^ 2 * ((2 : ℕ).factorial : ℝ) * exp 1)):= by ring
lemma q_110 (n : ℕ) (hn : 2 ≤ n) (α p : ℝ)
    (hp1 : 1 < p) (hp2 : p < 2) (hα : 1 - (n : ℝ) + (n : ℝ) / p < α) :
    ∃ (p₀ θ α₀ α₁ ε : ℝ),
      0 < ε ∧ ε < 1 / 2 ∧ 1 < p₀ ∧ p₀ < 2 ∧ 0 < θ ∧ θ < 1 ∧
      (1 - θ) / p₀ + θ / 2 = 1 / p ∧ α₁ = 1 - (n : ℝ) / 2 + ε ∧
      1 < α₀ ∧ (1 - θ) * α₀ + θ * α₁ = α := by
  have hp0 : 0 < p:= by linarith
  have hn_pos : (0 : ℝ) < (n : ℝ):= by exact_mod_cast (by omega : 0 < n)
  let Δ : ℝ:= α - (1 - (n : ℝ) + (n : ℝ) / p)
  have hΔ : 0 < Δ := by dsimp [Δ]; linarith
  let ε : ℝ:= min (1 / 4) (Δ / 4)
  have hε0 : 0 < ε := lt_min (by norm_num) (by positivity)
  have hε1 : ε < 1 / 2:= lt_of_le_of_lt (min_le_left _ _) (by norm_num)
  have hεΔ : ε ≤ Δ / 4:= min_le_right _ _
  let inv_p0 : ℝ:= max ((1 + 1 / p) / 2) (1 - Δ / (4 * (n : ℝ)))
  have hinv_gt : 1 / p < inv_p0:= by
    have h1 : 1 / p < 1:= (div_lt_one hp0).mpr hp1
    exact lt_of_lt_of_le (by linarith) (le_max_left _ _)
  have hinv_lt1 : inv_p0 < 1:= by
    have h1 : (1 + 1 / p) / 2 < 1:= by have : 1 / p < 1:= (div_lt_one hp0).mpr hp1; linarith
    have h2 : 1 - Δ / (4 * (n : ℝ)) < 1:= by
      have hpos : 0 < Δ / (4 * (n : ℝ)):= by positivity
      linarith only [hpos]
    exact max_lt h1 h2
  have hinv_pos : 0 < inv_p0:= lt_trans (by positivity) hinv_gt
  let p₀ : ℝ:= inv_p0⁻¹
  have hp₀_gt1 : 1 < p₀ := (one_lt_inv₀ hinv_pos).mpr hinv_lt1
  have hp₀_lt_p : p₀ < p:= by
    dsimp [p₀]; rw [inv_lt_comm₀ hinv_pos hp0]; simpa [one_div] using hinv_gt
  have hp₀_lt2 : p₀ < 2:= lt_trans hp₀_lt_p hp2
  have hp₀_pos : 0 < p₀ := by linarith
  have h1p₀ : 1 / p₀ = inv_p0:= by dsimp [p₀]; rw [one_div,inv_inv]
  have h1p₀_gt_half : 1 / 2 < 1 / p₀ := one_div_lt_one_div_of_lt hp₀_pos hp₀_lt2
  let θ : ℝ:= (1 / p₀ - 1 / p) / (1 / p₀ - 1 / 2)
  have hθ0 : 0 < θ := div_pos (by linarith [h1p₀,hinv_gt]) (by linarith)
  have hθ1 : θ < 1:= by
    dsimp [θ]; rw [div_lt_one (by linarith)]
    have : 1 / 2 < 1 / p:= one_div_lt_one_div_of_lt hp0 hp2
    linarith
  have hθ_p : (1 - θ) / p₀ + θ / 2 = 1 / p:= by
    dsimp [θ]
    have h2p0 : 2 - p₀ ≠ 0:= by linarith
    field_simp [hp₀_pos.ne',hp0.ne',h2p0]
    ring
  let α₁ : ℝ:= 1 - (n : ℝ) / 2 + ε
  let α₀ : ℝ:= (α - θ * α₁) / (1 - θ)
  have hα₀_gt1 : 1 < α₀ := by
    dsimp [α₀]; rw [one_lt_div (by linarith)]
    have hid : 1 - (n : ℝ) / 2 * θ = 1 - (n : ℝ) + (n : ℝ) / p + (n : ℝ) * (1 - θ) * (1 - 1 / p₀):= by
      have h1 : (n : ℝ) / p = (n : ℝ) * ((1 - θ) / p₀ + θ / 2):= by rw [hθ_p]; ring
      rw [h1]; ring
    have hsmall : (n : ℝ) * (1 - θ) * (1 - 1 / p₀) ≤ Δ / 4:= by
      have h1 : 1 - 1 / p₀ ≤ Δ / (4 * (n : ℝ)):= by
        rw [h1p₀]; linarith [le_max_right ((1 + 1 / p) / 2) (1 - Δ / (4 * (n : ℝ)))]
      have h2 : (n : ℝ) * (1 - 1 / p₀) ≤ Δ / 4:= by
        calc (n : ℝ) * (1 - 1 / p₀) ≤ (n : ℝ) * (Δ / (4 * (n : ℝ))):= mul_le_mul_of_nonneg_left h1 hn_pos.le
          _ = Δ / 4:= by field_simp [hn_pos.ne']
      calc (n : ℝ) * (1 - θ) * (1 - 1 / p₀) = (1 - θ) * ((n : ℝ) * (1 - 1 / p₀)):= by ring
        _ ≤ 1 * (Δ / 4):= mul_le_mul (by linarith) h2 (by nlinarith [h1p₀,hinv_lt1]) zero_le_one
        _ = Δ / 4:= one_mul _
    have hθε : θ * ε ≤ Δ / 4:= by
      calc θ * ε ≤ 1 * (Δ / 4):= mul_le_mul hθ1.le hεΔ hε0.le zero_le_one
        _ = Δ / 4:= one_mul _
    dsimp [α₁, Δ] at *
    linarith
  have hα_interp : (1 - θ) * α₀ + θ * α₁ = α := by
    dsimp [α₀]; field_simp [(by linarith : 1 - θ ≠ 0)]; ring
  exact ⟨p₀, θ, α₀, α₁, ε,hε0,hε1,hp₀_gt1,hp₀_lt2,hθ0,hθ1,hθ_p,rfl,hα₀_gt1,hα_interp⟩
lemma q_111 (n : ℕ) (hn : 2 ≤ n) (α p : ℝ)
    (hp1 : 1 < p) (hp2 : p < 2) (hα : 1 - (n : ℝ) + (n : ℝ) / p < α) :
    let q : ℝ:= p / (p - 1)
    ∃ M : ℝ,0 < M ∧ ∀ (δ : ℝ),0 < δ →
      ∀ {ι κ : Type*} [Fintype ι] [Fintype κ]
        (c : ι → ℂ) (E : ι → Set (Space n))
        (_hEm : ∀ k,MeasurableSet (E k)) (_hEfin : ∀ k,volume (E k) < ⊤)
        (_hEdisj : Pairwise (Function.onFun Disjoint E))
        (d : κ → ℂ) (F : κ → Set (Space n))
        (_hFm : ∀ l,MeasurableSet (F l)) (_hFfin : ∀ l,volume (F l) < ⊤)
        (_hFdisj : Pairwise (Function.onFun Disjoint F))
        (τ : κ → {t : ℝ // 0 < t}),
        let f : Space n → ℂ:= fun x => ∑ k : ι,c k * (E k).indicator (fun _ => (1 : ℂ)) x
        ‖∑ l : κ,d l * ∫ x in F l,P3B.q_60 n (α : ℂ) δ (τ l).val f x‖ ≤
          M * (∑ k : ι, ‖c k‖ ^ p * (volume (E k)).toReal) ^ (1 / p) *
              (∑ l : κ, ‖d l‖ ^ q * (volume (F l)).toReal) ^ (1 / q):= by
  intro q
  have hp0 : 0 < p:= by linarith
  have hq0 : 0 < q:= div_pos hp0 (by linarith)
  obtain ⟨p₀, θ, α₀, α₁, ε,hε0,hε1,hp₀_gt1,hp₀_lt2,hθ0,hθ1,hθ_p,hα₁_eq,hα₀_gt1,hα_interp⟩ :=
    q_110 n hn α p hp1 hp2 hα
  obtain ⟨C₀,hC₀,hBound0⟩:= P3B.q_71 n hn hα₀_gt1 hp₀_gt1
  obtain ⟨C₁,hC₁,hBound1⟩:= P3C.q_90 n hε0 hε1
  let B₀ : ℝ:= (2 * max 1 |α₁ - α₀|) ^ n * (n.factorial : ℝ) * exp 1
  let K₁ : ℝ:= 1 + ‖((α₁ + (n : ℝ) / 2 : ℝ) : ℂ)‖ + |α₁ - α₀|
  let B₁ : ℝ:= exp 1 * K₁ ^ 2 * ((2 * max 1 (1 : ℝ)) ^ 2 * ((2 : ℕ).factorial : ℝ) * exp 1)
  let M₀ : ℝ:= C₀ * B₀
  let M₁ : ℝ:= C₁ * B₁
  have hB₀ : 0 < B₀ := by
    dsimp [B₀]
    exact mul_pos (mul_pos (pow_pos (mul_pos zero_lt_two (lt_of_lt_of_le zero_lt_one (le_max_left _ _))) _)
      (Nat.cast_pos.mpr (Nat.factorial_pos _))) (exp_pos _)
  have hK₁ : 0 < K₁ := by dsimp [K₁]; linarith [norm_nonneg ((α₁ + (n : ℝ) / 2 : ℝ) : ℂ),abs_nonneg (α₁ - α₀)]
  have hB₁ : 0 < B₁ := by
    dsimp [B₁]
    exact mul_pos (mul_pos (exp_pos _) (sq_pos_of_pos hK₁))
      (mul_pos (mul_pos (pow_pos (mul_pos zero_lt_two (lt_of_lt_of_le zero_lt_one (le_max_left _ _))) _)
        (Nat.cast_pos.mpr (Nat.factorial_pos 2))) (exp_pos _))
  have hM₀ : 0 < M₀ := mul_pos hC₀ hB₀
  have hM₁ : 0 < M₁ := mul_pos hC₁ hB₁
  let M : ℝ:= M₀ ^ (1 - θ) * M₁ ^ θ
  have hM : 0 < M:= mul_pos (rpow_pos_of_pos hM₀ _) (rpow_pos_of_pos hM₁ _)
  refine ⟨M,hM,fun δ hδ ι κ _ _ c E hEm hEfin hEdisj d F hFm hFfin hFdisj τ => ?_⟩
  intro f
  set A_p : ℝ:= ∑ k : ι, ‖c k‖ ^ p * (volume (E k)).toReal with hAp_def
  set B_q : ℝ:= ∑ l : κ, ‖d l‖ ^ q * (volume (F l)).toReal with hBq_def
  have hAp_nn : 0 ≤ A_p:= Finset.sum_nonneg fun _ _ => mul_nonneg (rpow_nonneg (norm_nonneg _) _) ENNReal.toReal_nonneg
  have hBq_nn : 0 ≤ B_q:= Finset.sum_nonneg fun _ _ => mul_nonneg (rpow_nonneg (norm_nonneg _) _) ENNReal.toReal_nonneg
  by_cases hAp0 : A_p = 0
  · have hf_ae0 : f =ᵐ[volume] 0:= by
      have hterm0 : ∀ k : ι, ‖c k‖ ^ p * (volume (E k)).toReal = 0:= fun k =>
        (Finset.sum_eq_zero_iff_of_nonneg (fun j _ => mul_nonneg (rpow_nonneg (norm_nonneg _) _) ENNReal.toReal_nonneg)).mp
          hAp0 k (Finset.mem_univ k)
      have hkc : ∀ k : ι, ∀ᵐ x : Space n ∂volume,c k * (E k).indicator (fun _ => (1 : ℂ)) x = 0:= by
        intro k
        rcases mul_eq_zero.mp (hterm0 k) with hc0 | hv0
        · have hck : c k = 0:= norm_eq_zero.mp ((rpow_eq_zero (norm_nonneg _) hp0.ne').mp hc0)
          exact Eventually.of_forall fun _ => by simp [hck]
        · have hve0 : volume (E k) = 0:= ((ENNReal.toReal_eq_zero_iff _).mp hv0).resolve_right (hEfin k).ne
          filter_upwards [compl_mem_ae_iff.mpr (by simpa using hve0)] with x hx
          simp [indicator_of_notMem hx]
      filter_upwards [ae_all_iff.mpr hkc] with x hx
      simp [f,hx]
    have hFf0 : ∀ ξ : Space n, 𝓕 f ξ = 0:= fun ξ => by
      rw [fourier_eq]
      refine integral_eq_zero_of_ae ?_
      filter_upwards [hf_ae0] with y hy; simp [hy]
    have hm0 : ∀ l : κ, ∫ x in F l,P3B.q_60 n (α : ℂ) δ (τ l).val f x = 0:= fun l => by
      simp [P3B.q_60,hFf0]
    simp only [hm0,mul_zero,Finset.sum_const_zero,norm_zero]
    exact mul_nonneg (mul_nonneg hM.le (rpow_nonneg hAp_nn _)) (rpow_nonneg hBq_nn _)
  by_cases hBq0 : B_q = 0
  · have hterm0 : ∀ l : κ, ‖d l‖ ^ q * (volume (F l)).toReal = 0:= fun l =>
      (Finset.sum_eq_zero_iff_of_nonneg (fun j _ => mul_nonneg (rpow_nonneg (norm_nonneg _) _) ENNReal.toReal_nonneg)).mp
        hBq0 l (Finset.mem_univ l)
    have hzero : ∀ l : κ,d l * ∫ x in F l,P3B.q_60 n (α : ℂ) δ (τ l).val f x = 0:= by
      intro l
      rcases mul_eq_zero.mp (hterm0 l) with hd0 | hv0
      · have hdl : d l = 0:= norm_eq_zero.mp ((rpow_eq_zero (norm_nonneg _) hq0.ne').mp hd0)
        simp [hdl]
      · have hvf0 : volume (F l) = 0:= ((ENNReal.toReal_eq_zero_iff _).mp hv0).resolve_right (hFfin l).ne
        simp [Measure.restrict_eq_zero.mpr hvf0]
    simp only [hzero,Finset.sum_const_zero,norm_zero]
    exact mul_nonneg (mul_nonneg hM.le (rpow_nonneg hAp_nn _)) (rpow_nonneg hBq_nn _)
  have hAp_pos : 0 < A_p:= lt_of_le_of_ne hAp_nn (Ne.symm hAp0)
  have hBq_pos : 0 < B_q:= lt_of_le_of_ne hBq_nn (Ne.symm hBq0)
  let np : ℝ:= A_p ^ (1 / p)
  let nq : ℝ:= B_q ^ (1 / q)
  have hnp_pos : 0 < np:= rpow_pos_of_pos hAp_pos _
  have hnq_pos : 0 < nq:= rpow_pos_of_pos hBq_pos _
  let c' : ι → ℂ:= fun k => c k / (np : ℂ)
  let d' : κ → ℂ:= fun l => d l / (nq : ℂ)
  have hc'_sum : ∑ k : ι, ‖c' k‖ ^ p * (volume (E k)).toReal = 1:= by
    have hterm : ∀ k : ι, ‖c' k‖ ^ p * (volume (E k)).toReal = A_p⁻¹ * (‖c k‖ ^ p * (volume (E k)).toReal):= fun k => by
      dsimp [c',np]
      rw [norm_div,norm_real,norm_eq_abs,abs_of_pos hnp_pos,
        Real.div_rpow (norm_nonneg _) hnp_pos.le, ← rpow_mul hAp_pos.le,
        one_div_mul_cancel hp0.ne',rpow_one,div_eq_inv_mul]; ring
    simp_rw [hterm]
    rw [← Finset.mul_sum,inv_mul_cancel₀ hAp_pos.ne']
  have hd'_sum : ∑ l : κ, ‖d' l‖ ^ q * (volume (F l)).toReal = 1:= by
    have hterm : ∀ l : κ, ‖d' l‖ ^ q * (volume (F l)).toReal = B_q⁻¹ * (‖d l‖ ^ q * (volume (F l)).toReal):= fun l => by
      dsimp [d',nq]
      rw [norm_div,norm_real,norm_eq_abs,abs_of_pos hnq_pos,
        Real.div_rpow (norm_nonneg _) hnq_pos.le, ← rpow_mul hBq_pos.le,
        one_div_mul_cancel hq0.ne',rpow_one,div_eq_inv_mul]; ring
    simp_rw [hterm]
    rw [← Finset.mul_sum,inv_mul_cancel₀ hBq_pos.ne']
  let αz : ℂ → ℂ:= fun z => (1 - z) * (α₀ : ℂ) + z * (α₁ : ℂ)
  let pinv : ℂ → ℂ:= fun z => (1 - z) / (p₀ : ℂ) + z / 2
  let cz : ι → ℂ → ℂ:= fun k z =>
    if c' k = 0 then 0 else (c' k / (‖c' k‖ : ℂ)) * ((‖c' k‖ : ℂ) ^ ((p : ℂ) * pinv z))
  let dz : κ → ℂ → ℂ:= fun l z =>
    if d' l = 0 then 0 else (d' l / (‖d' l‖ : ℂ)) * ((‖d' l‖ : ℂ) ^ ((q : ℂ) * (1 - pinv z)))
  let pair : ι → κ → ℂ → ℂ:= fun k l z =>
    ∫ x in F l,P3B.q_60 n (αz z) δ (τ l).val ((E k).indicator (fun _ => (1 : ℂ))) x
  let Φ : ℂ → ℂ:= fun z =>
    Complex.exp (z ^ 2 - (θ : ℂ) ^ 2) * ∑ l : κ,dz l z * ∑ k : ι,cz k z * pair k l z
  have hcz_θ : ∀ k : ι,cz k (θ : ℂ) = c' k:= fun k => by
    dsimp only [cz,pinv]
    split_ifs with h0
    · exact h0.symm
    · have hexp : (p : ℂ) * ((1 - (θ : ℂ)) / (p₀ : ℂ) + (θ : ℂ) / 2) = 1:= by
        have h1 : (p : ℝ) * ((1 - θ) / p₀ + θ / 2) = 1:= by rw [hθ_p]; field_simp [hp0.ne']
        exact_mod_cast h1
      rw [hexp,Complex.cpow_one,div_mul_cancel₀ _ (ofReal_ne_zero.mpr (norm_ne_zero_iff.mpr h0))]
  have hdz_θ : ∀ l : κ,dz l (θ : ℂ) = d' l:= fun l => by
    dsimp only [dz,pinv]
    split_ifs with h0
    · exact h0.symm
    · have hexp : (q : ℂ) * (1 - ((1 - (θ : ℂ)) / (p₀ : ℂ) + (θ : ℂ) / 2)) = 1:= by
        have h1 : (q : ℝ) * (1 - ((1 - θ) / p₀ + θ / 2)) = 1:= by
          rw [hθ_p]; dsimp [q]; field_simp [hp0.ne',(by linarith : p - 1 ≠ 0)]
        exact_mod_cast h1
      rw [hexp,Complex.cpow_one,div_mul_cancel₀ _ (ofReal_ne_zero.mpr (norm_ne_zero_iff.mpr h0))]
  have hαz_θ : αz (θ : ℂ) = (α : ℂ):= by
    dsimp [αz]; rw [← Complex.ofReal_one, ← Complex.ofReal_sub, ← Complex.ofReal_mul, ← Complex.ofReal_mul,
      ← Complex.ofReal_add,hα_interp]
  have hre_strip : ∀ z : ℂ,z.re ∈ Icc (0 : ℝ) 1 → 1 + ε ≤ (αz z + (n : ℂ) / 2).re:= by
    intro z hz
    have hre : (αz z + (n : ℂ) / 2).re = (1 - z.re) * (α₀ + (n : ℝ) / 2) + z.re * (1 + ε):= by
      dsimp [αz]; rw [hα₁_eq]; simp; ring
    rw [hre]
    have hle : 1 + ε ≤ α₀ + (n : ℝ) / 2:= by
      have hn2 : (2 : ℝ) ≤ (n : ℝ):= by exact_mod_cast hn
      linarith only [hα₀_gt1,hε1,hn2]
    nlinarith [hz.1,hz.2]
  have hΦ_diff : DiffContOnCl ℂ Φ (Complex.HadamardThreeLines.verticalStrip 0 1):= by
    let Ω : Set ℂ:= {z : ℂ | 1 / 2 < (αz z + (n : ℂ) / 2).re}
    have hcl_sub : closure (Complex.HadamardThreeLines.verticalStrip 0 1) ⊆ Ω := by
      intro z hz
      have hre : z.re ∈ Icc (0 : ℝ) 1:= by
        have h1 : Complex.HadamardThreeLines.verticalStrip 0 1 ⊆ Complex.HadamardThreeLines.verticalClosedStrip 0 1 :=
          fun w hw => ⟨hw.1.le,hw.2.le⟩
        have h2 : IsClosed (Complex.HadamardThreeLines.verticalClosedStrip 0 1) :=
          isClosed_Icc.preimage Complex.continuous_re
        exact closure_minimal h1 h2 hz
      have hge:= hre_strip z hre
      change 1 / 2 < (αz z + (n : ℂ) / 2).re
      linarith only [hge,hε0]
    have hΦ_on_Ω : DifferentiableOn ℂ Φ Ω := by
      have hexp_d : DifferentiableOn ℂ (fun z : ℂ => Complex.exp (z ^ 2 - (θ : ℂ) ^ 2)) Ω :=
        (Differentiable.cexp ((differentiable_id.pow 2).sub (differentiable_const _))).differentiableOn
      have hcz_d : ∀ k : ι,DifferentiableOn ℂ (cz k) Ω := fun k => by
        dsimp only [cz]; split_ifs with h0
        · exact differentiableOn_const _
        · have hne : (‖c' k‖ : ℂ) ≠ 0:= ofReal_ne_zero.mpr (norm_ne_zero_iff.mpr h0)
          have hpinv : Differentiable ℂ (fun z : ℂ => (p : ℂ) * pinv z) :=
            ((((differentiable_const (1 : ℂ)).sub differentiable_id).div_const (p₀ : ℂ)).add
              (differentiable_id.div_const (2 : ℂ))).const_mul (p : ℂ)
          exact (Differentiable.const_mul (Differentiable.const_cpow hpinv (Or.inl hne)) _).differentiableOn
      have hdz_d : ∀ l : κ,DifferentiableOn ℂ (dz l) Ω := fun l => by
        dsimp only [dz]; split_ifs with h0
        · exact differentiableOn_const _
        · have hne : (‖d' l‖ : ℂ) ≠ 0:= ofReal_ne_zero.mpr (norm_ne_zero_iff.mpr h0)
          have hqinv : Differentiable ℂ (fun z : ℂ => (q : ℂ) * (1 - pinv z)) :=
            ((differentiable_const (1 : ℂ)).sub
              ((((differentiable_const (1 : ℂ)).sub differentiable_id).div_const (p₀ : ℂ)).add
                (differentiable_id.div_const (2 : ℂ)))).const_mul (q : ℂ)
          exact (Differentiable.const_mul (Differentiable.const_cpow hqinv (Or.inl hne)) _).differentiableOn
      have hpair_d : ∀ k : ι, ∀ l : κ,DifferentiableOn ℂ (pair k l) Ω := fun k l =>
        q_99 hδ (hEm k) (hEfin k) (hFm l) (hFfin l)
      refine hexp_d.mul (DifferentiableOn.fun_sum fun l _ => (hdz_d l).mul
        (DifferentiableOn.fun_sum fun k _ => (hcz_d k).mul (hpair_d k l)))
    refine ⟨hΦ_on_Ω.mono (subset_closure.trans hcl_sub),hΦ_on_Ω.continuousOn.mono hcl_sub⟩
  have hΦ_bdd : BddAbove ((norm ∘ Φ) '' Complex.HadamardThreeLines.verticalClosedStrip 0 1) :=
    q_107 hε0 hp0 hp₀_gt1 hp₀_lt2 hq0 hδ hre_strip c' E hEm d' F hFfin τ
  have hΦ_left : ∀ z ∈ Complex.re ⁻¹' {(0 : ℝ)}, ‖Φ z‖ ≤ M₀ := fun z hz0 =>
    q_108 hε0 hp0 hp₀_gt1 hq0 hδ hC₀ hre_strip hBound0 c' E hEm hEfin hEdisj hc'_sum
      d' F hFm hFfin hFdisj hd'_sum τ z hz0
  have hΦ_right : ∀ z ∈ Complex.re ⁻¹' {(1 : ℝ)}, ‖Φ z‖ ≤ M₁ := fun z hz1 =>
    q_109 hε0 hp0 hq0 hδ hC₁ hα₁_eq hBound1 c' E hEm hEfin hEdisj hc'_sum
      d' F hFm hFfin hFdisj hd'_sum τ z hz1
  have hθ_mem : (θ : ℂ) ∈ Complex.HadamardThreeLines.verticalClosedStrip 0 1:= by
    simp [Complex.HadamardThreeLines.verticalClosedStrip,hθ0.le,hθ1.le]
  have hhad:= Complex.HadamardThreeLines.norm_le_interp_of_mem_verticalClosedStrip₀₁'
    Φ hθ_mem hΦ_diff hΦ_bdd hΦ_left hΦ_right
  simp only [Complex.ofReal_re] at hhad
  have hre_α : 1 / 2 < ((α : ℂ) + (n : ℂ) / 2).re:= by
    have h1:= hre_strip (θ : ℂ) (by simp [hθ0.le,hθ1.le])
    rw [hαz_θ] at h1
    linarith only [h1,hε0]
  have hE_int : ∀ k ∈ (Finset.univ : Finset ι),Integrable ((E k).indicator (fun _ => (1 : ℂ))) volume:= fun k _ =>
    (integrable_indicator_iff (hEm k)).mpr (integrableOn_const (hEfin k).ne)
  have hΦ_θ_eq : Φ (θ : ℂ) = ((np * nq : ℝ) : ℂ)⁻¹ *
      ∑ l : κ,d l * ∫ x in F l,P3B.q_60 n (α : ℂ) δ (τ l).val f x:= by
    dsimp only [Φ]
    rw [sub_self,Complex.exp_zero,one_mul]
    simp_rw [hdz_θ,hcz_θ]
    have hinner_θ : ∀ l : κ, ∑ k : ι,c' k * pair k l (θ : ℂ) =
        (np : ℂ)⁻¹ * ∫ x in F l,P3B.q_60 n (α : ℂ) δ (τ l).val f x:= fun l => by
      have hlin_f : ∀ x : Space n,
          P3B.q_60 n (α : ℂ) δ (τ l).val f x =
            ∑ k : ι,c k * P3B.q_60 n (α : ℂ) δ (τ l).val
              ((E k).indicator (fun _ => (1 : ℂ))) x:= fun x =>
        q_101 Finset.univ (α : ℂ) hδ hre_α (τ l).val c
          (fun k => (E k).indicator (fun _ => (1 : ℂ))) hE_int x
      have hterm_int_F : ∀ k ∈ (Finset.univ : Finset ι),
          Integrable (fun x : Space n => c k * P3B.q_60 n (α : ℂ) δ (τ l).val
            ((E k).indicator (fun _ => (1 : ℂ))) x) (volume.restrict (F l)):= fun k _ => by
        have hcont_m:= q_92 (α : ℂ) δ (τ l).val ((E k).indicator (fun _ => (1 : ℂ)))
        exact (q_93 (hFfin l) _).mono' (continuous_const.mul hcont_m).aestronglyMeasurable
          (Eventually.of_forall fun x => by
            rw [norm_mul]
            exact mul_le_mul_of_nonneg_left (q_102 hδ hre_α (τ l).val (hEm k) x) (norm_nonneg _))
      simp_rw [hlin_f]
      rw [integral_finsetSum _ hterm_int_F,Finset.mul_sum]
      refine Finset.sum_congr rfl fun k _ => ?_
      rw [integral_const_mul]
      dsimp only [c',pair]; rw [hαz_θ]; ring
    simp_rw [hinner_θ]
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun l _ => ?_
    dsimp only [d']; push_cast; ring
  rw [hΦ_θ_eq,norm_mul,norm_inv,norm_real,norm_eq_abs,abs_of_pos (mul_pos hnp_pos hnq_pos)] at hhad
  have hmul:= mul_le_mul_of_nonneg_left hhad (mul_pos hnp_pos hnq_pos).le
  rw [← mul_assoc,mul_inv_cancel₀ (mul_pos hnp_pos hnq_pos).ne',one_mul] at hmul
  calc ‖∑ l : κ,d l * ∫ x in F l,P3B.q_60 n (α : ℂ) δ (τ l).val f x‖
      ≤ (np * nq) * M:= hmul
    _ = M * np * nq:= by ring
end P4A
namespace P4B
abbrev Space (n : ℕ):= EuclideanSpace ℝ (Fin n)
noncomputable def q_112 (n : ℕ) (α r : ℝ) : ℝ :=
  let a:= α + (n : ℝ) / 2
  Gamma a * ∑' j : ℕ,
    (-((Real.pi * r) ^ 2)) ^ j / ((j.factorial : ℝ) * Gamma (a + j))
noncomputable def q_113 {n : ℕ} (α t : ℝ) (f : SchwartzMap (Space n) ℂ) : Space n → ℂ :=
  𝓕⁻ (fun ξ : Space n => (q_112 n α (t * ‖ξ‖) : ℂ) *
    (𝓕 (f : Space n → ℂ)) ξ)
lemma q_114 {α β : Type*} [MeasurableSpace α] {T : Finset β}
    {g : β → α → ℝ≥0∞} (hg : ∀ b ∈ T,Measurable (g b)) :
    Measurable (fun x => ⨆ b ∈ T,g b x):= by
  have heq : (fun x => ⨆ b ∈ T,g b x) = fun x => ⨆ b : T,g b.1 x:= funext fun x => iSup_subtype'
  rw [heq]
  exact Measurable.iSup fun b : T => hg b.1 b.2
lemma q_115 {β : Type*} (T : Finset β) (f : β → ℝ≥0∞) {p : ℝ} (hp : 0 < p) :
    (⨆ b ∈ T,f b) ^ p = ⨆ b ∈ T,f b ^ p:= by
  by_cases hTn : T.Nonempty
  · apply le_antisymm
    · rw [iSup_subtype']
      have h1:= (ENNReal.orderIsoRpow p hp).map_iSup (fun b : T => f b.1)
      change (ENNReal.orderIsoRpow p hp) (⨆ b : T,f b.1) ≤ _
      rw [h1]
      exact iSup_le fun b => le_iSup₂ (f:= fun b' (_ : b' ∈ T) => f b' ^ p) b.1 b.2
    · exact iSup₂_le fun b hb => rpow_le_rpow (le_iSup₂ (f:= fun b' (_ : b' ∈ T) => f b') b hb) hp.le
  · rw [Finset.not_nonempty_iff_eq_empty.mp hTn]; simp [ENNReal.zero_rpow_of_pos hp]
lemma q_116 {n : ℕ} {S : Set (Space n)} (hSm : MeasurableSet S)
    {h : Space n → ℂ} (hh : Measurable h) :
    ∃ (s : ℕ → SimpleFunc (Space n) ℂ),
      (∀ m x,x ∉ S → s m x = 0) ∧
      (∀ m x, ‖s m x‖ ≤ 2 * ‖h x‖) ∧
      (∀ x ∈ S,Tendsto (fun m => s m x) atTop (𝓝 (h x))):= by
  let h_rp : Space n → ℝ≥0∞ := fun x => ofReal (max 0 (h x).re)
  let h_rm : Space n → ℝ≥0∞ := fun x => ofReal (max 0 (-(h x).re))
  let h_ip : Space n → ℝ≥0∞ := fun x => ofReal (max 0 (h x).im)
  let h_im : Space n → ℝ≥0∞ := fun x => ofReal (max 0 (-(h x).im))
  have hm_rp : Measurable h_rp:= ENNReal.continuous_ofReal.measurable.comp (measurable_const.max (Complex.continuous_re.measurable.comp hh))
  have hm_rm : Measurable h_rm:= ENNReal.continuous_ofReal.measurable.comp (measurable_const.max ((Complex.continuous_re.measurable.comp hh).neg))
  have hm_ip : Measurable h_ip:= ENNReal.continuous_ofReal.measurable.comp (measurable_const.max (Complex.continuous_im.measurable.comp hh))
  have hm_im : Measurable h_im:= ENNReal.continuous_ofReal.measurable.comp (measurable_const.max ((Complex.continuous_im.measurable.comp hh).neg))
  let s : ℕ → SimpleFunc (Space n) ℂ:= fun m =>
    SimpleFunc.piecewise S hSm
      (((SimpleFunc.eapprox h_rp m).map (fun r => (r.toReal : ℂ)) -
        (SimpleFunc.eapprox h_rm m).map (fun r => (r.toReal : ℂ))) +
       ((SimpleFunc.eapprox h_ip m).map (fun r => Complex.I * (r.toReal : ℂ)) -
        (SimpleFunc.eapprox h_im m).map (fun r => Complex.I * (r.toReal : ℂ))))
      (SimpleFunc.const (Space n) 0)
  refine ⟨s, ?_, ?_, ?_⟩
  · intro m x hx
    simp [s,SimpleFunc.piecewise_apply,hx]
  · intro m x
    by_cases hx : x ∈ S
    · simp only [s,SimpleFunc.piecewise_apply,if_pos hx,SimpleFunc.coe_add,SimpleFunc.coe_sub,
        SimpleFunc.coe_map,Pi.add_apply,Pi.sub_apply,Function.comp_apply]
      have hle_rp : (SimpleFunc.eapprox h_rp m x).toReal ≤ max 0 (h x).re:= by
        have h1 : SimpleFunc.eapprox h_rp m x ≤ h_rp x :=
          (le_iSup (fun k => SimpleFunc.eapprox h_rp k x) m).trans (SimpleFunc.iSup_eapprox_apply hm_rp x).le
        exact (ENNReal.toReal_mono ofReal_ne_top h1).trans_eq (ENNReal.toReal_ofReal (le_max_left _ _))
      have hle_rm : (SimpleFunc.eapprox h_rm m x).toReal ≤ max 0 (-(h x).re):= by
        have h1 : SimpleFunc.eapprox h_rm m x ≤ h_rm x :=
          (le_iSup (fun k => SimpleFunc.eapprox h_rm k x) m).trans (SimpleFunc.iSup_eapprox_apply hm_rm x).le
        exact (ENNReal.toReal_mono ofReal_ne_top h1).trans_eq (ENNReal.toReal_ofReal (le_max_left _ _))
      have hle_ip : (SimpleFunc.eapprox h_ip m x).toReal ≤ max 0 (h x).im:= by
        have h1 : SimpleFunc.eapprox h_ip m x ≤ h_ip x :=
          (le_iSup (fun k => SimpleFunc.eapprox h_ip k x) m).trans (SimpleFunc.iSup_eapprox_apply hm_ip x).le
        exact (ENNReal.toReal_mono ofReal_ne_top h1).trans_eq (ENNReal.toReal_ofReal (le_max_left _ _))
      have hle_im : (SimpleFunc.eapprox h_im m x).toReal ≤ max 0 (-(h x).im):= by
        have h1 : SimpleFunc.eapprox h_im m x ≤ h_im x :=
          (le_iSup (fun k => SimpleFunc.eapprox h_im k x) m).trans (SimpleFunc.iSup_eapprox_apply hm_im x).le
        exact (ENNReal.toReal_mono ofReal_ne_top h1).trans_eq (ENNReal.toReal_ofReal (le_max_left _ _))
      have hre_bd : |(SimpleFunc.eapprox h_rp m x).toReal - (SimpleFunc.eapprox h_rm m x).toReal| ≤ |(h x).re| := by
        rw [abs_le]
        by_cases hr : 0 ≤ (h x).re
        · rw [max_eq_right hr] at hle_rp; rw [max_eq_left (by linarith)] at hle_rm
          have h0 : (SimpleFunc.eapprox h_rm m x).toReal = 0:= le_antisymm hle_rm ENNReal.toReal_nonneg
          rw [h0,sub_zero,abs_of_nonneg hr]; exact ⟨by linarith [ENNReal.toReal_nonneg (a:= SimpleFunc.eapprox h_rp m x)],hle_rp⟩
        · push Not at hr
          rw [max_eq_left hr.le] at hle_rp; rw [max_eq_right (by linarith)] at hle_rm
          have h0 : (SimpleFunc.eapprox h_rp m x).toReal = 0:= le_antisymm hle_rp ENNReal.toReal_nonneg
          rw [h0,zero_sub,abs_of_neg hr]; exact ⟨by linarith,by linarith [ENNReal.toReal_nonneg (a:= SimpleFunc.eapprox h_rm m x)]⟩
      have him_bd : |(SimpleFunc.eapprox h_ip m x).toReal - (SimpleFunc.eapprox h_im m x).toReal| ≤ |(h x).im| := by
        rw [abs_le]
        by_cases hi : 0 ≤ (h x).im
        · rw [max_eq_right hi] at hle_ip; rw [max_eq_left (by linarith)] at hle_im
          have h0 : (SimpleFunc.eapprox h_im m x).toReal = 0:= le_antisymm hle_im ENNReal.toReal_nonneg
          rw [h0,sub_zero,abs_of_nonneg hi]; exact ⟨by linarith [ENNReal.toReal_nonneg (a:= SimpleFunc.eapprox h_ip m x)],hle_ip⟩
        · push Not at hi
          rw [max_eq_left hi.le] at hle_ip; rw [max_eq_right (by linarith)] at hle_im
          have h0 : (SimpleFunc.eapprox h_ip m x).toReal = 0:= le_antisymm hle_ip ENNReal.toReal_nonneg
          rw [h0,zero_sub,abs_of_neg hi]; exact ⟨by linarith,by linarith [ENNReal.toReal_nonneg (a:= SimpleFunc.eapprox h_im m x)]⟩
      have h1 : ‖(((SimpleFunc.eapprox h_rp m x).toReal : ℂ) - ((SimpleFunc.eapprox h_rm m x).toReal : ℂ)) +
          (Complex.I * ((SimpleFunc.eapprox h_ip m x).toReal : ℂ) - Complex.I * ((SimpleFunc.eapprox h_im m x).toReal : ℂ))‖ ≤
          |(h x).re| + |(h x).im| := by
        refine (norm_add_le _ _).trans (add_le_add ?_ ?_)
        · rw [← Complex.ofReal_sub,norm_real,norm_eq_abs]; exact hre_bd
        · rw [← mul_sub, ← Complex.ofReal_sub,norm_mul,Complex.norm_I,one_mul,norm_real,norm_eq_abs]; exact him_bd
      exact h1.trans (by linarith [Complex.abs_re_le_norm (h x),Complex.abs_im_le_norm (h x)])
    · simp only [s,SimpleFunc.piecewise_apply,if_neg hx,SimpleFunc.const_apply,norm_zero]
      exact mul_nonneg zero_le_two (norm_nonneg _)
  · intro x hx
    simp only [s,SimpleFunc.piecewise_apply,if_pos hx,SimpleFunc.coe_add,SimpleFunc.coe_sub,
      SimpleFunc.coe_map,Pi.add_apply,Pi.sub_apply,Function.comp_apply]
    have ht_rp : Tendsto (fun m => (SimpleFunc.eapprox h_rp m x).toReal) atTop (𝓝 (max 0 (h x).re)):= by
      have h1:= (ENNReal.tendsto_toReal ofReal_ne_top).comp (SimpleFunc.tendsto_eapprox hm_rp x)
      rw [show (h_rp x).toReal = max 0 (h x).re from ENNReal.toReal_ofReal (le_max_left 0 _)] at h1
      exact h1
    have ht_rm : Tendsto (fun m => (SimpleFunc.eapprox h_rm m x).toReal) atTop (𝓝 (max 0 (-(h x).re))):= by
      have h1:= (ENNReal.tendsto_toReal ofReal_ne_top).comp (SimpleFunc.tendsto_eapprox hm_rm x)
      rw [show (h_rm x).toReal = max 0 (-(h x).re) from ENNReal.toReal_ofReal (le_max_left 0 _)] at h1
      exact h1
    have ht_ip : Tendsto (fun m => (SimpleFunc.eapprox h_ip m x).toReal) atTop (𝓝 (max 0 (h x).im)):= by
      have h1:= (ENNReal.tendsto_toReal ofReal_ne_top).comp (SimpleFunc.tendsto_eapprox hm_ip x)
      rw [show (h_ip x).toReal = max 0 (h x).im from ENNReal.toReal_ofReal (le_max_left 0 _)] at h1
      exact h1
    have ht_im : Tendsto (fun m => (SimpleFunc.eapprox h_im m x).toReal) atTop (𝓝 (max 0 (-(h x).im))):= by
      have h1:= (ENNReal.tendsto_toReal ofReal_ne_top).comp (SimpleFunc.tendsto_eapprox hm_im x)
      rw [show (h_im x).toReal = max 0 (-(h x).im) from ENNReal.toReal_ofReal (le_max_left 0 _)] at h1
      exact h1
    have hre_id : ((max 0 (h x).re : ℝ) : ℂ) - ((max 0 (-(h x).re) : ℝ) : ℂ) = ((h x).re : ℂ):= by
      rw [← Complex.ofReal_sub]; congr 1
      by_cases h0 : 0 ≤ (h x).re
      · rw [max_eq_right h0,max_eq_left (by linarith),sub_zero]
      · push Not at h0; rw [max_eq_left h0.le,max_eq_right (by linarith),zero_sub,neg_neg]
    have him_id : Complex.I * ((max 0 (h x).im : ℝ) : ℂ) - Complex.I * ((max 0 (-(h x).im) : ℝ) : ℂ) =
        ((h x).im : ℂ) * Complex.I:= by
      rw [← mul_sub, ← Complex.ofReal_sub,mul_comm]; congr 2
      by_cases h0 : 0 ≤ (h x).im
      · rw [max_eq_right h0,max_eq_left (by linarith),sub_zero]
      · push Not at h0; rw [max_eq_left h0.le,max_eq_right (by linarith),zero_sub,neg_neg]
    have htot:= ((continuous_ofReal.continuousAt.tendsto.comp ht_rp).sub
      (continuous_ofReal.continuousAt.tendsto.comp ht_rm)).add
      (((tendsto_const_nhds (x:= Complex.I)).mul (continuous_ofReal.continuousAt.tendsto.comp ht_ip)).sub
        ((tendsto_const_nhds (x:= Complex.I)).mul (continuous_ofReal.continuousAt.tendsto.comp ht_im)))
    rwa [hre_id,him_id,Complex.re_add_im] at htot
lemma q_117 {n : ℕ} {S : Set (Space n)} (s : SimpleFunc (Space n) ℂ)
    (hsupp : ∀ x,x ∉ S → s x = 0) :
    let ι := {v : ℂ // v ∈ s.range.erase 0}
    (∀ v : ι,MeasurableSet (s ⁻¹' {v.1})) ∧
    (∀ v : ι,s ⁻¹' {v.1} ⊆ S) ∧
    Pairwise (Function.onFun Disjoint (fun v : ι => s ⁻¹' {v.1})) ∧
    (∀ x : Space n,s x = ∑ v : ι,v.1 * (s ⁻¹' {v.1}).indicator (fun _ => (1 : ℂ)) x):= by
  intro ι
  refine ⟨fun v => s.measurableSet_fiber v.1,fun v x hx => ?_, ?_,fun x => ?_⟩
  · by_contra hnot
    exact (Finset.mem_erase.mp v.2).1 ((Set.mem_singleton_iff.mp hx).symm.trans (hsupp x hnot))
  · intro u v huv
    rw [Function.onFun,Set.disjoint_left]
    intro x hxu hxv
    exact huv (Subtype.ext ((Set.mem_singleton_iff.mp hxu).symm.trans (Set.mem_singleton_iff.mp hxv)))
  · by_cases h0 : s x = 0
    · rw [h0]; symm
      refine Finset.sum_eq_zero fun v _ => ?_
      have hnot : x ∉ s ⁻¹' {v.1}:= fun hx => (Finset.mem_erase.mp v.2).1 ((Set.mem_singleton_iff.mp hx).symm.trans h0)
      simp [indicator_of_notMem hnot]
    · let v₀ : ι := ⟨s x,Finset.mem_erase.mpr ⟨h0,SimpleFunc.mem_range_self s x⟩⟩
      symm
      rw [Finset.sum_eq_single v₀]
      · simp [v₀]
      · intro v _ hne
        have hnot : x ∉ s ⁻¹' {v.1}:= fun hx => hne (Subtype.ext ((Set.mem_singleton_iff.mp hx).symm))
        simp [indicator_of_notMem hnot]
      · intro h; exact (h (Finset.mem_univ v₀)).elim
lemma q_118 {n : ℕ} {α p M δ : ℝ} (hp1 : 1 < p) (hM : 0 < M)
    (hδ : 0 < δ) (hre_α : 1 / 2 < ((α : ℂ) + (n : ℂ) / 2).re)
    (hInterp : ∀ {ι : Type} {κ : Type} [Fintype ι] [Fintype κ]
      (c : ι → ℂ) (E : ι → Set (Space n))
      (_hEm : ∀ k,MeasurableSet (E k)) (_hEfin : ∀ k,volume (E k) < ⊤)
      (_hEdisj : Pairwise (Function.onFun Disjoint E))
      (d : κ → ℂ) (F : κ → Set (Space n))
      (_hFm : ∀ l,MeasurableSet (F l)) (_hFfin : ∀ l,volume (F l) < ⊤)
      (_hFdisj : Pairwise (Function.onFun Disjoint F))
      (τ : κ → {t : ℝ // 0 < t}),
      let f : Space n → ℂ:= fun x => ∑ k : ι,c k * (E k).indicator (fun _ => (1 : ℂ)) x
      ‖∑ l : κ,d l * ∫ x in F l,P3B.q_60 n (α : ℂ) δ (τ l).val f x‖ ≤
        M * (∑ k : ι, ‖c k‖ ^ p * (volume (E k)).toReal) ^ (1 / p) *
            (∑ l : κ, ‖d l‖ ^ (p / (p - 1)) * (volume (F l)).toReal) ^ (1 / (p / (p - 1))))
    {mT : ℕ} (hmT : 0 < mT) (ts : Fin mT → {t : ℝ // 0 < t})
    {ι : Type} [Fintype ι] (c : ι → ℂ) (E : ι → Set (Space n))
    (hEm : ∀ k,MeasurableSet (E k)) (hEfin : ∀ k,volume (E k) < ⊤)
    (hEdisj : Pairwise (Function.onFun Disjoint E))
    (R : ℕ) :
    let f : Space n → ℂ:= fun x => ∑ k : ι,c k * (E k).indicator (fun _ => (1 : ℂ)) x
    let huniv_ne : (Finset.univ : Finset (Fin mT)).Nonempty:= ⟨⟨0,hmT⟩,Finset.mem_univ _⟩
    let MT : Space n → ℝ:= fun x =>
      Finset.univ.sup' huniv_ne fun j : Fin mT => ‖P3B.q_60 n (α : ℂ) δ (ts j).val f x‖
    ∫⁻ x in ball (0 : Space n) ((R : ℝ) + 1),ofReal (MT x) ^ p ≤
      ofReal (M ^ p) * ∫⁻ x : Space n,ofReal (‖f x‖ ^ p):= by
  intro f huniv_ne MT
  have hp0 : 0 < p:= by linarith
  let q : ℝ:= p / (p - 1)
  have hq0 : 0 < q:= div_pos hp0 (by linarith)
  have hpq : p.HolderConjugate q:= Real.holderConjugate_iff.mpr ⟨hp1,by
    dsimp [q]; field_simp [(by linarith : p - 1 ≠ 0)]; ring⟩
  have hgauss_int:= P4A.q_94 n hδ
  let Mmax : ℝ:= (‖((α : ℂ) + (n : ℂ) / 2) - 1 / 2‖ / (((α : ℂ) + (n : ℂ) / 2).re - 1 / 2)) *
    (∫ ξ : Space n,exp (-(π * δ ^ 2 * ‖ξ‖ ^ 2))) * (∫ y : Space n, ‖f y‖) + 1
  have hMmax_pos : 0 < Mmax:= by
    have h1 : 0 ≤ ∫ ξ : Space n,exp (-(π * δ ^ 2 * ‖ξ‖ ^ 2)):= integral_nonneg fun _ => (exp_pos _).le
    have h2 : 0 ≤ ∫ y : Space n, ‖f y‖ := integral_nonneg fun _ => norm_nonneg _
    have h3 : 0 ≤ ‖((α : ℂ) + (n : ℂ) / 2) - 1 / 2‖ / (((α : ℂ) + (n : ℂ) / 2).re - 1 / 2) :=
      div_nonneg (norm_nonneg _) (by linarith)
    have h123 : 0 ≤ (‖((α : ℂ) + (n : ℂ) / 2) - 1 / 2‖ / (((α : ℂ) + (n : ℂ) / 2).re - 1 / 2)) *
        (∫ ξ : Space n,exp (-(π * δ ^ 2 * ‖ξ‖ ^ 2))) * (∫ y : Space n, ‖f y‖) :=
      mul_nonneg (mul_nonneg h3 h1) h2
    exact lt_of_lt_of_le zero_lt_one (by dsimp only [Mmax]; linarith only [h123])
  have hcont_j : ∀ j : Fin mT,Continuous (fun x : Space n =>
      P3B.q_60 n (α : ℂ) δ (ts j).val f x):= fun j =>
    P4A.q_92 (α : ℂ) δ (ts j).val f
  have hbd_j : ∀ j : Fin mT, ∀ x : Space n,
      ‖P3B.q_60 n (α : ℂ) δ (ts j).val f x‖ ≤ Mmax:= fun j x => by
    unfold P3B.q_60
    calc _ ≤ ∫ ξ, ‖𝐞 (inner ℝ ξ x) • (P1.q_9 ((α : ℂ) + (n : ℂ) / 2) ((ts j).val * ‖ξ‖) *
            (exp (-(π * δ ^ 2 * ‖ξ‖ ^ 2)) : ℂ) * 𝓕 f ξ)‖ := norm_integral_le_integral_norm _
      _ ≤ ∫ ξ,((‖((α : ℂ) + (n : ℂ) / 2) - 1 / 2‖ / (((α : ℂ) + (n : ℂ) / 2).re - 1 / 2)) * (∫ y, ‖f y‖)) *
            exp (-(π * δ ^ 2 * ‖ξ‖ ^ 2)):= by
          refine integral_mono_of_nonneg (Eventually.of_forall fun _ => norm_nonneg _)
            (hgauss_int.const_mul _) (Eventually.of_forall fun ξ => ?_)
          dsimp only
          rw [smul_def,smul_eq_mul,norm_mul,norm_coe,one_mul,norm_mul,norm_mul,
            norm_real,norm_eq_abs,abs_of_pos (exp_pos _)]
          have h1:= P1.q_18 hre_α ((ts j).val * ‖ξ‖)
          have h2 : ‖𝓕 f ξ‖ ≤ ∫ y, ‖f y‖ := by
            rw [fourier_eq]
            refine (norm_integral_le_integral_norm _).trans_eq (integral_congr_ae (Eventually.of_forall fun y => ?_))
            dsimp only
            rw [smul_def,smul_eq_mul,norm_mul,norm_coe,one_mul]
          calc _ ≤ (‖((α : ℂ) + (n : ℂ) / 2) - 1 / 2‖ / (((α : ℂ) + (n : ℂ) / 2).re - 1 / 2)) *
                exp (-(π * δ ^ 2 * ‖ξ‖ ^ 2)) * (∫ y, ‖f y‖):= by
                have:= exp_pos (-(π * δ ^ 2 * ‖ξ‖ ^ 2))
                have : 0 ≤ ‖((α : ℂ) + (n : ℂ) / 2) - 1 / 2‖ / (((α : ℂ) + (n : ℂ) / 2).re - 1 / 2):= div_nonneg (norm_nonneg _) (by linarith)
                gcongr
            _ = _:= by ring
      _ ≤ Mmax:= by rw [integral_const_mul]; dsimp [Mmax]; linarith
  have hMT_nn : ∀ x,0 ≤ MT x:= fun x =>
    le_trans (norm_nonneg _) (Finset.le_sup' (fun j : Fin mT => ‖P3B.q_60 n (α : ℂ) δ (ts j).val f x‖)
      (Finset.mem_univ (⟨0,hmT⟩ : Fin mT)))
  have hMT_le : ∀ x,MT x ≤ Mmax:= fun x => Finset.sup'_le huniv_ne _ fun j _ => hbd_j j x
  have hMT_cont : Continuous MT:= by
    have hfin : ∀ s : Finset (Fin mT),(hs : s.Nonempty) →
        Continuous (fun x : Space n => s.sup' hs fun j => ‖P3B.q_60 n (α : ℂ) δ (ts j).val f x‖):= by
      intro s
      induction s using Finset.induction with
      | empty => intro hs; exact absurd hs Finset.not_nonempty_empty
      | insert a s _ ih =>
        intro hs
        by_cases hs' : s.Nonempty
        · have heq : (fun x : Space n => (insert a s).sup' hs fun j =>
              ‖P3B.q_60 n (α : ℂ) δ (ts j).val f x‖) =
              fun x => max ‖P3B.q_60 n (α : ℂ) δ (ts a).val f x‖
                (s.sup' hs' fun j => ‖P3B.q_60 n (α : ℂ) δ (ts j).val f x‖) :=
            funext fun x => Finset.sup'_insert hs' _
          rw [heq]; exact (hcont_j a).norm.max (ih hs')
        · have hs0 : s = ∅ := Finset.not_nonempty_iff_eq_empty.mp hs'
          subst hs0
          simpa using (hcont_j a).norm
    exact hfin Finset.univ huniv_ne
  let P : Fin mT → Set (Space n):= fun j =>
    {x : Space n | ‖P3B.q_60 n (α : ℂ) δ (ts j).val f x‖ = MT x ∧
      ∀ i : Fin mT,i < j → ‖P3B.q_60 n (α : ℂ) δ (ts i).val f x‖ < MT x}
  have hPm : ∀ j : Fin mT,MeasurableSet (P j):= fun j => by
    have h1 : MeasurableSet {x : Space n | ‖P3B.q_60 n (α : ℂ) δ (ts j).val f x‖ = MT x} :=
      (isClosed_eq (hcont_j j).norm hMT_cont).measurableSet
    have h2 : MeasurableSet {x : Space n | ∀ i : Fin mT,i < j →
        ‖P3B.q_60 n (α : ℂ) δ (ts i).val f x‖ < MT x}:= by
      rw [show {x : Space n | ∀ i : Fin mT,i < j →
          ‖P3B.q_60 n (α : ℂ) δ (ts i).val f x‖ < MT x} =
          ⋂ i : Fin mT,if i < j then {x : Space n | ‖P3B.q_60 n (α : ℂ) δ (ts i).val f x‖ < MT x} else univ by
        ext x; simp only [Set.mem_ofPred_eq,mem_iInter]; constructor
        · intro h i
          split_ifs with hij
          · exact h i hij
          · trivial
        · intro h i hij; have:= h i; rwa [if_pos hij] at this]
      exact MeasurableSet.iInter fun i => by
        split_ifs
        · exact (isOpen_lt (hcont_j i).norm hMT_cont).measurableSet
        · exact MeasurableSet.univ
    exact h1.inter h2
  have hPdisj : Pairwise (Function.onFun Disjoint P):= by
    intro i j hij
    rw [Function.onFun,Set.disjoint_left]
    intro x hxi hxj
    rcases lt_or_gt_of_ne hij with hlt | hgt
    · linarith [hxi.1,hxj.2 i hlt]
    · linarith [hxj.1,hxi.2 j hgt]
  have hPcover : ∀ x : Space n, ∃ j : Fin mT,x ∈ P j:= fun x => by
    have hex : ∃ j : Fin mT, ‖P3B.q_60 n (α : ℂ) δ (ts j).val f x‖ = MT x:= by
      obtain ⟨j,_,hj⟩:= Finset.exists_mem_eq_sup' huniv_ne
        (fun i : Fin mT => ‖P3B.q_60 n (α : ℂ) δ (ts i).val f x‖)
      exact ⟨j,hj.symm⟩
    let Sx : Finset (Fin mT):= Finset.univ.filter fun j =>
      ‖P3B.q_60 n (α : ℂ) δ (ts j).val f x‖ = MT x
    have hSx : Sx.Nonempty:= by obtain ⟨j,hj⟩:= hex; exact ⟨j,Finset.mem_filter.mpr ⟨Finset.mem_univ j,hj⟩⟩
    let j₀ : Fin mT:= Sx.min' hSx
    have hj₀_mem:= Finset.min'_mem Sx hSx
    refine ⟨j₀,(Finset.mem_filter.mp hj₀_mem).2,fun i hi => ?_⟩
    have hle:= Finset.le_sup' (fun k : Fin mT => ‖P3B.q_60 n (α : ℂ) δ (ts k).val f x‖) (Finset.mem_univ i)
    refine lt_of_le_of_ne hle fun heq => ?_
    have hi_mem : i ∈ Sx:= Finset.mem_filter.mpr ⟨Finset.mem_univ i,heq⟩
    exact (not_le_of_gt hi) (Finset.min'_le Sx i hi_mem)
  let BR : Set (Space n):= ball (0 : Space n) ((R : ℝ) + 1)
  have hBRm : MeasurableSet BR:= isOpen_ball.measurableSet
  have hBRfin : volume BR < ⊤ := measure_ball_lt_top
  let w : Fin mT → Space n → ℂ:= fun j x =>
    if MT x = 0 then 0 else ((MT x ^ (p - 1) : ℝ) : ℂ) *
      (star (P3B.q_60 n (α : ℂ) δ (ts j).val f x) / (MT x : ℂ))
  have hw_meas : ∀ j : Fin mT,Measurable (w j):= fun j => by
    refine Measurable.ite (isClosed_eq hMT_cont continuous_const).measurableSet measurable_const ?_
    exact (continuous_ofReal.measurable.comp (hMT_cont.measurable.pow_const (p - 1))).mul
      ((continuous_star.measurable.comp (hcont_j j).measurable).div (continuous_ofReal.measurable.comp hMT_cont.measurable))
  have hw_pair : ∀ j : Fin mT, ∀ x ∈ P j,
      w j x * P3B.q_60 n (α : ℂ) δ (ts j).val f x = ((MT x ^ p : ℝ) : ℂ):= by
    intro j x hx
    dsimp only [w]
    split_ifs with h0
    · rw [h0,zero_rpow hp0.ne',Complex.ofReal_zero,zero_mul]
    · have hpos : 0 < MT x:= lt_of_le_of_ne (hMT_nn x) (Ne.symm h0)
      have hmul_star : star (P3B.q_60 n (α : ℂ) δ (ts j).val f x) *
          P3B.q_60 n (α : ℂ) δ (ts j).val f x = ((MT x ^ 2 : ℝ) : ℂ):= by
        rw [RCLike.star_def,mul_comm,Complex.mul_conj,Complex.normSq_eq_norm_sq,hx.1]
      have hne : (MT x : ℂ) ≠ 0:= ofReal_ne_zero.mpr hpos.ne'
      calc ((MT x ^ (p - 1) : ℝ) : ℂ) * (star (P3B.q_60 n (α : ℂ) δ (ts j).val f x) / (MT x : ℂ)) *
            P3B.q_60 n (α : ℂ) δ (ts j).val f x
          = ((MT x ^ (p - 1) : ℝ) : ℂ) *
            ((star (P3B.q_60 n (α : ℂ) δ (ts j).val f x) *
              P3B.q_60 n (α : ℂ) δ (ts j).val f x) / (MT x : ℂ)):= by ring
        _ = ((MT x ^ (p - 1) : ℝ) : ℂ) * (((MT x ^ 2 : ℝ) : ℂ) / (MT x : ℂ)):= by rw [hmul_star]
        _ = ((MT x ^ (p - 1) * MT x : ℝ) : ℂ):= by
            push_cast; field_simp [hne]
        _ = ((MT x ^ p : ℝ) : ℂ):= by
            congr 1; rw [rpow_sub hpos,rpow_one,div_mul_cancel₀ _ hpos.ne']
  have hw_norm : ∀ j : Fin mT, ∀ x ∈ P j, ‖w j x‖ = MT x ^ (p - 1):= by
    intro j x hx
    dsimp only [w]
    split_ifs with h0
    · rw [h0,norm_zero,zero_rpow (by linarith)]
    · have hpos : 0 < MT x:= lt_of_le_of_ne (hMT_nn x) (Ne.symm h0)
      rw [norm_mul,norm_div,norm_real,norm_real,norm_eq_abs,norm_eq_abs,
        norm_star,hx.1,abs_of_pos hpos,abs_of_pos (rpow_pos_of_pos hpos _),div_self hpos.ne',mul_one]
  have hw_norm_q : ∀ j : Fin mT, ∀ x ∈ P j, ‖w j x‖ ^ q = MT x ^ p:= fun j x hx => by
    rw [hw_norm j x hx, ← rpow_mul (hMT_nn x)]
    congr 1; dsimp [q]; field_simp [(by linarith : p - 1 ≠ 0)]
  have happrox_j : ∀ j : Fin mT, ∃ s : ℕ → SimpleFunc (Space n) ℂ,
      (∀ m x,x ∉ P j ∩ BR → s m x = 0) ∧
      (∀ m x, ‖s m x‖ ≤ 2 * ‖w j x‖) ∧
      (∀ x ∈ P j ∩ BR,Tendsto (fun m => s m x) atTop (𝓝 (w j x))):= fun j =>
    q_116 ((hPm j).inter hBRm) (hw_meas j)
  choose s hs_supp hs_bd hs_lim using happrox_j
  let IR : ℝ:= ∫ x in BR,MT x ^ p
  have hIR_nn : 0 ≤ IR:= integral_nonneg fun x => rpow_nonneg (hMT_nn x) _
  let Ap : ℝ:= ∑ k : ι, ‖c k‖ ^ p * (volume (E k)).toReal
  have hAp_nn : 0 ≤ Ap:= Finset.sum_nonneg fun _ _ => mul_nonneg (rpow_nonneg (norm_nonneg _) _) ENNReal.toReal_nonneg
  have hm_bound : ∀ m : ℕ,
      ‖∑ j : Fin mT, ∫ x in P j ∩ BR,s j m x * P3B.q_60 n (α : ℂ) δ (ts j).val f x‖ ≤
        M * Ap ^ (1 / p) * (∑ j : Fin mT, ∫ x in P j ∩ BR, ‖s j m x‖ ^ q) ^ (1 / q):= by
    intro m
    let ιj : Fin mT → Type:= fun j => {v : ℂ // v ∈ (s j m).range.erase 0}
    let κ : Type:= Σ j : Fin mT, ιj j
    let d : κ → ℂ:= fun l => l.2.1
    let F : κ → Set (Space n):= fun l => (s l.1 m) ⁻¹' {l.2.1}
    let τ : κ → {t : ℝ // 0 < t}:= fun l => ts l.1
    have hFm : ∀ l : κ,MeasurableSet (F l):= fun l => (s l.1 m).measurableSet_fiber l.2.1
    have hFsub : ∀ l : κ,F l ⊆ P l.1 ∩ BR:= fun l => (q_117 (s l.1 m) (hs_supp l.1 m)).2.1 l.2
    have hFfin : ∀ l : κ,volume (F l) < ⊤ := fun l =>
      lt_of_le_of_lt (measure_mono ((hFsub l).trans Set.inter_subset_right)) hBRfin
    have hFdisj : Pairwise (Function.onFun Disjoint F):= by
      intro l₁ l₂ hne
      rw [Function.onFun,Set.disjoint_left]
      intro x hx₁ hx₂
      by_cases hj : l₁.1 = l₂.1
      · obtain ⟨j,v₁⟩:= l₁; obtain ⟨j',v₂⟩:= l₂; dsimp only at hj; subst hj
        have hv : v₁ ≠ v₂ := fun h => hne (by subst h; rfl)
        exact Set.disjoint_left.mp ((q_117 (s j m) (hs_supp j m)).2.2.1 hv) hx₁ hx₂
      · exact Set.disjoint_left.mp (hPdisj hj) (hFsub l₁ hx₁).1 (hFsub l₂ hx₂).1
    have hhi:= hInterp c E hEm hEfin hEdisj d F hFm hFfin hFdisj τ
    have hLHS_eq : ∑ l : κ,d l * ∫ x in F l,P3B.q_60 n (α : ℂ) δ (τ l).val f x =
        ∑ j : Fin mT, ∫ x in P j ∩ BR,s j m x * P3B.q_60 n (α : ℂ) δ (ts j).val f x:= by
      rw [Fintype.sum_sigma]
      refine Finset.sum_congr rfl fun j _ => ?_
      have hdec:= (q_117 (s j m) (hs_supp j m)).2.2.2
      have hpt : ∀ x : Space n,s j m x * P3B.q_60 n (α : ℂ) δ (ts j).val f x =
          ∑ v : ιj j,v.1 * ((s j m ⁻¹' {v.1}).indicator
            (fun y => P3B.q_60 n (α : ℂ) δ (ts j).val f y) x):= fun x => by
        rw [hdec x,Finset.sum_mul]
        refine Finset.sum_congr rfl fun v _ => ?_
        by_cases hx : x ∈ s j m ⁻¹' {v.1} <;> simp [hx]
      simp_rw [hpt]
      have hterm_int : ∀ v ∈ (Finset.univ : Finset (ιj j)),
          Integrable (fun x : Space n => v.1 * (s j m ⁻¹' {v.1}).indicator
            (fun y => P3B.q_60 n (α : ℂ) δ (ts j).val f y) x) (volume.restrict (P j ∩ BR)):= fun v _ => by
        have h1 : Integrable (fun x : Space n => P3B.q_60 n (α : ℂ) δ (ts j).val f x)
            (volume.restrict (P j ∩ BR)) :=
          (P4A.q_93 (lt_of_le_of_lt (measure_mono Set.inter_subset_right) hBRfin) _).mono'
            (hcont_j j).aestronglyMeasurable (Eventually.of_forall (hbd_j j))
        exact (h1.indicator ((s j m).measurableSet_fiber v.1)).const_mul v.1
      rw [integral_finsetSum _ hterm_int]
      refine Finset.sum_congr rfl fun v _ => ?_
      rw [integral_const_mul,setIntegral_indicator ((s j m).measurableSet_fiber v.1),
        Set.inter_eq_self_of_subset_right (hFsub ⟨j,v⟩)]
    have hRHS_eq : ∑ l : κ, ‖d l‖ ^ q * (volume (F l)).toReal =
        ∑ j : Fin mT, ∫ x in P j ∩ BR, ‖s j m x‖ ^ q:= by
      rw [Fintype.sum_sigma]
      refine Finset.sum_congr rfl fun j _ => ?_
      have hdec:= (q_117 (s j m) (hs_supp j m)).2.2.2
      have hdisj_v:= (q_117 (s j m) (hs_supp j m)).2.2.1
      have hpt : ∀ x : Space n, ‖s j m x‖ ^ q =
          ∑ v : ιj j,(s j m ⁻¹' {v.1}).indicator (fun _ => ‖v.1‖ ^ q) x:= fun x => by
        by_cases hex : ∃ v : ιj j,x ∈ s j m ⁻¹' {v.1}
        · obtain ⟨v₀,hv₀⟩:= hex
          have hoth : ∀ v : ιj j,v ≠ v₀ → x ∉ s j m ⁻¹' {v.1}:= fun v hne hx =>
            Set.disjoint_left.mp (hdisj_v hne) hx hv₀
          have hL : s j m x = v₀.1:= Set.mem_singleton_iff.mp hv₀
          rw [hL,Finset.sum_eq_single v₀]
          · simp [indicator_of_mem hv₀]
          · intro v _ hne; simp [indicator_of_notMem (hoth v hne)]
          · intro h; exact (h (Finset.mem_univ v₀)).elim
        · push Not at hex
          have hL : s j m x = 0:= by
            rw [hdec x]; exact Finset.sum_eq_zero fun v _ => by simp [indicator_of_notMem (hex v)]
          rw [hL,norm_zero,zero_rpow hq0.ne']
          symm; exact Finset.sum_eq_zero fun v _ => by simp [indicator_of_notMem (hex v)]
      simp_rw [hpt]
      have hterm_int : ∀ v ∈ (Finset.univ : Finset (ιj j)),
          Integrable (fun x : Space n => (s j m ⁻¹' {v.1}).indicator (fun _ => ‖v.1‖ ^ q) x)
            (volume.restrict (P j ∩ BR)):= fun v _ =>
        (P4A.q_93 (lt_of_le_of_lt (measure_mono Set.inter_subset_right) hBRfin) _).indicator
          ((s j m).measurableSet_fiber v.1)
      rw [integral_finsetSum _ hterm_int]
      refine Finset.sum_congr rfl fun v _ => ?_
      rw [setIntegral_indicator ((s j m).measurableSet_fiber v.1),
        Set.inter_eq_self_of_subset_right (hFsub ⟨j,v⟩),setIntegral_const,smul_eq_mul,Measure.real,mul_comm]
    rw [← hLHS_eq, ← hRHS_eq]; exact hhi
  have hint_BR : IntegrableOn (fun x : Space n => MT x ^ p) BR volume :=
    (P4A.q_93 hBRfin _).mono' (hMT_cont.measurable.pow_const p).aestronglyMeasurable
      (Eventually.of_forall fun x => by
        rw [norm_eq_abs,abs_of_nonneg (rpow_nonneg (hMT_nn x) _)]
        exact rpow_le_rpow (hMT_nn x) (hMT_le x) hp0.le)
  have hsum_IR : ∑ j : Fin mT, ∫ x in P j ∩ BR,MT x ^ p = IR:= by
    have hunion : (⋃ j ∈ (Finset.univ : Finset (Fin mT)),P j ∩ BR) = BR:= by
      ext x; simp only [mem_iUnion,exists_prop,Finset.mem_univ,true_and,mem_inter_iff]
      exact ⟨fun ⟨_,_,hx⟩ => hx,fun hx => by obtain ⟨j,hj⟩:= hPcover x; exact ⟨j,hj,hx⟩⟩
    rw [← integral_biUnion_finset (Finset.univ : Finset (Fin mT))
      (fun j _ => (hPm j).inter hBRm)
      (fun i _ j _ hij => (hPdisj hij).mono Set.inter_subset_left Set.inter_subset_left)
      (fun j _ => hint_BR.mono_set Set.inter_subset_right),hunion]
  have hLHS_lim : Tendsto (fun m : ℕ =>
      ‖∑ j : Fin mT, ∫ x in P j ∩ BR,s j m x * P3B.q_60 n (α : ℂ) δ (ts j).val f x‖)
      atTop (𝓝 IR):= by
    have hsum_j : ∀ j : Fin mT,Tendsto (fun m : ℕ =>
        ∫ x in P j ∩ BR,s j m x * P3B.q_60 n (α : ℂ) δ (ts j).val f x)
        atTop (𝓝 (∫ x in P j ∩ BR,((MT x ^ p : ℝ) : ℂ))):= fun j => by
      refine tendsto_integral_of_dominated_convergence (fun _ => (2 * Mmax ^ (p - 1)) * Mmax) ?_
        (P4A.q_93 (lt_of_le_of_lt (measure_mono Set.inter_subset_right) hBRfin) _) ?_ ?_
      · intro m; exact ((s j m).measurable.mul (hcont_j j).measurable).aestronglyMeasurable
      · intro m
        filter_upwards [ae_restrict_mem ((hPm j).inter hBRm)] with x hx
        rw [norm_mul]
        have h1 : ‖s j m x‖ ≤ 2 * Mmax ^ (p - 1) :=
          (hs_bd j m x).trans (mul_le_mul_of_nonneg_left
            ((hw_norm j x hx.1).trans_le (rpow_le_rpow (hMT_nn x) (hMT_le x) (by linarith))) zero_le_two)
        exact mul_le_mul h1 (hbd_j j x) (norm_nonneg _) (mul_nonneg zero_le_two (rpow_nonneg hMmax_pos.le _))
      · filter_upwards [ae_restrict_mem ((hPm j).inter hBRm)] with x hx
        rw [← hw_pair j x hx.1]
        exact (hs_lim j x hx).mul tendsto_const_nhds
    have htot:= (tendsto_finsetSum (Finset.univ : Finset (Fin mT)) fun j _ => hsum_j j).norm
    have hval : ‖∑ j : Fin mT, ∫ x in P j ∩ BR,((MT x ^ p : ℝ) : ℂ)‖ = IR:= by
      have h1 : ∑ j : Fin mT, ∫ x in P j ∩ BR,((MT x ^ p : ℝ) : ℂ) = ((IR : ℝ) : ℂ):= by
        simp_rw [integral_complex_ofReal, ← Complex.ofReal_sum,hsum_IR]
      rw [h1,norm_real,norm_eq_abs,abs_of_nonneg hIR_nn]
    rwa [hval] at htot
  have hRHS_lim : Tendsto (fun m : ℕ =>
      M * Ap ^ (1 / p) * (∑ j : Fin mT, ∫ x in P j ∩ BR, ‖s j m x‖ ^ q) ^ (1 / q))
      atTop (𝓝 (M * Ap ^ (1 / p) * IR ^ (1 / q))):= by
    have hsum_j : ∀ j : Fin mT,Tendsto (fun m : ℕ => ∫ x in P j ∩ BR, ‖s j m x‖ ^ q)
        atTop (𝓝 (∫ x in P j ∩ BR,MT x ^ p)):= fun j => by
      refine tendsto_integral_of_dominated_convergence (fun _ => (2 * Mmax ^ (p - 1)) ^ q) ?_
        (P4A.q_93 (lt_of_le_of_lt (measure_mono Set.inter_subset_right) hBRfin) _) ?_ ?_
      · intro m; exact ((s j m).measurable.norm.pow_const q).aestronglyMeasurable
      · intro m
        filter_upwards [ae_restrict_mem ((hPm j).inter hBRm)] with x hx
        rw [norm_eq_abs,abs_of_nonneg (rpow_nonneg (norm_nonneg _) _)]
        have h1 : ‖s j m x‖ ≤ 2 * Mmax ^ (p - 1) :=
          (hs_bd j m x).trans (mul_le_mul_of_nonneg_left
            ((hw_norm j x hx.1).trans_le (rpow_le_rpow (hMT_nn x) (hMT_le x) (by linarith))) zero_le_two)
        exact rpow_le_rpow (norm_nonneg _) h1 hq0.le
      · filter_upwards [ae_restrict_mem ((hPm j).inter hBRm)] with x hx
        rw [← hw_norm_q j x hx.1]
        exact ((hs_lim j x hx).norm).rpow_const (Or.inr hq0.le)
    have htot:= tendsto_finsetSum (Finset.univ : Finset (Fin mT)) fun j _ => hsum_j j
    rw [hsum_IR] at htot
    exact tendsto_const_nhds.mul (htot.rpow_const (Or.inr (div_nonneg zero_le_one hq0.le)))
  have hIR_le : IR ≤ M * Ap ^ (1 / p) * IR ^ (1 / q) :=
    le_of_tendsto_of_tendsto hLHS_lim hRHS_lim (Eventually.of_forall hm_bound)
  have hIR_final : IR ≤ M ^ p * Ap:= by
    by_cases h0 : IR = 0
    · rw [h0]; exact mul_nonneg (rpow_nonneg hM.le _) hAp_nn
    · have hIR_pos : 0 < IR:= lt_of_le_of_ne hIR_nn (Ne.symm h0)
      have hdiv : IR ^ (1 / p) ≤ M * Ap ^ (1 / p):= by
        have h1 : IR / IR ^ (1 / q) ≤ M * Ap ^ (1 / p):= (div_le_iff₀ (rpow_pos_of_pos hIR_pos _)).mpr hIR_le
        have h2 : IR / IR ^ (1 / q) = IR ^ (1 / p):= by
          calc IR / IR ^ (1 / q) = IR ^ (1 : ℝ) / IR ^ (1 / q):= by rw [rpow_one]
            _ = IR ^ (1 - 1 / q):= (rpow_sub hIR_pos 1 (1 / q)).symm
            _ = IR ^ (1 / p):= by congr 1; simp only [one_div]; linarith [hpq.inv_add_inv_eq_one]
        rwa [h2] at h1
      have hpow:= rpow_le_rpow (rpow_pos_of_pos hIR_pos _).le hdiv hp0.le
      rw [← rpow_mul hIR_pos.le,one_div_mul_cancel hp0.ne',rpow_one,
        Real.mul_rpow hM.le (rpow_nonneg hAp_nn _), ← rpow_mul hAp_nn,
        one_div_mul_cancel hp0.ne',rpow_one] at hpow
      exact hpow
  have hlin_BR : ∫⁻ x in BR,ofReal (MT x) ^ p = ofReal IR:= by
    rw [ofReal_integral_eq_lintegral_ofReal hint_BR (Eventually.of_forall fun x => rpow_nonneg (hMT_nn x) _)]
    refine setLIntegral_congr_fun hBRm fun x _ => ofReal_rpow_of_nonneg (hMT_nn x) hp0.le
  have hf_Lp : ∫⁻ x : Space n,ofReal (‖f x‖ ^ p) = ofReal Ap :=
    P4A.q_96 c E hEm hEfin hEdisj hp0
  rw [hlin_BR,hf_Lp, ← ofReal_mul (rpow_nonneg hM.le _)]
  exact ofReal_le_ofReal hIR_final
lemma q_119 (n : ℕ) (hn : 2 ≤ n) (α p : ℝ)
    (hp1 : 1 < p) (hp2 : p < 2) (hα : 1 - (n : ℝ) + (n : ℝ) / p < α) :
    ∃ M : ℝ,0 < M ∧ ∀ (δ : ℝ),0 < δ → ∀ (T : Finset {t : ℝ // 0 < t}),
      ∀ {ι : Type} [Fintype ι] (c : ι → ℂ) (E : ι → Set (Space n)),
        (∀ k,MeasurableSet (E k)) → (∀ k,volume (E k) < ⊤) →
        Pairwise (Function.onFun Disjoint E) →
        let f : Space n → ℂ:= fun x => ∑ k : ι,c k * (E k).indicator (fun _ => (1 : ℂ)) x
        ∫⁻ x : Space n,(⨆ t ∈ T,ofReal ‖P3B.q_60 n (α : ℂ) δ t.val f x‖) ^ p ≤
          ofReal (M ^ p) * ∫⁻ x : Space n,ofReal (‖f x‖ ^ p):= by
  obtain ⟨M,hM,hInterp⟩:= P4A.q_111 n hn α p hp1 hp2 hα
  refine ⟨M,hM,fun δ hδ T ι _ c E hEm hEfin hEdisj => ?_⟩
  intro f
  have hp0 : 0 < p:= by linarith
  by_cases hT : T.Nonempty
  · let mT : ℕ:= T.card
    have hmT : 0 < mT:= Finset.card_pos.mpr hT
    let eT : Fin mT ≃ T:= (Fintype.equivFinOfCardEq (Fintype.card_coe T)).symm
    let ts : Fin mT → {t : ℝ // 0 < t}:= fun j => (eT j).1
    have hre_α : 1 / 2 < ((α : ℂ) + (n : ℂ) / 2).re:= by
      have hn2 : (2 : ℝ) ≤ (n : ℝ):= by exact_mod_cast hn
      have h1 : 1 / 2 < 1 / p:= one_div_lt_one_div_of_lt hp0 hp2
      have h2 : (n : ℝ) / 2 < (n : ℝ) / p:= by
        rw [div_eq_mul_inv,div_eq_mul_inv]; exact mul_lt_mul_of_pos_left (by simpa [one_div] using h1) (by linarith)
      simp; linarith
    have huniv_ne : (Finset.univ : Finset (Fin mT)).Nonempty:= ⟨⟨0,hmT⟩,Finset.mem_univ _⟩
    let MT : Space n → ℝ:= fun x =>
      Finset.univ.sup' huniv_ne fun j : Fin mT => ‖P3B.q_60 n (α : ℂ) δ (ts j).val f x‖
    have hMT_cont : Continuous MT:= by
      have hfin : ∀ s : Finset (Fin mT),(hs : s.Nonempty) →
          Continuous (fun x : Space n => s.sup' hs fun j => ‖P3B.q_60 n (α : ℂ) δ (ts j).val f x‖):= by
        intro s
        induction s using Finset.induction with
        | empty => intro hs; exact absurd hs Finset.not_nonempty_empty
        | insert a s _ ih =>
          intro hs
          by_cases hs' : s.Nonempty
          · have heq : (fun x : Space n => (insert a s).sup' hs fun j =>
                ‖P3B.q_60 n (α : ℂ) δ (ts j).val f x‖) =
                fun x => max ‖P3B.q_60 n (α : ℂ) δ (ts a).val f x‖
                  (s.sup' hs' fun j => ‖P3B.q_60 n (α : ℂ) δ (ts j).val f x‖) :=
              funext fun x => Finset.sup'_insert hs' _
            rw [heq]; exact (P4A.q_92 (α : ℂ) δ (ts a).val f).norm.max (ih hs')
          · have hs0 : s = ∅ := Finset.not_nonempty_iff_eq_empty.mp hs'
            subst hs0
            simpa using (P4A.q_92 (α : ℂ) δ (ts a).val f).norm
      exact hfin Finset.univ huniv_ne
    have hMT_eq_sup : ∀ x : Space n,
        (⨆ t ∈ T,ofReal ‖P3B.q_60 n (α : ℂ) δ t.val f x‖) = ofReal (MT x):= fun x => by
      apply le_antisymm
      · refine iSup₂_le fun t ht => ofReal_le_ofReal ?_
        let j : Fin mT:= eT.symm ⟨t,ht⟩
        have hts : ts j = t:= by dsimp [ts,j]; simp
        rw [← hts]
        exact Finset.le_sup' (fun i : Fin mT => ‖P3B.q_60 n (α : ℂ) δ (ts i).val f x‖) (Finset.mem_univ j)
      · obtain ⟨j,_,hj⟩:= Finset.exists_mem_eq_sup' huniv_ne
          (fun i : Fin mT => ‖P3B.q_60 n (α : ℂ) δ (ts i).val f x‖)
        dsimp only [MT]
        rw [hj]
        exact le_iSup₂ (f:= fun t (_ : t ∈ T) => ofReal ‖P3B.q_60 n (α : ℂ) δ t.val f x‖)
          (ts j) (eT j).2
    simp_rw [hMT_eq_sup]
    have hsup_ball : ∀ x : Space n,ofReal (MT x) ^ p =
        ⨆ R : ℕ,(ball (0 : Space n) ((R : ℝ) + 1)).indicator (fun y => ofReal (MT y) ^ p) x:= fun x => by
      apply le_antisymm
      · obtain ⟨R,hR⟩:= exists_nat_gt ‖x‖
        refine le_iSup_of_le R ?_
        rw [indicator_of_mem (by rw [mem_ball,dist_zero_right]; linarith)]
      · exact iSup_le fun R => Set.indicator_le_self _ _ x
    calc ∫⁻ x : Space n,ofReal (MT x) ^ p
        = ∫⁻ x : Space n, ⨆ R : ℕ,(ball (0 : Space n) ((R : ℝ) + 1)).indicator
            (fun y => ofReal (MT y) ^ p) x:= lintegral_congr hsup_ball
      _ = ⨆ R : ℕ, ∫⁻ x : Space n,(ball (0 : Space n) ((R : ℝ) + 1)).indicator
            (fun y => ofReal (MT y) ^ p) x:= by
          refine lintegral_iSup (fun R => ((ENNReal.continuous_ofReal.measurable.comp hMT_cont.measurable).pow_const p).indicator
            isOpen_ball.measurableSet) fun R₁ R₂ hR x => ?_
          by_cases hx : x ∈ ball (0 : Space n) ((R₁ : ℝ) + 1)
          · have hx2 : x ∈ ball (0 : Space n) ((R₂ : ℝ) + 1):= by
              rw [mem_ball,dist_zero_right] at hx ⊢
              have : (R₁ : ℝ) ≤ (R₂ : ℝ):= Nat.cast_le.mpr hR
              linarith
            rw [indicator_of_mem hx,indicator_of_mem hx2]
          · rw [indicator_of_notMem hx]; exact zero_le
      _ ≤ ofReal (M ^ p) * ∫⁻ x : Space n,ofReal (‖f x‖ ^ p):= by
          refine iSup_le fun R => ?_
          rw [lintegral_indicator isOpen_ball.measurableSet]
          exact q_118 hp1 hM hδ hre_α (hInterp δ hδ) hmT ts c E hEm hEfin hEdisj R
  · rw [Finset.not_nonempty_iff_eq_empty.mp hT]
    simp [ENNReal.zero_rpow_of_pos hp0]
lemma q_120 {n : ℕ} {α p M : ℝ} (hp1 : 1 < p) (_hM : 0 < M)
    (hre_α : 1 / 2 < ((α : ℂ) + (n : ℂ) / 2).re)
    (hSimple : ∀ (δ : ℝ),0 < δ → ∀ (T : Finset {t : ℝ // 0 < t}),
      ∀ {ι : Type} [Fintype ι] (c : ι → ℂ) (E : ι → Set (Space n)),
        (∀ k,MeasurableSet (E k)) → (∀ k,volume (E k) < ⊤) →
        Pairwise (Function.onFun Disjoint E) →
        let f : Space n → ℂ:= fun x => ∑ k : ι,c k * (E k).indicator (fun _ => (1 : ℂ)) x
        ∫⁻ x : Space n,(⨆ t ∈ T,ofReal ‖P3B.q_60 n (α : ℂ) δ t.val f x‖) ^ p ≤
          ofReal (M ^ p) * ∫⁻ x : Space n,ofReal (‖f x‖ ^ p))
    (f : SchwartzMap (Space n) ℂ) {δ : ℝ} (hδ : 0 < δ) (T : Finset {t : ℝ // 0 < t}) :
    ∫⁻ x : Space n,(⨆ t ∈ T,ofReal ‖P3B.q_60 n (α : ℂ) δ t.val f x‖) ^ p ≤
      ofReal (M ^ p) * ∫⁻ x : Space n,ofReal (‖f x‖ ^ p):= by
  have hp0 : 0 < p:= by linarith
  have hgauss_int:= P4A.q_94 n hδ
  obtain ⟨g,_,hg_bd,hg_lim⟩:= q_116 MeasurableSet.univ (f.continuous.measurable)
  let s : ℕ → SimpleFunc (Space n) ℂ:= fun m =>
    SimpleFunc.piecewise (ball (0 : Space n) ((m : ℝ) + 1)) isOpen_ball.measurableSet
      (g m) (SimpleFunc.const (Space n) 0)
  have hs_supp : ∀ (m : ℕ) (x : Space n),x ∉ ball (0 : Space n) ((m : ℝ) + 1) → s m x = 0:= fun m x hx => by
    simp [s,SimpleFunc.piecewise_apply,hx]
  have hs_bd : ∀ (m : ℕ) (x : Space n), ‖s m x‖ ≤ 2 * ‖f x‖ := fun m x => by
    by_cases hx : x ∈ ball (0 : Space n) ((m : ℝ) + 1)
    · simp only [s,SimpleFunc.piecewise_apply,if_pos hx]; exact hg_bd m x
    · simp only [s,SimpleFunc.piecewise_apply,if_neg hx,SimpleFunc.const_apply,norm_zero]
      exact mul_nonneg zero_le_two (norm_nonneg _)
  have hs_lim : ∀ x : Space n,Tendsto (fun m => s m x) atTop (𝓝 (f x)):= fun x => by
    refine (hg_lim x (Set.mem_univ x)).congr' ?_
    obtain ⟨N,hN⟩:= exists_nat_gt ‖x‖
    filter_upwards [Filter.eventually_ge_atTop N] with m hm
    have hx : x ∈ ball (0 : Space n) ((m : ℝ) + 1):= by
      rw [mem_ball,dist_zero_right]
      have : (N : ℝ) ≤ (m : ℝ):= Nat.cast_le.mpr hm
      linarith
    simp [s,SimpleFunc.piecewise_apply,hx]
  have hF_lim : ∀ ξ : Space n,Tendsto (fun m => 𝓕 (fun y => s m y) ξ) atTop (𝓝 (𝓕 (f : Space n → ℂ) ξ)):= fun ξ => by
    simp_rw [fourier_eq]
    refine tendsto_integral_of_dominated_convergence (fun y => 2 * ‖f y‖) ?_ (f.integrable.norm.const_mul 2) ?_ ?_
    · intro m
      have heq : (fun y : Space n => 𝐞 (-inner ℝ y ξ) • s m y) =
          fun y => (𝐞 (-inner ℝ y ξ) : ℂ) * s m y:= funext fun y => by rw [smul_def,smul_eq_mul]
      rw [heq]
      exact ((continuous_subtype_val.comp (continuous_fourierChar.comp (continuous_neg.comp
        (continuous_id.inner continuous_const)))).measurable.mul (s m).measurable).aestronglyMeasurable
    · intro m
      refine Eventually.of_forall fun y => ?_
      rw [smul_def,smul_eq_mul,norm_mul,norm_coe,one_mul]
      exact hs_bd m y
    · refine Eventually.of_forall fun y => ?_
      exact tendsto_const_nhds.smul (hs_lim y)
  have hF_bd : ∀ (m : ℕ) (ξ : Space n), ‖𝓕 (fun y => s m y) ξ‖ ≤ 2 * ∫ y : Space n, ‖f y‖ := fun m ξ => by
    rw [fourier_eq]
    calc ‖∫ y : Space n, 𝐞 (-inner ℝ y ξ) • s m y‖
        ≤ ∫ y : Space n, ‖𝐞 (-inner ℝ y ξ) • s m y‖ := norm_integral_le_integral_norm _
      _ ≤ ∫ y : Space n,2 * ‖f y‖ := integral_mono_of_nonneg (Eventually.of_forall fun _ => norm_nonneg _)
          (f.integrable.norm.const_mul 2) (Eventually.of_forall fun y => by
            dsimp only
            rw [smul_def,smul_eq_mul,norm_mul,norm_coe,one_mul]
            exact hs_bd m y)
      _ = 2 * ∫ y : Space n, ‖f y‖ := integral_const_mul _ _
  have hmoll_lim : ∀ (t : {t : ℝ // 0 < t}) (x : Space n),
      Tendsto (fun m => P3B.q_60 n (α : ℂ) δ t.val (fun y => s m y) x)
        atTop (𝓝 (P3B.q_60 n (α : ℂ) δ t.val f x)):= fun t x => by
    unfold P3B.q_60
    let Bξ : ℝ:= (‖((α : ℂ) + (n : ℂ) / 2) - 1 / 2‖ / (((α : ℂ) + (n : ℂ) / 2).re - 1 / 2)) *
      (2 * ∫ y : Space n, ‖f y‖)
    refine tendsto_integral_of_dominated_convergence (fun ξ => Bξ * exp (-(π * δ ^ 2 * ‖ξ‖ ^ 2))) ?_
      (hgauss_int.const_mul Bξ) ?_ ?_
    · intro m
      have hc : Continuous (fun r : ℝ => P1.q_9 ((α : ℂ) + (n : ℂ) / 2) r):= continuous_iff_continuousAt.mpr fun r =>
        (P1.q_19 (by linarith) r).continuousAt
      have hs_int : Integrable (fun y => s m y) volume :=
        (f.integrable.norm.const_mul 2).mono' (s m).measurable.aestronglyMeasurable (Eventually.of_forall (hs_bd m))
      have hFs : Continuous (𝓕 (fun y => s m y)) :=
        VectorFourier.fourierIntegral_continuous continuous_fourierChar (continuous_inner (𝕜 := ℝ)) hs_int
      exact ((continuous_fourierChar.comp (continuous_id.inner continuous_const)).smul
        (((hc.comp (continuous_const.mul continuous_norm)).mul (continuous_ofReal.comp (by fun_prop))).mul hFs)).aestronglyMeasurable
    · intro m
      refine Eventually.of_forall fun ξ => ?_
      rw [smul_def,smul_eq_mul,norm_mul,norm_coe,one_mul,norm_mul,norm_mul,
        norm_real,norm_eq_abs,abs_of_pos (exp_pos _)]
      have h1:= P1.q_18 hre_α (t.val * ‖ξ‖)
      have h2:= hF_bd m ξ
      have h3 : 0 ≤ ‖((α : ℂ) + (n : ℂ) / 2) - 1 / 2‖ / (((α : ℂ) + (n : ℂ) / 2).re - 1 / 2) :=
        div_nonneg (norm_nonneg _) (by linarith)
      have h4:= exp_pos (-(π * δ ^ 2 * ‖ξ‖ ^ 2))
      calc _ ≤ (‖((α : ℂ) + (n : ℂ) / 2) - 1 / 2‖ / (((α : ℂ) + (n : ℂ) / 2).re - 1 / 2)) *
            exp (-(π * δ ^ 2 * ‖ξ‖ ^ 2)) * (2 * ∫ y : Space n, ‖f y‖):= by gcongr
        _ = Bξ * exp (-(π * δ ^ 2 * ‖ξ‖ ^ 2)):= by dsimp [Bξ]; ring
    · refine Eventually.of_forall fun ξ => ?_
      exact tendsto_const_nhds.smul (tendsto_const_nhds.mul (hF_lim ξ))
  have hm_le : ∀ m : ℕ,
      ∫⁻ x : Space n,(⨆ t ∈ T,ofReal ‖P3B.q_60 n (α : ℂ) δ t.val (fun y => s m y) x‖) ^ p ≤
        ofReal (M ^ p) * ∫⁻ x : Space n,ofReal (‖s m x‖ ^ p):= fun m => by
    obtain ⟨hfm,hfsub,hfdisj,hfdec⟩:= q_117 (s m) (hs_supp m)
    have hfin : ∀ v : {v : ℂ // v ∈ (s m).range.erase 0},volume (s m ⁻¹' {v.1}) < ⊤ := fun v =>
      lt_of_le_of_lt (measure_mono (hfsub v)) measure_ball_lt_top
    have h1:= hSimple δ hδ T (fun v : {v : ℂ // v ∈ (s m).range.erase 0} => v.1)
      (fun v : {v : ℂ // v ∈ (s m).range.erase 0} => s m ⁻¹' {v.1}) hfm hfin hfdisj
    have hfun : (fun y => ∑ v : {v : ℂ // v ∈ (s m).range.erase 0},
        v.1 * (s m ⁻¹' {v.1}).indicator (fun _ => (1 : ℂ)) y) = fun y => s m y:= funext fun y => (hfdec y).symm
    rwa [hfun] at h1
  have hRHS_lim : Tendsto (fun m : ℕ => ∫⁻ x : Space n,ofReal (‖s m x‖ ^ p))
      atTop (𝓝 (∫⁻ x : Space n,ofReal (‖f x‖ ^ p))):= by
    have hf_Lp_int : Integrable (fun x : Space n => ‖f x‖ ^ p) volume:= by
      obtain ⟨Cf,hCf⟩:= f.decay' 0 0
      let B : ℝ:= max Cf 0
      have hB : ∀ x : Space n, ‖f x‖ ≤ B:= fun x => by
        have hx:= hCf x
        simp only [pow_zero,one_mul,norm_iteratedFDeriv_zero] at hx
        exact le_trans hx (le_max_left _ _)
      refine (f.integrable.norm.const_mul (B ^ (p - 1))).mono'
        (f.continuous.norm.measurable.pow_const p).aestronglyMeasurable (Eventually.of_forall fun x => ?_)
      rw [norm_eq_abs,abs_of_nonneg (rpow_nonneg (norm_nonneg _) _)]
      by_cases hx0 : ‖f x‖ = 0
      · rw [hx0,zero_rpow hp0.ne',mul_zero]
      · have hpos : 0 < ‖f x‖ := lt_of_le_of_ne (norm_nonneg _) (Ne.symm hx0)
        calc ‖f x‖ ^ p = ‖f x‖ ^ (p - 1) * ‖f x‖ := by
              rw [rpow_sub hpos,rpow_one,div_mul_cancel₀ _ hpos.ne']
          _ ≤ B ^ (p - 1) * ‖f x‖ :=
              mul_le_mul_of_nonneg_right (rpow_le_rpow hpos.le (hB x) (by linarith)) hpos.le
    have hreal_lim : Tendsto (fun m : ℕ => ∫ x : Space n, ‖s m x‖ ^ p) atTop (𝓝 (∫ x : Space n, ‖f x‖ ^ p)):= by
      refine tendsto_integral_of_dominated_convergence (fun x => (2 : ℝ) ^ p * ‖f x‖ ^ p) ?_
        (hf_Lp_int.const_mul _) ?_ ?_
      · intro m; exact ((s m).measurable.norm.pow_const p).aestronglyMeasurable
      · intro m
        refine Eventually.of_forall fun x => ?_
        rw [norm_eq_abs,abs_of_nonneg (rpow_nonneg (norm_nonneg _) _),
          ← Real.mul_rpow zero_le_two (norm_nonneg _)]
        exact rpow_le_rpow (norm_nonneg _) (hs_bd m x) hp0.le
      · exact Eventually.of_forall fun x => ((hs_lim x).norm).rpow_const (Or.inr hp0.le)
    have heq_m : ∀ m : ℕ, ∫⁻ x : Space n,ofReal (‖s m x‖ ^ p) = ofReal (∫ x : Space n, ‖s m x‖ ^ p):= fun m => by
      have hint_m : Integrable (fun x : Space n => ‖s m x‖ ^ p) volume :=
        (hf_Lp_int.const_mul ((2 : ℝ) ^ p)).mono' ((s m).measurable.norm.pow_const p).aestronglyMeasurable
          (Eventually.of_forall fun x => by
            rw [norm_eq_abs,abs_of_nonneg (rpow_nonneg (norm_nonneg _) _),
              ← Real.mul_rpow zero_le_two (norm_nonneg _)]
            exact rpow_le_rpow (norm_nonneg _) (hs_bd m x) hp0.le)
      exact (ofReal_integral_eq_lintegral_ofReal hint_m (Eventually.of_forall fun _ => rpow_nonneg (norm_nonneg _) _)).symm
    have heq_f : ∫⁻ x : Space n,ofReal (‖f x‖ ^ p) = ofReal (∫ x : Space n, ‖f x‖ ^ p) :=
      (ofReal_integral_eq_lintegral_ofReal hf_Lp_int (Eventually.of_forall fun _ => rpow_nonneg (norm_nonneg _) _)).symm
    simp_rw [heq_m,heq_f]
    exact ENNReal.continuous_ofReal.continuousAt.tendsto.comp hreal_lim
  have hpt_lim : ∀ x : Space n,
      (⨆ t ∈ T,ofReal ‖P3B.q_60 n (α : ℂ) δ t.val f x‖) ^ p ≤
        liminf (fun m => (⨆ t ∈ T,ofReal ‖P3B.q_60 n (α : ℂ) δ t.val (fun y => s m y) x‖) ^ p) atTop:= by
    intro x
    rw [q_115 T (fun t => ofReal ‖P3B.q_60 n (α : ℂ) δ t.val f x‖) hp0]
    refine iSup₂_le fun t ht => ?_
    have hlim_t : Tendsto (fun m => ofReal ‖P3B.q_60 n (α : ℂ) δ t.val (fun y => s m y) x‖ ^ p)
        atTop (𝓝 (ofReal ‖P3B.q_60 n (α : ℂ) δ t.val f x‖ ^ p)) :=
      ((ENNReal.continuous_rpow_const.comp ENNReal.continuous_ofReal).continuousAt.tendsto).comp ((hmoll_lim t x).norm)
    rw [← hlim_t.liminf_eq]
    exact liminf_le_liminf (Eventually.of_forall fun m =>
      rpow_le_rpow (le_iSup₂ (f:= fun t' (_ : t' ∈ T) =>
        ofReal ‖P3B.q_60 n (α : ℂ) δ t'.val (fun y => s m y) x‖) t ht) hp0.le)
  have hmeas_m : ∀ m : ℕ,Measurable (fun x : Space n =>
      (⨆ t ∈ T,ofReal ‖P3B.q_60 n (α : ℂ) δ t.val (fun y => s m y) x‖) ^ p):= fun m =>
    Measurable.pow_const (q_114 fun t _ =>
      (ENNReal.continuous_ofReal.comp (P4A.q_92 (α : ℂ) δ t.val (fun y => s m y)).norm).measurable) p
  have hliminf_le : liminf (fun m => ∫⁻ x : Space n,
      (⨆ t ∈ T,ofReal ‖P3B.q_60 n (α : ℂ) δ t.val (fun y => s m y) x‖) ^ p) atTop ≤
      ofReal (M ^ p) * ∫⁻ x : Space n,ofReal (‖f x‖ ^ p):= by
    have hlim_rhs : Tendsto (fun m => ofReal (M ^ p) * ∫⁻ x : Space n,ofReal (‖s m x‖ ^ p))
        atTop (𝓝 (ofReal (M ^ p) * ∫⁻ x : Space n,ofReal (‖f x‖ ^ p))) :=
      ENNReal.Tendsto.const_mul hRHS_lim (Or.inr ofReal_ne_top)
    rw [← hlim_rhs.liminf_eq]
    exact liminf_le_liminf (Eventually.of_forall hm_le)
  exact (lintegral_mono hpt_lim).trans ((lintegral_liminf_le hmeas_m).trans hliminf_le)
lemma q_121 {n : ℕ} {α p M : ℝ} (hp1 : 1 < p)
    (hpole : ∀ j : ℕ, α + (n : ℝ) / 2 ≠ -(j : ℝ))
    (hre_α : 1 / 2 < ((α : ℂ) + (n : ℂ) / 2).re)
    (f : SchwartzMap (Space n) ℂ)
    (hSchwartz_moll : ∀ (δ : ℝ),0 < δ → ∀ (T : Finset {t : ℝ // 0 < t}),
      ∫⁻ x : Space n,(⨆ t ∈ T,ofReal ‖P3B.q_60 n (α : ℂ) δ t.val f x‖) ^ p ≤
        ofReal (M ^ p) * ∫⁻ x : Space n,ofReal (‖f x‖ ^ p))
    (T : Finset {t : ℝ // 0 < t}) :
    ∫⁻ x : Space n,(⨆ t ∈ T,ofReal ‖q_113 α t.val f x‖) ^ p ≤
      ofReal (M ^ p) * ∫⁻ x : Space n,ofReal (‖f x‖ ^ p):= by
  have hp0 : 0 < p:= by linarith
  have hcSph_eq : ∀ r : ℝ,P1.q_9 ((α : ℂ) + (n : ℂ) / 2) r =
      (q_112 n α r : ℂ):= fun r => by
    have hcast : ((α : ℂ) + (n : ℂ) / 2) = ((α + (n : ℝ) / 2 : ℝ) : ℂ):= by push_cast; rfl
    rw [hcast,P1.q_12 (fun j => by intro h; exact hpole j (by linarith))]
    rfl
  have hδ_lim : ∀ (t : {t : ℝ // 0 < t}) (x : Space n),
      Tendsto (fun k : ℕ => P3B.q_60 n (α : ℂ) (1 / ((k : ℝ) + 1)) t.val f x)
        atTop (𝓝 (q_113 α t.val f x)):= fun t x => by
    unfold P3B.q_60 q_113
    rw [Real.fourierInv_eq]
    let B0 : ℝ:= ‖((α : ℂ) + (n : ℂ) / 2) - 1 / 2‖ / (((α : ℂ) + (n : ℂ) / 2).re - 1 / 2)
    let Ff : SchwartzMap (Space n) ℂ:= 𝓕 f
    refine tendsto_integral_of_dominated_convergence (fun ξ => B0 * ‖Ff ξ‖) ?_ (Ff.integrable.norm.const_mul B0) ?_ ?_
    · intro k
      have hc : Continuous (fun r : ℝ => P1.q_9 ((α : ℂ) + (n : ℂ) / 2) r):= continuous_iff_continuousAt.mpr fun r =>
        (P1.q_19 (by linarith) r).continuousAt
      exact ((continuous_fourierChar.comp (continuous_id.inner continuous_const)).smul
        (((hc.comp (continuous_const.mul continuous_norm)).mul
          (continuous_ofReal.comp (by fun_prop))).mul Ff.continuous)).aestronglyMeasurable
    · intro k
      refine Eventually.of_forall fun ξ => ?_
      rw [smul_def,smul_eq_mul,norm_mul,norm_coe,one_mul,norm_mul,norm_mul,
        norm_real,norm_eq_abs,abs_of_pos (exp_pos _)]
      have h1:= P1.q_18 hre_α (t.val * ‖ξ‖)
      have h2 : exp (-(π * (1 / ((k : ℝ) + 1)) ^ 2 * ‖ξ‖ ^ 2)) ≤ 1 :=
        exp_le_one_iff.mpr (neg_nonpos.mpr (by positivity))
      have hFf_eq : (𝓕 (f : Space n → ℂ)) ξ = Ff ξ := by dsimp [Ff]; rw [SchwartzMap.fourier_coe]
      rw [hFf_eq]
      calc _ ≤ B0 * 1 * ‖Ff ξ‖ := by
            have : 0 ≤ B0:= div_nonneg (norm_nonneg _) (by linarith)
            gcongr
        _ = B0 * ‖Ff ξ‖ := by rw [mul_one]
    · refine Eventually.of_forall fun ξ => ?_
      rw [← hcSph_eq (t.val * ‖ξ‖)]
      have hexp1 : Tendsto (fun k : ℕ => ((exp (-(π * (1 / ((k : ℝ) + 1)) ^ 2 * ‖ξ‖ ^ 2)) : ℝ) : ℂ))
          atTop (𝓝 (1 : ℂ)):= by
        have h0 : Tendsto (fun k : ℕ => -(π * (1 / ((k : ℝ) + 1)) ^ 2 * ‖ξ‖ ^ 2)) atTop (𝓝 (0 : ℝ)):= by
          have h0' := (((tendsto_one_div_add_atTop_nhds_zero_nat.pow 2).const_mul π).mul_const (‖ξ‖ ^ 2)).neg
          rwa [zero_pow two_ne_zero,mul_zero,zero_mul,neg_zero] at h0'
        have h1 : Tendsto (fun k : ℕ => exp (-(π * (1 / ((k : ℝ) + 1)) ^ 2 * ‖ξ‖ ^ 2))) atTop (𝓝 (1 : ℝ)):= by
          have h1' := (Real.continuous_exp.tendsto 0).comp h0
          rw [exp_zero] at h1'
          exact h1'
        have h2:= (continuous_ofReal.tendsto 1).comp h1
        rw [Complex.ofReal_one] at h2
        exact h2
      have hprod : Tendsto (fun k : ℕ =>
          P1.q_9 ((α : ℂ) + (n : ℂ) / 2) (t.val * ‖ξ‖) *
            ((exp (-(π * (1 / ((k : ℝ) + 1)) ^ 2 * ‖ξ‖ ^ 2)) : ℝ) : ℂ) *
            (𝓕 (f : Space n → ℂ)) ξ)
          atTop (𝓝 (P1.q_9 ((α : ℂ) + (n : ℂ) / 2) (t.val * ‖ξ‖) *
            (𝓕 (f : Space n → ℂ)) ξ)):= by
        have h:= ((tendsto_const_nhds (x:= P1.q_9 ((α : ℂ) + (n : ℂ) / 2) (t.val * ‖ξ‖))).mul hexp1).mul
          (tendsto_const_nhds (x:= (𝓕 (f : Space n → ℂ)) ξ))
        rw [mul_one] at h
        exact h
      exact (tendsto_const_nhds (x:= 𝐞 (inner ℝ ξ x))).smul hprod
  have hpt_lim : ∀ x : Space n,
      (⨆ t ∈ T,ofReal ‖q_113 α t.val f x‖) ^ p ≤
        liminf (fun k : ℕ => (⨆ t ∈ T,ofReal ‖P3B.q_60 n (α : ℂ) (1 / ((k : ℝ) + 1)) t.val f x‖) ^ p) atTop:= by
    intro x
    rw [q_115 T (fun t => ofReal ‖q_113 α t.val f x‖) hp0]
    refine iSup₂_le fun t ht => ?_
    have hlim_t : Tendsto (fun k : ℕ => ofReal ‖P3B.q_60 n (α : ℂ) (1 / ((k : ℝ) + 1)) t.val f x‖ ^ p)
        atTop (𝓝 (ofReal ‖q_113 α t.val f x‖ ^ p)) :=
      ((ENNReal.continuous_rpow_const.comp ENNReal.continuous_ofReal).continuousAt.tendsto).comp ((hδ_lim t x).norm)
    rw [← hlim_t.liminf_eq]
    exact liminf_le_liminf (Eventually.of_forall fun k =>
      rpow_le_rpow (le_iSup₂ (f:= fun t' (_ : t' ∈ T) =>
        ofReal ‖P3B.q_60 n (α : ℂ) (1 / ((k : ℝ) + 1)) t'.val f x‖) t ht) hp0.le)
  have hmeas_k : ∀ k : ℕ,Measurable (fun x : Space n =>
      (⨆ t ∈ T,ofReal ‖P3B.q_60 n (α : ℂ) (1 / ((k : ℝ) + 1)) t.val f x‖) ^ p):= fun k =>
    Measurable.pow_const (q_114 fun t _ =>
      (ENNReal.continuous_ofReal.comp
        (P4A.q_92 (α : ℂ) (1 / ((k : ℝ) + 1)) t.val (f : Space n → ℂ)).norm).measurable) p
  have hliminf_le : liminf (fun k : ℕ => ∫⁻ x : Space n,
      (⨆ t ∈ T,ofReal ‖P3B.q_60 n (α : ℂ) (1 / ((k : ℝ) + 1)) t.val f x‖) ^ p) atTop ≤
      ofReal (M ^ p) * ∫⁻ x : Space n,ofReal (‖f x‖ ^ p) :=
    liminf_le_of_frequently_le' (Eventually.of_forall fun k : ℕ => hSchwartz_moll (1 / ((k : ℝ) + 1)) (by positivity) T).frequently
  exact (lintegral_mono hpt_lim).trans ((lintegral_liminf_le hmeas_k).trans hliminf_le)
theorem q_122 (n : ℕ) (hn : 2 ≤ n) (α p : ℝ)
    (hp1 : 1 < p) (hp2 : p < 2) (hpole : ∀ j : ℕ, α + (n : ℝ) / 2 ≠ -(j : ℝ))
    (hα : 1 - (n : ℝ) + (n : ℝ) / p < α) :
    ∃ C : ℝ≥0, ∀ f : SchwartzMap (Space n) ℂ,
      (∫⁻ x : Space n,(⨆ t : {t : ℝ // 0 < t ∧ t ≤ 1},
          ofReal ‖q_113 α t.val f x‖) ^ p) ≤
        (C : ℝ≥0∞) * ∫⁻ x : Space n,(ofReal ‖f x‖) ^ p:= by
  obtain ⟨M,hM,hSimple⟩:= q_119 n hn α p hp1 hp2 hα
  have hp0 : 0 < p:= by linarith
  have hre_α : 1 / 2 < ((α : ℂ) + (n : ℂ) / 2).re:= by
    have hn2 : (2 : ℝ) ≤ (n : ℝ):= by exact_mod_cast hn
    have h1 : 1 / 2 < 1 / p:= one_div_lt_one_div_of_lt hp0 hp2
    have h2 : (n : ℝ) / 2 < (n : ℝ) / p:= by
      rw [div_eq_mul_inv,div_eq_mul_inv]; exact mul_lt_mul_of_pos_left (by simpa [one_div] using h1) (by linarith)
    simp; linarith
  let C : ℝ≥0:= ⟨M ^ p,rpow_nonneg hM.le p⟩
  refine ⟨C,fun f => ?_⟩
  have hC_eq : (C : ℝ≥0∞) = ofReal (M ^ p):= by
    rw [ENNReal.ofReal_eq_coe_nnreal (rpow_nonneg hM.le p)]; rfl
  have hSchwartz_finset : ∀ (T : Finset {t : ℝ // 0 < t}),
      ∫⁻ x : Space n,(⨆ t ∈ T,ofReal ‖q_113 α t.val f x‖) ^ p ≤
        ofReal (M ^ p) * ∫⁻ x : Space n,ofReal (‖f x‖ ^ p) :=
    q_121 hp1 hpole hre_α f
      (fun δ hδ T => q_120 hp1 hM hre_α hSimple f hδ T)
  have hcont_t : ∀ x : Space n,Continuous (fun t : ℝ => q_113 α t f x):= fun x => by
    have hcSph_eq : ∀ r : ℝ,P1.q_9 ((α : ℂ) + (n : ℂ) / 2) r =
        (q_112 n α r : ℂ):= fun r => by
      have hcast : ((α : ℂ) + (n : ℂ) / 2) = ((α + (n : ℝ) / 2 : ℝ) : ℂ):= by push_cast; rfl
      rw [hcast,P1.q_12 (fun j => by intro h; exact hpole j (by linarith))]
      rfl
    have hc : Continuous (fun r : ℝ => P1.q_9 ((α : ℂ) + (n : ℂ) / 2) r):= continuous_iff_continuousAt.mpr fun r =>
      (P1.q_19 (by linarith) r).continuousAt
    let B0 : ℝ:= ‖((α : ℂ) + (n : ℂ) / 2) - 1 / 2‖ / (((α : ℂ) + (n : ℂ) / 2).re - 1 / 2)
    let Ff : SchwartzMap (Space n) ℂ:= 𝓕 f
    have hfun : (fun t : ℝ => q_113 α t f x) =
        fun t => ∫ ξ : Space n, 𝐞 (inner ℝ ξ x) • (P1.q_9 ((α : ℂ) + (n : ℂ) / 2) (t * ‖ξ‖) * Ff ξ):= by
      ext t; unfold q_113; rw [Real.fourierInv_eq]
      refine integral_congr_ae (Eventually.of_forall fun ξ => by dsimp only; rw [hcSph_eq]; rfl)
    rw [hfun]
    refine continuous_of_dominated (bound:= fun ξ => B0 * ‖Ff ξ‖) ?_ ?_ (Ff.integrable.norm.const_mul B0) ?_
    · intro t
      exact ((continuous_fourierChar.comp (continuous_id.inner continuous_const)).smul
        ((hc.comp (continuous_const.mul continuous_norm)).mul Ff.continuous)).aestronglyMeasurable
    · intro t
      refine Eventually.of_forall fun ξ => ?_
      rw [smul_def,smul_eq_mul,norm_mul,norm_coe,one_mul,norm_mul]
      exact mul_le_mul_of_nonneg_right (P1.q_18 hre_α (t * ‖ξ‖)) (norm_nonneg _)
    · refine Eventually.of_forall fun ξ => ?_
      exact continuous_const.smul ((hc.comp (continuous_id.mul continuous_const)).mul continuous_const)
  let Q01:= {q : ℚ // 0 < q ∧ q ≤ 1}
  have hQ01_ne : Nonempty Q01:= ⟨⟨1,zero_lt_one,le_rfl⟩⟩
  obtain ⟨enum,henum⟩:= exists_surjective_nat Q01
  let qpos : ℕ → {t : ℝ // 0 < t}:= fun k => ⟨((enum k).1 : ℝ),Rat.cast_pos.mpr (enum k).2.1⟩
  let TN : ℕ → Finset {t : ℝ // 0 < t}:= fun N => (Finset.range (N + 1)).image qpos
  have hsup_eq : ∀ x : Space n,
      (⨆ t : {t : ℝ // 0 < t ∧ t ≤ 1},ofReal ‖q_113 α t.val f x‖) ^ p =
        ⨆ N : ℕ,(⨆ t ∈ TN N,ofReal ‖q_113 α t.val f x‖) ^ p:= by
    intro x
    have hsup1 : (⨆ t : {t : ℝ // 0 < t ∧ t ≤ 1},ofReal ‖q_113 α t.val f x‖) =
        ⨆ N : ℕ, ⨆ t ∈ TN N,ofReal ‖q_113 α t.val f x‖ := by
      apply le_antisymm
      · refine iSup_le fun ⟨t,ht0,ht1⟩ => ?_
        have hseq_q : ∀ k : ℕ, ∃ q : Q01, |(q.1 : ℝ) - t| < 1 / ((k : ℝ) + 1):= fun k => by
          let a : ℝ:= max (t / 2) (t - 1 / ((k : ℝ) + 1))
          have ha_lt : a < t:= max_lt (by linarith) (by linarith [show (0 : ℝ) < 1 / ((k : ℝ) + 1) by positivity])
          obtain ⟨q,hqa,hqt⟩:= exists_rat_btwn ha_lt
          have hq0 : (0 : ℚ) < q:= by
            have : (0 : ℝ) < (q : ℝ):= lt_trans (lt_of_lt_of_le (by linarith) (le_max_left _ _)) hqa
            exact_mod_cast this
          have hq1 : q ≤ 1:= by
            have : (q : ℝ) ≤ (1 : ℝ):= hqt.le.trans ht1
            exact_mod_cast this
          refine ⟨⟨q,hq0,hq1⟩, ?_⟩
          rw [abs_lt]
          have ha2 : t - 1 / ((k : ℝ) + 1) < (q : ℝ):= lt_of_le_of_lt (le_max_right _ _) hqa
          exact ⟨by linarith,by linarith [show (0 : ℝ) < 1 / ((k : ℝ) + 1) by positivity]⟩
        choose qk hqk using hseq_q
        have htend_q : Tendsto (fun k : ℕ => ((qk k).1 : ℝ)) atTop (𝓝 t):= by
          rw [Metric.tendsto_atTop]
          intro ε hε
          obtain ⟨K,hK⟩:= exists_nat_gt (1 / ε)
          refine ⟨K,fun k hk => ?_⟩
          rw [Real.dist_eq]
          refine lt_trans (hqk k) ?_
          have h1 : 1 / ε < (k : ℝ) + 1:= lt_of_lt_of_le hK (by exact_mod_cast (by omega : K ≤ k + 1))
          rw [div_lt_iff₀ (by positivity)]
          have:= (div_lt_iff₀ hε).mp h1
          linarith
        have htend_val : Tendsto (fun k : ℕ => ofReal ‖q_113 α ((qk k).1 : ℝ) f x‖)
            atTop (𝓝 (ofReal ‖q_113 α t f x‖)) :=
          (ENNReal.continuous_ofReal.comp (hcont_t x).norm).continuousAt.tendsto.comp htend_q
        refine le_of_tendsto htend_val (Eventually.of_forall fun k => ?_)
        obtain ⟨N,hN⟩:= henum (qk k)
        refine le_iSup_of_le N ?_
        have hmem : qpos N ∈ TN N:= Finset.mem_image.mpr ⟨N,Finset.mem_range.mpr (Nat.lt_succ_self N),rfl⟩
        have hval : (qpos N).val = ((qk k).1 : ℝ):= by dsimp [qpos]; rw [hN]
        rw [← hval]
        exact le_iSup₂ (f:= fun s (_ : s ∈ TN N) => ofReal ‖q_113 α s.val f x‖) (qpos N) hmem
      · refine iSup_le fun N => iSup₂_le fun s hs => ?_
        obtain ⟨k,_,rfl⟩:= Finset.mem_image.mp hs
        exact le_iSup (fun t : {t : ℝ // 0 < t ∧ t ≤ 1} =>
          ofReal ‖q_113 α t.val f x‖)
          ⟨(qpos k).val,(qpos k).2,by dsimp [qpos]; exact_mod_cast (enum k).2.2⟩
    rw [hsup1]
    exact (ENNReal.orderIsoRpow p hp0).map_iSup (fun N : ℕ =>
      ⨆ t ∈ TN N,ofReal ‖q_113 α t.val f x‖)
  have hmeas_N : ∀ N : ℕ,Measurable (fun x : Space n =>
      (⨆ t ∈ TN N,ofReal ‖q_113 α t.val f x‖) ^ p):= fun N =>
    Measurable.pow_const (q_114 fun t _ =>
      (ENNReal.continuous_ofReal.comp (P4A.q_91 _).norm).measurable) p
  have hmono_N : Monotone (fun N : ℕ => fun x : Space n =>
      (⨆ t ∈ TN N,ofReal ‖q_113 α t.val f x‖) ^ p):= fun N₁ N₂ hN x => by
    refine rpow_le_rpow (iSup₂_le fun t ht => ?_) hp0.le
    have hsub : TN N₁ ⊆ TN N₂ := Finset.image_subset_image (Finset.range_mono (Nat.succ_le_succ hN))
    exact le_iSup₂ (f:= fun s (_ : s ∈ TN N₂) => ofReal ‖q_113 α s.val f x‖) t (hsub ht)
  have hRHS_eq : ∫⁻ x : Space n,ofReal (‖f x‖ ^ p) = ∫⁻ x : Space n,(ofReal ‖f x‖) ^ p :=
    lintegral_congr fun x => (ofReal_rpow_of_nonneg (norm_nonneg _) hp0.le).symm
  calc ∫⁻ x : Space n,(⨆ t : {t : ℝ // 0 < t ∧ t ≤ 1},
          ofReal ‖q_113 α t.val f x‖) ^ p
      = ∫⁻ x : Space n, ⨆ N : ℕ,(⨆ t ∈ TN N,ofReal ‖q_113 α t.val f x‖) ^ p :=
        lintegral_congr hsup_eq
    _ = ⨆ N : ℕ, ∫⁻ x : Space n,(⨆ t ∈ TN N,ofReal ‖q_113 α t.val f x‖) ^ p :=
        lintegral_iSup hmeas_N hmono_N
    _ ≤ ofReal (M ^ p) * ∫⁻ x : Space n,ofReal (‖f x‖ ^ p) :=
        iSup_le fun N => hSchwartz_finset (TN N)
    _ = (C : ℝ≥0∞) * ∫⁻ x : Space n,(ofReal ‖f x‖) ^ p:= by rw [hC_eq,hRHS_eq]
end P4B
theorem OMA.solution : OMA.R_arxiv_2611_05154_R1.H2 :=
  fun n α p hn hp1 hp2 hpole hα =>
    P4B.q_122 n hn α p hp1 hp2 hpole hα

