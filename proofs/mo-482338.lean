import OMAStatements.S_mo_482338

open GenContFract Filter Finset
open scoped BigOperators Topology
namespace OMA.Inverted

lemma not_term {x : ℝ} (hx : Irrational x) (j : ℕ) : ¬(GenContFract.of x).TerminatedAt j := by
  intro h
  obtain ⟨r, hr⟩ := (GenContFract.terminates_iff_rat x).mp ⟨j,h⟩
  exact hx ⟨r,hr.symm⟩

lemma int_aux (x : ℝ) (hx : Irrational x) (n : ℕ) :
    ∃ a b : ℤ, ((GenContFract.of x).contsAux n).a = a ∧ ((GenContFract.of x).contsAux n).b = b := by
  induction n using Nat.strong_induction_on with
  | h n ih =>
    rcases n with _ | _ | n
    · exact ⟨1,0,by simp,by simp⟩
    · exact ⟨⌊x⌋,1,by simp,by simp⟩
    · obtain ⟨p,hp⟩ := Option.ne_none_iff_exists'.mp (not_term hx n)
      obtain ⟨ha,b,hb⟩ := of_partNum_eq_one_and_exists_int_partDen_eq hp
      obtain ⟨a₀,b₀,ha₀,hb₀⟩ := ih n (by omega)
      obtain ⟨a₁,b₁,ha₁,hb₁⟩ := ih (n+1) (by omega)
      refine ⟨b*a₁+a₀,b*b₁+b₀,?_⟩
      rw [show n+1+1 = n+2 by omega, contsAux_recurrence hp rfl rfl]
      simp [ha,hb,ha₀,hb₀,ha₁,hb₁]

noncomputable def pn (x : ℝ) (j : ℕ) : ℤ := ⌊(GenContFract.of x).nums j⌋
noncomputable def qn (x : ℝ) (j : ℕ) : ℕ := ⌊(GenContFract.of x).dens j⌋₊

lemma pn_cast {x : ℝ} (hx : Irrational x) (j : ℕ) :
    (pn x j : ℝ) = (GenContFract.of x).nums j := by
  obtain ⟨a,b,ha,hb⟩ := int_aux x hx (j+1)
  change (⌊((GenContFract.of x).contsAux (j+1)).a⌋ : ℝ) = _
  rw [num_eq_conts_a,nth_cont_eq_succ_nth_contAux,ha,Int.floor_intCast]

lemma qn_cast {x : ℝ} (hx : Irrational x) (j : ℕ) :
    (qn x j : ℝ) = (GenContFract.of x).dens j := by
  obtain ⟨a,b,ha,hb⟩ := int_aux x hx (j+1)
  have h : 0 ≤ b := by exact_mod_cast hb ▸ (zero_le_of_contsAux_b (v:=x) (n:=j+1))
  unfold qn
  rw [den_eq_conts_b,nth_cont_eq_succ_nth_contAux,hb, ← Int.toNat_of_nonneg h, Int.cast_natCast, Nat.floor_natCast]

lemma qn_pos {x : ℝ} (hx : Irrational x) (j : ℕ) : 0 < qn x j := by
  have h := succ_nth_fib_le_of_nth_den (v:=x) (n:=j) (Or.inr (not_term hx _))
  rw [← qn_cast hx] at h
  exact (Nat.fib_pos.mpr (Nat.succ_pos j)).trans_le (by exact_mod_cast h)

lemma qn_mono {x : ℝ} (hx : Irrational x) : Monotone (qn x) := by
  apply monotone_nat_of_le_succ
  intro j
  exact_mod_cast (by simpa only [← qn_cast hx] using (of_den_mono (v:=x) (n:=j)) : (qn x j : ℝ) ≤ (qn x (j+1) : ℝ))

lemma qn_step {x : ℝ} (hx : Irrational x) (j : ℕ) : qn x (j+1) + qn x j ≤ qn x (j+2) := by
  obtain ⟨p,hp⟩ := Option.ne_none_iff_exists'.mp (not_term hx (j+1))
  have ha := (of_partNum_eq_one_and_exists_int_partDen_eq hp).1
  have hb := of_one_le_get?_partDen (partDen_eq_s_b hp)
  have he : (GenContFract.of x).dens (j+2) = (GenContFract.of x).dens (j+1) * p.b + (GenContFract.of x).dens j := by
    simp only [den_eq_conts_b,nth_cont_eq_succ_nth_contAux]
    rw [contsAux_recurrence hp rfl rfl]
    simp [ha, mul_comm]
  have hr : (qn x (j+1) : ℝ) + qn x j ≤ qn x (j+2) := by
    simp only [qn_cast hx, he]
    have hm := mul_le_mul_of_nonneg_left hb (zero_le_of_den (v:=x) (n:=j+1))
    linarith
  exact_mod_cast hr

lemma qn_bound {x : ℝ} (hx : Irrational x) (j : ℕ) : j+1 ≤ 2 * qn x j := by
  induction j using Nat.strong_induction_on with
  | h j ih =>
    rcases j with _ | _ | j
    · have := qn_pos hx 0; omega
    · exact Nat.mul_le_mul_left 2 (qn_pos hx 1)
    · have h := ih (j+1) (by omega)
      have h' := qn_step hx j
      have h'' := qn_pos hx j
      change j+2+1 ≤ 2 * qn x (j+2)
      omega

noncomputable def delta (x : ℝ) (j : ℕ) : ℝ := (qn x j : ℝ) * x - pn x j

lemma cf_error {x : ℝ} (hx : Irrational x) (j : ℕ) :
    ∃ t : ℝ, 0 ≤ t ∧ t ≤ 1 ∧
      delta x j = (-1 : ℝ)^j / (qn x (j+1) + t * qn x j) := by
  obtain ⟨gp,hgp⟩ := Option.ne_none_iff_exists'.mp (not_term hx j)
  obtain ⟨s,hs,hb⟩ := IntFractPair.exists_succ_get?_stream_of_gcf_of_get?_eq_some hgp
  obtain ⟨r,hr,hr0,hrs⟩ := IntFractPair.succ_nth_stream_eq_some_iff.mp hs
  have hdiff : r.fr⁻¹ = gp.b + s.fr := by
    rw [← hb, ← hrs]
    change _ = (⌊r.fr⁻¹⌋ : ℝ) + (r.fr⁻¹ - ⌊r.fr⁻¹⌋)
    ring
  have ha := (of_partNum_eq_one_and_exists_int_partDen_eq hgp).1
  have hn : (GenContFract.of x).dens (j+1) = gp.b * (GenContFract.of x).dens j + ((GenContFract.of x).contsAux j).b := by
    simp [den_eq_conts_b,nth_cont_eq_succ_nth_contAux,contsAux_recurrence hgp rfl rfl,ha]
  have ht := IntFractPair.nth_stream_fr_nonneg_lt_one hs
  refine ⟨s.fr,ht.1,ht.2.le,?_⟩
  have h := sub_convs_eq hr
  dsimp only at h
  rw [if_neg hr0, ← nth_cont_eq_succ_nth_contAux, ← den_eq_conts_b, hdiff] at h
  rw [show (gp.b + s.fr) * (GenContFract.of x).dens j + ((GenContFract.of x).contsAux j).b =
    (GenContFract.of x).dens (j+1) + s.fr * (GenContFract.of x).dens j by rw [hn]; ring] at h
  rw [conv_eq_num_div_den, ← pn_cast hx, ← qn_cast hx, ← qn_cast hx] at h
  have hq : (0 : ℝ) < qn x j := by exact_mod_cast qn_pos hx j
  have hq' : (0 : ℝ) < qn x (j+1) := by exact_mod_cast qn_pos hx (j+1)
  have hp : (0 : ℝ) < qn x (j+1) + s.fr * qn x j := add_pos_of_pos_of_nonneg hq' (mul_nonneg ht.1 hq.le)
  unfold delta
  calc
    (qn x j : ℝ) * x - pn x j = qn x j * (x - pn x j / (qn x j : ℝ)) := by field_simp
    _ = _ := by rw [h]; field_simp

lemma det_cast {x : ℝ} (hx : Irrational x) (j : ℕ) :
    pn x j * (qn x (j+1) : ℤ) - (qn x j : ℤ) * pn x (j+1) = (-1 : ℤ)^(j+1) := by
  have h := (SimpContFract.of x).determinant (not_term hx j)
  change (GenContFract.of x).nums j * (GenContFract.of x).dens (j+1) -
    (GenContFract.of x).dens j * (GenContFract.of x).nums (j+1) = _ at h
  rw [← pn_cast hx, ← qn_cast hx, ← pn_cast hx, ← qn_cast hx] at h
  exact_mod_cast h

lemma multiple {x : ℝ} (hx : Irrational x) {n : ℕ} (hn : 0<n) {m : ℤ}
    (h : 2 * (n : ℝ) * |(n : ℝ)*x - m| < 1) :
    ∃ j k : ℕ, 0<k ∧ n = k * qn x j ∧ m = (k : ℤ) * pn x j := by
  let r := Rat.divInt m (n : ℤ)
  have hnR : (0 : ℝ) < n := by exact_mod_cast hn
  have hd : r.den ≤ n := by
    have hv : (r.den : ℤ) ∣ (n : ℤ) := Rat.den_dvd _ _
    exact Nat.le_of_dvd hn (by exact_mod_cast hv)
  have hcr : (r : ℝ) = (m : ℝ) / n := by
    change (↑(Rat.divInt m (n:ℤ)) : ℝ) = _
    rw [Rat.cast_divInt, Int.cast_natCast]
  have hL : |x - (r : ℝ)| < 1 / (2 * (r.den : ℝ)^2) := by
    have hden : (0 : ℝ) < r.den := by exact_mod_cast r.den_pos
    have hds : (r.den : ℝ) ≤ n := by exact_mod_cast hd
    rw [hcr, show x - (m : ℝ) / n = ((n : ℝ)*x-m)/n by field_simp, abs_div, abs_of_pos hnR]
    calc
      _ < 1 / (2 * (n : ℝ)^2) := by
        apply (div_lt_iff₀ hnR).mpr
        have hh := (lt_div_iff₀ (by positivity : (0:ℝ)<2*n)).mpr (by simpa [mul_comm] using h)
        convert hh using 1 <;> field_simp
      _ ≤ _ := by gcongr
  obtain ⟨j,hj⟩ := Real.exists_convs_eq_rat hL
  rw [conv_eq_num_div_den, ← pn_cast hx, ← qn_cast hx, hcr] at hj
  have hq : (0 : ℝ) < qn x j := by exact_mod_cast qn_pos hx j
  have hc : pn x j * (n : ℤ) = m * (qn x j : ℤ) := by exact_mod_cast (div_eq_div_iff hq.ne' hnR.ne').mp hj
  let s : ℤ := (-1 : ℤ)^(j+1)
  let a : ℤ := m * (qn x (j+1) : ℤ) - (n : ℤ) * pn x (j+1)
  have hs : s*s = 1 := by dsimp [s]; rw [← mul_pow]; simp
  have hd' : (qn x j : ℤ) * a = (n : ℤ)*s := by
    dsimp [a,s]
    rw [← det_cast hx j]
    linear_combination -(qn x (j+1) : ℤ) * hc
  have hn' : (n : ℤ) = (s*a) * (qn x j : ℤ) := by
    calc
      (n : ℤ) = s*((n : ℤ)*s) := by linear_combination -(n : ℤ)*hs
      _ = _ := by rw [← hd']; ring
  have hp : 0 < s*a := by
    have hnp : (0 : ℤ) < n := by exact_mod_cast hn
    have hqp : (0 : ℤ) < qn x j := by exact_mod_cast qn_pos hx j
    by_contra! hneg
    exact (not_lt_of_ge (mul_nonpos_of_nonpos_of_nonneg hneg hqp.le)) (hn' ▸ hnp)
  let k := (s*a).toNat
  have hk : (k : ℤ) = s*a := Int.toNat_of_nonneg hp.le
  rw [← hk] at hn'
  have hm : m = (k : ℤ)*pn x j := by
    apply mul_right_cancel₀ (by exact_mod_cast hq.ne' : (qn x j : ℤ) ≠ 0)
    rw [← hc, hn']; ring
  exact ⟨j,k,by exact_mod_cast (hk.symm ▸ hp),by exact_mod_cast hn',hm⟩

noncomputable def sg (m : ℤ) : ℝ := (-1 : ℝ)^m
lemma sg_abs (m : ℤ) : |sg m| = 1 := by simp [sg, abs_zpow]
lemma sg_ne (m : ℤ) : sg m ≠ 0 := by unfold sg; positivity
lemma sg_sq (m : ℤ) : sg m * sg m = 1 := by
  have h := congrArg (fun a : ℝ => a ^ 2) (sg_abs m)
  simpa [sq_abs,pow_two] using h

noncomputable def four (x : ℝ) (n : ℕ) : ℝ := 1 / ((n : ℝ)^3 * Real.sin ((n : ℝ)*Real.pi*x))
noncomputable def near (x : ℝ) (n : ℕ) : ℤ := round ((n:ℝ)*x)
noncomputable def res (x : ℝ) (n : ℕ) : ℝ := (n:ℝ)*x - near x n
noncomputable abbrev fine (x : ℝ) (n : ℕ) : Prop := 2 * (n:ℝ) * |res x n| < 1
noncomputable def linearized (x : ℝ) (n : ℕ) : ℝ :=
  if fine x n then sg (near x n) / ((n:ℝ)^3 * (Real.pi * res x n)) else 0

lemma residual_ne {x : ℝ} (hx : Irrational x) {n : ℕ} (hn : 0<n) (m : ℤ) : (n:ℝ)*x - m ≠ 0 := by
  intro h
  have hq : (0:ℝ) < n := by exact_mod_cast hn
  apply hx
  refine ⟨(m:ℚ)/(n:ℚ),?_⟩
  push_cast
  apply (div_eq_iff hq.ne').mpr
  linarith

lemma phase (x : ℝ) (n : ℕ) (m : ℤ) :
    Real.sin ((n:ℝ)*Real.pi*x) = sg m * Real.sin (Real.pi*((n:ℝ)*x-m)) := by
  rw [show (n:ℝ)*Real.pi*x = Real.pi*((n:ℝ)*x-m)+(m:ℝ)*Real.pi by ring]
  exact Real.sin_add_int_mul_pi _ _

lemma sine_ne {x : ℝ} (hx : Irrational x) {n : ℕ} (hn : 0<n) : Real.sin ((n:ℝ)*Real.pi*x) ≠ 0 := by
  intro h
  obtain ⟨m,hm⟩ := Real.sin_eq_zero_iff.mp h
  apply residual_ne hx hn m
  have hp := Real.pi_pos
  apply (mul_right_cancel₀ hp.ne' : (↑n*x-(m:ℝ))*Real.pi = 0*Real.pi → _)
  linear_combination -hm

lemma close_round {y : ℝ} {m : ℤ} (h : |y - (m : ℝ)| < 1/2) : round y = m := by
  rw [round_eq, Int.floor_eq_iff]
  constructor <;> linarith [(abs_lt.mp h).1, (abs_lt.mp h).2]

lemma power_sum (k : ℕ) (hk : 1 < k) : Summable (fun n : ℕ => 1 / (n : ℝ)^k) :=
  Real.summable_one_div_nat_pow.mpr hk

lemma recip_sin_error {y : ℝ} (h₁ : y ≠ 0) (h₂ : |y| ≤ Real.pi / 2) :
    |1 / Real.sin y - 1 / y| ≤ 1 := by
  have hp := Real.pi_pos
  have hpi : Real.pi < 4 := Real.pi_lt_four
  have hpos := abs_pos.mpr h₁
  have hlow := Real.mul_abs_le_abs_sin h₂
  have hlow' : |y| / 2 ≤ |Real.sin y| := by
    apply le_trans _ hlow
    have hh : (1/2 : ℝ) ≤ 2 / Real.pi := (le_div_iff₀ hp).2 (by linarith)
    simpa only [div_mul_eq_mul_div,one_mul] using mul_le_mul_of_nonneg_right hh hpos.le
  have hsin : Real.sin y ≠ 0 := abs_pos.mp (by linarith)
  have hc : |y - Real.sin y| ≤ |y|^3 / 6 := by
    rcases le_or_gt 0 y with hy | hy
    · rw [abs_of_nonneg hy, abs_of_nonneg (sub_nonneg.mpr (Real.sin_le hy))]
      linarith [Real.sin_ge_sub_cube hy]
    · rw [abs_of_neg hy, ← abs_neg (y - Real.sin y),
        show -(y-Real.sin y) = -y-Real.sin (-y) by rw [Real.sin_neg]; ring,
        abs_of_nonneg (sub_nonneg.mpr (Real.sin_le (by linarith : 0 ≤ -y)))]
      linarith [Real.sin_ge_sub_cube (by linarith : 0 ≤ -y)]
  rw [show 1 / Real.sin y - 1/y = (y - Real.sin y) / (Real.sin y * y) by field_simp, abs_div, abs_mul]
  apply (div_le_iff₀ (mul_pos (abs_pos.mpr hsin) hpos)).2
  rw [one_mul]
  refine hc.trans ?_
  calc
    |y|^3/6 ≤ (|y|/2)*|y| := by
      nlinarith [mul_nonneg (show 0 ≤ 3 - |y| by linarith) (sq_nonneg |y|)]
    _ ≤ _ := mul_le_mul_of_nonneg_right hlow' hpos.le

lemma linear_error_bound {x : ℝ} (hx : Irrational x) (n : ℕ) :
    |four x n - linearized x n| ≤ 1 / (n:ℝ)^2 := by
  by_cases hn : n = 0
  · subst n; simp [four,linearized]
  have hn' : 0 < n := Nat.pos_of_ne_zero hn
  have hnR : (0:ℝ)<n := by exact_mod_cast hn'
  have h1 : (1:ℝ)≤n := by exact_mod_cast hn'
  have hp := Real.pi_pos
  have ht : |res x n| ≤ 1/2 := abs_sub_round _
  have hangle : |Real.pi * res x n| ≤ Real.pi / 2 := by
    rw [abs_mul, abs_of_pos hp]
    linarith [mul_le_mul_of_nonneg_left ht hp.le]
  have hphase : Real.sin ((n:ℝ)*Real.pi*x) = sg (near x n) * Real.sin (Real.pi*res x n) := phase ..
  by_cases hf : fine x n
  · have hnz := mul_ne_zero hp.ne' (residual_ne hx hn' (near x n))
    have hsin : Real.sin (Real.pi * res x n) ≠ 0 := by
      intro hh
      exact sine_ne hx hn' (by simp [hphase,hh])
    have he : four x n - linearized x n = (sg (near x n) / (n:ℝ)^3) *
        (1 / Real.sin (Real.pi * res x n) - 1 / (Real.pi * res x n)) := by
      rw [four, linearized, if_pos hf, hphase]
      have hs := sg_sq (near x n)
      field_simp [sg_ne, hnR.ne', hsin, hnz]
      linear_combination Real.pi * (-hs)
    rw [he, abs_mul, abs_div, sg_abs, abs_of_pos (pow_pos hnR _)]
    calc
      _ ≤ (1 / (n:ℝ)^3) * 1 := by gcongr; exact recip_sin_error hnz hangle
      _ ≤ _ := by rw [mul_one]; gcongr; nlinarith [mul_nonneg (sub_nonneg.mpr h1) (sq_nonneg (n:ℝ))]
  · rw [linearized, if_neg hf, sub_zero, four, hphase, abs_div, abs_mul, abs_mul, sg_abs, one_mul, abs_one,
      abs_of_pos (pow_pos hnR _)]
    have hh := Real.mul_abs_le_abs_sin hangle
    rw [abs_mul, abs_of_pos hp,
      show 2 / Real.pi * (Real.pi * |res x n|) = 2 * |res x n| by field_simp] at hh
    have hf' : 1 ≤ 2 * (n:ℝ) * |res x n| := le_of_not_gt hf
    have hb : 1 ≤ (n:ℝ) * |Real.sin (Real.pi * res x n)| := by
      linarith [mul_le_mul_of_nonneg_left hh hnR.le]
    apply one_div_le_one_div_of_le (sq_pos_of_pos hnR)
    nlinarith [mul_le_mul_of_nonneg_left hb (sq_nonneg (n:ℝ))]

lemma linear_error {x : ℝ} (hx : Irrational x) : Summable (fun n => four x n - linearized x n) := by
  apply Summable.of_norm_bounded (power_sum 2 (by decide))
  simpa only [Real.norm_eq_abs] using linear_error_bound hx

noncomputable def wt (m : ℤ) : ℝ := if m % 2 = 0 then 1 else 7/8
noncomputable def kernel (m : ℤ) (k : ℕ) : ℝ := sg ((k : ℤ)*m) / (k:ℝ)^4
noncomputable def zz : ℝ := Real.pi^4/90
lemma zz_pos : 0 < zz := by unfold zz; positivity
lemma wt_bound (m : ℤ) : (7:ℝ)/8 ≤ wt m ∧ wt m ≤ 1 := by unfold wt; split <;> norm_num
lemma kernel_abs (m : ℤ) (k : ℕ) : |kernel m k| = 1/(k:ℝ)^4 := by
  rw [kernel,abs_div,sg_abs,abs_of_nonneg (by positivity : 0 ≤ (k:ℝ)^4)]
lemma kernel_summable (m : ℤ) : Summable (kernel m) := by
  apply Summable.of_norm_bounded (power_sum 4 (by decide))
  intro k
  rw [Real.norm_eq_abs, kernel_abs]

lemma kernel_sum (m : ℤ) : HasSum (kernel m) (zz * wt m * sg m) := by
  by_cases he : m % 2 = 0
  · have ev : Even m := Int.even_iff.mpr he
    have H : kernel m = (fun k : ℕ => 1/(k:ℝ)^4) := by
      funext k
      simp [kernel, sg, (ev.mul_left (k:ℤ)).neg_one_zpow]
    simpa [H, wt, he, zz, sg, ev.neg_one_zpow] using hasSum_zeta_four
  · have od : Odd m := Int.odd_iff.mpr (by omega)
    have two (k : ℕ) : 1 / ((2*k : ℕ) : ℝ)^4 = (1 / (k:ℝ)^4) / 16 := by
      push_cast
      rw [mul_pow]
      norm_num
      ring
    have i0 : Function.Injective (fun k : ℕ => 2*k) := by intro a b h; dsimp only at h; omega
    have i1 : Function.Injective (fun k : ℕ => 2*k+1) := by intro a b h; dsimp only at h; omega
    have h0 : Summable (fun k : ℕ => 1 / ((2*k : ℕ) : ℝ)^4) := (power_sum 4 (by decide)).comp_injective i0
    have h1 : Summable (fun k : ℕ => 1 / ((2*k+1 : ℕ) : ℝ)^4) := (power_sum 4 (by decide)).comp_injective i1
    have hs := tsum_even_add_odd (f := fun k : ℕ => 1/(k:ℝ)^4) h0 h1
    have heven : (∑' k : ℕ, 1 / ((2*k : ℕ) : ℝ)^4) = zz / 16 := by
      simp only [two, tsum_div_const, hasSum_zeta_four.tsum_eq, zz]
    have heq := tsum_even_add_odd (f := kernel m) ((kernel_summable m).comp_injective i0)
      ((kernel_summable m).comp_injective i1)
    have ke (k : ℕ) : kernel m (2*k) = 1 / ((2*k : ℕ) : ℝ)^4 := by
      have e : Even ((↑(2*k) : ℤ)*m) := by
        apply Even.mul_right
        exact Int.even_iff.mpr (by push_cast; omega)
      rw [kernel,sg,e.neg_one_zpow]
    have ko (k : ℕ) : kernel m (2*k+1) = -(1 / ((2*k+1 : ℕ) : ℝ)^4) := by
      have o : Odd ((↑(2*k+1) : ℤ)*m) := (Int.odd_iff.mpr (by push_cast; omega)).mul od
      rw [kernel,sg,o.neg_one_zpow,neg_div]
    simp only [ke,ko,tsum_neg] at heq
    rw [heven] at heq hs
    rw [hasSum_zeta_four.tsum_eq] at hs
    have H : (∑' k, kernel m k) = zz * wt m * sg m := by
      simp only [wt,if_neg he,sg,od.neg_one_zpow]
      unfold zz at *
      linarith
    exact H ▸ (kernel_summable m).hasSum

noncomputable def amp (x : ℝ) (j : ℕ) : ℝ := 1 / ((qn x j : ℝ)^3 * (Real.pi * delta x j))
noncomputable abbrev good (x : ℝ) (j k : ℕ) : Prop := 0 < k ∧ 2 * (k:ℝ)^2 * qn x j * |delta x j| < 1

lemma good_upper {x : ℝ} (hx : Irrational x) (j k : ℕ) (h : good x j k) : k * qn x j < qn x (j+1) := by
  obtain ⟨t,ht,ht',he⟩ := cf_error hx j
  have hq : (0 : ℝ) < qn x j := by exact_mod_cast qn_pos hx j
  have hq' : (0 : ℝ) < qn x (j+1) := by exact_mod_cast qn_pos hx (j+1)
  have hD : (0 : ℝ) < qn x (j+1) + t * qn x j := add_pos_of_pos_of_nonneg hq' (mul_nonneg ht hq.le)
  have hk : (1 : ℝ) ≤ k := by exact_mod_cast h.1
  have hh := h.2
  rw [he, abs_div, abs_neg_one_pow, abs_of_pos hD, ← mul_div_assoc] at hh
  have hm := (div_lt_iff₀ hD).mp hh
  have hmul : (k:ℝ) + 1 ≤ 2*(k:ℝ)^2 := by nlinarith [sq_nonneg ((k:ℝ)-1)]
  have hr : (k:ℝ) * qn x j < qn x (j+1) := by
    linarith [mul_le_mul_of_nonneg_right hmul hq.le, mul_le_mul_of_nonneg_right ht' hq.le]
  exact_mod_cast hr

lemma at_multiple {x : ℝ} (hx : Irrational x) (j k : ℕ) (h : good x j k) :
    fine x (k * qn x j) ∧ linearized x (k * qn x j) = amp x j * kernel (pn x j) k := by
  have hq : (0 : ℝ) < qn x j := by exact_mod_cast qn_pos hx j
  have hk : (1 : ℝ) ≤ k := by exact_mod_cast h.1
  have hk0 : (0 : ℝ)<k := by linarith
  have connection : (↑(k * qn x j) : ℝ) * x - ((↑k : ℤ) * pn x j : ℤ) = (k:ℝ) * delta x j := by
    push_cast
    unfold delta
    ring
  have hh : |(↑(k * qn x j) : ℝ) * x - ((↑k : ℤ) * pn x j : ℤ)| < 1/2 := by
    rw [connection,abs_mul,abs_of_pos hk0]
    have hN : (1:ℝ)≤ (k:ℝ)*qn x j := by exact_mod_cast Nat.mul_pos h.1 (qn_pos hx j)
    nlinarith [h.2, mul_nonneg (sub_nonneg.mpr hN) (mul_nonneg hk0.le (abs_nonneg (delta x j)))]
  have hm : near x (k * qn x j) = (k : ℤ) * pn x j := close_round hh
  have hr : res x (k * qn x j) = k * delta x j := by simpa only [res,hm] using connection
  have hf : fine x (k * qn x j) := by
    change 2 * (↑(k * qn x j) : ℝ) * |res x (k * qn x j)| < 1
    rw [hr,abs_mul,abs_of_pos hk0,Nat.cast_mul]
    nlinarith [h.2]
  refine ⟨hf,?_⟩
  rw [linearized,if_pos hf,hm,hr,amp,kernel,Nat.cast_mul,mul_pow,div_mul_div_comm,one_mul]
  apply congrArg (fun d : ℝ => sg ((k:ℤ)*pn x j)/d)
  ring

lemma row_bij {x : ℝ} (hx : Irrational x) (j N : ℕ) (hN : N ≤ qn x (j+1)) :
    (∑ n ∈ Ico (qn x j) N, linearized x n) =
      ∑ k ∈ (range N).filter (fun k => good x j k ∧ k * qn x j < N), amp x j * kernel (pn x j) k := by
  have hfilter : (∑ n ∈ (Ico (qn x j) N).filter (fine x), linearized x n) = ∑ n ∈ Ico (qn x j) N, linearized x n := by
    rw [sum_filter]
    apply sum_congr rfl
    intro n hn
    by_cases h : fine x n <;> simp [linearized,h]
  rw [← hfilter]
  symm
  apply sum_bij (fun k _ => k * qn x j)
  · intro k hk
    simp only [mem_filter, mem_range, mem_Ico] at hk ⊢
    refine ⟨⟨?_,hk.2.2⟩,(at_multiple hx j k hk.2.1).1⟩
    simpa using Nat.mul_le_mul_right (qn x j) hk.2.1.1
  · intro a ha b hb he
    exact Nat.eq_of_mul_eq_mul_right (qn_pos hx j) he
  · intro n hn
    simp only [mem_filter,mem_Ico] at hn
    have hp : 0 < n := (qn_pos hx j).trans_le hn.1.1
    obtain ⟨i,k,hk,hnk,hm⟩ := multiple hx hp hn.2
    have hg : good x i k := by
      refine ⟨hk,?_⟩
      have hh := hn.2
      change 2 * (n:ℝ) * |(n:ℝ)*x - near x n| < 1 at hh
      rw [hm, hnk, Nat.cast_mul, Int.cast_mul, Int.cast_natCast,
        show (k:ℝ) * qn x i * x - (k:ℝ) * pn x i = (k:ℝ)*delta x i by unfold delta; ring,
        abs_mul, abs_of_nonneg (Nat.cast_nonneg _)] at hh
      nlinarith
    have hiU : n < qn x (i+1) := hnk ▸ good_upper hx i k hg
    have hiL : qn x i ≤ n := hnk ▸ (by simpa using Nat.mul_le_mul_right (qn x i) hk : qn x i ≤ k * qn x i)
    have hij : i=j := by
      rcases lt_trichotomy i j with h | h | h
      · exact False.elim ((not_lt_of_ge (le_trans (qn_mono hx (by omega : i+1 ≤ j)) hn.1.1)) hiU)
      · exact h
      · exact False.elim ((not_lt_of_ge (hN.trans (le_trans (qn_mono hx (by omega : j+1 ≤ i)) hiL))) hn.1.2)
    subst i
    refine ⟨k,mem_filter.mpr ⟨mem_range.mpr ?_,hg, hnk ▸ hn.1.2⟩,hnk.symm⟩
    have hle : k ≤ k * qn x j := by simpa using Nat.mul_le_mul_left k (qn_pos hx j)
    exact (hle.trans_eq hnk.symm).trans_lt hn.1.2
  · intro k hk
    exact (at_multiple hx j k (mem_filter.mp hk).2.1).2.symm

lemma row_partial {x : ℝ} (hx : Irrational x) (j N : ℕ) (hN : N ≤ qn x (j+1)) :
    |∑ n ∈ Ico (qn x j) N, linearized x n| ≤ zz * |amp x j| := by
  rw [row_bij hx j N hN]
  refine (abs_sum_le_sum_abs _ _).trans ?_
  simp only [abs_mul,kernel_abs,← mul_sum]
  rw [mul_comm zz]
  gcongr
  exact hasSum_zeta_four.summable.sum_le_tsum _ (fun _ _ => by positivity) |>.trans_eq hasSum_zeta_four.tsum_eq

lemma row_drop_bound {x : ℝ} (hx : Irrational x) (j k : ℕ) (hn : ¬ good x j k) :
    |amp x j * kernel (pn x j) k| ≤ (2 / (Real.pi * (qn x j : ℝ)^2)) * (1/(k:ℝ)^2) := by
  by_cases hk : k = 0
  · subst k; simp [kernel]
  have hq : (0 : ℝ) < qn x j := by exact_mod_cast qn_pos hx j
  have hk0 : (0 : ℝ) < k := by exact_mod_cast Nat.pos_of_ne_zero hk
  have h := le_of_not_gt (fun hh => hn ⟨Nat.pos_of_ne_zero hk,hh⟩)
  have hd : 0 < |delta x j| := by
    by_contra! hd
    rw [le_antisymm hd (abs_nonneg _),mul_zero] at h
    linarith
  rw [abs_mul,kernel_abs,amp,abs_div,abs_one,abs_mul,abs_mul,abs_of_pos (pow_pos hq _),abs_of_pos Real.pi_pos]
  have hpi := Real.pi_pos
  have he : 1 / (((qn x j:ℝ)^3 * (Real.pi * |delta x j|)) * (k:ℝ)^4) =
      (1 / (2 * (k:ℝ)^2 * qn x j * |delta x j|)) * ((2 / (Real.pi * (qn x j:ℝ)^2))*(1/(k:ℝ)^2)) := by
    field_simp
  rw [div_mul_div_comm,mul_one,he]
  exact mul_le_of_le_one_left (by positivity) ((div_le_iff₀ (by positivity)).2 (by simpa using h))

noncomputable def model (x : ℝ) (j : ℕ) : ℝ := amp x j * (zz * wt (pn x j) * sg (pn x j))
noncomputable def target (x : ℝ) (j : ℕ) : ℝ := sg ((j:ℤ)+pn x j) * wt (pn x j) * qn x (j+1) / (qn x j : ℝ)^3

lemma row_full {x : ℝ} (hx : Irrational x) (j : ℕ) :
    |(∑ n ∈ Ico (qn x j) (qn x (j+1)), linearized x n) - model x j| ≤
      (2 / (Real.pi * (qn x j : ℝ)^2)) * (Real.pi^2/6) := by
  rw [row_bij hx j _ le_rfl]
  let s := (range (qn x (j+1))).filter (fun k => good x j k ∧ k * qn x j < qn x (j+1))
  let f := fun k => amp x j * kernel (pn x j) k
  let g := fun k => if k ∈ s then f k else 0
  have hs : ∀ k, k ∈ s ↔ good x j k := by
    intro k
    simp only [s,mem_filter,mem_range]
    refine ⟨fun h => h.2.1,fun h => ?_⟩
    have hu := good_upper hx j k h
    have hl : k ≤ k * qn x j := by simpa using Nat.mul_le_mul_left k (qn_pos hx j)
    exact ⟨hl.trans_lt hu,h,hu⟩
  have hg : HasSum g (∑ k ∈ s, f k) := by
    have hg' : HasSum g (∑ k ∈ s, g k) := hasSum_sum_of_ne_finset_zero (fun n hn => if_neg hn)
    convert hg' using 1
    exact sum_congr rfl (fun n hn => (if_pos hn).symm)
  have hf : HasSum f (model x j) := (kernel_sum _).mul_left _
  change |(∑ k ∈ s, f k) - model x j| ≤ _
  rw [← (hg.sub hf).tsum_eq]
  have hb : Summable (fun k : ℕ => (2 / (Real.pi * (qn x j:ℝ)^2)) * (1/(k:ℝ)^2)) := hasSum_zeta_two.summable.mul_left _
  have hle : ∀ k, |g k - f k| ≤ (2 / (Real.pi * (qn x j:ℝ)^2)) * (1/(k:ℝ)^2) := by
    intro k
    by_cases hk : k ∈ s
    · simp only [g, if_pos hk, sub_self, abs_zero]; positivity
    · simp only [g, if_neg hk, zero_sub, abs_neg]
      exact row_drop_bound hx j k (mt (hs k).2 hk)
  have hh : Summable (fun k => ‖g k - f k‖) := hb.of_nonneg_of_le (fun _ => norm_nonneg _) (by simpa only [Real.norm_eq_abs] using hle)
  calc
    _ ≤ ∑' k, |g k - f k| := by simpa only [Real.norm_eq_abs] using norm_tsum_le_tsum_norm hh
    _ ≤ _ := (hh.congr (fun k => Real.norm_eq_abs _)).tsum_le_tsum hle hb |>.trans_eq (hasSum_zeta_two.mul_left _).tsum_eq

noncomputable def ps (f : ℕ → ℝ) (N : ℕ) := ∑ k ∈ range N, f k
noncomputable def cv (f : ℕ → ℝ) : Prop := ∃ L : ℝ, Tendsto (ps f) atTop (𝓝 L)

lemma cv_terms {f : ℕ → ℝ} (h : cv f) : Tendsto f atTop (𝓝 0) := by
  obtain ⟨L,hL⟩ := h
  have hs := (tendsto_add_atTop_iff_nat 1).2 hL
  have ht := hs.sub hL
  simpa only [ps, sum_range_succ_sub_sum, sub_self] using ht

lemma cv_perturb {f g : ℕ → ℝ} (h : Summable (fun n => f n - g n)) : cv f ↔ cv g := by
  have hh : Tendsto (fun N => ps f N - ps g N) atTop (𝓝 (∑' n, (f n - g n))) := by
    simpa only [ps, sum_sub_distrib] using h.hasSum.tendsto_sum_nat
  constructor
  · rintro ⟨L,hL⟩
    refine ⟨_, (hL.sub hh).congr (fun n => ?_)⟩
    ring
  · rintro ⟨L,hL⟩
    refine ⟨_, (hL.add hh).congr (fun n => ?_)⟩
    ring

lemma cv_mul {f : ℕ → ℝ} {c : ℝ} (hc : c ≠ 0) : cv (fun n => c * f n) ↔ cv f := by
  constructor
  · rintro ⟨L,h⟩
    have hh := tendsto_const_nhds (x := c⁻¹) |>.mul h
    refine ⟨_, hh.congr (fun n => ?_)⟩
    change c⁻¹ * (∑ k ∈ range n, c*f k) = _
    rw [← mul_sum, ← mul_assoc, inv_mul_cancel₀ hc, one_mul]
    rfl
  · rintro ⟨L,h⟩
    have hh := tendsto_const_nhds (x := c) |>.mul h
    refine ⟨_, hh.congr (fun n => ?_)⟩
    exact mul_sum _ _ _

lemma block_ps (f : ℕ → ℝ) {q : ℕ → ℕ} (hq : Monotone q) (j : ℕ) :
    ps (fun i => ∑ n ∈ Ico (q i) (q (i+1)), f n) j = ps f (q j) - ps f (q 0) := by
  induction j with
  | zero => simp [ps]
  | succ j IH =>
    rw [ps, sum_range_succ, ← ps, IH, sum_Ico_eq_sub _ (hq (Nat.le_succ j)), ps, ps, ps]
    ring

lemma block_forward {f : ℕ → ℝ} {q : ℕ → ℕ} (hq : Monotone q) (ht : Tendsto q atTop atTop)
    (h : cv f) : cv (fun j => ∑ n ∈ Ico (q j) (q (j+1)), f n) := by
  obtain ⟨L,hL⟩ := h
  refine ⟨_, ((hL.comp ht).sub (tendsto_const_nhds (x := ps f (q 0)))).congr (fun j => ?_)⟩
  exact (block_ps f hq j).symm

lemma block_reverse {f : ℕ → ℝ} {q : ℕ → ℕ} {b : ℕ → ℝ}
    (hq : Monotone q) (ht : Tendsto q atTop atTop) (hb : Tendsto b atTop (𝓝 0))
    (hB : ∀ j N : ℕ, q j ≤ N → N ≤ q (j+1) → |∑ n ∈ Ico (q j) N, f n| ≤ b j)
    (h : cv (fun j => ∑ n ∈ Ico (q j) (q (j+1)), f n)) : cv f := by
  obtain ⟨L,hL⟩ := h
  have hsub : Tendsto (fun j => ps f (q j)) atTop (𝓝 (L + ps f (q 0))) := by
    refine (hL.add (tendsto_const_nhds (x := ps f (q 0)))).congr (fun j => ?_)
    change ps (fun i => ∑ n ∈ Ico (q i) (q (i+1)), f n) j + _ = _
    rw [block_ps f hq]; ring
  refine ⟨L+ps f (q 0), Metric.tendsto_atTop.mpr ?_⟩
  intro e he
  obtain ⟨M,hM⟩ := Metric.tendsto_atTop.mp hsub (e/2) (by positivity)
  obtain ⟨K,hK⟩ := Metric.tendsto_atTop.mp hb (e/2) (by positivity)
  refine ⟨q (max M K), ?_⟩
  intro N hN
  have hex : ∃ i, N < q i := by
    obtain ⟨i,hi⟩ := eventually_atTop.mp ((tendsto_atTop.mp ht) (N+1))
    exact ⟨i, by have := hi i le_rfl; omega⟩
  let i := Nat.find hex
  have hi : N < q i := Nat.find_spec hex
  have hlt : max M K < i := by
    by_contra! hn
    exact (not_lt_of_ge (le_trans (hq hn) hN)) hi
  let j := i-1
  have hj : j+1 = i := by dsimp [j]; omega
  have hqj : q j ≤ N := le_of_not_gt (Nat.find_min hex (show j < Nat.find hex by change j < i; dsimp [j]; omega))
  have hjM : M ≤ j := by have := le_max_left M K; omega
  have hjK : K ≤ j := by have := le_max_right M K; omega
  have ha := hM j hjM
  have hb' := hK j hjK
  simp only [Real.dist_eq, sub_zero] at ha hb' ⊢
  have hs : |ps f N - ps f (q j)| ≤ b j := by
    simpa only [sum_Ico_eq_sub f hqj, ps] using hB j N hqj (hj ▸ hi.le)
  calc
    _ ≤ |ps f N - ps f (q j)| + |ps f (q j) - (L + ps f (q 0))| := by
      simpa only [sub_add_sub_cancel] using abs_add_le (ps f N - ps f (q j)) (ps f (q j) - (L + ps f (q 0)))
    _ < _ := by linarith [le_abs_self (b j)]

lemma qtop {q : ℕ → ℕ} (hq : ∀ j, j+1 ≤ 2*q j) : Tendsto q atTop atTop := by
  refine tendsto_atTop.mpr (fun k => eventually_atTop.mpr ⟨2*k,?_⟩)
  intro j hj
  have := hq j
  omega

lemma qsummable {q : ℕ → ℕ} (hq : ∀ j, j+1 ≤ 2*q j) : Summable (fun j => 1/(q j:ℝ)^2) := by
  have hs := ((summable_nat_add_iff 1).2 (power_sum 2 (by decide))).mul_left (4:ℝ)
  apply hs.of_nonneg_of_le (fun _ => by positivity)
  intro j
  have hp : (0:ℝ) < q j := by exact_mod_cast (show 0 < q j by have := hq j; omega)
  have hj : (0:ℝ) < ↑(j+1) := by positivity
  have hl : ((j+1:ℕ):ℝ) ≤ 2*q j := by exact_mod_cast hq j
  have hh : ((j+1:ℕ):ℝ)^2 ≤ (2*(q j:ℝ))^2 := pow_le_pow_left₀ hj.le hl 2
  change 1/(q j:ℝ)^2 ≤ 4*(1 / ((j+1:ℕ):ℝ)^2)
  rw [mul_one_div]
  apply (div_le_div_iff₀ (by positivity) (by positivity)).2
  nlinarith

lemma amp_formula {q Q d t : ℝ} {j : ℕ} (hq : 0 < q) (hQ : 0 < Q) (ht : 0 ≤ t)
    (he : d = (-1 : ℝ)^j / (Q+t*q)) :
    1/(q^3*(Real.pi*d)) = (-1 : ℝ)^j * (Q+t*q)/(Real.pi*q^3) := by
  rw [he]
  have hD : 0 < Q + t*q := add_pos_of_pos_of_nonneg hQ (mul_nonneg ht hq.le)
  have hpi := Real.pi_pos
  have hsg : (-1 : ℝ)^j ≠ 0 := by positivity
  have hsq : (-1 : ℝ)^j * (-1 : ℝ)^j = 1 := by rw [← mul_pow]; simp
  set s : ℝ := (-1 : ℝ)^j
  field_simp [hq.ne',hD.ne',hpi.ne',hsg]
  simpa only [pow_two] using hsq.symm

lemma model_bound {x : ℝ} (hx : Irrational x) (j : ℕ) :
    |model x j - (zz/Real.pi) * target x j| ≤ (zz/Real.pi) * (1/(qn x j:ℝ)^2) := by
  obtain ⟨t,ht,ht',he⟩ := cf_error hx j
  have hq : (0 : ℝ) < qn x j := by exact_mod_cast qn_pos hx j
  have hQ : (0 : ℝ) < qn x (j+1) := by exact_mod_cast qn_pos hx (j+1)
  have hp := Real.pi_pos
  let p := pn x j
  let q : ℝ := qn x j
  let Q : ℝ := qn x (j+1)
  change |(1/(q^3*(Real.pi*delta x j))) * (zz * wt p * sg p) - (zz/Real.pi) * (sg ((j:ℤ)+p) * wt p * Q / q^3)| ≤ _
  have hs : sg ((j:ℤ)+p) = (-1:ℝ)^j * sg p := by simp [sg,zpow_add₀]
  rw [amp_formula hq hQ ht he,hs]
  rw [show (-1 : ℝ)^j * (Q+t*q)/(Real.pi*q^3) * (zz*wt p*sg p) -
        (zz/Real.pi)*((-1:ℝ)^j*sg p*wt p*Q/q^3) =
        ((-1:ℝ)^j * sg p) * ((zz/Real.pi)*(1/q^2)*(t*wt p)) by
          field_simp [show q ≠ 0 from hq.ne', hp.ne'] <;> ring]
  have hw := wt_bound p
  have hz := zz_pos
  have hwt : 0 ≤ wt p := by linarith [hw.1]
  have hnn : 0 ≤ (zz/Real.pi)*(1/q^2) := by positivity
  have htwt : t*wt p ≤ 1 := (mul_le_mul_of_nonneg_left hw.2 ht).trans (by simpa using ht')
  have habn := mul_nonneg hnn (mul_nonneg ht hwt)
  rw [abs_mul,abs_mul,abs_neg_one_pow,sg_abs,one_mul,abs_of_nonneg habn]
  simpa only [mul_one,one_mul] using mul_le_mul_of_nonneg_left htwt hnn

lemma amp_little {a : ℕ → ℝ} {p : ℕ → ℤ} (h : cv (fun j => a j * (zz * wt (p j) * sg (p j)))) :
    Tendsto (fun j => zz * |a j|) atTop (𝓝 0) := by
  have hL := cv_terms h
  apply Metric.tendsto_atTop.mpr
  intro e he
  obtain ⟨J,hJ⟩ := Metric.tendsto_atTop.mp hL (e/2) (by positivity)
  refine ⟨J,fun j hj => ?_⟩
  have hh := hJ j hj
  have hw := (wt_bound (p j)).1
  have hz := zz_pos
  have hw0 : 0 ≤ wt (p j) := by linarith
  rw [Real.dist_eq,sub_zero,abs_mul,abs_mul,sg_abs,mul_one,abs_of_nonneg (mul_nonneg hz.le hw0)] at hh
  rw [Real.dist_eq,sub_zero,abs_of_nonneg (by positivity)]
  nlinarith [mul_le_mul_of_nonneg_right hw (mul_nonneg hz.le (abs_nonneg (a j)))]

lemma cv_criterion {x : ℝ} (hx : Irrational x) : cv (four x) ↔ cv (target x) := by
  let b := fun j => ∑ n ∈ Ico (qn x j) (qn x (j+1)), linearized x n
  have hq := qsummable (qn_bound hx)
  have ht := qtop (qn_bound hx)
  have hc : cv b ↔ cv (model x) := by
    apply cv_perturb
    apply Summable.of_norm_bounded (hq.mul_left ((2/Real.pi)*(Real.pi^2/6)))
    intro j
    rw [Real.norm_eq_abs]
    have hb := row_full hx j
    convert hb using 1
    simp only [div_eq_mul_inv,mul_inv_rev]
    ring
  have hm : cv (model x) ↔ cv (target x) := by
    refine (cv_perturb ?_).trans (cv_mul (div_ne_zero zz_pos.ne' Real.pi_pos.ne'))
    exact Summable.of_norm_bounded (hq.mul_left (zz/Real.pi)) (by simpa only [Real.norm_eq_abs] using model_bound hx)
  rw [cv_perturb (linear_error hx), ← hm]
  constructor
  · intro h
    exact hc.mp (block_forward (qn_mono hx) ht h)
  · intro h
    exact block_reverse (qn_mono hx) ht (amp_little h) (fun j N _ hN => row_partial hx j N hN) (hc.mpr h)

lemma four_ps (x : ℝ) (N : ℕ) :
    (∑ n ∈ Icc 1 N, four x n) = ps (four x) (N+1) := by
  rw [show Icc 1 N = Ico 1 (N+1) by ext n; simp only [mem_Icc,mem_Ico]; omega,
    sum_Ico_eq_sub _ (Nat.succ_pos N), sum_range_one, show four x 0 = 0 by simp [four], sub_zero]
  rfl

end OMA.Inverted

open OMA.Inverted in
theorem OMA.solution : type_of% @OMA.S_mo_482338.main := by
  intro x hx
  dsimp only
  have hl : (∃ L : ℝ, Tendsto (fun N : ℕ => ∑ n ∈ Icc 1 N, four x n) atTop (𝓝 L)) ↔ cv (four x) := by
    unfold cv
    exact exists_congr (fun L => by simp only [four_ps, tendsto_add_atTop_iff_nat])
  have hr : (fun j : ℕ => let p := Int.floor ((GenContFract.of x).nums j)
        let w : ℝ := if p % 2 = 0 then 1 else 7/8
        (-1:ℝ)^((j:ℤ)+p) * w * (GenContFract.of x).dens (j+1) / ((GenContFract.of x).dens j)^3) = target x := by
    funext j
    simp only [target, pn, wt, sg, qn_cast hx]
    rfl
  change (∃ L : ℝ, Tendsto (fun N : ℕ => ∑ n ∈ Icc 1 N, four x n) atTop (𝓝 L)) ↔ _
  rw [hl]
  have hh := cv_criterion hx
  rw [← hr] at hh
  exact hh
