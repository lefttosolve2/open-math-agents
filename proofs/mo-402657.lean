import OMAStatements.S_mo_402657

namespace OMA.S_mo_402657
open Real Finset Filter
noncomputable section

private lemma shift (n : ℕ) :
    smooth (n+1) = smooth n + m n * (Real.log (n+1 : ℕ) - Real.log n) := by
  unfold smooth m
  rw [sum_Icc_succ_top (by omega : 1 ≤ n+1), sub_self, mul_zero, add_zero,
    sum_mul, ← sum_add_distrib]
  exact sum_congr rfl fun k _ => by ring

private lemma summation (n : ℕ) :
    energy n = (∑ k ∈ Icc 1 n, centered k) + m n * (smooth n - 1) := by
  induction n with
  | zero => simp [energy, m]
  | succ n ih =>
    have hm : m (n+1) = m n + c (n+1) := by
      exact sum_Icc_succ_top (by omega : 1 ≤ n+1) _
    have he : energy (n+1) = energy n + m n ^ 2 * (Real.log (n+1 : ℕ) - Real.log n) :=
      sum_range_succ _ n
    rw [he, ih, sum_Icc_succ_top (by omega : 1 ≤ n+1), hm, centered, shift]
    ring

private lemma row {a n : ℕ} (ha : 1 ≤ a) (hn : a ≤ n) :
    (∑ b ∈ Ioc a n, c b * (Real.log a - Real.log b)) =
      smooth n - smooth a - m n * (Real.log n - Real.log a) := by
  let f := fun b : ℕ => c b * (Real.log a - Real.log b)
  have h : (Icc 1 a) ∪ (Ioc a n) = Icc 1 n := by
    ext i
    simp only [mem_union, mem_Icc, mem_Ioc]
    omega
  have hd : Disjoint (Icc 1 a) (Ioc a n) := by
    rw [Finset.disjoint_left]
    intro b hb hb'
    exact (not_lt.mpr (mem_Icc.mp hb).2) (mem_Ioc.mp hb').1
  have he := sum_union (f := f) hd
  rw [h] at he
  have hs : (∑ b ∈ Icc 1 n, f b) = smooth n - m n * (Real.log n - Real.log a) := by
    rw [smooth, m, sum_mul, ← sum_sub_distrib]
    exact sum_congr rfl fun b _ => by unfold f; ring
  change (∑ b ∈ Ioc a n, f b) = _
  change _ = smooth a + (∑ b ∈ Ioc a n, f b) at he
  linarith

private lemma L_one (n : ℕ) : 1 ≤ L n :=
  le_add_of_nonneg_right (Finset.sum_nonneg fun _ _ => by positivity)

private lemma L_pos (n : ℕ) : 0 < L n := lt_of_lt_of_le zero_lt_one (L_one n)

private lemma Lmono : Monotone L := by
  intro a b hab
  unfold L
  exact add_le_add le_rfl (Finset.sum_le_sum_of_subset_of_nonneg
    (Finset.Icc_subset_Icc le_rfl hab) fun _ _ _ => by positivity)

private lemma log_le (n : ℕ) : Real.log (n+1 : ℕ) ≤ L n := by
  have he := log_add_one_le_harmonic n
  rw [harmonic_eq_sum_Icc] at he
  simp only [Rat.cast_sum, Rat.cast_inv, Rat.cast_natCast] at he
  exact he.trans (le_add_of_nonneg_left zero_le_one)

private lemma Llarge : Tendsto L atTop atTop := by
  have h : Tendsto (fun n : ℕ => Real.log (n+1 : ℕ)) atTop atTop :=
    Real.tendsto_log_atTop.comp (tendsto_natCast_atTop_atTop.comp (tendsto_add_atTop_nat 1))
  exact tendsto_atTop.mpr fun b => (h.eventually (eventually_ge_atTop b)).mono
    fun n hn => hn.trans (log_le n)

private lemma c_bound (a : ℕ) : |c a| ≤ (a : ℝ)⁻¹ := by
  have h : |(ArithmeticFunction.moebius a : ℝ)| ≤ 1 := by
    exact_mod_cast ArithmeticFunction.abs_moebius_le_one (n := a)
  rw [c, abs_div, abs_of_nonneg (show 0 ≤ (a:ℝ) from Nat.cast_nonneg _), ← one_div]
  exact div_le_div_of_nonneg_right h (Nat.cast_nonneg _)

private lemma range_eq (f : ℕ → ℝ) (h : f 0 = 0) (n : ℕ) :
    ∑ k ∈ Icc 1 n, f k = ∑ k ∈ range (n+1), f k := by
  rw [← Ico_add_one_right_eq_Icc, sum_Ico_eq_sub _ (by omega : 1 ≤ n+1),
    sum_range_one, h, sub_zero]

private lemma centered_zero : centered 0 = 0 := by simp [centered,c]

private lemma step_bound {C : ℝ} (h : Estimates C) (n : ℕ) :
    |centered (n+1)| ≤ C / L n - C / L (n+1) := by
  have hc := h.1
  have hn := L_pos n
  have hs := L_pos (n+1)
  have ht : L n ≤ L (n+1) := Lmono (Nat.le_succ n)
  have hd : ((↑(n+1) : ℝ))⁻¹ = L (n+1) - L n := by
    rw [L,L,sum_Icc_succ_top (by omega : 1 ≤ n+1)]
    ring
  have hw : |centered (n+1)| ≤ C / L n - C / L (n+1) := by
    rw [centered, abs_mul, abs_sub_comm]
    calc
      _ ≤ ((↑(n+1) : ℝ))⁻¹ * (C / L (n+1)^2) :=
        mul_le_mul (c_bound _) (h.2 _ (by omega)).1 (abs_nonneg _) (by positivity)
      _ ≤ ((↑(n+1) : ℝ))⁻¹ * (C / (L n * L (n+1))) := by
        rw [pow_two]
        gcongr
      _ = _ := by rw [hd]; field_simp
  exact hw

private lemma center_bound {C : ℝ} (h : Estimates C) (n : ℕ) :
    ∑ k ∈ Icc 1 n, |centered k| ≤ C - C/L n := by
  have hc := h.1
  induction n with
  | zero => simp [L]
  | succ n ih =>
    rw [sum_Icc_succ_top (by omega : 1 ≤ n+1)]
    have hw := step_bound h n
    linarith

private lemma center_summable {C : ℝ} (h : Estimates C) : Summable centered := by
  apply summable_norm_iff.mp
  apply summable_of_sum_range_le (c := C) (fun _ => norm_nonneg _)
  intro n
  cases n with
  | zero => simpa using h.1
  | succ n =>
    simp only [Real.norm_eq_abs]
    rw [← range_eq (fun k => |centered k|) (by simp [centered_zero])]
    exact (center_bound h n).trans (sub_le_self _ (div_nonneg h.1 (L_pos _).le))

open MeasureTheory in
private lemma mass_eq (n : ℕ) (hn : 1 ≤ n) :
    IntervalIntegrable (fun x : ℝ => m ⌊x⌋₊ ^ 2 * x⁻¹) volume 1 n ∧
      mass n = energy n := by
  induction n, hn using Nat.le_induction with
  | base => simp [mass, energy, m]
  | succ n hn ih =>
    let f := fun x : ℝ => m ⌊x⌋₊ ^ 2 * x⁻¹
    let g := fun x : ℝ => m n ^ 2 * x⁻¹
    have hn' : 0 < (n : ℝ) := by exact_mod_cast (show 0 < n by omega)
    have hs : (n : ℝ) ≤ (↑(n+1) : ℝ) := by simp
    have ha : f =ᵐ[volume.restrict (Set.uIoc (n:ℝ) (↑(n+1) : ℝ))] g := by
      rw [Set.uIoc_of_le hs, Measure.restrict_congr_set Ico_ae_eq_Ioc.symm]
      filter_upwards [ae_restrict_mem measurableSet_Ico] with x hx
      have hfl : ⌊x⌋₊ = n := (Nat.floor_eq_iff (hn'.le.trans hx.1)).mpr
        ⟨hx.1, by simpa using hx.2⟩
      simp only [f,g,hfl]
    have hne (x : ℝ) (hx : x ∈ Set.uIcc (n:ℝ) (↑(n+1) : ℝ)) : x ≠ 0 := by
      rw [Set.uIcc_of_le hs] at hx
      exact (hn'.trans_le hx.1).ne'
    have hi : IntervalIntegrable f volume (n:ℝ) (↑(n+1) : ℝ) := by
      apply IntervalIntegrable.congr_ae _ ha.symm
      exact ((continuousOn_id.inv₀ hne).intervalIntegrable).const_mul _
    refine ⟨ih.1.trans hi, ?_⟩
    have he : energy (n+1) = energy n + m n ^ 2 * (Real.log (n+1 : ℕ) - Real.log n) :=
      sum_range_succ _ n
    rw [he, ← ih.2, mass, ← intervalIntegral.integral_add_adjacent_intervals ih.1 hi,
      intervalIntegral.integral_congr_ae_restrict ha]
    unfold g
    rw [intervalIntegral.integral_const_mul, integral_inv (fun h => hne 0 h rfl),
      Real.log_div (by positivity) hn'.ne']
    rfl

private lemma row_bound {C : ℝ} (h : Estimates C) {a r n : ℕ}
    (ha : 1 ≤ a) (har : a ≤ r) (hrn : r ≤ n) :
    |smooth n - 1 - m n * (Real.log n - Real.log a)| ≤ 2*C / L r ^ 2 := by
  have hc := h.1
  have hl := L_pos n
  have hr := L_pos r
  have han := har.trans hrn
  have hx := ha.trans han
  have he := h.2 n hx
  have ha' : 1 ≤ (a : ℝ) := by exact_mod_cast ha
  have hb' : 0 < (n : ℝ) := by exact_mod_cast (show 0 < n by omega)
  have hl' : |Real.log n - Real.log a| ≤ L n := by
    rw [abs_of_nonneg (sub_nonneg.mpr
      (Real.log_le_log (by linarith : 0 < (a:ℝ)) (by exact_mod_cast han)))]
    apply (sub_le_self _ (Real.log_nonneg ha')).trans
    exact (Real.log_le_log hb' (by simp : (n:ℝ) ≤ (↑(n+1):ℝ))).trans (log_le n)
  apply (abs_sub _ _).trans
  rw [abs_mul]
  calc
    _ ≤ C / L n ^ 2 + (C / L n ^ 3) * L n :=
      add_le_add he.1 (mul_le_mul he.2 hl' (abs_nonneg _) (by positivity))
    _ = 2*C / L n ^ 2 := by field_simp; ring
    _ ≤ _ := by have := Lmono hrn; gcongr

private lemma triangle_error {C : ℝ} (h : Estimates C) (N : ℕ) :
    |triangle N - ∑ k ∈ Icc 1 (Nat.sqrt N), centered k| ≤ 2*C / L (Nat.sqrt N) := by
  let r := Nat.sqrt N
  have hc := h.1
  have hp := L_pos r
  rw [triangle, ← sum_sub_distrib]
  apply (abs_sum_le_sum_abs _ _).trans
  calc
    _ ≤ ∑ a ∈ Icc 1 r, (a:ℝ)⁻¹ * (2*C / L r ^ 2) := by
      refine sum_le_sum ?_
      intro a ha
      obtain ⟨ha,har⟩ := mem_Icc.mp ha
      have hrn : r ≤ N/a :=
        (Nat.le_div_iff_mul_le ha).mpr ((Nat.mul_le_mul_left r har).trans (Nat.sqrt_le N))
      rw [row ha (har.trans hrn), centered, ← mul_sub,
        show smooth (N/a) - smooth a - m (N/a) * (Real.log (N/a : ℕ) - Real.log a) -
          (1 - smooth a) = smooth (N/a) - 1 - m (N/a) *
          (Real.log (N/a : ℕ) - Real.log a) by ring, abs_mul]
      exact mul_le_mul (c_bound a) (row_bound h ha har hrn) (abs_nonneg _) (by positivity)
    _ ≤ L r * (2*C / L r ^ 2) := by
      rw [← sum_mul]
      exact mul_le_mul_of_nonneg_right (le_add_of_nonneg_left zero_le_one) (by positivity)
    _ = 2*C / L r := by field_simp

private lemma sqrt_large : Tendsto Nat.sqrt atTop atTop := by
  apply tendsto_atTop.mpr
  intro n
  filter_upwards [eventually_ge_atTop (n*n)] with m hm
  exact Nat.le_sqrt.mpr hm

private lemma center_limit {C : ℝ} (h : Estimates C) :
    Tendsto (fun n => ∑ k ∈ Icc 1 n, centered k) atTop (nhds (∑' k, centered k)) := by
  apply ((center_summable h).tendsto_sum_tsum_nat.comp (tendsto_add_atTop_nat 1)).congr'
  exact Eventually.of_forall fun n => (range_eq centered centered_zero n).symm

private lemma tail_bound {C : ℝ} (h : Estimates C) (n : ℕ) :
    |(∑' k, centered k) - ∑ k ∈ Icc 1 n, centered k| ≤ C / L n := by
  apply le_of_tendsto ((center_limit h).sub_const _).abs
  filter_upwards [eventually_ge_atTop n] with N hN
  change |(∑ k ∈ Icc 1 N, centered k) - ∑ k ∈ Icc 1 n, centered k| ≤ _
  apply le_trans _ (sub_le_self _ (div_nonneg h.1 (L_pos N).le))
  induction N, hN using Nat.le_induction with
  | base => simp
  | succ N _ ih =>
    rw [sum_Icc_succ_top (by omega : 1 ≤ N+1), add_sub_right_comm]
    apply (abs_add_le _ _).trans
    linarith [step_bound h N]

private lemma log_step {n : ℕ} (hn : 1 ≤ n) :
    ((↑(n+1) : ℝ))⁻¹ ≤ Real.log (n+1 : ℕ) - Real.log n := by
  have hp : 0 < (n:ℝ) := by exact_mod_cast hn
  have hs : 0 < (↑(n+1) : ℝ) := by positivity
  have hh := Real.log_le_sub_one_of_pos (div_pos hp hs)
  rw [Real.log_div hp.ne' hs.ne'] at hh
  have hd : (n:ℝ) / (↑(n+1) : ℝ) - 1 = -((↑(n+1) : ℝ))⁻¹ := by
    push_cast
    field_simp
    ring
  linarith

private lemma window_error {n N : ℕ} (hn : 1 ≤ n) (hle : n ≤ N) :
    |smooth N - smooth n - m n * (Real.log N - Real.log n)| ≤
      (Real.log N - Real.log n)^2 := by
  have hp : 0 < (n:ℝ) := by exact_mod_cast hn
  have hr : (∑ k ∈ Ioc n N, (k : ℝ)⁻¹) ≤ Real.log N - Real.log n := by
    induction N, hle using Nat.le_induction with
    | base => simp
    | succ N h ih =>
      rw [sum_Ioc_succ_top h]
      linarith [log_step (hn.trans h)]
  let g := fun k : ℕ => c k * (Real.log N - Real.log k)
  have he : smooth N - smooth n - m n * (Real.log N - Real.log n) =
      ∑ k ∈ Ioc n N, g k := by
    have hu : (Icc 1 n) ∪ (Ioc n N) = Icc 1 N := by
      ext i
      simp only [mem_union, mem_Icc, mem_Ioc]
      omega
    have hd : Disjoint (Icc 1 n) (Ioc n N) := by
      rw [Finset.disjoint_left]
      intro k hk hk'
      exact (not_lt.mpr (mem_Icc.mp hk).2) (mem_Ioc.mp hk').1
    have h₁ := sum_union (f := g) hd
    rw [hu] at h₁
    have h₂ : (∑ k ∈ Icc 1 n, g k) = smooth n + m n * (Real.log N - Real.log n) := by
      rw [smooth,m,sum_mul,← sum_add_distrib]
      exact sum_congr rfl fun k _ => by unfold g; ring
    change smooth N = _ at h₁
    linarith
  rw [he]
  have hL : 0 ≤ Real.log N - Real.log n :=
    sub_nonneg.mpr (Real.log_le_log hp (by exact_mod_cast hle))
  apply (abs_sum_le_sum_abs _ _).trans
  calc
    _ ≤ ∑ k ∈ Ioc n N, (k : ℝ)⁻¹ * (Real.log N - Real.log n) := by
      refine sum_le_sum ?_
      intro k hk
      obtain ⟨hnk,hkN⟩ := mem_Ioc.mp hk
      have hk' : (n:ℝ) ≤ k := by exact_mod_cast hnk.le
      have hl := Real.log_le_log (hp.trans_le hk') (by exact_mod_cast hkN : (k:ℝ) ≤ N)
      unfold g
      rw [abs_mul,abs_of_nonneg (sub_nonneg.mpr hl)]
      exact mul_le_mul (c_bound _) (sub_le_sub_left (Real.log_le_log hp hk') _)
        (sub_nonneg.mpr hl) (by positivity)
    _ ≤ _ := by rw [← sum_mul, sq]; exact mul_le_mul_of_nonneg_right hr hL

private lemma spacing {n : ℕ} (hn : 1 ≤ n) :
    (n : ℝ)⁻¹ ≤ 6*Real.exp 2 / L n ^3 := by
  have hp : 0 < (n : ℝ) := by exact_mod_cast hn
  have hL := L_pos n
  have hh := harmonic_le_one_add_log n
  rw [harmonic_eq_sum_Icc] at hh
  simp only [Rat.cast_sum, Rat.cast_inv, Rat.cast_natCast] at hh
  have hl : L n ≤ 2 + Real.log n := by unfold L; linarith
  have he := (Real.pow_div_factorial_le_exp (L n) hL.le 3).trans
    (Real.exp_le_exp.mpr hl)
  rw [Real.exp_add, Real.exp_log hp] at he
  norm_num [Nat.factorial] at he
  field_simp
  linarith

private lemma choose_window {n : ℕ} (hn : 1 ≤ n) :
    ∃ N : ℕ, n ≤ N ∧ 1 / L n ^ 3 ≤ Real.log N - Real.log n ∧
      Real.log N - Real.log n ≤ (1 + 6*Real.exp 2) / L n ^ 3 := by
  let d : ℝ := 1 / L n ^ 3
  have hL := L_pos n
  have hd : 0 < d := by unfold d; positivity
  have hp : 0 < (n : ℝ) := by exact_mod_cast hn
  let y := (n:ℝ) * Real.exp d
  let N := ⌈y⌉₊
  have hny : (n : ℝ) ≤ y :=
    le_mul_of_one_le_right hp.le (Real.one_le_exp_iff.mpr hd.le)
  have hy : 0 < y := hp.trans_le hny
  have hyN : y ≤ (N:ℝ) := Nat.le_ceil _
  have he : Real.log y = Real.log n + d := by
    unfold y
    rw [ Real.log_mul hp.ne' (Real.exp_pos d).ne', Real.log_exp]
  refine ⟨N, by exact_mod_cast hny.trans hyN, ?_, ?_⟩
  · change d ≤ _
    linarith [Real.log_le_log hy hyN]
  have hu := Nat.ceil_lt_add_one hy.le
  change (N : ℝ) < y + 1 at hu
  have hx := hy.trans_le hyN
  have hb := Real.log_le_sub_one_of_pos (div_pos hx hy)
  rw [Real.log_div hx.ne' hy.ne'] at hb
  have hq : (N:ℝ) / y - 1 ≤ (n:ℝ)⁻¹ := by
    have hq₁ : (N:ℝ) / y ≤ (y+1)/y := div_le_div_of_nonneg_right hu.le hy.le
    have hq₂ := inv_anti₀ hp hny
    rw [add_div, div_self hy.ne', one_div] at hq₁
    linarith
  rw [add_div]
  change _ ≤ d + _
  linarith [spacing hn]

private lemma unsmooth {C : ℝ} (h : SmoothedEstimate C) : Estimates (D C) := by
  have hc := h.1
  have hC : C ≤ D C := by unfold D; linarith [Real.exp_pos 2]
  refine ⟨hc.trans hC, ?_⟩
  intro n hn
  have hL := L_pos n
  have hone := L_one n
  have hs := h.2 n hn
  constructor
  · apply hs.trans
    exact div_le_div₀ (hc.trans hC) hC (by positivity)
      (pow_le_pow_right₀ hone (by decide : 2 ≤ 6))
  obtain ⟨N,hnN,hlo,hhi⟩ := choose_window hn
  let δ := Real.log N - Real.log n
  have h₀ : 0 < δ := lt_of_lt_of_le (by positivity : 0 < 1 / L n ^ 3) hlo
  have hs' : |smooth N - 1| ≤ C / L n ^ 6 :=
    (h.2 _ (hn.trans hnN)).trans (div_le_div_of_nonneg_left hc (by positivity)
      (pow_le_pow_left₀ hL.le (Lmono hnN) 6))
  have hd : |smooth N - smooth n| ≤ 2*C / L n ^ 6 := by
    rw [show smooth N - smooth n = (smooth N-1)-(smooth n-1) by ring]
    apply (abs_sub _ _).trans
    rw [mul_div_assoc]
    linarith
  have ha : |m n| * δ ≤ 2*C / L n ^ 6 + δ^2 := by
    have hw := window_error hn hnN
    change |smooth N-smooth n-m n*δ| ≤ δ^2 at hw
    rw [← abs_of_pos h₀, ← abs_mul, sq_abs]
    rw [show m n * δ = (smooth N-smooth n)-(smooth N-smooth n-m n*δ) by ring]
    exact (abs_sub _ _).trans (add_le_add hd hw)
  have hb : 2*C/L n ^6 ≤ (2*C/L n ^3)*δ := by
    calc
      _ = (2*C/L n ^3)*(1/L n ^3) := by field_simp
      _ ≤ _ := mul_le_mul_of_nonneg_left hlo (by positivity)
  apply le_of_mul_le_mul_right _ h₀
  calc
    _ ≤ 2*C / L n ^ 6 + δ^2 := ha
    _ ≤ (2*C/L n ^3)*δ + ((1 + 6*Real.exp 2)/L n ^3)*δ :=
      add_le_add hb (by rw [sq]; exact mul_le_mul_of_nonneg_right hhi h₀.le)
    _ = _ := by unfold D; ring

private lemma tri_global {C : ℝ} (h : Estimates C) (N : ℕ) :
    |triangle N - ∑' k, centered k| ≤ 3*C/L (Nat.sqrt N) := by
  let S := ∑ k ∈ Icc 1 (Nat.sqrt N), centered k
  rw [show triangle N - ∑' k, centered k =
      (triangle N - S) - ((∑' k, centered k) - S) by ring]
  apply (abs_sub _ _).trans
  exact (add_le_add (triangle_error h N) (tail_bound h (Nat.sqrt N))).trans
    (by apply le_of_eq; ring)

private lemma mass_global {C : ℝ} (h : Estimates C) {n : ℕ} (hn : 1 ≤ n) :
    |mass n - ∑' k, centered k| ≤ (C + C^2)/L n := by
  obtain ⟨hs,hm⟩ := h.2 _ hn
  have hc := h.1
  have hl := L_pos n
  have he : |m n * (smooth n - 1)| ≤ C^2/L n := by
    rw [abs_mul]
    apply (mul_le_mul hm hs (abs_nonneg _) (by positivity)).trans
    calc
      _ = C^2 / L n ^ 5 := by ring
      _ ≤ _ := div_le_div_of_nonneg_left (by positivity) hl
        (le_self_pow₀ (L_one n) (by decide : 5 ≠ 0))
  rw [(mass_eq n hn).2, summation, add_sub_right_comm]
  apply (abs_add_le _ _).trans
  rw [abs_sub_comm]
  exact (add_le_add (tail_bound h n) he).trans (by rw [add_div])

private lemma limit_by_bound {f : ℕ → ℝ} {v K : ℝ} {r : ℕ → ℕ}
    (hr : Tendsto r atTop atTop)
    (h : ∀ n : ℕ, 1 ≤ n → |f n - v| ≤ K / L (r n)) :
    Tendsto f atTop (nhds v) := by
  apply tendsto_iff_norm_sub_tendsto_zero.mpr
  apply tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds
    ((tendsto_const_nhds (x := K)).div_atTop (Llarge.comp hr))
    (Eventually.of_forall fun _ => norm_nonneg _)
  filter_upwards [eventually_ge_atTop (1 : ℕ)] with n hn
  rw [Real.norm_eq_abs]
  exact h n hn

private lemma drift {n k : ℕ} (hn : 1 ≤ n) (hk : n ≤ k) :
    |m k - m n| ≤ Real.log k - Real.log n := by
  induction k, hk using Nat.le_induction with
  | base => simp
  | succ k hk ih =>
    have hm : m (k+1) = m k + c (k+1) := sum_Icc_succ_top (by omega : 1 ≤ k+1) _
    rw [hm, add_sub_right_comm]
    apply (abs_add_le _ _).trans
    linarith [c_bound (k+1), log_step (hn.trans hk)]

private lemma dissipation {n : ℕ} (hn : 1 ≤ n) {t : ℝ} (ht : 0 < t)
    (htn : 2*t ≤ |m n|) :
    ∃ N : ℕ, n ≤ N ∧ t^3 ≤ energy N - energy n := by
  let x := (n : ℝ) * Real.exp t
  let N := ⌈x⌉₊
  have hp : 0 < (n:ℝ) := by exact_mod_cast hn
  have hnx : (n:ℝ) ≤ x := le_mul_of_one_le_right hp.le (Real.one_le_exp_iff.mpr ht.le)
  have hx : 0 < x := hp.trans_le hnx
  have hxN : x ≤ (N:ℝ) := Nat.le_ceil _
  have hnN : n ≤ N := by exact_mod_cast hnx.trans hxN
  have he : Real.log x = Real.log n + t := by
    unfold x
    rw [Real.log_mul hp.ne' (Real.exp_pos _).ne', Real.log_exp]
  refine ⟨N, hnN, ?_⟩
  have hl : t ≤ Real.log N - Real.log n := by linarith [Real.log_le_log hx hxN]
  calc
    t^3 ≤ t^2 * (Real.log N - Real.log n) := by
      rw [pow_succ]
      exact mul_le_mul_of_nonneg_left hl (sq_nonneg _)
    _ = ∑ k ∈ Ico n N, t^2 * (Real.log (k+1 : ℕ) - Real.log k) := by
      rw [← mul_sum, sum_Ico_sub (fun k : ℕ => Real.log k) hnN]
    _ ≤ _ := by
      rw [energy,energy,← sum_Ico_eq_sub _ hnN]
      apply sum_le_sum
      intro k hk
      obtain ⟨hnk,hkN⟩ := mem_Ico.mp hk
      have hk' : (n:ℝ) ≤ (k:ℝ) := by exact_mod_cast hnk
      have hkx : (k:ℝ) < x := Nat.lt_ceil.mp hkN
      have hlk := Real.log_le_log (hp.trans_le hk') hkx.le
      have hm : t ≤ |m k| := by
        have hu := abs_sub_abs_le_abs_sub (m n) (m k)
        rw [abs_sub_comm] at hu
        linarith [drift hn hnk]
      apply mul_le_mul_of_nonneg_right _ ((by positivity : 0 ≤ ((↑(k+1) : ℝ))⁻¹).trans
        (log_step (hn.trans hnk)))
      simpa using pow_le_pow_left₀ ht.le hm 2

private lemma weighted_row (n a : ℕ) (ha : 1 ≤ a) :
    c a * (harmonic (n/a) : ℝ) =
      ∑ b ∈ Icc 1 n, if a ∣ b then (ArithmeticFunction.moebius a:ℝ) / b else 0 := by
  rw [harmonic_eq_sum_Icc, Rat.cast_sum, mul_sum, ← sum_filter]
  apply sum_bij (fun b _ => b*a)
  · intro b hb
    obtain ⟨hb₁,hb₂⟩ := mem_Icc.mp hb
    exact mem_filter.mpr ⟨mem_Icc.mpr ⟨Nat.mul_pos hb₁ ha,
      (Nat.le_div_iff_mul_le ha).mp hb₂⟩, dvd_mul_left _ _⟩
  · intro i _ j _ h
    exact Nat.eq_of_mul_eq_mul_right ha h
  · intro k hk
    obtain ⟨hk,hak⟩ := mem_filter.mp hk
    obtain ⟨hk₁,hk₂⟩ := mem_Icc.mp hk
    have he := Nat.div_mul_cancel hak
    refine ⟨k/a, mem_Icc.mpr ⟨?_, (Nat.le_div_iff_mul_le ha).mpr (he.le.trans hk₂)⟩, he⟩
    exact (Nat.le_div_iff_mul_le ha).mpr (by simpa using Nat.le_of_dvd hk₁ hak)
  · intro b hb
    rw [Rat.cast_inv,Rat.cast_natCast,Nat.cast_mul,c]
    simp [div_eq_mul_inv, mul_comm, mul_left_comm, mul_assoc]

private lemma convolution {n : ℕ} (hn : 1 ≤ n) :
    ∑ a ∈ Icc 1 n, c a * (harmonic (n/a) : ℝ) = 1 := by
  calc
    _ = ∑ a ∈ Icc 1 n, ∑ b ∈ Icc 1 n,
          if a ∣ b then (ArithmeticFunction.moebius a:ℝ) / b else 0 :=
      sum_congr rfl fun a ha => weighted_row n a (mem_Icc.mp ha).1
    _ = ∑ b ∈ Icc 1 n, if b = 1 then (1:ℝ) else 0 := by
      rw [sum_comm]
      apply sum_congr rfl
      intro b hb
      obtain ⟨hb₁,hb₂⟩ := mem_Icc.mp hb
      have hs : (Icc 1 n).filter (fun a => a ∣ b) = b.divisors := by
        ext a
        rw [mem_filter,mem_Icc,Nat.mem_divisors]
        constructor
        · intro h
          exact ⟨h.2,by omega⟩
        · rintro ⟨h,_⟩
          exact ⟨⟨Nat.pos_of_dvd_of_pos h hb₁, (Nat.le_of_dvd hb₁ h).trans hb₂⟩,h⟩
      rw [← sum_filter, hs]
      simp_rw [div_eq_mul_inv]
      rw [← sum_mul, ← Int.cast_sum, ← ArithmeticFunction.coe_mul_zeta_apply,
        ArithmeticFunction.moebius_mul_coe_zeta]
      by_cases h : b = 1
      · subst b; simp
      · simp [h]
    _ = _ := by simp [hn]

private lemma floor_error {n a : ℕ} (ha : 1 ≤ a) (han : a ≤ n) :
    |Real.log n - Real.log a + Real.eulerMascheroniConstant - (harmonic (n/a):ℝ)| ≤
      2*(a:ℝ)/n := by
  let q := n/a
  have ha' : 0 < (a:ℝ) := by exact_mod_cast ha
  have hn' : 0 < (n:ℝ) := by exact_mod_cast (ha.trans han)
  have hq : 1 ≤ q := (Nat.le_div_iff_mul_le ha).mpr (by simpa using han)
  have hq' : 0 < (q:ℝ) := by exact_mod_cast hq
  have hu := Real.eulerMascheroniConstant_lt_eulerMascheroniSeq' q
  rw [Real.eulerMascheroniSeq', if_neg (by omega : q ≠ 0)] at hu
  have hl := Real.eulerMascheroniSeq_lt_eulerMascheroniConstant q
  rw [Real.eulerMascheroniSeq] at hl
  have h₁ : (q:ℝ) ≤ (n:ℝ)/a :=
    (le_div_iff₀ ha').mpr (by exact_mod_cast Nat.div_mul_le_self n a)
  have h₂ : (n:ℝ)/a ≤ (q:ℝ) + 1 := by
    apply (div_le_iff₀ ha').mpr
    rw [mul_comm]
    exact_mod_cast (Nat.lt_mul_div_succ n ha).le
  have hlog₁ := Real.log_le_log hq' h₁
  have hlog₂ := Real.log_le_log (div_pos hn' ha') h₂
  rw [Real.log_div hn'.ne' ha'.ne'] at hlog₁ hlog₂
  have he : Real.log ((q:ℝ)+1) - Real.log q ≤ 2*(a:ℝ)/n := by
    rw [← Real.log_div (by positivity) hq'.ne']
    apply (Real.log_le_sub_one_of_pos (by positivity)).trans
    have hq₁ : 1 ≤ (q:ℝ) := by exact_mod_cast hq
    have h₃ := (div_le_iff₀ ha').mp h₂
    field_simp
    nlinarith
  change |Real.log n - Real.log a + _ - (harmonic q:ℝ)| ≤ _
  rw [abs_le]
  constructor <;> linarith

private lemma smooth_bound {n : ℕ} (hn : 1 ≤ n) :
    |smooth n + m n * Real.eulerMascheroniConstant - 1| ≤ 2 := by
  have hn' : 0 < (n:ℝ) := by exact_mod_cast hn
  let γ := Real.eulerMascheroniConstant
  let f := fun a : ℕ => c a * (Real.log n - Real.log a + γ - (harmonic (n/a) : ℝ))
  have he : smooth n + m n * γ - 1 = ∑ a ∈ Icc 1 n, f a := by
    rw [smooth, m, ← convolution hn, sum_mul, ← sum_add_distrib, ← sum_sub_distrib]
    exact sum_congr rfl fun a _ => by unfold f; ring
  rw [he]
  apply (abs_sum_le_sum_abs _ _).trans
  calc
    _ ≤ ∑ _a ∈ Icc 1 n, 2 / (n:ℝ) := by
      refine sum_le_sum ?_
      intro a ha
      obtain ⟨ha,han⟩ := mem_Icc.mp ha
      have ha' : 0 < (a:ℝ) := by exact_mod_cast ha
      rw [show f a = c a * (Real.log n - Real.log a + γ - (harmonic (n/a) : ℝ)) from rfl,
        abs_mul]
      apply (mul_le_mul (c_bound _) (floor_error ha han) (abs_nonneg _) (by positivity)).trans
      apply le_of_eq
      field_simp
    _ = _ := by
      rw [sum_const, nsmul_eq_mul, Nat.card_Icc, Nat.add_sub_cancel]
      field_simp

private lemma m_zero {I : ℝ} (h : Tendsto mass atTop (nhds I)) :
    Tendsto m atTop (nhds 0) := by
  have he : Tendsto energy atTop (nhds I) :=
    h.congr' ((eventually_ge_atTop (1 : ℕ)).mono fun n hn => (mass_eq n hn).2)
  apply Metric.tendsto_nhds.mpr
  intro ε hε
  let t := ε/2
  have ht : 0 < t := by unfold t; positivity
  have htol : 0 < t^3/2 := by positivity
  obtain ⟨k,hk⟩ := eventually_atTop.1 (Metric.tendsto_nhds.mp he _ htol)
  filter_upwards [eventually_ge_atTop k, eventually_ge_atTop 1] with n hkn hn
  rw [Real.dist_eq, sub_zero]
  by_contra! hne
  obtain ⟨N, hnN, hlarge⟩ := dissipation hn ht (by unfold t; linarith)
  have h₁ := hk n hkn
  have h₂ := hk N (hkn.trans hnN)
  rw [Real.dist_eq, abs_lt] at h₁ h₂
  linarith

private lemma direct_limit {I : ℝ} (h : Tendsto mass atTop (nhds I)) :
    Tendsto (fun n => ∑ k ∈ Icc 1 n, centered k) atTop (nhds I) := by
  have hm := m_zero h
  let γ := Real.eulerMascheroniConstant
  have hu : Tendsto (fun n => |m n| * (2 + |m n * γ|)) atTop (nhds 0) := by
    simpa using hm.abs.mul ((hm.mul_const γ).abs.const_add 2)
  have hv : Tendsto (fun n => m n * (smooth n - 1)) atTop (nhds 0) := by
    apply (tendsto_zero_iff_abs_tendsto_zero _).mpr
    apply tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds hu
      (Eventually.of_forall fun _ => abs_nonneg _)
    filter_upwards [eventually_ge_atTop (1 : ℕ)] with n hn
    change |m n * (smooth n - 1)| ≤ _
    rw [abs_mul]
    apply mul_le_mul_of_nonneg_left _ (abs_nonneg _)
    rw [show smooth n - 1 = (smooth n + m n * γ - 1) - m n * γ by ring]
    exact (abs_sub _ _).trans (add_le_add (smooth_bound hn) le_rfl)
  have hl := h.sub hv
  rw [sub_zero] at hl
  apply hl.congr'
  filter_upwards [eventually_ge_atTop (1 : ℕ)] with n hn
  rw [(mass_eq n hn).2, summation, add_sub_cancel_right]

end
end OMA.S_mo_402657

open OMA.S_mo_402657 Filter in
theorem OMA.solution : type_of% @OMA.S_mo_402657.main := by
  refine ⟨fun n hn => (mass_eq n hn).2.trans (summation n), fun _ h => direct_limit h, ?_⟩
  intro C hc
  have h := unsmooth hc
  refine ⟨h, ?_, tail_bound h, tri_global h, ?_, ?_⟩
  · simpa only [Real.norm_eq_abs] using (center_summable h).norm
  · exact limit_by_bound (r := id) (K := D C + D C ^ 2) tendsto_id (fun _ hn => mass_global h hn)
  · exact limit_by_bound (K := 3 * D C) sqrt_large (fun n _ => tri_global h n)
