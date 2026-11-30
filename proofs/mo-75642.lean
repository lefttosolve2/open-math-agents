import OMAStatements.S_mo_75642

-- Problem: mo-75642 (statement written in this run, statements/mo-75642.lean)
-- Credit: @julianibarz

open Filter Finset
open scoped Topology

namespace MO75642

open OMA.S_mo_75642

variable {μ α b : ℝ}

-- Use a right-closed block so the logarithm has the same integer floor throughout.
lemma frac_eq_of_block (hμ : 0 < μ) (hμ' : μ < 1)
    {k n : ℕ} (hl : (μ⁻¹)^k < (n : ℝ)) (hu : (n : ℝ) ≤ (μ⁻¹)^(k+1)) :
    fracLog μ n = (k : ℝ) + 1 - Real.logb μ⁻¹ n := by
  have hb : 1 < μ⁻¹ := (one_lt_inv₀ hμ).2 hμ'
  have bp : 0 < μ⁻¹ := zero_lt_one.trans hb
  have np : 0 < (n : ℝ) := (pow_pos bp _).trans hl
  have ll := (Real.logb_lt_logb_iff hb (pow_pos bp k) np).2 hl
  have lu := (Real.logb_le_logb hb np (pow_pos bp (k+1))).2 hu
  simp only [Real.logb_pow, Real.logb_self_eq_one hb, mul_one, Nat.cast_add,
    Nat.cast_one] at ll lu
  have he : Real.logb μ n = -Real.logb μ⁻¹ n := by
    simpa only [inv_inv] using Real.logb_inv_base μ⁻¹ (n : ℝ)
  change Int.fract (Real.logb μ n) = _
  rw [he, Int.fract]
  have hf : ⌊-Real.logb μ⁻¹ (n : ℝ)⌋ = -(k : ℤ) - 1 := by
    rw [Int.floor_eq_iff]
    push_cast
    constructor <;> linarith
  rw [hf]
  push_cast
  ring

noncomputable def endpoint (b : ℝ) (k : ℕ) : ℕ := ⌊b^k⌋₊

noncomputable def cutoff (b α : ℝ) (k : ℕ) : ℕ := ⌊b^(1-α) * b^k⌋₊

lemma threshold (hb : 1 < b) (ha : 0 < α) (ha' : α < 1) :
    1 < b^(1-α) ∧ b^(1-α) < b := by
  constructor
  · exact Real.one_lt_rpow hb (sub_pos.mpr ha')
  · simpa only [Real.rpow_one] using
      (Real.rpow_lt_rpow_of_exponent_lt hb (show 1-α < (1:ℝ) by linarith))

lemma endpoint_zero (b : ℝ) : endpoint b 0 = 1 := by simp [endpoint]

lemma endpoint_pos (hb : 1 < b) (k : ℕ) : 1 ≤ endpoint b k :=
  (Nat.one_le_floor_iff _).2 (one_le_pow₀ hb.le)

lemma endpoint_le_cutoff (hb : 1 < b) (ha : 0 < α) (ha' : α < 1) (k : ℕ) :
    endpoint b k ≤ cutoff b α k :=
  Nat.floor_mono (le_mul_of_one_le_left (by positivity) (threshold hb ha ha').1.le)

lemma cutoff_le_endpoint (hb : 1 < b) (ha : 0 < α) (ha' : α < 1) (k : ℕ) :
    cutoff b α k ≤ endpoint b (k+1) := by
  apply Nat.floor_mono
  rw [pow_succ']
  exact mul_le_mul_of_nonneg_right (threshold hb ha ha').2.le (by positivity)

lemma block_iff (hμ : 0 < μ) (hμ' : μ < 1) {k n : ℕ}
    (hl : endpoint μ⁻¹ k < n) (hu : n ≤ endpoint μ⁻¹ (k+1)) :
    fracLog μ n < α ↔ cutoff μ⁻¹ α k < n := by
  have hb : 1 < μ⁻¹ := (one_lt_inv₀ hμ).2 hμ'
  have bp := zero_lt_one.trans hb
  have hl' := Nat.lt_of_floor_lt hl
  have np := (pow_pos bp k).trans hl'
  have dp : 0 < μ⁻¹ ^ (1-α) * (μ⁻¹)^k := by positivity
  have hu' := (Nat.le_floor_iff (pow_nonneg bp.le _)).1 hu
  rw [frac_eq_of_block hμ hμ' hl' hu', cutoff, Nat.floor_lt dp.le,
    ← Real.logb_lt_logb_iff hb dp np,
    Real.logb_mul (Real.rpow_pos_of_pos bp _).ne' (pow_ne_zero _ bp.ne'),
    Real.logb_rpow bp hb.ne', Real.logb_pow, Real.logb_self_eq_one hb, mul_one]
  constructor <;> intro h <;> linarith

noncomputable def selectedSum (μ α : ℝ) (f : ℕ → ℝ) (N : ℕ) : ℝ :=
  ∑ n ∈ (Icc 1 N).filter (fun n => fracLog μ n < α), f n

-- Separate the completed blocks from the selected portion of the current block.
lemma prefix_split (hμ : 0 < μ) (hμ' : μ < 1) (ha : 0 < α) (ha' : α < 1)
    {k N : ℕ} (hl : endpoint μ⁻¹ k ≤ N) (hu : N ≤ endpoint μ⁻¹ (k+1))
    (f : ℕ → ℝ) :
    selectedSum μ α f N = selectedSum μ α f (endpoint μ⁻¹ k) + ∑ n ∈ Ioc (cutoff μ⁻¹ α k) N, f n := by
  classical
  have hb : 1 < μ⁻¹ := (one_lt_inv₀ hμ).2 hμ'
  have hA := endpoint_pos hb k
  simp only [selectedSum, Icc_eq_cons_Ioc (hA.trans hl), Icc_eq_cons_Ioc hA, sum_filter, sum_cons]
  rw [← sum_Ioc_consecutive (fun n => if fracLog μ n < α then f n else 0) hA hl, ← add_assoc]
  congr 1
  rw [← sum_filter]
  congr 1
  ext n
  simp only [mem_filter, mem_Ioc]
  constructor
  · rintro ⟨⟨hn, hN⟩, h⟩
    exact ⟨(block_iff hμ hμ' hn (hN.trans hu)).1 h, hN⟩
  · rintro ⟨hn, hN⟩
    have hn' := (endpoint_le_cutoff hb ha ha' k).trans_lt hn
    exact ⟨⟨hn', hN⟩, (block_iff hμ hμ' hn' (hN.trans hu)).2 hn⟩

lemma prefix_mono (h : ∀ n, 0 ≤ f n) : Monotone (selectedSum μ α f) := by
  intro m n hmn
  exact sum_le_sum_of_subset_of_nonneg (filter_subset_filter _ (Icc_subset_Icc le_rfl hmn))
    (fun i _ _ => h i)

lemma prefix_one (ha : 0 < α) (f : ℕ → ℝ) : selectedSum μ α f 1 = f 1 := by
  classical
  simp [selectedSum, Finset.sum_filter, fracLog, ha]

lemma emp_eq (μ α : ℝ) (N : ℕ) :
    empCDF μ α N = selectedSum μ α (fun _ => 1) N / (N : ℝ) := by
  classical
  simp [empCDF, selectedSum]

lemma prefix_split_count (hμ : 0 < μ) (hμ' : μ < 1) (ha : 0 < α) (ha' : α < 1)
    {k N : ℕ} (hl : endpoint μ⁻¹ k ≤ N) (hu : N ≤ endpoint μ⁻¹ (k+1)) :
    selectedSum μ α (fun _ => 1) N =
      selectedSum μ α (fun _ => 1) (endpoint μ⁻¹ k) + max 0 ((N : ℝ) - cutoff μ⁻¹ α k) := by
  rw [prefix_split hμ hμ' ha ha' hl hu]
  simp only [sum_const, nsmul_eq_mul, mul_one, Nat.card_Ioc]
  rcases le_total (cutoff μ⁻¹ α k) N with h | h
  · rw [Nat.cast_sub h, max_eq_right (sub_nonneg.mpr (by exact_mod_cast h))]
  · rw [Nat.sub_eq_zero_of_le h, Nat.cast_zero,
      max_eq_left (sub_nonpos.mpr (by exact_mod_cast h))]

lemma endpoint_tendsto (hb : 1 < b) : Tendsto (endpoint b) atTop atTop :=
  tendsto_nat_floor_atTop.comp (tendsto_pow_atTop_atTop_of_one_lt hb)

lemma cutoff_tendsto (hb : 1 < b) (ha : 0 < α) (ha' : α < 1) :
    Tendsto (cutoff b α) atTop atTop :=
  tendsto_atTop_mono (endpoint_le_cutoff hb ha ha') (endpoint_tendsto hb)

noncomputable def blockIndex (b : ℝ) (N : ℕ) : ℕ := ⌊Real.logb b (N : ℝ)⌋₊

lemma blockIndex_bounds (hb : 1 < b) {N : ℕ} (hN : 1 ≤ N) :
    b^(blockIndex b N) ≤ (N : ℝ) ∧ (N : ℝ) < b^(blockIndex b N + 1) := by
  have bp := zero_lt_one.trans hb
  have hn : (1 : ℝ) ≤ N := by exact_mod_cast hN
  have np : 0 < (N : ℝ) := zero_lt_one.trans_le hn
  have hlog := Real.logb_nonneg hb hn
  constructor
  · apply (Real.logb_le_logb hb (pow_pos bp _) np).1
    simpa [blockIndex, Real.logb_pow, Real.logb_self_eq_one hb] using Nat.floor_le hlog
  · apply (Real.logb_lt_logb_iff hb np (pow_pos bp _)).1
    simpa [blockIndex, Real.logb_pow, Real.logb_self_eq_one hb] using
      Nat.lt_floor_add_one (Real.logb b (N : ℝ))

lemma blockIndex_tendsto (hb : 1 < b) : Tendsto (blockIndex b) atTop atTop :=
  tendsto_nat_floor_atTop.comp ((Real.tendsto_logb_atTop hb).comp tendsto_natCast_atTop_atTop)

lemma dense_frac (hμ : 0 < μ) (hμ' : μ < 1) (u v : ℝ) (hu : 0 ≤ u) (huv : u < v)
    (hv : v ≤ 1) : ∃ n : ℕ, 1 ≤ n ∧ u < fracLog μ n ∧ fracLog μ n < v := by
  let b := μ⁻¹
  have hb : 1 < b := (one_lt_inv₀ hμ).2 hμ'
  have bp := zero_lt_one.trans hb
  let L := b^(1-v)
  let U := b^(1-u)
  have hlu : L < U := Real.rpow_lt_rpow_of_exponent_lt hb (by linarith)
  have hl : 1 ≤ L := Real.one_le_rpow hb.le (by linarith)
  have hu' : U ≤ b := by
    simpa only [Real.rpow_one] using Real.rpow_le_rpow_of_exponent_le hb.le
      (show 1-u ≤ (1:ℝ) by linarith)
  obtain ⟨k, hk⟩ := eventually_atTop.1
    ((tendsto_pow_atTop_atTop_of_one_lt hb).eventually_gt_atTop (1 / (U-L)))
  have hg : 1 < (U-L)*b^k := (div_lt_iff₀ (sub_pos.mpr hlu)).1 (hk k le_rfl) |>.trans_eq (mul_comm _ _)
  let n := ⌊L*b^k⌋₊ + 1
  have hnp : (n : ℝ) = (⌊L*b^k⌋₊ : ℝ)+1 := by simp [n]
  have hnlo : L*b^k < n := by rw [hnp]; exact Nat.lt_floor_add_one _
  have hnhi : (n : ℝ) < U*b^k := by
    rw [hnp]
    nlinarith [Nat.floor_le (show 0 ≤ L*b^k by positivity)]
  have h1 : b^k < (n : ℝ) := (le_mul_of_one_le_left (by positivity) hl).trans_lt hnlo
  have h2 : (n : ℝ) ≤ b^(k+1) := hnhi.le.trans (by
    rw [pow_succ']; exact mul_le_mul_of_nonneg_right hu' (by positivity))
  have hn0 : 0 < (n : ℝ) := (pow_pos bp _).trans h1
  have hloglo := Real.logb_lt_logb hb (show 0 < L*b^k by positivity) hnlo
  have hloghi := Real.logb_lt_logb hb hn0 hnhi
  dsimp only [L, U] at hloglo hloghi
  simp only [Real.logb_mul (Real.rpow_pos_of_pos bp _).ne' (pow_ne_zero _ bp.ne'),
    Real.logb_rpow bp hb.ne', Real.logb_pow, Real.logb_self_eq_one hb, mul_one] at hloglo hloghi
  have hf : fracLog μ n = (k : ℝ) + 1 - Real.logb b n := frac_eq_of_block hμ hμ' h1 h2
  exact ⟨n, by omega, by rw [hf]; linarith, by rw [hf]; linarith⟩

lemma floor_scaled_tendsto (hb : 1 < b) {d : ℝ} (hd : 0 ≤ d) :
    Tendsto (fun k : ℕ => (⌊d*b^k⌋₊ : ℝ)/b^k) atTop (𝓝 d) :=
  (tendsto_nat_floor_mul_div_atTop hd).comp (tendsto_pow_atTop_atTop_of_one_lt hb)

noncomputable def upper (b α : ℝ) : ℝ := (b - b^(1-α))/(b-1)

lemma upper_bounds (hb : 1 < b) (ha : 0 < α) (ha' : α < 1) :
    0 < upper b α ∧ upper b α < 1 := by
  have h := threshold hb ha ha'
  exact ⟨div_pos (sub_pos.mpr h.2) (sub_pos.mpr hb),
    (div_lt_one (sub_pos.mpr hb)).2 (by linarith [h.1])⟩

lemma upper_identity (hb : 1 < b) :
    upper b α * (b-1) = b - b^(1-α) :=
  div_mul_cancel₀ _ (sub_ne_zero.mpr hb.ne')

-- Rounding the two endpoints changes each complete block count by at most one.
lemma count_error (hμ : 0 < μ) (hμ' : μ < 1) (ha : 0 < α) (ha' : α < 1)
    (k : ℕ) :
    |selectedSum μ α (fun _ => 1) (endpoint μ⁻¹ k) - upper μ⁻¹ α * (μ⁻¹)^k| ≤ (k : ℝ)+1 := by
  let b := μ⁻¹
  have hb : 1 < b := (one_lt_inv₀ hμ).2 hμ'
  have hp := upper_bounds hb ha ha'
  induction k with
  | zero =>
    simp only [endpoint_zero, prefix_one ha, pow_zero, mul_one, Nat.cast_zero, zero_add]
    exact abs_le.mpr ⟨by linarith [hp.2], by linarith [hp.1]⟩
  | succ k ih =>
    have hab := endpoint_le_cutoff hb ha ha' k
    have hbc := cutoff_le_endpoint hb ha ha' k
    rw [prefix_split_count hμ hμ' ha ha' (hab.trans hbc) le_rfl,
      max_eq_right (sub_nonneg.mpr (by exact_mod_cast hbc : (cutoff b α k : ℝ) ≤ endpoint b (k+1)))]
    change |selectedSum μ α (fun _ => 1) (endpoint b k) +
        ((endpoint b (k+1) : ℝ) - cutoff b α k) - upper b α * b^(k+1)| ≤ _
    change |selectedSum μ α (fun _ => 1) (endpoint b k) - upper b α * b^k| ≤ _ at ih
    have hs : upper b α * b^(k+1) = upper b α * b^k + (b - b^(1-α)) * b^k := by
      have := congrArg (fun x : ℝ => x*b^k) (upper_identity (α := α) hb)
      rw [pow_succ']
      linarith only [show upper b α * (b-1) * b^k = _ from this]
    have ea1 := Nat.floor_le (show 0 ≤ b^(k+1) by positivity)
    have ea2 := Nat.lt_floor_add_one (b^(k+1))
    have et1 := Nat.floor_le (show 0 ≤ b^(1-α) * b^k by positivity)
    have et2 := Nat.lt_floor_add_one (b^(1-α) * b^k)
    change (endpoint b (k+1) : ℝ) ≤ _ at ea1
    change b^(k+1) < (endpoint b (k+1) : ℝ) + 1 at ea2
    change (cutoff b α k : ℝ) ≤ _ at et1
    change b^(1-α) * b^k < (cutoff b α k : ℝ) + 1 at et2
    rw [pow_succ'] at ea1 ea2
    rw [hs, Nat.cast_succ, abs_le] at *
    exact ⟨by linarith [ih.1], by linarith [ih.2]⟩

lemma count_scaled_limit (hμ : 0 < μ) (hμ' : μ < 1) (ha : 0 < α) (ha' : α < 1) :
    Tendsto (fun k : ℕ => selectedSum μ α (fun _ => 1) (endpoint μ⁻¹ k) / (μ⁻¹)^k)
      atTop (𝓝 (upper μ⁻¹ α)) := by
  let b := μ⁻¹
  have hb : 1 < b := (one_lt_inv₀ hμ).2 hμ'
  have hp (k : ℕ) : 0 < b^k := pow_pos (zero_lt_one.trans hb) k
  have hlinear : Tendsto (fun k : ℕ => ((k : ℝ)+1)/b^k) atTop (𝓝 0) := by
    have h := (tendsto_pow_const_div_const_pow_of_one_lt 1 hb).add
      (tendsto_pow_const_div_const_pow_of_one_lt 0 hb)
    simpa only [pow_one, pow_zero, ← add_div, add_zero] using h
  rw [← tendsto_sub_nhds_zero_iff]
  apply squeeze_zero_norm (fun k => ?_) hlinear
  rw [← mul_div_cancel_right₀ (upper b α) (hp k).ne', ← sub_div, Real.norm_eq_abs,
    abs_div, abs_of_pos (hp k)]
  exact (div_le_div_iff_of_pos_right (hp k)).2 (count_error hμ hμ' ha ha' k)

lemma emp_endpoint_limits (hμ : 0 < μ) (hμ' : μ < 1) (ha : 0 < α) (ha' : α < 1) :
    Tendsto (fun k => empCDF μ α (endpoint μ⁻¹ k)) atTop (𝓝 (upper μ⁻¹ α)) ∧
    Tendsto (fun k => empCDF μ α (cutoff μ⁻¹ α k)) atTop (𝓝 (upper μ⁻¹ α / μ⁻¹^(1-α))) := by
  let b := μ⁻¹
  have hb : 1 < b := (one_lt_inv₀ hμ).2 hμ'
  have hd : 0 < b^(1-α) := Real.rpow_pos_of_pos (zero_lt_one.trans hb) _
  have hp (k : ℕ) : b^k ≠ 0 := pow_ne_zero _ (zero_lt_one.trans hb).ne'
  have h := count_scaled_limit hμ hμ' ha ha'
  have hA : Tendsto (fun k => (endpoint b k : ℝ) / b^k) atTop (𝓝 1) := by
    simpa [endpoint] using (floor_scaled_tendsto hb (d := 1) zero_le_one)
  have hB : Tendsto (fun k => (cutoff b α k : ℝ) / b^k) atTop (𝓝 (b^(1-α))) :=
    floor_scaled_tendsto hb hd.le
  constructor
  · have hh := h.div hA one_ne_zero
    rw [div_one] at hh
    apply hh.congr
    intro k
    change (_ / b^k) / (_ / b^k) = _
    rw [div_div_div_cancel_right₀ (hp k), emp_eq]
  · apply (h.div hB hd.ne').congr
    intro k
    change (_ / b^k) / (_ / b^k) = _
    rw [div_div_div_cancel_right₀ (hp k), emp_eq,
      prefix_split_count hμ hμ' ha ha' (endpoint_le_cutoff hb ha ha' k)
        (cutoff_le_endpoint hb ha ha' k), sub_self, max_self, add_zero]

-- Within the real-valued count model, the extrema occur at the cutoff and block endpoints.
lemma model_bounds {b d P y x : ℝ} (hd : 1 < d) (hP : 0 < P) (hP' : P < 1)
    (hPb : P*(b-1) = b-d) (hl : y ≤ x) (hu : x ≤ b*y) :
    (P/d)*x ≤ P*y + max 0 (x-d*y) ∧ P*y + max 0 (x-d*y) ≤ P*x := by
  have hQ : 0 < P/d := div_pos hP (zero_lt_one.trans hd)
  have hQ' : P/d ≤ 1 := (div_le_one (zero_lt_one.trans hd)).2 (hP'.le.trans hd.le)
  have hQd : P/d*d = P := div_mul_cancel₀ _ (zero_lt_one.trans hd).ne'
  constructor
  · rcases le_total x (d*y) with h | h
    · rw [max_eq_left (sub_nonpos.mpr h), add_zero]
      calc
        P/d*x ≤ P/d*(d*y) := mul_le_mul_of_nonneg_left h hQ.le
        _ = P*y := by rw [← mul_assoc, hQd]
    · rw [max_eq_right (sub_nonneg.mpr h)]
      have hh : (P/d)*(x-d*y) ≤ x-d*y :=
        mul_le_of_le_one_left (sub_nonneg.mpr h) hQ'
      rw [mul_sub, ← mul_assoc, hQd] at hh
      linarith
  · rw [← le_sub_iff_add_le', max_le_iff]
    constructor
    · exact sub_nonneg.mpr (mul_le_mul_of_nonneg_left hl hP.le)
    · have hh := mul_le_mul_of_nonneg_left hu (sub_nonneg.mpr hP'.le)
      have he := congrArg (fun z : ℝ => z*y) hPb
      linarith only [hh, show P*(b-1)*y = (b-d)*y from he]

lemma eventual_emp_bounds (hμ : 0 < μ) (hμ' : μ < 1) (ha : 0 < α) (ha' : α < 1)
    {ε : ℝ} (hε : 0 < ε) :
    ∀ᶠ N : ℕ in atTop, upper μ⁻¹ α / μ⁻¹^(1-α) - ε ≤ empCDF μ α N ∧
      empCDF μ α N ≤ upper μ⁻¹ α + ε := by
  let b := μ⁻¹
  let d := b^(1-α)
  let P := upper b α
  have hb : 1 < b := (one_lt_inv₀ hμ).2 hμ'
  have hp := upper_bounds hb ha ha'
  have herr : Tendsto (fun k : ℕ => ((k : ℝ)+2)/b^k) atTop (𝓝 0) := by
    have h := (tendsto_pow_const_div_const_pow_of_one_lt 1 hb).add
      ((tendsto_pow_const_div_const_pow_of_one_lt 0 hb).const_mul 2)
    simpa only [pow_one, pow_zero, ← mul_div_assoc, mul_one, ← add_div, mul_zero, add_zero] using h
  filter_upwards [eventually_ge_atTop 1,
    (herr.comp (blockIndex_tendsto hb)).eventually_lt_const hε] with N hN hsmall
  let k := blockIndex b N
  have hn : 0 < (N : ℝ) := Nat.cast_pos.mpr hN
  have hbounds := blockIndex_bounds hb hN
  have hl' : endpoint b k ≤ N := by
    exact_mod_cast (Nat.floor_le (show 0 ≤ b^k by positivity)).trans hbounds.1
  have hu' : N ≤ endpoint b (k+1) := Nat.le_floor hbounds.2.le
  have hsmall' : (k : ℝ)+2 ≤ ε*(N : ℝ) :=
    ((div_lt_iff₀ (pow_pos (zero_lt_one.trans hb) k)).1 hsmall).le.trans
      (mul_le_mul_of_nonneg_left hbounds.1 hε.le)
  have hcut := Nat.floor_le (show 0 ≤ d*b^k by positivity)
  have hcut' := Nat.lt_floor_add_one (d*b^k)
  change (cutoff b α k : ℝ) ≤ d*b^k at hcut
  change d*b^k < (cutoff b α k : ℝ)+1 at hcut'
  have hm1 : max 0 ((N : ℝ)-d*b^k) ≤ max 0 ((N : ℝ)-cutoff b α k) :=
    max_le_max_left _ (by linarith)
  have hm2 : max 0 ((N : ℝ)-cutoff b α k) ≤ max 0 ((N : ℝ)-d*b^k)+1 := by
    apply max_le
    · linarith [le_max_left (0:ℝ) ((N : ℝ)-d*b^k)]
    · linarith [le_max_right (0:ℝ) ((N : ℝ)-d*b^k)]
  have hmodel := model_bounds (threshold hb ha ha').1 hp.1 hp.2
    (upper_identity (α := α) hb) hbounds.1
    (show (N : ℝ) ≤ b*b^k by simpa only [← pow_succ'] using hbounds.2.le)
  have hcount := abs_le.mp (count_error hμ hμ' ha ha' k)
  rw [emp_eq, prefix_split_count hμ hμ' ha ha' hl' hu']
  constructor
  · apply (le_div_iff₀ hn).2
    change (P/d-ε)*(N : ℝ) ≤ _
    linarith only [hsmall', hm1, hmodel.1, hcount.1]
  · apply (div_le_iff₀ hn).2
    change _ ≤ (P+ε)*(N : ℝ)
    linarith only [hsmall', hm2, hmodel.2, hcount.2]

lemma harmonic_segment {a t : ℕ} (h : a ≤ t) :
    (∑ n ∈ Ioc a t, (n : ℝ)⁻¹) = (harmonic t : ℝ) - (harmonic a : ℝ) := by
  induction t, h using Nat.le_induction with
  | base => simp
  | succ t ht ih =>
    rw [sum_Ioc_succ_top ht, ih, harmonic_succ]
    push_cast
    ring

-- The Euler–Mascheroni errors cancel between the two ends of a block.
lemma weighted_block_limit (hb : 1 < b) (ha : 0 < α) (ha' : α < 1) :
    Tendsto (fun k : ℕ => ∑ n ∈ Ioc (cutoff b α k) (endpoint b (k+1)), (n : ℝ)⁻¹)
      atTop (𝓝 (α * Real.log b)) := by
  let d := b^(1-α)
  have bp := zero_lt_one.trans hb
  have dp : 0 < d := Real.rpow_pos_of_pos bp _
  have eTop : Tendsto (fun k : ℕ => endpoint b (k+1)) atTop atTop :=
    (endpoint_tendsto hb).comp (tendsto_add_atTop_nat 1)
  have tTop := cutoff_tendsto hb ha ha'
  have hU : Tendsto (fun k : ℕ => (endpoint b (k+1) : ℝ)/b^k) atTop (𝓝 b) := by
    simpa only [endpoint, pow_succ'] using floor_scaled_tendsto hb bp.le
  have hL : Tendsto (fun k : ℕ => (cutoff b α k : ℝ)/b^k) atTop (𝓝 d) :=
    floor_scaled_tendsto hb dp.le
  have hr : Tendsto (fun k : ℕ => (endpoint b (k+1) : ℝ)/(cutoff b α k : ℝ))
      atTop (𝓝 (b/d)) := by
    apply (hU.div hL dp.ne').congr
    intro k
    exact div_div_div_cancel_right₀ (pow_ne_zero k bp.ne') _ _
  have hlog := hr.log (div_ne_zero bp.ne' dp.ne')
  have hlog' : Tendsto (fun k : ℕ => Real.log (endpoint b (k+1) : ℝ) -
      Real.log (cutoff b α k : ℝ)) atTop (𝓝 (α * Real.log b)) := by
    rw [Real.log_div bp.ne' dp.ne', show Real.log d = (1-α)*Real.log b from Real.log_rpow bp _,
      show Real.log b - (1-α)*Real.log b = α*Real.log b by ring] at hlog
    apply hlog.congr
    intro k
    have e : 0 < (endpoint b (k+1) : ℝ) := Nat.cast_pos.mpr (endpoint_pos hb _)
    have t : 0 < (cutoff b α k : ℝ) :=
      Nat.cast_pos.mpr ((endpoint_pos hb k).trans (endpoint_le_cutoff hb ha ha' k))
    exact Real.log_div e.ne' t.ne'
  have hH := (Real.tendsto_harmonic_sub_log.comp eTop).sub
    (Real.tendsto_harmonic_sub_log.comp tTop)
  have h := hH.add hlog'
  rw [sub_self, zero_add] at h
  apply h.congr
  intro k
  rw [harmonic_segment (cutoff_le_endpoint hb ha ha' k)]
  simp only [Function.comp_apply]
  ring

lemma weighted_endpoint_limit (hμ : 0 < μ) (hμ' : μ < 1) (ha : 0 < α) (ha' : α < 1) :
    Tendsto (fun k : ℕ => selectedSum μ α (fun n => (n : ℝ)⁻¹) (endpoint μ⁻¹ k) / (k : ℝ))
      atTop (𝓝 (α * Real.log μ⁻¹)) := by
  let b := μ⁻¹
  have hb : 1 < b := (one_lt_inv₀ hμ).2 hμ'
  let w : ℕ → ℝ := fun k => ∑ n ∈ Ioc (cutoff b α k) (endpoint b (k+1)), (n : ℝ)⁻¹
  have hs (k : ℕ) : selectedSum μ α (fun n => (n : ℝ)⁻¹) (endpoint b k) =
      1 + ∑ i ∈ range k, w i := by
    induction k with
    | zero => simp [endpoint_zero, prefix_one ha]
    | succ k ih =>
      rw [prefix_split hμ hμ' ha ha'
        ((endpoint_le_cutoff hb ha ha' k).trans (cutoff_le_endpoint hb ha ha' k)) le_rfl,
        ih, sum_range_succ, add_assoc]
  have hC := (weighted_block_limit hb ha ha').cesaro
  have h := (tendsto_const_div_atTop_nhds_zero_nat (𝕜 := ℝ) 1).add hC
  rw [zero_add] at h
  apply h.congr
  intro k
  rw [hs, add_div]
  simp only [div_eq_inv_mul, w]

lemma succ_div_tendsto :
    Tendsto (fun k : ℕ => ((k : ℝ)+1)/(k : ℝ)) atTop (𝓝 1) := by
  have h := (tendsto_one_div_atTop_nhds_zero_nat (𝕜 := ℝ)).const_add 1
  simp only [add_zero] at h
  apply h.congr'
  filter_upwards [eventually_ne_atTop (0 : ℕ)] with k hk
  rw [add_div, div_self (Nat.cast_ne_zero.mpr hk : (k:ℝ) ≠ 0)]

lemma log_weighted_limit (hμ : 0 < μ) (hμ' : μ < 1) (ha : 0 < α) (ha' : α < 1) :
    Tendsto (logCDF μ α) atTop (𝓝 α) := by
  let b := μ⁻¹
  have hb : 1 < b := (one_lt_inv₀ hμ).2 hμ'
  have hlb := Real.log_pos hb
  let k := blockIndex b
  let W := selectedSum μ α (fun n => (n : ℝ)⁻¹)
  have kTop := blockIndex_tendsto hb
  have hW := weighted_endpoint_limit hμ hμ' ha ha'
  have hWs : Tendsto (fun j : ℕ => W (endpoint b (j+1)) / (j : ℝ)) atTop
      (𝓝 (α * Real.log b)) := by
    have h := (hW.comp (tendsto_add_atTop_nat 1)).mul succ_div_tendsto
    rw [mul_one] at h
    apply h.congr
    intro j
    change (W (endpoint b (j+1)) / ((j+1 : ℕ) : ℝ)) * (((j : ℝ)+1)/(j : ℝ)) = _
    push_cast
    have hne : (j : ℝ)+1 ≠ 0 := by positivity
    field_simp
  have hW' : Tendsto (fun N : ℕ => W N / (k N : ℝ)) atTop (𝓝 (α * Real.log b)) := by
    apply (hW.comp kTop).squeeze' (hWs.comp kTop)
    · filter_upwards [eventually_ge_atTop 1] with N hN
      have h := (blockIndex_bounds hb hN).1
      have he : endpoint b (k N) ≤ N := by
        exact_mod_cast (Nat.floor_le (show 0 ≤ b^(k N) by positivity)).trans h
      exact div_le_div_of_nonneg_right (prefix_mono (fun n => by positivity) he) (by positivity)
    · filter_upwards [eventually_ge_atTop 1] with N hN
      have he : N ≤ endpoint b (k N+1) := Nat.le_floor (blockIndex_bounds hb hN).2.le
      exact div_le_div_of_nonneg_right (prefix_mono (fun n => by positivity) he) (by positivity)
  have hLog : Tendsto (fun N : ℕ => Real.log (N : ℝ) / (k N : ℝ)) atTop (𝓝 (Real.log b)) := by
    have hHi := (succ_div_tendsto.comp kTop).mul_const (Real.log b)
    rw [one_mul] at hHi
    apply tendsto_const_nhds.squeeze' hHi
    · filter_upwards [eventually_ge_atTop 1, kTop.eventually_ge_atTop 1] with N hN hk
      have h := Real.log_le_log (show 0 < b^(k N) by positivity) (blockIndex_bounds hb hN).1
      rw [Real.log_pow] at h
      exact (le_div_iff₀ (Nat.cast_pos.mpr hk)).2 (by simpa only [mul_comm] using h)
    · filter_upwards [eventually_ge_atTop 1, kTop.eventually_ge_atTop 1] with N hN hk
      have h := Real.log_le_log (Nat.cast_pos.mpr hN) (blockIndex_bounds hb hN).2.le
      rw [Real.log_pow, Nat.cast_add, Nat.cast_one] at h
      change _ ≤ (((k N : ℝ)+1)/(k N : ℝ)) * Real.log b
      rw [div_mul_eq_mul_div]
      exact div_le_div_of_nonneg_right h (by positivity)
  have h := hW'.div hLog hlb.ne'
  rw [mul_div_cancel_right₀ α hlb.ne'] at h
  apply h.congr'
  filter_upwards [kTop.eventually_ge_atTop 1] with N hk
  change (W N/(k N : ℝ))/(Real.log (N : ℝ)/(k N : ℝ)) = _
  rw [div_div_div_cancel_right₀ (Nat.cast_pos.mpr hk : 0 < (k N : ℝ)).ne']
  rfl

lemma empirical_limits (hμ : 0 < μ) (hμ' : μ < 1) (ha : 0 < α) (ha' : α < 1) :
    liminf (empCDF μ α) atTop = upper μ⁻¹ α / μ⁻¹^(1-α) ∧
    limsup (empCDF μ α) atTop = upper μ⁻¹ α ∧
    ¬ Tendsto (empCDF μ α) atTop (𝓝 α) := by
  let b := μ⁻¹
  let P := upper b α
  let d := b^(1-α)
  have hb : 1 < b := (one_lt_inv₀ hμ).2 hμ'
  have hlow : atTop.IsBoundedUnder (· ≥ ·) (empCDF μ α) :=
    isBoundedUnder_of_eventually_ge ((eventual_emp_bounds hμ hμ' ha ha' zero_lt_one).mono
      (fun _ h => h.1))
  have hhigh : atTop.IsBoundedUnder (· ≤ ·) (empCDF μ α) :=
    isBoundedUnder_of_eventually_le ((eventual_emp_bounds hμ hμ' ha ha' zero_lt_one).mono
      (fun _ h => h.2))
  obtain ⟨haLim, hcLim⟩ := emp_endpoint_limits hμ hμ' ha ha'
  have haTop := endpoint_tendsto hb
  have hcTop := cutoff_tendsto hb ha ha'
  refine ⟨le_antisymm ?_ ?_, le_antisymm ?_ ?_, ?_⟩
  · exact liminf_le_of_le hlow (fun _ hy => ge_of_tendsto hcLim (hcTop.eventually hy))
  · apply (le_liminf_iff' hhigh.isCoboundedUnder_ge hlow).2
    intro y hy
    change y < P/d at hy
    exact (eventual_emp_bounds hμ hμ' ha ha' (sub_pos.mpr hy)).mono
      (fun _ h => by simpa [P, d, b] using h.1)
  · apply (limsup_le_iff' hlow.isCoboundedUnder_le hhigh).2
    intro y hy
    change P < y at hy
    exact (eventual_emp_bounds hμ hμ' ha ha' (sub_pos.mpr hy)).mono
      (fun _ h => by simpa [P, b] using h.2)
  · exact le_limsup_of_le hhigh (fun _ hy => le_of_tendsto haLim (haTop.eventually hy))
  · intro h
    have e1 := tendsto_nhds_unique haLim (h.comp haTop)
    have e2 := tendsto_nhds_unique hcLim (h.comp hcTop)
    have hd : 1 < d := (threshold hb ha ha').1
    have hp : 0 < P := (upper_bounds hb ha ha').1
    have hn : P/d < P := (div_lt_iff₀ (zero_lt_one.trans hd)).2
      (lt_mul_of_one_lt_right hp hd)
    exact hn.ne (e2.trans e1.symm)

lemma power_formulas (hμ : 0 < μ) (hμ' : μ < 1) :
    upper μ⁻¹ α / μ⁻¹^(1-α) = (μ ^ (-α) - 1) / (μ ^ (-1 : ℝ) - 1) ∧
    upper μ⁻¹ α = (1 - μ ^ α) / (1 - μ) := by
  have hb : 1 < μ⁻¹ := (one_lt_inv₀ hμ).2 hμ'
  have bp := zero_lt_one.trans hb
  have hA := Real.rpow_pos_of_pos hμ α
  have hd : μ⁻¹^(1-α) = μ⁻¹ * μ^α := by
    rw [Real.rpow_sub bp, Real.rpow_one, Real.inv_rpow hμ.le, div_inv_eq_mul]
  constructor
  · rw [upper, hd, Real.rpow_neg hμ.le, Real.rpow_neg_one]
    field_simp [hμ.ne', hA.ne', sub_ne_zero.mpr hb.ne']
  · rw [upper, hd]
    field_simp [hμ.ne', sub_ne_zero.mpr hb.ne', sub_ne_zero.mpr hμ'.ne']

end MO75642

theorem OMA.solution : type_of% @OMA.S_mo_75642.main := by
  intro μ hμ hμ'
  refine ⟨MO75642.dense_frac hμ hμ', ?_⟩
  intro α ha ha'
  obtain ⟨hl, hu, hn⟩ := MO75642.empirical_limits hμ hμ' ha ha'
  obtain ⟨el, eu⟩ := MO75642.power_formulas (α := α) hμ hμ'
  exact ⟨hl.trans el, hu.trans eu, hn, MO75642.log_weighted_limit hμ hμ' ha ha'⟩
