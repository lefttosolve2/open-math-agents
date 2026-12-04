import OMAStatements.S_mo_201098
import Mathlib

namespace OMA.MO201098
open OMA.S_mo_201098

lemma f_summable {x : ℝ} (hx : x ∈ Set.Ioo (0 : ℝ) 1) :
    Summable (fun k : ℕ => (-1 : ℝ) ^ k * x ^ (2 ^ k)) := by
  refine Summable.of_norm_bounded (summable_geometric_of_lt_one hx.1.le hx.2) ?_
  intro k
  rw [norm_mul, norm_pow, norm_neg, norm_one, one_pow, one_mul, norm_pow,
    Real.norm_of_nonneg hx.1.le]
  exact pow_le_pow_of_le_one hx.1.le hx.2.le (Nat.lt_two_pow_self).le

lemma f_sq {x : ℝ} (hx : x ∈ Set.Ioo (0 : ℝ) 1) : f (x ^ 2) = x - f x := by
  have hs := f_summable hx
  have h1 : f x = x + ∑' k : ℕ, (-1 : ℝ) ^ (k + 1) * x ^ (2 ^ (k + 1)) := by
    unfold f
    rw [hs.tsum_eq_zero_add]
    simp
  have h2 : f (x ^ 2) = ∑' k : ℕ, (-1 : ℝ) ^ k * x ^ (2 ^ (k + 1)) := by
    unfold f
    congr 1
    ext k
    rw [← pow_mul, pow_succ, mul_comm (2 ^ k) 2]
  have h3 : (∑' k : ℕ, (-1 : ℝ) ^ (k + 1) * x ^ (2 ^ (k + 1)))
      = - ∑' k : ℕ, (-1 : ℝ) ^ k * x ^ (2 ^ (k + 1)) := by
    rw [← tsum_neg]
    congr 1
    ext k
    rw [pow_succ]
    ring
  rw [h2]
  linarith

lemma g_summable_aux (L : ℝ) (c : ℕ → ℝ) (hc : ∀ m, 1 ≤ c m) :
    Summable (fun m : ℕ => L ^ m / (m.factorial * c m)) := by
  refine Summable.of_norm_bounded (Real.summable_pow_div_factorial |L|) ?_
  intro m
  have hf : (0 : ℝ) < m.factorial := by exact_mod_cast Nat.factorial_pos m
  rw [Real.norm_eq_abs, abs_div, abs_pow, abs_of_pos (mul_pos hf (by linarith [hc m]))]
  apply div_le_div_of_nonneg_left (by positivity) hf
  nlinarith [hc m]

lemma g_sq {x : ℝ} (hx : x ∈ Set.Ioo (0 : ℝ) 1) : g (x ^ 2) = x - g x := by
  set L := Real.log x with hL
  have hc : ∀ m : ℕ, (1 : ℝ) ≤ 1 + 2 ^ m := fun m => by
    have : (0 : ℝ) ≤ 2 ^ m := by positivity
    linarith
  have hs1 := g_summable_aux L (fun m => 1 + 2 ^ m) hc
  have hs2 := g_summable_aux (2 * L) (fun m => 1 + 2 ^ m) hc
  have hg2 : g (x ^ 2) = ∑' m : ℕ, (2 * L) ^ m / (m.factorial * (1 + 2 ^ m)) := by
    unfold g gb
    rw [Real.log_pow]
    push_cast
    rfl
  have hsum : g x + g (x ^ 2) = ∑' m : ℕ, L ^ m / m.factorial := by
    rw [hg2]
    unfold g gb
    rw [← hL, ← hs1.tsum_add hs2]
    congr 1
    ext m
    have hf : (0 : ℝ) < m.factorial := by exact_mod_cast Nat.factorial_pos m
    have h2 : (0 : ℝ) < 1 + 2 ^ m := by positivity
    rw [mul_pow]
    field_simp
  have hexp : (∑' m : ℕ, L ^ m / m.factorial) = x := by
    have := congrFun (NormedSpace.exp_eq_tsum_div (𝔸 := ℝ)) L
    rw [← this, ← Real.exp_eq_exp_ℝ, hL, Real.exp_log hx.1]
  linarith

lemma d_sq {x : ℝ} (hx : x ∈ Set.Ioo (0 : ℝ) 1) : d (x ^ 2) = - d x := by
  unfold d
  rw [f_sq hx, g_sq hx]
  ring

lemma sq_mem {x : ℝ} (hx : x ∈ Set.Ioo (0 : ℝ) 1) : x ^ 2 ∈ Set.Ioo (0 : ℝ) 1 :=
  ⟨pow_pos hx.1 2, by nlinarith [hx.1, hx.2]⟩

lemma pow_mem {x : ℝ} (hx : x ∈ Set.Ioo (0 : ℝ) 1) (n : ℕ) (hn : 0 < n) :
    x ^ n ∈ Set.Ioo (0 : ℝ) 1 :=
  ⟨pow_pos hx.1 n, pow_lt_one₀ hx.1.le hx.2 hn.ne'⟩

/-- General window lemma: a function invariant under `y ↦ y ^ b` on `(0,1)` takes on every
window `[x ^ b, x]` exactly its values on `(0,1)`. -/
lemma window {α : Type*} (φ : ℝ → α) (b : ℕ) (hb : 2 ≤ b)
    (hφ : ∀ y ∈ Set.Ioo (0 : ℝ) 1, φ (y ^ b) = φ y) {x : ℝ} (hx : x ∈ Set.Ioo (0 : ℝ) 1) :
    φ '' Set.Icc (x ^ b) x = φ '' Set.Ioo 0 1 := by
  have hb0 : 0 < b := by omega
  have hiter : ∀ m : ℕ, ∀ y ∈ Set.Ioo (0 : ℝ) 1, φ (y ^ (b ^ m)) = φ y := by
    intro m
    induction m with
    | zero => intro y _; simp
    | succ m ih =>
      intro y hy
      rw [pow_succ, pow_mul, hφ _ (pow_mem hy _ (pow_pos hb0 m)), ih y hy]
  apply Set.Subset.antisymm
  · apply Set.image_mono
    intro y hy
    exact ⟨lt_of_lt_of_le (pow_pos hx.1 b) hy.1, lt_of_le_of_lt hy.2 hx.2⟩
  · rintro _ ⟨y, hy, rfl⟩
    set a := - Real.log x with ha
    set t := - Real.log y with ht
    have ha0 : 0 < a := by rw [ha]; linarith [Real.log_neg hx.1 hx.2]
    have ht0 : 0 < t := by rw [ht]; linarith [Real.log_neg hy.1 hy.2]
    have hb1 : (1 : ℝ) < b := by exact_mod_cast (show 1 < b by omega)
    obtain ⟨n, hn1, hn2⟩ := exists_mem_Ico_zpow (div_pos ht0 ha0) hb1
    have hbpos : (0 : ℝ) < (b : ℝ) ^ n := zpow_pos (by linarith) n
    set s := t / (b : ℝ) ^ n with hs
    have hs1 : a ≤ s := by
      rw [hs, le_div_iff₀ hbpos]
      rw [le_div_iff₀ ha0] at hn1
      linarith
    have hs2 : s < b * a := by
      rw [hs, div_lt_iff₀ hbpos]
      rw [zpow_add_one₀ (by linarith), div_lt_iff₀ ha0] at hn2
      linarith
    have hs0 : 0 < s := lt_of_lt_of_le ha0 hs1
    refine ⟨Real.exp (-s), ⟨?_, ?_⟩, ?_⟩
    · have : x ^ b = Real.exp (-(b * a)) := by
        rw [ha, mul_neg, neg_neg, Real.exp_nat_mul, Real.exp_log hx.1]
      rw [this]
      exact Real.exp_le_exp.mpr (by linarith)
    · have : x = Real.exp (-a) := by rw [ha, neg_neg, Real.exp_log hx.1]
      conv_rhs => rw [this]
      exact Real.exp_le_exp.mpr (by linarith)
    · have hemem : Real.exp (-s) ∈ Set.Ioo (0 : ℝ) 1 :=
        ⟨Real.exp_pos _, Real.exp_lt_one_iff.mpr (by linarith)⟩
      have hy' : y = Real.exp (-t) := by rw [ht, neg_neg, Real.exp_log hy.1]
      obtain ⟨m, hm | hm⟩ := Int.eq_nat_or_neg n
      · -- t = b^m * s, so y = exp(-s)^(b^m)
        have : y = Real.exp (-s) ^ (b ^ m) := by
          rw [hy', ← Real.exp_nat_mul]
          congr 1
          rw [hs, hm, zpow_natCast]
          push_cast
          field_simp
        rw [this, hiter m _ hemem]
      · -- s = b^m * t, so exp(-s) = y^(b^m)
        have : Real.exp (-s) = y ^ (b ^ m) := by
          rw [hy', ← Real.exp_nat_mul]
          congr 1
          rw [hs, hm, zpow_neg, zpow_natCast]
          push_cast
          field_simp
        rw [this, hiter m _ hy]


lemma exp_sub_one_tsum (u : ℝ) :
    Real.exp u - 1 = ∑' m : ℕ, u ^ (m + 1) / ((m + 1).factorial : ℝ) := by
  have h := congrFun (NormedSpace.exp_eq_tsum_div (𝔸 := ℝ)) u
  rw [← Real.exp_eq_exp_ℝ] at h
  rw [h, (Real.summable_pow_div_factorial u).tsum_eq_zero_add]
  simp

/-- the double family -/
noncomputable def T (L b : ℝ) (h m : ℕ) : ℝ :=
  L ^ (m + 1) / ((m + 1).factorial : ℝ) * (-(b ^ (m + 1))⁻¹) ^ h

lemma c_eq {b : ℝ} (hb : 1 < b) {x : ℝ} (hx : x ∈ Set.Ioo (0 : ℝ) 1) (h : ℕ) :
    (-1 : ℝ) ^ h * (x ^ ((b ^ h)⁻¹) - 1) = ∑' m : ℕ, T (Real.log x) b h m := by
  have hb0 : (0 : ℝ) < b := by linarith
  rw [Real.rpow_def_of_pos hx.1, exp_sub_one_tsum, ← tsum_mul_left]
  congr 1
  ext m
  unfold T
  have hbh : (0 : ℝ) < b ^ h := pow_pos hb0 h
  rw [neg_pow ((b ^ (m + 1))⁻¹), mul_pow]
  simp only [inv_pow, ← pow_mul, mul_comm h (m + 1)]
  ring

lemma T_summable {b : ℝ} (hb : 1 < b) (L : ℝ) : Summable (Function.uncurry (T L b)) := by
  have hb0 : (0 : ℝ) < b := by linarith
  have h1 : Summable (fun h : ℕ => ‖(b⁻¹) ^ h‖) := by
    simp only [norm_pow, Real.norm_eq_abs, abs_inv, abs_of_pos hb0]
    exact summable_geometric_of_lt_one (by positivity) (inv_lt_one_of_one_lt₀ hb)
  have h2 : Summable (fun m : ℕ => ‖|L| ^ (m + 1) / ((m + 1).factorial : ℝ)‖) := by
    have := (summable_nat_add_iff 1).mpr (Real.summable_pow_div_factorial |L|)
    refine this.congr ?_
    intro m
    rw [Real.norm_eq_abs,
      abs_of_nonneg (by positivity : (0 : ℝ) ≤ |L| ^ (m + 1) / ((m + 1).factorial : ℝ))]
  refine Summable.of_norm_bounded (summable_mul_of_summable_norm h1 h2) ?_
  rintro ⟨h, m⟩
  simp only [Function.uncurry_apply_pair, T]
  rw [norm_mul, norm_div, norm_pow, norm_pow, Real.norm_eq_abs, Real.norm_eq_abs,
    Real.norm_eq_abs, abs_neg, abs_inv, abs_pow, abs_of_pos hb0]
  rw [mul_comm]
  have hf : (0 : ℝ) < ((m + 1).factorial : ℝ) := by exact_mod_cast Nat.factorial_pos _
  rw [abs_of_pos hf]
  apply mul_le_mul_of_nonneg_right _ (by positivity)
  apply pow_le_pow_left₀ (by positivity)
  apply inv_anti₀ hb0
  calc b = b ^ 1 := (pow_one b).symm
    _ ≤ b ^ (m + 1) := pow_le_pow_right₀ hb.le (by omega)

lemma inner_sum {b : ℝ} (hb : 1 < b) (L : ℝ) (m : ℕ) :
    ∑' h : ℕ, T L b h m = L ^ (m + 1) / ((m + 1).factorial : ℝ) * (1 + (b ^ (m + 1))⁻¹)⁻¹ := by
  have hb0 : (0 : ℝ) < b := by linarith
  unfold T
  rw [tsum_mul_left, tsum_geometric_of_abs_lt_one, sub_neg_eq_add]
  rw [abs_neg, abs_inv, abs_of_pos (pow_pos hb0 _)]
  apply inv_lt_one_of_one_lt₀
  calc (1 : ℝ) < b := hb
    _ = b ^ 1 := (pow_one b).symm
    _ ≤ b ^ (m + 1) := pow_le_pow_right₀ hb.le (by omega)

lemma c_summable {b : ℝ} (hb : 1 < b) {x : ℝ} (hx : x ∈ Set.Ioo (0 : ℝ) 1) :
    Summable (fun h : ℕ => (-1 : ℝ) ^ h * (x ^ ((b ^ h)⁻¹) - 1)) := by
  have := (T_summable hb (Real.log x)).prod
  refine this.congr ?_
  intro h
  rw [c_eq hb hx h]
  rfl

lemma c_bound {b : ℝ} (hb : 1 < b) {x : ℝ} (hx : x ∈ Set.Ioo (0 : ℝ) 1) (h : ℕ) :
    |(-1 : ℝ) ^ h * (x ^ ((b ^ h)⁻¹) - 1)| ≤ |Real.log x| * (b⁻¹) ^ h := by
  have hb0 : (0 : ℝ) < b := by linarith
  have hL : Real.log x < 0 := Real.log_neg hx.1 hx.2
  have he : (0 : ℝ) < (b ^ h)⁻¹ := inv_pos.mpr (pow_pos hb0 h)
  rw [abs_mul, abs_pow, abs_neg, abs_one, one_pow, one_mul, Real.rpow_def_of_pos hx.1]
  have hu : Real.log x * (b ^ h)⁻¹ ≤ 0 := mul_nonpos_of_nonpos_of_nonneg hL.le he.le
  have h1 : Real.exp (Real.log x * (b ^ h)⁻¹) ≤ 1 := Real.exp_le_one_iff.mpr hu
  have h2 := Real.add_one_le_exp (Real.log x * (b ^ h)⁻¹)
  rw [abs_of_nonpos (by linarith), abs_of_neg hL, inv_pow]
  nlinarith

lemma series_value {b : ℝ} (hb : 1 < b) {x : ℝ} (hx : x ∈ Set.Ioo (0 : ℝ) 1) :
    ∑' h : ℕ, (-1 : ℝ) ^ h * (x ^ ((b ^ h)⁻¹) - 1) = x - gb b x - 1 / 2 := by
  have hb0 : (0 : ℝ) < b := by linarith
  set L := Real.log x with hL
  have hcomm := (T_summable hb L).tsum_comm
  rw [tsum_congr (c_eq hb hx), ← hL, ← hcomm, tsum_congr (inner_sum hb L)]
  -- right-hand side
  have hexp : x = ∑' n : ℕ, L ^ n / (n.factorial : ℝ) := by
    have := congrFun (NormedSpace.exp_eq_tsum_div (𝔸 := ℝ)) L
    rw [← this, ← Real.exp_eq_exp_ℝ, hL, Real.exp_log hx.1]
  have hc : ∀ m : ℕ, (1 : ℝ) ≤ 1 + b ^ m := fun m => by
    have : (0 : ℝ) ≤ b ^ m := by positivity
    linarith
  have hs1 := Real.summable_pow_div_factorial L
  have hs2 := g_summable_aux L (fun m => 1 + b ^ m) hc
  have hdiff : x - gb b x = ∑' n : ℕ, (L ^ n / (n.factorial : ℝ) -
      L ^ n / ((n.factorial : ℝ) * (1 + b ^ n))) := by
    rw [hs1.tsum_sub hs2, ← hexp]
    rfl
  rw [hdiff, (hs1.sub hs2).tsum_eq_zero_add]
  simp only [pow_zero, Nat.factorial_zero, Nat.cast_one, div_one, one_mul]
  norm_num
  congr 1
  ext m
  have hf : (0 : ℝ) < ((m + 1).factorial : ℝ) := by exact_mod_cast Nat.factorial_pos _
  have hbm : (0 : ℝ) < b ^ (m + 1) := pow_pos hb0 _
  field_simp
  ring

lemma abel_q4 {b : ℝ} (hb : 1 < b) {x : ℝ} (hx : x ∈ Set.Ioo (0 : ℝ) 1) :
    Filter.Tendsto (fun r : ℝ => ∑' h : ℕ, (-1 : ℝ) ^ h * x ^ ((b ^ h)⁻¹) * r ^ h)
      (nhdsWithin 1 (Set.Iio 1)) (nhds (x - gb b x)) := by
  set c : ℕ → ℝ := fun h => (-1 : ℝ) ^ h * (x ^ ((b ^ h)⁻¹) - 1) with hcdef
  have hcs : Summable c := c_summable hb hx
  have hval : ∑' h, c h = x - gb b x - 1 / 2 := series_value hb hx
  have hA : Filter.Tendsto (fun r : ℝ => ∑' h, c h * r ^ h) (nhdsWithin 1 (Set.Iio 1))
      (nhds (x - gb b x - 1 / 2)) := by
    rw [← hval]
    exact Real.tendsto_tsum_powerSeries_nhdsWithin_lt hcs.hasSum.tendsto_sum_nat
  have hB : Filter.Tendsto (fun r : ℝ => (1 + r)⁻¹) (nhdsWithin 1 (Set.Iio 1))
      (nhds ((1 + 1)⁻¹)) := by
    apply tendsto_nhdsWithin_of_tendsto_nhds
    exact ((continuous_const.add continuous_id).tendsto 1).inv₀ (by norm_num)
  have hlim : x - gb b x = (x - gb b x - 1 / 2) + (1 + 1)⁻¹ := by norm_num
  rw [hlim]
  refine (hA.add hB).congr' ?_
  filter_upwards [Ioo_mem_nhdsLT (show (0 : ℝ) < 1 by norm_num)] with r hr
  have hb0 : (0 : ℝ) < b := by linarith
  have hr1 : |r| < 1 := by rw [abs_of_pos hr.1]; exact hr.2
  have hsA : Summable (fun h => c h * r ^ h) := by
    refine Summable.of_norm_bounded ((summable_geometric_of_lt_one (by positivity)
      (inv_lt_one_of_one_lt₀ hb)).mul_left |Real.log x|) ?_
    intro h
    rw [Real.norm_eq_abs, abs_mul, abs_pow]
    calc |c h| * |r| ^ h ≤ |c h| * 1 :=
          mul_le_mul_of_nonneg_left (pow_le_one₀ (abs_nonneg r) hr1.le) (abs_nonneg _)
      _ ≤ |Real.log x| * (b⁻¹) ^ h := by rw [mul_one]; exact c_bound hb hx h
  have hsB : Summable (fun h : ℕ => (-r) ^ h) :=
    summable_geometric_of_abs_lt_one (by rwa [abs_neg])
  have hgeo : ∑' h : ℕ, (-r) ^ h = (1 + r)⁻¹ := by
    rw [tsum_geometric_of_abs_lt_one (by rwa [abs_neg]), sub_neg_eq_add]
  show ∑' h, c h * r ^ h + (1 + r)⁻¹ = ∑' h : ℕ, (-1 : ℝ) ^ h * x ^ ((b ^ h)⁻¹) * r ^ h
  rw [← hgeo, ← hsA.tsum_add hsB]
  congr 1
  ext h
  rw [hcdef, neg_pow r h]
  ring

end OMA.MO201098

open OMA.MO201098 in
theorem OMA.solution : type_of% @OMA.S_mo_201098.main := by
  refine ⟨fun x hx => d_sq hx, fun x hx => ?_, fun x hx => ?_, fun b hb x hx => abel_q4 hb hx⟩
  · refine window (fun y => |OMA.S_mo_201098.d y|) 2 le_rfl ?_ hx
    intro y hy
    rw [d_sq hy, abs_neg]
  · refine window OMA.S_mo_201098.d 4 (by norm_num) ?_ hx
    intro y hy
    have : y ^ 4 = (y ^ 2) ^ 2 := by ring
    rw [this, d_sq (sq_mem hy), d_sq hy, neg_neg]
