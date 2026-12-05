import OMAStatements.S_mo_391126
import Mathlib

namespace Mo391126

open Filter Topology

private noncomputable def F (u : ℝ) : ℝ :=
  u ^ 2 * Real.cos (Real.pi / u ^ 2)

private noncomputable def f (u : ℝ) : ℝ :=
  if u = 0 then 0
  else 2 * u * Real.cos (Real.pi / u ^ 2) + 2 * Real.pi / u * Real.sin (Real.pi / u ^ 2)

private lemma hasDerivAt_F (u : ℝ) : HasDerivAt F (f u) u := by
  by_cases hu : u = 0
  · subst hu
    simp only [f, ↓reduceIte]
    rw [hasDerivAt_iff_tendsto_slope_zero]
    have hF0 : F 0 = 0 := by simp [F]
    have hbound : ∀ t : ℝ, t ≠ 0 → ‖t⁻¹ • (F (0 + t) - F 0)‖ ≤ ‖t‖ := by
      intro t ht
      rw [zero_add, hF0, sub_zero, F, smul_eq_mul, Real.norm_eq_abs, Real.norm_eq_abs]
      have : t⁻¹ * (t ^ 2 * Real.cos (Real.pi / t ^ 2)) = t * Real.cos (Real.pi / t ^ 2) := by
        field_simp [ht]
      rw [this, abs_mul]
      calc |t| * |Real.cos (Real.pi / t ^ 2)| ≤ |t| * 1 := by
            gcongr; exact Real.abs_cos_le_one _
        _ = |t| := mul_one _
    refine squeeze_zero_norm' (a := fun t => ‖t‖) ?_ ?_
    · filter_upwards [self_mem_nhdsWithin] with t ht
      exact hbound t ht
    · exact tendsto_norm_zero.mono_left nhdsWithin_le_nhds
  · simp only [f, hu, ↓reduceIte]
    have h1 : HasDerivAt (fun x : ℝ => x ^ 2) (2 * u) u := by
      simpa using (hasDerivAt_pow 2 u)
    have hu2 : u ^ 2 ≠ 0 := pow_ne_zero 2 hu
    have h2 : HasDerivAt (fun x : ℝ => Real.pi / x ^ 2) ((0 * u ^ 2 - Real.pi * (2 * u)) / (u ^ 2) ^ 2) u :=
      ((hasDerivAt_const u Real.pi).div h1 hu2).congr_of_eventuallyEq (Eventually.of_forall fun _ => rfl)
    have h3 : HasDerivAt (fun x : ℝ => Real.cos (Real.pi / x ^ 2))
        (-Real.sin (Real.pi / u ^ 2) * ((0 * u ^ 2 - Real.pi * (2 * u)) / (u ^ 2) ^ 2)) u :=
      (Real.hasDerivAt_cos _).comp u h2
    have h4 : HasDerivAt F
        (2 * u * Real.cos (Real.pi / u ^ 2) +
          u ^ 2 * (-Real.sin (Real.pi / u ^ 2) * ((0 * u ^ 2 - Real.pi * (2 * u)) / (u ^ 2) ^ 2))) u :=
      (h1.mul h3).congr_of_eventuallyEq (Eventually.of_forall fun _ => rfl)
    have hval : 2 * u * Real.cos (Real.pi / u ^ 2) +
          u ^ 2 * (-Real.sin (Real.pi / u ^ 2) * ((0 * u ^ 2 - Real.pi * (2 * u)) / (u ^ 2) ^ 2)) =
        2 * u * Real.cos (Real.pi / u ^ 2) + 2 * Real.pi / u * Real.sin (Real.pi / u ^ 2) := by
      field_simp [hu]
      ring
    rwa [hval] at h4

private noncomputable def c (k : ℕ) : ℝ :=
  1 / Real.sqrt ((k : ℝ) + 2)

private lemma c_pos (k : ℕ) : 0 < c k := by
  unfold c
  positivity

private lemma c_strictAnti : StrictAnti c := by
  intro a b hab
  unfold c
  have ha : (0 : ℝ) < (a : ℝ) + 2 := by positivity
  have hab' : (a : ℝ) + 2 < (b : ℝ) + 2 := by exact_mod_cast Nat.add_lt_add_right hab 2
  exact one_div_lt_one_div_of_lt (Real.sqrt_pos.mpr ha) (Real.sqrt_lt_sqrt ha.le hab')

private lemma c_tendsto_zero : Tendsto c atTop (𝓝 0) := by
  have h1 : Tendsto (fun k : ℕ => ((k : ℝ) + 2)) atTop atTop :=
    tendsto_natCast_atTop_atTop.atTop_add tendsto_const_nhds
  have h2 : Tendsto (fun k : ℕ => Real.sqrt ((k : ℝ) + 2)) atTop atTop :=
    Real.tendsto_sqrt_atTop.comp h1
  show Tendsto (fun k : ℕ => 1 / Real.sqrt ((k : ℝ) + 2)) atTop (𝓝 0)
  exact tendsto_const_nhds.div_atTop h2

private noncomputable def s (k : ℕ) : ℝ :=
  if Even k then 1 else 1 / 2

private lemma s_bounds (k : ℕ) : 1 / 2 ≤ s k ∧ s k ≤ 1 := by
  unfold s
  split_ifs <;> constructor <;> norm_num

private lemma s_pos (k : ℕ) : 0 < s k := by
  linarith [(s_bounds k).1]

private noncomputable def d (k : ℕ) : ℝ :=
  s k * (c k - c (k + 1))

private lemma d_nonneg (k : ℕ) : 0 ≤ d k := by
  unfold d
  have h1 : 0 < c k - c (k + 1) := sub_pos.mpr (c_strictAnti (Nat.lt_succ_self k))
  exact mul_nonneg (s_pos k).le h1.le

private lemma summable_c_diff : Summable (fun k => c k - c (k + 1)) := by
  have hsum : HasSum (fun k => c k - c (k + 1)) (c 0 - 0) := by
    rw [hasSum_iff_tendsto_nat_of_nonneg (fun k => sub_nonneg.mpr (c_strictAnti.antitone (Nat.le_succ k)))]
    have htel : ∀ n : ℕ, ∑ k ∈ Finset.range n, (c k - c (k + 1)) = c 0 - c n := by
      intro n
      induction n with
      | zero => simp
      | succ n ih => rw [Finset.sum_range_succ, ih]; ring
    simp_rw [htel]
    exact tendsto_const_nhds.sub c_tendsto_zero
  exact hsum.summable

private lemma summable_d : Summable d := by
  refine Summable.of_nonneg_of_le d_nonneg (fun k => ?_) summable_c_diff
  unfold d
  have h1 : 0 ≤ c k - c (k + 1) := sub_nonneg.mpr (c_strictAnti.antitone (Nat.le_succ k))
  nlinarith [(s_bounds k).2]

private noncomputable def y (m : ℕ) : ℝ :=
  ∑' k : ℕ, d (m + k)

private lemma y_sub_succ (m : ℕ) : y m - y (m + 1) = s m * (c m - c (m + 1)) := by
  have hs : Summable (fun k => d (m + k)) := summable_d.comp_injective (add_right_injective m)
  have h := hs.tsum_eq_zero_add
  have hshift : (∑' k : ℕ, d (m + (k + 1))) = y (m + 1) := by
    unfold y
    congr 1
    ext k
    rw [add_assoc, add_comm 1 k]
  change (∑' k : ℕ, d (m + k)) - y (m + 1) = s m * (c m - c (m + 1))
  rw [h, add_zero, hshift]
  unfold d
  ring

private lemma y_bounds (m : ℕ) : (1 / 2) * c m ≤ y m ∧ y m ≤ c m := by
  have htel : HasSum (fun k => c (m + k) - c (m + k + 1)) (c m) := by
    rw [hasSum_iff_tendsto_nat_of_nonneg (fun k => sub_nonneg.mpr (c_strictAnti.antitone (Nat.le_succ _)))]
    have hsum : ∀ n : ℕ, ∑ k ∈ Finset.range n, (c (m + k) - c (m + k + 1)) = c m - c (m + n) := by
      intro n
      induction n with
      | zero => simp
      | succ n ih =>
        rw [Finset.sum_range_succ, ih]
        have : m + (n + 1) = m + n + 1 := by omega
        rw [this]; ring
    simp_rw [hsum]
    have hlim : Tendsto (fun n => c (m + n)) atTop (𝓝 0) := by
      simpa [Function.comp_def, add_comm m] using c_tendsto_zero.comp (tendsto_add_atTop_nat m)
    simpa using tendsto_const_nhds.sub hlim
  have hs_d : Summable (fun k => d (m + k)) := summable_d.comp_injective (add_right_injective m)
  constructor
  · have hhalf : HasSum (fun k => (1 / 2) * (c (m + k) - c (m + k + 1))) ((1 / 2) * c m) :=
      htel.mul_left (1 / 2)
    rw [← hhalf.tsum_eq]
    refine Summable.tsum_le_tsum (fun k => ?_) hhalf.summable hs_d
    unfold d
    have hpos : 0 ≤ c (m + k) - c (m + k + 1) :=
      sub_nonneg.mpr (c_strictAnti.antitone (Nat.le_succ _))
    nlinarith [(s_bounds (m + k)).1]
  · rw [← htel.tsum_eq]
    refine Summable.tsum_le_tsum (fun k => ?_) hs_d htel.summable
    unfold d
    have hpos : 0 ≤ c (m + k) - c (m + k + 1) :=
      sub_nonneg.mpr (c_strictAnti.antitone (Nat.le_succ _))
    nlinarith [(s_bounds (m + k)).2]

private lemma y_tendsto_zero : Tendsto y atTop (𝓝 0) := by
  refine squeeze_zero (fun m => by linarith [(y_bounds m).1, c_pos m]) (fun m => (y_bounds m).2) c_tendsto_zero

private lemma y_strictAnti : StrictAnti y := by
  refine strictAnti_nat_of_succ_lt (fun m => ?_)
  have h := y_sub_succ m
  have hpos : 0 < s m * (c m - c (m + 1)) :=
    mul_pos (s_pos m) (sub_pos.mpr (c_strictAnti (Nat.lt_succ_self m)))
  linarith

private noncomputable def idx (u : ℝ) : ℕ :=
  Nat.floor (1 / u ^ 2) - 2

private lemma idx_spec {u : ℝ} (hu0 : 0 < u) (hu1 : u ≤ c 0) :
    c (idx u + 1) < u ∧ u ≤ c (idx u) := by
  have hsq : 2 ≤ 1 / u ^ 2 := by
    have hc0 : c 0 ^ 2 = 1 / 2 := by
      unfold c
      rw [div_pow, one_pow]
      norm_num
    have hle : u ^ 2 ≤ 1 / 2 := by
      calc u ^ 2 ≤ c 0 ^ 2 := pow_le_pow_left₀ hu0.le hu1 2
        _ = 1 / 2 := hc0
    have hu2pos : 0 < u ^ 2 := pow_pos hu0 2
    rw [le_div_iff₀ hu2pos]
    linarith
  have hfl_ge : 2 ≤ Nat.floor (1 / u ^ 2) := Nat.le_floor hsq
  have hfl_le : (Nat.floor (1 / u ^ 2) : ℝ) ≤ 1 / u ^ 2 := Nat.floor_le (by positivity)
  have hfl_lt : 1 / u ^ 2 < (Nat.floor (1 / u ^ 2) : ℝ) + 1 := Nat.lt_floor_add_one _
  have hidx_cast : ((idx u : ℝ) + 2) = (Nat.floor (1 / u ^ 2) : ℝ) := by
    unfold idx
    have : Nat.floor (1 / u ^ 2) - 2 + 2 = Nat.floor (1 / u ^ 2) := Nat.sub_add_cancel hfl_ge
    exact_mod_cast this
  have hidx1_cast : ((idx u + 1 : ℕ) : ℝ) + 2 = (Nat.floor (1 / u ^ 2) : ℝ) + 1 := by
    push_cast; linarith
  have hu2pos : 0 < u ^ 2 := pow_pos hu0 2
  constructor
  · unfold c
    rw [hidx1_cast, div_lt_iff₀ (Real.sqrt_pos.mpr (by positivity))]
    have h1 : 1 < u ^ 2 * ((Nat.floor (1 / u ^ 2) : ℝ) + 1) := by
      rw [div_lt_iff₀ hu2pos] at hfl_lt
      linarith
    have h2 : (1 : ℝ) < (u * Real.sqrt ((Nat.floor (1 / u ^ 2) : ℝ) + 1)) ^ 2 := by
      rw [mul_pow, Real.sq_sqrt (by positivity)]
      exact h1
    nlinarith [sq_nonneg (u * Real.sqrt ((Nat.floor (1 / u ^ 2) : ℝ) + 1) - 1),
      mul_pos hu0 (Real.sqrt_pos.mpr (by positivity : (0 : ℝ) < (Nat.floor (1 / u ^ 2) : ℝ) + 1))]
  · unfold c
    rw [hidx_cast, le_div_iff₀ (Real.sqrt_pos.mpr (by positivity))]
    have h1 : u ^ 2 * (Nat.floor (1 / u ^ 2) : ℝ) ≤ 1 := by
      rw [le_div_iff₀ hu2pos] at hfl_le
      linarith
    have h2 : (u * Real.sqrt (Nat.floor (1 / u ^ 2) : ℝ)) ^ 2 ≤ 1 ^ 2 := by
      rw [mul_pow, Real.sq_sqrt (by positivity), one_pow]
      exact h1
    nlinarith [mul_nonneg hu0.le (Real.sqrt_nonneg (Nat.floor (1 / u ^ 2) : ℝ))]

private lemma idx_eq_of_mem {k : ℕ} {u : ℝ} (h1 : c (k + 1) < u) (h2 : u ≤ c k) :
    idx u = k := by
  have hu0 : 0 < u := lt_trans (c_pos (k + 1)) h1
  have hu1 : u ≤ c 0 := le_trans h2 (c_strictAnti.antitone (Nat.zero_le k))
  have ⟨ha, hb⟩ := idx_spec hu0 hu1
  by_contra hne
  rcases lt_or_gt_of_ne hne with hlt | hgt
  · have hle : idx u + 1 ≤ k := hlt
    have : c k ≤ c (idx u + 1) := c_strictAnti.antitone hle
    linarith
  · have hle : k + 1 ≤ idx u := hgt
    have : c (idx u) ≤ c (k + 1) := c_strictAnti.antitone hle
    linarith

private noncomputable def g (u : ℝ) : ℝ :=
  if u ≤ 0 then u
  else if u ≤ c 0 then
    let k := idx u
    y (k + 1) + s k * (u - c (k + 1))
  else
    y 0 + (u - c 0)

private lemma g_eq_on_Icc {k : ℕ} {u : ℝ} (h1 : c (k + 1) ≤ u) (h2 : u ≤ c k) :
    g u = y (k + 1) + s k * (u - c (k + 1)) := by
  have hu0 : ¬ u ≤ 0 := not_le.mpr (lt_of_lt_of_le (c_pos (k + 1)) h1)
  have hu1 : u ≤ c 0 := le_trans h2 (c_strictAnti.antitone (Nat.zero_le k))
  rcases eq_or_lt_of_le h1 with rfl | hlt
  · simp only [g, hu0, hu1, ↓reduceIte, sub_self, mul_zero, add_zero]
    have hidx : idx (c (k + 1)) = k + 1 :=
      idx_eq_of_mem (c_strictAnti (Nat.lt_succ_self (k + 1))) le_rfl
    rw [hidx]
    have := y_sub_succ (k + 1)
    linarith
  · simp only [g, hu0, hu1, ↓reduceIte]
    rw [idx_eq_of_mem hlt h2]

private lemma g_c (k : ℕ) : g (c k) = y k := by
  rw [g_eq_on_Icc (c_strictAnti.antitone (Nat.le_succ k)) le_rfl]
  have := y_sub_succ k
  linarith

private lemma g_lip_pos {u v : ℝ} (hu : 0 < u) (huv : u ≤ v) (hv : v ≤ c 0) :
    (1 / 2) * (v - u) ≤ g v - g u ∧ g v - g u ≤ v - u := by
  have ⟨hu1, hu2⟩ := idx_spec hu (le_trans huv hv)
  have ⟨hv1, hv2⟩ := idx_spec (lt_of_lt_of_le hu huv) hv
  have hgu := g_eq_on_Icc hu1.le hu2
  have hgv := g_eq_on_Icc hv1.le hv2
  set ku := idx u
  set kv := idx v
  have hkv_le_ku : kv ≤ ku := by
    by_contra hlt
    push Not at hlt
    have : c kv ≤ c (ku + 1) := c_strictAnti.antitone hlt
    linarith
  -- Helper: for any m ≤ n, 1/2*(c m - c n) ≤ y m - y n ≤ c m - c n
  have hyn : ∀ m n : ℕ, m ≤ n →
      (1 / 2) * (c m - c n) ≤ y m - y n ∧ y m - y n ≤ c m - c n := by
    intro m n hmn
    induction hmn with
    | refl => simp
    | @step n hmn ih =>
      have hsub := y_sub_succ n
      have hpos : 0 ≤ c n - c (n + 1) := sub_nonneg.mpr (c_strictAnti.antitone (Nat.le_succ n))
      have ⟨hs1, hs2⟩ := s_bounds n
      constructor <;> nlinarith
  rcases eq_or_lt_of_le hkv_le_ku with heq | hlt
  · rw [heq] at hgv
    have ⟨hs1, hs2⟩ := s_bounds ku
    rw [hgv, hgu]
    constructor <;> nlinarith
  · have hmid := hyn (kv + 1) ku hlt
    have ⟨hs1u, hs2u⟩ := s_bounds ku
    have ⟨hs1v, hs2v⟩ := s_bounds kv
    have hysu := y_sub_succ ku
    -- g v - g u = (g v - y (kv+1)) + (y (kv+1) - y ku) + (y ku - g u)
    have hgu_diff : y ku - g u = s ku * (c ku - u) := by
      rw [hgu]; linarith
    have hgv_diff : g v - y (kv + 1) = s kv * (v - c (kv + 1)) := by
      rw [hgv]; ring
    have hsplit : g v - g u = (g v - y (kv + 1)) + (y (kv + 1) - y ku) + (y ku - g u) := by ring
    have hv_split : v - u = (v - c (kv + 1)) + (c (kv + 1) - c ku) + (c ku - u) := by ring
    rw [hsplit, hgv_diff, hgu_diff, hv_split]
    constructor <;> nlinarith

private lemma g_biLip {u v : ℝ} (huv : u ≤ v) :
    (1 / 2) * (v - u) ≤ g v - g u ∧ g v - g u ≤ v - u := by
  have g_zero : g 0 = 0 := by simp [g]
  have g_pos_zero : ∀ w : ℝ, 0 < w → w ≤ c 0 → (1 / 2) * w ≤ g w ∧ g w ≤ w := by
    intro w hw0 hw1
    have ⟨h1, h2⟩ := idx_spec hw0 hw1
    have hgw := g_eq_on_Icc h1.le h2
    have ⟨hy1, hy2⟩ := y_bounds (idx w + 1)
    have ⟨hs1, hs2⟩ := s_bounds (idx w)
    rw [hgw]
    constructor <;> nlinarith
  by_cases hv0 : v ≤ 0
  · have hu0 : u ≤ 0 := le_trans huv hv0
    simp only [g, hu0, hv0, ↓reduceIte]
    constructor <;> linarith
  · push Not at hv0
    by_cases hu0 : u ≤ 0
    · have hgu : g u = u := by simp [g, hu0]
      by_cases hvc : v ≤ c 0
      · have ⟨h1, h2⟩ := g_pos_zero v hv0 hvc
        rw [hgu]; constructor <;> linarith
      · push Not at hvc
        have hgv : g v = y 0 + (v - c 0) := by
          simp [g, not_le.mpr hv0, not_le.mpr hvc]
        have ⟨hy1, hy2⟩ := y_bounds 0
        rw [hgu, hgv]; constructor <;> linarith
    · push Not at hu0
      by_cases hvc : v ≤ c 0
      · exact g_lip_pos hu0 huv hvc
      · push Not at hvc
        have hgv : g v = y 0 + (v - c 0) := by
          simp [g, not_le.mpr hv0, not_le.mpr hvc]
        by_cases huc : u ≤ c 0
        · have ⟨h1, h2⟩ := g_lip_pos hu0 huc le_rfl
          rw [g_c 0] at h1 h2
          rw [hgv]; constructor <;> linarith
        · push Not at huc
          have hgu : g u = y 0 + (u - c 0) := by
            simp [g, not_le.mpr hu0, not_le.mpr huc]
          rw [hgu, hgv]; constructor <;> linarith

private lemma g_strictMono : StrictMono g := by
  intro u v huv
  have h := (g_biLip huv.le).1
  linarith

private lemma g_continuous : Continuous g := by
  rw [Metric.continuous_iff]
  intro x ε hε
  refine ⟨ε, hε, fun y hy => ?_⟩
  rw [Real.dist_eq] at hy ⊢
  rcases le_total x y with hxy | hyx
  · have ⟨h1, h2⟩ := g_biLip hxy
    rw [abs_of_nonneg (by linarith)]
    linarith [le_abs_self (y - x), abs_sub_comm y x]
  · have ⟨h1, h2⟩ := g_biLip hyx
    rw [abs_sub_comm, abs_of_nonneg (by linarith)]
    linarith [le_abs_self (x - y), abs_sub_comm x y]

private lemma g_surjective : Function.Surjective g := by
  have htop : Tendsto g atTop atTop := by
    rw [tendsto_atTop_atTop]
    intro b
    refine ⟨max 0 (2 * b), fun x hx => ?_⟩
    have hx0 : 0 ≤ x := le_trans (le_max_left _ _) hx
    have h1 := (g_biLip hx0).1
    have hg0 : g 0 = 0 := by simp [g]
    have hxb : 2 * b ≤ x := le_trans (le_max_right _ _) hx
    linarith
  have hbot : Tendsto g atBot atBot := by
    rw [tendsto_atBot_atBot]
    intro b
    refine ⟨min 0 b, fun x hx => ?_⟩
    have hx0 : x ≤ 0 := le_trans hx (min_le_left _ _)
    have hgx : g x = x := by simp [g, hx0]
    have hxb : x ≤ b := le_trans hx (min_le_right _ _)
    linarith
  exact g_continuous.surjective htop hbot

private noncomputable def gHomeo : ℝ ≃ₜ ℝ :=
  (StrictMono.orderIsoOfSurjective g g_strictMono g_surjective).toHomeomorph

private lemma gHomeo_apply (u : ℝ) : gHomeo u = g u := rfl

private lemma hHomeo_eq_on_Icc {k : ℕ} {x : ℝ} (h1 : y (k + 1) ≤ x) (h2 : x ≤ y k) :
    gHomeo.symm x = c (k + 1) + (s k)⁻¹ * (x - y (k + 1)) := by
  have hspos := s_pos k
  set u := c (k + 1) + (s k)⁻¹ * (x - y (k + 1))
  have hu1 : c (k + 1) ≤ u := by
    have : 0 ≤ (s k)⁻¹ * (x - y (k + 1)) := mul_nonneg (inv_nonneg.mpr hspos.le) (sub_nonneg.mpr h1)
    linarith
  have hu2 : u ≤ c k := by
    have hsub := y_sub_succ k
    have hle : x - y (k + 1) ≤ s k * (c k - c (k + 1)) := by linarith
    have : (s k)⁻¹ * (x - y (k + 1)) ≤ c k - c (k + 1) := by
      calc (s k)⁻¹ * (x - y (k + 1)) ≤ (s k)⁻¹ * (s k * (c k - c (k + 1))) :=
            mul_le_mul_of_nonneg_left hle (inv_nonneg.mpr hspos.le)
        _ = c k - c (k + 1) := by field_simp [hspos.ne']
    linarith
  have hgu : gHomeo u = x := by
    rw [gHomeo_apply, g_eq_on_Icc hu1 hu2]
    change y (k + 1) + s k * (c (k + 1) + (s k)⁻¹ * (x - y (k + 1)) - c (k + 1)) = x
    field_simp [hspos.ne']
    ring
  rw [← hgu, gHomeo.symm_apply_apply]

private lemma F_c (k : ℕ) : F (c k) = (-1 : ℝ) ^ k / ((k : ℝ) + 2) := by
  unfold F c
  have hpos : (0 : ℝ) < (k : ℝ) + 2 := by positivity
  have hsq : (1 / Real.sqrt ((k : ℝ) + 2)) ^ 2 = 1 / ((k : ℝ) + 2) := by
    rw [div_pow, one_pow, Real.sq_sqrt hpos.le]
  rw [hsq]
  have hdiv : Real.pi / (1 / ((k : ℝ) + 2)) = (((k + 2 : ℕ) : ℝ)) * Real.pi := by
    push_cast; field_simp [hpos.ne']
  rw [hdiv, Real.cos_nat_mul_pi]
  have hpow : (-1 : ℝ) ^ (k + 2) = (-1 : ℝ) ^ k := by
    rw [pow_add]; norm_num
  rw [hpow]
  ring

/-- A real derivative can lose its antiderivative under a homeomorphic change of variable. -/
private theorem proof_main : ∃ (f F : ℝ → ℝ) (h : ℝ ≃ₜ ℝ), (∀ x, HasDerivAt F (f x) x) ∧
    ¬ ∃ G : ℝ → ℝ, ∀ x, HasDerivAt G (f (h x)) x := by
  refine ⟨f, F, gHomeo.symm, hasDerivAt_F, ?_⟩
  rintro ⟨G, hG⟩
  -- On each [y (k+1), y k], G (y k) - G (y (k+1)) = s k * (F (c k) - F (c (k+1)))
  have hstep : ∀ k : ℕ, G (y k) - G (y (k + 1)) = s k * (F (c k) - F (c (k + 1))) := by
    intro k
    let H : ℝ → ℝ := fun x => G x - s k * F (gHomeo.symm x)
    have hH_cont : ContinuousOn H (Set.Icc (y (k + 1)) (y k)) := by
      have hGc : Continuous G := continuous_iff_continuousAt.mpr (fun x => (hG x).continuousAt)
      have hFc : Continuous F := continuous_iff_continuousAt.mpr (fun x => (hasDerivAt_F x).continuousAt)
      exact (hGc.sub (continuous_const.mul (hFc.comp gHomeo.symm.continuous))).continuousOn
    have hH_deriv : ∀ x ∈ Set.Ioo (y (k + 1)) (y k), HasDerivAt H 0 x := by
      intro x hx
      have hlin : gHomeo.symm =ᶠ[𝓝 x] (fun t => c (k + 1) + (s k)⁻¹ * (t - y (k + 1))) := by
        filter_upwards [Ioo_mem_nhds hx.1 hx.2] with t ht
        exact hHomeo_eq_on_Icc ht.1.le ht.2.le
      have hder_h : HasDerivAt gHomeo.symm (s k)⁻¹ x := by
        refine HasDerivAt.congr_of_eventuallyEq ?_ hlin
        have h1 : HasDerivAt (fun t : ℝ => t - y (k + 1)) 1 x := (hasDerivAt_id x).sub_const _
        have h2 : HasDerivAt (fun t : ℝ => (s k)⁻¹ * (t - y (k + 1))) ((s k)⁻¹ * 1) x := h1.const_mul _
        simpa using h2.const_add (c (k + 1))
      have hder_Fh : HasDerivAt (fun t => F (gHomeo.symm t)) (f (gHomeo.symm x) * (s k)⁻¹) x :=
        (hasDerivAt_F (gHomeo.symm x)).comp x hder_h
      have hder_sFh : HasDerivAt (fun t => s k * F (gHomeo.symm t)) (f (gHomeo.symm x)) x := by
        have hsne := (s_pos k).ne'
        have hmul : s k * (f (gHomeo.symm x) * (s k)⁻¹) = f (gHomeo.symm x) := by
          rw [← mul_assoc, mul_comm (s k), mul_assoc, mul_inv_cancel₀ hsne, mul_one]
        rw [← hmul]
        exact hder_Fh.const_mul (s k)
      have hsub : HasDerivAt (fun t => G t - s k * F (gHomeo.symm t)) (f (gHomeo.symm x) - f (gHomeo.symm x)) x :=
        ((hG x).sub hder_sFh).congr_of_eventuallyEq (Eventually.of_forall fun _ => rfl)
      simpa [H, sub_self] using hsub
    have hlt : y (k + 1) < y k := y_strictAnti (Nat.lt_succ_self k)
    obtain ⟨_, _, hslope⟩ := exists_hasDerivAt_eq_slope H (fun _ => 0) hlt hH_cont
      (fun x hx => hH_deriv x hx)
    have hconst : H (y k) = H (y (k + 1)) := by
      have hne : y k - y (k + 1) ≠ 0 := sub_ne_zero.mpr hlt.ne'
      have hzero : (H (y k) - H (y (k + 1))) / (y k - y (k + 1)) = 0 := hslope.symm
      rw [div_eq_zero_iff] at hzero
      rcases hzero with h | h
      · linarith
      · exact absurd h hne
    have hhyk : gHomeo.symm (y k) = c k := by rw [← g_c k, ← gHomeo_apply, gHomeo.symm_apply_apply]
    have hhyk1 : gHomeo.symm (y (k + 1)) = c (k + 1) := by
      rw [← g_c (k + 1), ← gHomeo_apply, gHomeo.symm_apply_apply]
    simp only [H, hhyk, hhyk1] at hconst
    linarith
  -- Pair consecutive steps: G (y (2*n)) - G (y (2*n + 2)) ≥ 1 / (2*n + 2)
  have hpair : ∀ n : ℕ, 1 / (2 * (n : ℝ) + 2) ≤ G (y (2 * n)) - G (y (2 * n + 2)) := by
    intro n
    have h1 := hstep (2 * n)
    have h2 := hstep (2 * n + 1)
    have hs1 : s (2 * n) = 1 := by simp [s]
    have hs2 : s (2 * n + 1) = 1 / 2 := by
      unfold s
      have : ¬ Even (2 * n + 1) := by intro ⟨r, hr⟩; omega
      simp [this]
    rw [hs1] at h1
    rw [hs2] at h2
    have hFc0 := F_c (2 * n)
    have hFc1 := F_c (2 * n + 1)
    have hFc2 := F_c (2 * n + 2)
    have hp0 : (-1 : ℝ) ^ (2 * n) = 1 := by simp [pow_mul]
    have hp1 : (-1 : ℝ) ^ (2 * n + 1) = -1 := by simp [pow_add, pow_mul]
    have hp2 : (-1 : ℝ) ^ (2 * n + 2) = 1 := by simp [pow_add, pow_mul]
    rw [hp0] at hFc0; rw [hp1] at hFc1; rw [hp2] at hFc2
    have hsum : G (y (2 * n)) - G (y (2 * n + 2)) =
        (G (y (2 * n)) - G (y (2 * n + 1))) + (G (y (2 * n + 1)) - G (y (2 * n + 2))) := by ring
    rw [hsum, h1, h2, hFc0, hFc1, hFc2]
    push_cast
    have hpos1 : (0 : ℝ) < 2 * (n : ℝ) + 3 := by positivity
    have hpos2 : (0 : ℝ) < 2 * (n : ℝ) + 4 := by positivity
    have hdiff : (1 / (2 * (n : ℝ) + 4)) ≤ 1 / (2 * (n : ℝ) + 3) :=
      one_div_le_one_div_of_le hpos1 (by linarith)
    have h3 : 2 * (n : ℝ) + 1 + 2 = 2 * (n : ℝ) + 3 := by ring
    have h4 : 2 * (n : ℝ) + 2 + 2 = 2 * (n : ℝ) + 4 := by ring
    rw [h3, h4, neg_div]
    linarith
  -- Sum from n = 0 to N - 1
  have htel : ∀ N : ℕ,
      (1 / 2 : ℝ) * ∑ n ∈ Finset.range N, (1 / ((n : ℝ) + 1)) ≤ G (y 0) - G (y (2 * N)) := by
    intro N
    have hsum_G : ∑ n ∈ Finset.range N, (G (y (2 * n)) - G (y (2 * n + 2))) =
        G (y 0) - G (y (2 * N)) := by
      induction N with
      | zero => simp
      | succ N ih =>
        rw [Finset.sum_range_succ, ih]
        have : 2 * (N + 1) = 2 * N + 2 := by omega
        rw [this]; ring
    rw [← hsum_G, Finset.mul_sum]
    refine Finset.sum_le_sum (fun n _ => ?_)
    have h := hpair n
    have heq : (1 / 2 : ℝ) * (1 / ((n : ℝ) + 1)) = 1 / (2 * (n : ℝ) + 2) := by
      have : (n : ℝ) + 1 ≠ 0 := by positivity
      field_simp [this]
    linarith
  -- G (y 0) - G (y (2 * N)) → G (y 0) - G 0, contradicting harmonic divergence
  have hG_cont : ContinuousAt G 0 := (hG 0).continuousAt
  have hy2 : Tendsto (fun N : ℕ => y (2 * N)) atTop (𝓝 0) :=
    y_tendsto_zero.comp (tendsto_atTop_mono (fun n : ℕ => show n ≤ 2 * n by omega) tendsto_id)
  have hlim : Tendsto (fun N : ℕ => G (y 0) - G (y (2 * N))) atTop (𝓝 (G (y 0) - G 0)) :=
    tendsto_const_nhds.sub (hG_cont.tendsto.comp hy2)
  have hharm : Tendsto (fun N : ℕ => (1 / 2 : ℝ) * ∑ n ∈ Finset.range N, (1 / ((n : ℝ) + 1)))
      atTop atTop := by
    exact Real.tendsto_sum_range_one_div_nat_succ_atTop.const_mul_atTop (by norm_num : (0 : ℝ) < 1 / 2)
  have htop : Tendsto (fun N : ℕ => G (y 0) - G (y (2 * N))) atTop atTop :=
    tendsto_atTop_mono htel hharm
  exact not_tendsto_atTop_of_tendsto_nhds hlim htop

end Mo391126

theorem OMA.solution : type_of% @OMA.S_mo_391126.main := Mo391126.proof_main
