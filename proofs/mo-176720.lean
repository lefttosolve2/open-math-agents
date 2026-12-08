import OMAStatements.S_mo_176720

open OMA.S_mo_176720 MeasureTheory

lemma avg_sub_const {u : ℝ → ℝ} (hu : ∀ a b : ℝ, IntervalIntegrable u volume a b) {c d : ℝ}
    (h : c < d) (K : ℝ) :
    avg u c d - K = (d - c)⁻¹ * ∫ x in c..d, (u x - K) := by
  have hne : d - c ≠ 0 := by
    have : 0 < d - c := by linarith
    exact this.ne'
  rw [intervalIntegral.integral_sub (hu c d) intervalIntegrable_const,
    intervalIntegral.integral_const, smul_eq_mul]
  rw [show avg u c d = (d - c)⁻¹ * ∫ x in c..d, u x from rfl]
  field_simp

lemma osc_nonneg' {u : ℝ → ℝ} {c d : ℝ} (h : c < d) : 0 ≤ osc u c d := by
  unfold osc
  refine mul_nonneg (inv_nonneg.2 (by linarith)) ?_
  exact intervalIntegral.integral_nonneg h.le (fun _ _ => abs_nonneg _)

lemma int_abs_eq {u : ℝ → ℝ} {c d : ℝ} (h : c < d) :
    ∫ x in c..d, |u x - avg u c d| = (d - c) * osc u c d := by
  have hne : d - c ≠ 0 := by
    have : 0 < d - c := by linarith
    exact this.ne'
  unfold osc
  field_simp

lemma avg_sub_le {u : ℝ → ℝ} (hu : ∀ a b : ℝ, IntervalIntegrable u volume a b) {c c' d' d : ℝ}
    (h1 : c ≤ c') (h2 : c' < d') (h3 : d' ≤ d) (h4 : d - c ≤ 2 * (d' - c')) :
    |avg u c' d' - avg u c d| ≤ 2 * osc u c d := by
  have hcd : c < d := by linarith
  have hpos : 0 < d' - c' := by linarith
  have hint : IntervalIntegrable (fun x => |u x - avg u c d|) volume c d :=
    ((hu c d).sub intervalIntegrable_const).abs
  have e1 := avg_sub_const hu h2 (avg u c d)
  have e2 : |∫ x in c'..d', (u x - avg u c d)| ≤ ∫ x in c'..d', |u x - avg u c d| :=
    intervalIntegral.abs_integral_le_integral_abs h2.le
  have e3 : ∫ x in c'..d', |u x - avg u c d| ≤ ∫ x in c..d, |u x - avg u c d| :=
    intervalIntegral.integral_mono_interval h1 h2.le h3
      (Filter.Eventually.of_forall fun x => abs_nonneg _) hint
  have e4 := int_abs_eq (u := u) hcd
  have hosc : 0 ≤ osc u c d := osc_nonneg' hcd
  rw [e1, abs_mul, abs_of_pos (inv_pos.2 hpos), inv_mul_le_iff₀ hpos]
  nlinarith [mul_le_mul_of_nonneg_right h4 hosc]

lemma adj_le {u : ℝ → ℝ} (hu : ∀ a b : ℝ, IntervalIntegrable u volume a b) {r M : ℝ}
    (hM : ∀ c d : ℝ, c < d → d - c ≤ r → osc u c d ≤ M) {ℓ : ℝ} (hℓ : 0 < ℓ) (hr : 2 * ℓ ≤ r)
    (s : ℝ) : |avg u s (s + ℓ) - avg u (s + ℓ) (s + ℓ + ℓ)| ≤ 4 * M := by
  have hosc := hM s (s + ℓ + ℓ) (by linarith) (by linarith)
  have a1 := avg_sub_le hu (c := s) (c' := s) (d' := s + ℓ) (d := s + ℓ + ℓ) le_rfl
    (by linarith) (by linarith) (by linarith)
  have a2 := avg_sub_le hu (c := s) (c' := s + ℓ) (d' := s + ℓ + ℓ) (d := s + ℓ + ℓ)
    (by linarith) (by linarith) le_rfl (by linarith)
  have := abs_sub_le (avg u s (s + ℓ)) (avg u s (s + ℓ + ℓ)) (avg u (s + ℓ) (s + ℓ + ℓ))
  have h5 := abs_sub_comm (avg u (s + ℓ) (s + ℓ + ℓ)) (avg u s (s + ℓ + ℓ))
  linarith

lemma piece_le {u : ℝ → ℝ} (hu : ∀ a b : ℝ, IntervalIntegrable u volume a b) {r M : ℝ}
    (hM : ∀ c d : ℝ, c < d → d - c ≤ r → osc u c d ≤ M) {ℓ : ℝ} (hℓ : 0 < ℓ) (hr : ℓ ≤ r)
    (s K : ℝ) :
    ∫ x in s..s + ℓ, |u x - K| ≤ ℓ * M + ℓ * |avg u s (s + ℓ) - K| := by
  have hint : IntervalIntegrable (fun x => |u x - avg u s (s + ℓ)|) volume s (s + ℓ) :=
    ((hu s (s + ℓ)).sub intervalIntegrable_const).abs
  have hle : ∫ x in s..s + ℓ, |u x - K| ≤
      ∫ x in s..s + ℓ, (|u x - avg u s (s + ℓ)| + |avg u s (s + ℓ) - K|) := by
    refine intervalIntegral.integral_mono_on (by linarith)
      (((hu s (s + ℓ)).sub intervalIntegrable_const).abs) (hint.add intervalIntegrable_const)
      (fun x _ => ?_)
    have := abs_sub_le (u x) (avg u s (s + ℓ)) K
    exact this
  rw [intervalIntegral.integral_add hint intervalIntegrable_const,
    int_abs_eq (u := u) (by linarith : s < s + ℓ), intervalIntegral.integral_const,
    smul_eq_mul] at hle
  have h2 := hM s (s + ℓ) (by linarith) (by linarith)
  have := mul_le_mul_of_nonneg_left h2 hℓ.le
  linarith

lemma total_le {u : ℝ → ℝ} (hu : ∀ a b : ℝ, IntervalIntegrable u volume a b) {r M : ℝ}
    (hM : ∀ c d : ℝ, c < d → d - c ≤ r → osc u c d ≤ M) (hM0 : 0 ≤ M) {ℓ : ℝ} (hℓ : 0 < ℓ)
    (hr : 2 * ℓ ≤ r) (a : ℝ) (m : ℕ) :
    ∫ x in a..a + m * ℓ, |u x - avg u a (a + ℓ)| ≤ m * ℓ * (1 + 4 * m) * M := by
  set A : ℕ → ℝ := fun i => avg u (a + i * ℓ) (a + i * ℓ + ℓ) with hA
  have hA0 : A 0 = avg u a (a + ℓ) := by simp [hA]
  have hstep : ∀ i : ℕ, |A (i + 1) - A i| ≤ 4 * M := by
    intro i
    have e : a + ((i + 1 : ℕ) : ℝ) * ℓ = a + i * ℓ + ℓ := by push_cast; ring
    have := adj_le hu hM hℓ hr (a + i * ℓ)
    simp only [hA]
    rw [e, abs_sub_comm]
    exact this
  have hchain : ∀ i : ℕ, |A i - A 0| ≤ 4 * i * M := by
    intro i
    induction i with
    | zero => simp
    | succ n ih =>
      have := abs_sub_le (A (n + 1)) (A n) (A 0)
      have h2 := hstep n
      push_cast
      nlinarith
  induction m with
  | zero => simp
  | succ n ih =>
    have e : a + ((n + 1 : ℕ) : ℝ) * ℓ = a + n * ℓ + ℓ := by push_cast; ring
    rw [e, ← intervalIntegral.integral_add_adjacent_intervals (b := a + n * ℓ)
      (((hu a (a + n * ℓ)).sub intervalIntegrable_const).abs)
      (((hu (a + n * ℓ) (a + n * ℓ + ℓ)).sub intervalIntegrable_const).abs)]
    have hp := piece_le hu hM hℓ (by linarith) (a + n * ℓ) (avg u a (a + ℓ))
    have hc := hchain n
    rw [hA0] at hc
    have hn : (0 : ℝ) ≤ n := Nat.cast_nonneg n
    have h1 : ℓ * |avg u (a + n * ℓ) (a + n * ℓ + ℓ) - avg u a (a + ℓ)| ≤ ℓ * (4 * n * M) :=
      mul_le_mul_of_nonneg_left hc hℓ.le
    have h2 : (n : ℝ) * ℓ * (1 + 4 * n) * M + ℓ * (1 + 4 * n) * M ≤
        ((n + 1 : ℕ) : ℝ) * ℓ * (1 + 4 * ((n + 1 : ℕ) : ℝ)) * M := by
      push_cast
      have : 0 ≤ ℓ * M := mul_nonneg hℓ.le hM0
      nlinarith [mul_nonneg this hn, mul_nonneg (mul_nonneg this hn) hn]
    nlinarith

lemma int_abs_avg_le {u : ℝ → ℝ} (hu : ∀ a b : ℝ, IntervalIntegrable u volume a b) {c d : ℝ}
    (h : c < d) (K : ℝ) :
    ∫ x in c..d, |u x - avg u c d| ≤ 2 * ∫ x in c..d, |u x - K| := by
  have hpos : 0 < d - c := by linarith
  have e1 := avg_sub_const hu h K
  have e2 : |∫ x in c..d, (u x - K)| ≤ ∫ x in c..d, |u x - K| :=
    intervalIntegral.abs_integral_le_integral_abs h.le
  have hK : (d - c) * |avg u c d - K| ≤ ∫ x in c..d, |u x - K| := by
    rw [e1, abs_mul, abs_of_pos (inv_pos.2 hpos), ← mul_assoc, mul_inv_cancel₀ hpos.ne', one_mul]
    exact e2
  have hint : IntervalIntegrable (fun x => |u x - K|) volume c d :=
    ((hu c d).sub intervalIntegrable_const).abs
  have hle : ∫ x in c..d, |u x - avg u c d| ≤ ∫ x in c..d, (|u x - K| + |K - avg u c d|) := by
    refine intervalIntegral.integral_mono_on h.le
      (((hu c d).sub intervalIntegrable_const).abs) (hint.add intervalIntegrable_const)
      (fun x _ => ?_)
    exact abs_sub_le (u x) K (avg u c d)
  rw [intervalIntegral.integral_add hint intervalIntegrable_const, intervalIntegral.integral_const,
    smul_eq_mul, abs_sub_comm K] at hle
  linarith

theorem OMA.solution : type_of% @OMA.S_mo_176720.main := by
  intro u hu r M hr hM0 hM a b hab hb
  set L := b - a with hL
  have hLpos : 0 < L := by linarith
  set k : ℕ := ⌈2 * L / r⌉₊ with hk
  have hkpos : 0 < k := Nat.ceil_pos.2 (by positivity)
  have hk1 : 2 * L / r ≤ k := Nat.le_ceil _
  have hk2 : (k : ℝ) < 2 * L / r + 1 := Nat.ceil_lt_add_one (by positivity)
  have hkR : (0 : ℝ) < k := by exact_mod_cast hkpos
  set ℓ := L / k with hℓ
  have hℓpos : 0 < ℓ := by positivity
  have hkℓ : (k : ℝ) * ℓ = L := by rw [hℓ]; field_simp
  have h2ℓ : 2 * ℓ ≤ r := by
    have : 2 * L ≤ r * k := by
      rw [div_le_iff₀ hr] at hk1
      linarith
    rw [hℓ, ← mul_div_assoc, div_le_iff₀ hkR]
    linarith
  have hT := total_le hu hM hM0 hℓpos h2ℓ a k
  rw [hkℓ] at hT
  have hbe : a + L = b := by rw [hL]; ring
  rw [hbe] at hT
  have hI := int_abs_avg_le hu hab (avg u a (a + ℓ))
  have hosc : osc u a b = L⁻¹ * ∫ x in a..b, |u x - avg u a b| := by
    rw [hL]; rfl
  rw [hosc, inv_mul_le_iff₀ hLpos]
  have hk3 : (k : ℝ) ≤ 2 / r + 1 := by
    have : 2 * L / r ≤ 2 / r := by
      apply div_le_div_of_nonneg_right _ hr.le
      linarith
    linarith
  have hfin : (10 + 16 / r) * M * L ≥ 2 * (L * (1 + 4 * k) * M) := by
    have h16 : 16 / r = 8 * (2 / r) := by ring
    have : 2 * (1 + 4 * (k : ℝ)) ≤ 10 + 16 / r := by rw [h16]; linarith
    have hLM : 0 ≤ L * M := mul_nonneg hLpos.le hM0
    nlinarith [mul_le_mul_of_nonneg_right this hLM]
  linarith
