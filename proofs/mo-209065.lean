import OMAStatements.S_mo_209065

open OMA.S_mo_209065 Set Filter Topology

lemma P209065_Vbdd (V : ℝ → ℝ) (hV : Continuous V) (a B : ℝ) :
    ∃ M : ℝ, 0 ≤ M ∧ ∀ x ∈ Set.Icc a B, |V x| ≤ M := by
  obtain ⟨C, hC⟩ := isCompact_Icc.exists_bound_of_continuousOn (f := V) hV.continuousOn
  refine ⟨max C 0, le_max_right _ _, fun x hx => ?_⟩
  have := hC x hx
  rw [Real.norm_eq_abs] at this
  exact this.trans (le_max_left _ _)

lemma P209065_gron {E E' : ℝ → ℝ} {a B K ε δ : ℝ}
    (hE : ∀ x, HasDerivAt E (E' x) x) (h0 : |E a| ≤ δ)
    (hb : ∀ x ∈ Set.Ico a B, |E' x| ≤ K * |E x| + ε) :
    ∀ x ∈ Set.Icc a B, |E x| ≤ gronwallBound δ K ε (x - a) := by
  have := norm_le_gronwallBound_of_norm_deriv_right_le (f := E) (f' := E') (δ := δ) (K := K)
    (ε := ε) (a := a) (b := B) (fun x _ => (hE x).continuousAt.continuousWithinAt)
    (fun x _ => (hE x).hasDerivWithinAt) (by simpa using h0) (by simpa using hb)
  simpa using this

lemma P209065_energy (V : ℝ → ℝ) (a B M μ : ℝ) (hM : ∀ x ∈ Set.Icc a B, |V x| ≤ M)
    (w w' : ℝ → ℝ) (h1 : ∀ x, HasDerivAt w (w' x) x)
    (h2 : ∀ x, HasDerivAt w' ((V x - μ) * w x) x) (h0 : w a ^ 2 + w' a ^ 2 ≤ 1) :
    ∀ x ∈ Set.Icc a B, w x ^ 2 + w' x ^ 2 ≤ Real.exp ((1 + M + |μ|) * (x - a)) := by
  have hE : ∀ x, HasDerivAt (fun y => w y ^ 2 + w' y ^ 2)
      (2 * w x * w' x + 2 * w' x * ((V x - μ) * w x)) x := by
    intro x
    have := ((h1 x).mul (h1 x)).add ((h2 x).mul (h2 x))
    have e : (fun y => w y ^ 2 + w' y ^ 2) = fun y => w y * w y + w' y * w' y := by
      ext y; ring
    rw [e]
    exact this.congr_deriv (by ring)
  have key := P209065_gron (a := a) (B := B) (K := 1 + M + |μ|) (ε := 0) (δ := 1) hE
    (by rw [abs_of_nonneg (by positivity)]; exact h0) (by
      intro x hx
      have hx' : x ∈ Set.Icc a B := ⟨hx.1, hx.2.le⟩
      have hVx := hM x hx'
      rw [abs_of_nonneg (by positivity : (0:ℝ) ≤ w x ^ 2 + w' x ^ 2)]
      have e : 2 * w x * w' x + 2 * w' x * ((V x - μ) * w x)
          = (2 * w x * w' x) * (1 + V x - μ) := by ring
      rw [e, abs_mul, add_zero]
      have h3 : |2 * w x * w' x| ≤ w x ^ 2 + w' x ^ 2 := by
        rw [abs_le]; constructor <;> nlinarith [sq_nonneg (w x + w' x), sq_nonneg (w x - w' x)]
      have h4 : |1 + V x - μ| ≤ 1 + M + |μ| := by
        calc |1 + V x - μ| ≤ |1 + V x| + |μ| := by
              rw [sub_eq_add_neg]; exact (abs_add_le _ _).trans (by rw [abs_neg])
          _ ≤ (1 + |V x|) + |μ| := by
              have : |1 + V x| ≤ |(1:ℝ)| + |V x| := abs_add_le _ _
              simp only [abs_one] at this; linarith
          _ ≤ 1 + M + |μ| := by linarith
      calc |2 * w x * w' x| * |1 + V x - μ| ≤ (w x ^ 2 + w' x ^ 2) * (1 + M + |μ|) :=
            mul_le_mul h3 h4 (abs_nonneg _) (by positivity)
        _ = (1 + M + |μ|) * (w x ^ 2 + w' x ^ 2) := by ring)
  intro x hx
  have := key x hx
  rw [gronwallBound_ε0, abs_of_nonneg (by positivity)] at this
  simpa using this

lemma P209065_close (V : ℝ → ℝ) (a B M ν μ : ℝ) (hM : ∀ x ∈ Set.Icc a B, |V x| ≤ M)
    (hM0 : 0 ≤ M) (hμ : |μ - ν| ≤ 1) (u u' w w' : ℝ → ℝ)
    (hu1 : ∀ x, HasDerivAt u (u' x) x) (hu2 : ∀ x, HasDerivAt u' ((V x - ν) * u x) x)
    (hw1 : ∀ x, HasDerivAt w (w' x) x) (hw2 : ∀ x, HasDerivAt w' ((V x - μ) * w x) x)
    (hua : u a = 0) (hua' : u' a = 1) (hwa : w a = 0) (hwa' : w' a = 1) :
    ∀ x ∈ Set.Icc a B, (w x - u x) ^ 2 + (w' x - u' x) ^ 2 ≤
      |μ - ν| * (Real.exp ((2 + M + |ν|) * (B - a)) * Real.exp ((2 + M + |ν|) * (B - a))) := by
  set K : ℝ := 2 + M + |ν| with hK
  have hKpos : 2 ≤ K := by rw [hK]; have := abs_nonneg ν; linarith
  set C : ℝ := Real.exp (K * (B - a)) with hC
  have hen : ∀ x ∈ Set.Icc a B, w x ^ 2 + w' x ^ 2 ≤ C := by
    intro x hx
    have := P209065_energy V a B M μ hM w w' hw1 hw2 (by rw [hwa, hwa']; norm_num) x hx
    refine this.trans (Real.exp_le_exp.mpr ?_)
    have h1 : 1 + M + |μ| ≤ K := by
      have : |μ| ≤ |ν| + |μ - ν| := by
        calc |μ| = |(μ - ν) + ν| := by ring_nf
          _ ≤ |μ - ν| + |ν| := abs_add_le _ _
          _ = |ν| + |μ - ν| := add_comm _ _
      rw [hK]; linarith
    have h2 : x - a ≤ B - a := by linarith [hx.2]
    have h3 : 0 ≤ x - a := by linarith [hx.1]
    have h4 : 0 ≤ 1 + M + |μ| := by positivity
    calc (1 + M + |μ|) * (x - a) ≤ K * (x - a) := mul_le_mul_of_nonneg_right h1 h3
      _ ≤ K * (B - a) := mul_le_mul_of_nonneg_left h2 (by linarith)
  have hE : ∀ x, HasDerivAt (fun y => (w y - u y) ^ 2 + (w' y - u' y) ^ 2)
      (2 * (w x - u x) * (w' x - u' x) + 2 * (w' x - u' x) *
        ((V x - μ) * w x - (V x - ν) * u x)) x := by
    intro x
    have h1 := (hw1 x).sub (hu1 x)
    have h2 := (hw2 x).sub (hu2 x)
    have := (h1.mul h1).add (h2.mul h2)
    have e : (fun y => (w y - u y) ^ 2 + (w' y - u' y) ^ 2) =
        fun y => (w y - u y) * (w y - u y) + (w' y - u' y) * (w' y - u' y) := by
      ext y; ring
    rw [e]
    exact this.congr_deriv (by simp only [Pi.sub_apply]; ring)
  have key := P209065_gron (a := a) (B := B) (K := K) (ε := |μ - ν| * C) (δ := 0) hE
    (by rw [hwa, hwa', hua, hua']; norm_num) (by
      intro x hx
      have hx' : x ∈ Set.Icc a B := ⟨hx.1, hx.2.le⟩
      have hVx := hM x hx'
      have hDnn : (0:ℝ) ≤ (w x - u x) ^ 2 + (w' x - u' x) ^ 2 := by positivity
      rw [abs_of_nonneg hDnn]
      have e : 2 * (w x - u x) * (w' x - u' x) + 2 * (w' x - u' x) *
          ((V x - μ) * w x - (V x - ν) * u x) =
          (2 * (w x - u x) * (w' x - u' x)) * (1 + V x - ν) +
          (ν - μ) * (2 * (w' x - u' x) * w x) := by ring
      rw [e]
      have h3 : |2 * (w x - u x) * (w' x - u' x)| ≤ (w x - u x) ^ 2 + (w' x - u' x) ^ 2 := by
        rw [abs_le]; constructor <;>
          nlinarith [sq_nonneg ((w x - u x) + (w' x - u' x)), sq_nonneg ((w x - u x) - (w' x - u' x))]
      have h4 : |1 + V x - ν| ≤ 1 + M + |ν| := by
        calc |1 + V x - ν| ≤ |1 + V x| + |ν| := by
              rw [sub_eq_add_neg]; exact (abs_add_le _ _).trans (by rw [abs_neg])
          _ ≤ (1 + |V x|) + |ν| := by
              have : |1 + V x| ≤ |(1:ℝ)| + |V x| := abs_add_le _ _
              simp only [abs_one] at this; linarith
          _ ≤ 1 + M + |ν| := by linarith
      have h5 : |2 * (w' x - u' x) * w x| ≤ (w' x - u' x) ^ 2 + w x ^ 2 := by
        rw [abs_le]; constructor <;>
          nlinarith [sq_nonneg ((w' x - u' x) + w x), sq_nonneg ((w' x - u' x) - w x)]
      have hwx := hen x hx'
      have hsq : (w' x - u' x) ^ 2 + w x ^ 2 ≤ ((w x - u x) ^ 2 + (w' x - u' x) ^ 2) + C := by
        nlinarith [sq_nonneg (w' x), sq_nonneg (w x - u x), sq_nonneg (w' x - u' x)]
      have hD1 : |2 * (w x - u x) * (w' x - u' x) * (1 + V x - ν)| ≤
          (1 + M + |ν|) * ((w x - u x) ^ 2 + (w' x - u' x) ^ 2) := by
        rw [abs_mul]
        calc |2 * (w x - u x) * (w' x - u' x)| * |1 + V x - ν|
            ≤ ((w x - u x) ^ 2 + (w' x - u' x) ^ 2) * (1 + M + |ν|) :=
              mul_le_mul h3 h4 (abs_nonneg _) (by positivity)
          _ = _ := by ring
      have hD2 : |(ν - μ) * (2 * (w' x - u' x) * w x)| ≤
          |μ - ν| * (((w x - u x) ^ 2 + (w' x - u' x) ^ 2) + C) := by
        rw [abs_mul, abs_sub_comm ν μ]
        exact mul_le_mul_of_nonneg_left (h5.trans hsq) (abs_nonneg _)
      have hC0 : 0 ≤ C := (Real.exp_pos _).le
      have hD3 : |μ - ν| * ((w x - u x) ^ 2 + (w' x - u' x) ^ 2) ≤
          (w x - u x) ^ 2 + (w' x - u' x) ^ 2 := by
        calc _ ≤ 1 * ((w x - u x) ^ 2 + (w' x - u' x) ^ 2) :=
              mul_le_mul_of_nonneg_right hμ hDnn
          _ = _ := one_mul _
      calc _ ≤ |2 * (w x - u x) * (w' x - u' x) * (1 + V x - ν)| +
            |(ν - μ) * (2 * (w' x - u' x) * w x)| := abs_add_le _ _
        _ ≤ K * ((w x - u x) ^ 2 + (w' x - u' x) ^ 2) + |μ - ν| * C := by
            rw [hK]; nlinarith [hD1, hD2, hD3])
  intro x hx
  have h := key x hx
  rw [abs_of_nonneg (by positivity)] at h
  have hKne : K ≠ 0 := by linarith
  rw [gronwallBound_of_K_ne_0 hKne] at h
  simp only [zero_mul, zero_add] at h
  refine h.trans ?_
  have hexp : Real.exp (K * (x - a)) ≤ C := by
    rw [hC]; exact Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_left (by linarith [hx.2]) (by linarith))
  have hexp1 : 0 ≤ Real.exp (K * (x - a)) - 1 := by
    have : (1:ℝ) ≤ Real.exp (K * (x - a)) := Real.one_le_exp (by
      have := hx.1; nlinarith)
    linarith
  have hε : 0 ≤ |μ - ν| * C := by positivity
  calc |μ - ν| * C / K * (Real.exp (K * (x - a)) - 1)
      ≤ |μ - ν| * C * (Real.exp (K * (x - a)) - 1) := by
        have : |μ - ν| * C / K ≤ |μ - ν| * C := div_le_self hε (by linarith)
        exact mul_le_mul_of_nonneg_right this hexp1
    _ ≤ |μ - ν| * C * C := mul_le_mul_of_nonneg_left (by linarith) hε
    _ = _ := by ring

lemma P209065_green (V : ℝ → ℝ) (a b ν μ : ℝ) (u u' w w' : ℝ → ℝ)
    (hu1 : ∀ x, HasDerivAt u (u' x) x) (hu2 : ∀ x, HasDerivAt u' ((V x - ν) * u x) x)
    (hw1 : ∀ x, HasDerivAt w (w' x) x) (hw2 : ∀ x, HasDerivAt w' ((V x - μ) * w x) x)
    (hua : u a = 0) (hwa : w a = 0) (hwb : w b = 0) :
    (μ - ν) * ∫ x in a..b, u x * w x = -(u b * w' b) := by
  have hF : ∀ x, HasDerivAt (fun y => u' y * w y - u y * w' y) ((μ - ν) * (u x * w x)) x := by
    intro x
    have := ((hu2 x).mul (hw1 x)).sub ((hu1 x).mul (hw2 x))
    exact this.congr_deriv (by ring)
  have hcu : Continuous u := continuous_iff_continuousAt.2 fun x => (hu1 x).continuousAt
  have hcw : Continuous w := continuous_iff_continuousAt.2 fun x => (hw1 x).continuousAt
  have hint : IntervalIntegrable (fun x => (μ - ν) * (u x * w x)) MeasureTheory.volume a b :=
    (continuous_const.mul (hcu.mul hcw)).intervalIntegrable _ _
  have := intervalIntegral.integral_eq_sub_of_hasDerivAt (fun x _ => hF x) hint
  rw [intervalIntegral.integral_const_mul] at this
  rw [this]
  simp only [hwb, hwa, hua]
  ring

lemma P209065_normalize (V : ℝ → ℝ) (a b l : ℝ) (u u' : ℝ → ℝ) (h : IsDirEig V a b l u u') :
    ∃ v v' : ℝ → ℝ, IsDirEig V a b l v v' ∧ v' a = 1 := by
  obtain ⟨h1, h2, h3, h4, h5, h6⟩ := h
  refine ⟨fun x => u x / u' a, fun x => u' x / u' a, ⟨fun x => (h1 x).div_const _,
    fun x => ?_, by simp [h3], by simp [h4], div_ne_zero h5 h5, div_ne_zero h6 h5⟩, by simp [h5]⟩
  have := (h2 x).div_const (u' a)
  refine this.congr_deriv ?_
  ring

lemma P209065_limits (V : ℝ → ℝ) (hV : Continuous V) (a : ℝ) (lam : ℝ → ℝ)
    (W W' : ℝ → ℝ → ℝ)
    (hW : ∀ b, a < b → IsDirEig V a b (lam b) (W b) (W' b) ∧ W' b a = 1)
    (hcont : ContinuousOn lam (Set.Ioi a)) (b0 : ℝ) (hb0 : a < b0) (u u' : ℝ → ℝ)
    (hu1 : ∀ x, HasDerivAt u (u' x) x) (hu2 : ∀ x, HasDerivAt u' ((V x - lam b0) * u x) x)
    (hua : u a = 0) (hua' : u' a = 1) :
    Tendsto (fun b => W' b b) (𝓝 b0) (𝓝 (u' b0)) ∧
    Tendsto (fun b => ∫ x in a..b, u x * W b x) (𝓝 b0) (𝓝 (∫ x in a..b0, u x ^ 2)) := by
  set B := b0 + 1 with hB
  obtain ⟨M, hM0, hM⟩ := P209065_Vbdd V hV a B
  set K := 2 + M + |lam b0| with hK
  set c0 := Real.exp (K * (B - a)) * Real.exp (K * (B - a)) with hc0
  have hlamc : ContinuousAt lam b0 := hcont.continuousAt (Ioi_mem_nhds hb0)
  have hδ : Tendsto (fun b => |lam b - lam b0|) (𝓝 b0) (𝓝 0) := by
    have := (hlamc.tendsto.sub_const (lam b0)).abs
    simpa using this
  have hε : Tendsto (fun b => Real.sqrt (|lam b - lam b0| * c0)) (𝓝 b0) (𝓝 0) := by
    have h0 : Tendsto (fun b => |lam b - lam b0| * c0) (𝓝 b0) (𝓝 0) := by
      simpa using hδ.mul_const c0
    have := (Real.continuous_sqrt.tendsto 0).comp h0
    rw [Real.sqrt_zero] at this
    exact this
  have hev : ∀ᶠ b in 𝓝 b0, a < b ∧ b ≤ B ∧ |lam b - lam b0| ≤ 1 := by
    have h1 : ∀ᶠ b in 𝓝 b0, a < b := Ioi_mem_nhds hb0
    have h2 : ∀ᶠ b in 𝓝 b0, b < B := Iio_mem_nhds (by linarith)
    have h3 : ∀ᶠ b in 𝓝 b0, |lam b - lam b0| < 1 := hδ.eventually (Iio_mem_nhds one_pos)
    filter_upwards [h1, h2, h3] with b a1 a2 a3 using ⟨a1, a2.le, a3.le⟩
  have hclose : ∀ᶠ b in 𝓝 b0, a < b ∧ b ≤ B ∧
      (∀ x ∈ Set.Icc a b, |W b x - u x| ≤ Real.sqrt (|lam b - lam b0| * c0)) ∧
      |W' b b - u' b| ≤ Real.sqrt (|lam b - lam b0| * c0) := by
    filter_upwards [hev] with b ⟨hab, hbB, hb1⟩
    obtain ⟨⟨hw1, hw2, hwa, hwb, _, _⟩, hwa'⟩ := hW b hab
    have key := P209065_close V a B M (lam b0) (lam b) hM hM0 hb1 u u' (W b) (W' b) hu1 hu2
      hw1 hw2 hua hua' hwa hwa'
    refine ⟨hab, hbB, fun x hx => ?_, ?_⟩
    · have := key x ⟨hx.1, hx.2.trans hbB⟩
      exact Real.abs_le_sqrt (by nlinarith [sq_nonneg (W' b x - u' x)])
    · have := key b ⟨hab.le, hbB⟩
      exact Real.abs_le_sqrt (by nlinarith [sq_nonneg (W b b - u b)])
  have hcu : Continuous u := continuous_iff_continuousAt.2 fun x => (hu1 x).continuousAt
  have hcu' : Continuous u' := continuous_iff_continuousAt.2 fun x => (hu2 x).continuousAt
  constructor
  · have F1 : Tendsto (fun b => W' b b - u' b) (𝓝 b0) (𝓝 0) := by
      refine squeeze_zero_norm' ?_ hε
      filter_upwards [hclose] with b hb
      simpa [Real.norm_eq_abs] using hb.2.2.2
    have := F1.add (hcu'.tendsto b0)
    simpa using this
  · obtain ⟨Mu, hMu⟩ := isCompact_Icc.exists_bound_of_continuousOn (f := u) (s := Set.Icc a B)
      hcu.continuousOn
    have F2a : Tendsto (fun b => ∫ x in a..b, u x * (W b x - u x)) (𝓝 b0) (𝓝 0) := by
      have hbd : Tendsto (fun b => max Mu 0 * Real.sqrt (|lam b - lam b0| * c0) * (B - a))
          (𝓝 b0) (𝓝 0) := by
        have := (hε.const_mul (max Mu 0)).mul_const (B - a)
        simpa using this
      refine squeeze_zero_norm' ?_ hbd
      filter_upwards [hclose] with b ⟨hab, hbB, hx, _⟩
      have hle : ‖∫ x in a..b, u x * (W b x - u x)‖ ≤
          (max Mu 0 * Real.sqrt (|lam b - lam b0| * c0)) * |b - a| := by
        apply intervalIntegral.norm_integral_le_of_norm_le_const
        intro x hx'
        rw [Set.uIoc_of_le hab.le] at hx'
        have hx2 : x ∈ Set.Icc a b := ⟨hx'.1.le, hx'.2⟩
        have h1 : |u x| ≤ max Mu 0 := by
          have := hMu x ⟨hx2.1, hx2.2.trans hbB⟩
          rw [Real.norm_eq_abs] at this
          exact this.trans (le_max_left _ _)
        rw [Real.norm_eq_abs, abs_mul]
        exact mul_le_mul h1 (hx x hx2) (abs_nonneg _) (le_max_right _ _)
      refine hle.trans ?_
      rw [abs_of_nonneg (sub_nonneg.2 hab.le)]
      refine mul_le_mul_of_nonneg_left ?_ (mul_nonneg (le_max_right _ _) (Real.sqrt_nonneg _))
      linarith
    have F2b : Tendsto (fun b => ∫ x in a..b, u x ^ 2) (𝓝 b0) (𝓝 (∫ x in a..b0, u x ^ 2)) :=
      (intervalIntegral.continuous_primitive
        (fun s t => (hcu.pow 2).intervalIntegrable s t) a).tendsto b0
    have := F2a.add F2b
    rw [zero_add] at this
    refine this.congr' ?_
    filter_upwards [hclose] with b ⟨hab, _, _, _⟩
    obtain ⟨⟨hw1, _, _, _, _, _⟩, _⟩ := hW b hab
    have hcw : Continuous (W b) := continuous_iff_continuousAt.2 fun x => (hw1 x).continuousAt
    rw [← intervalIntegral.integral_add (f := fun x => u x * (W b x - u x))
      (g := fun x => u x ^ 2) ((hcu.mul (hcw.sub hcu)).intervalIntegrable _ _)
      ((hcu.pow 2).intervalIntegrable _ _)]
    congr 1
    ext x
    ring

lemma P209065_core (V : ℝ → ℝ) (hV : Continuous V) (a : ℝ) (lam : ℝ → ℝ)
    (hbr : ∀ b, a < b → ∃ w w' : ℝ → ℝ, IsDirEig V a b (lam b) w w' ∧ w' a = 1)
    (hcont : ContinuousOn lam (Set.Ioi a)) (b0 : ℝ) (hb0 : a < b0) (u u' : ℝ → ℝ)
    (hu1 : ∀ x, HasDerivAt u (u' x) x) (hu2 : ∀ x, HasDerivAt u' ((V x - lam b0) * u x) x)
    (hua : u a = 0) (hub : u b0 = 0) (hua' : u' a = 1) :
    HasDerivAt lam (-(u' b0) ^ 2 / ∫ x in a..b0, (u x) ^ 2) b0 := by
  choose! W W' hW using hbr
  obtain ⟨F1, F2⟩ := P209065_limits V hV a lam W W' hW hcont b0 hb0 u u' hu1 hu2 hua hua'
  have hcu : Continuous u := continuous_iff_continuousAt.2 fun x => (hu1 x).continuousAt
  have hI0 : 0 < ∫ x in a..b0, u x ^ 2 := by
    refine intervalIntegral.integral_pos hb0 (hcu.pow 2).continuousOn
      (fun x _ => sq_nonneg _) ?_
    by_contra hcon
    push Not at hcon
    have hz : ∀ x ∈ Set.Icc a b0, u x = 0 := by
      intro x hx
      have := hcon x hx
      nlinarith [sq_nonneg (u x)]
    have h1 : HasDerivWithinAt u (u' a) (Set.Icc a b0) a := (hu1 a).hasDerivWithinAt
    have h2 : HasDerivWithinAt u 0 (Set.Icc a b0) a :=
      (hasDerivWithinAt_const a (Set.Icc a b0) (0:ℝ)).congr (fun y hy => hz y hy) (hz a ⟨le_rfl, hb0.le⟩)
    have := (uniqueDiffOn_Icc hb0 a ⟨le_rfl, hb0.le⟩).eq_deriv _ h1 h2
    rw [hua'] at this
    exact one_ne_zero this
  rw [hasDerivAt_iff_tendsto_slope]
  have hslu : Tendsto (slope u b0) (𝓝[≠] b0) (𝓝 (u' b0)) :=
    hasDerivAt_iff_tendsto_slope.1 (hu1 b0)
  have F1' := F1.mono_left (nhdsWithin_le_nhds (s := {b0}ᶜ))
  have F2' := F2.mono_left (nhdsWithin_le_nhds (s := {b0}ᶜ))
  have hlim : Tendsto (fun b => -(slope u b0 b * W' b b / ∫ x in a..b, u x * W b x))
      (𝓝[≠] b0) (𝓝 (-(u' b0 * u' b0 / ∫ x in a..b0, u x ^ 2))) :=
    ((hslu.mul F1').div F2' hI0.ne').neg
  have e : -(u' b0 * u' b0 / ∫ x in a..b0, u x ^ 2) = -(u' b0) ^ 2 / ∫ x in a..b0, u x ^ 2 := by
    ring
  rw [e] at hlim
  refine hlim.congr' ?_
  have hpos : ∀ᶠ b in 𝓝 b0, 0 < ∫ x in a..b, u x * W b x := F2.eventually (Ioi_mem_nhds hI0)
  have hgt : ∀ᶠ b in 𝓝 b0, a < b := Ioi_mem_nhds hb0
  filter_upwards [eventually_nhdsWithin_of_eventually_nhds (hpos.and hgt), self_mem_nhdsWithin]
    with b ⟨hb1, hb2⟩ hb3
  have hne : b - b0 ≠ 0 := sub_ne_zero.2 hb3
  obtain ⟨⟨hw1, hw2, hwa, hwb, _, _⟩, _⟩ := hW b hb2
  have hg := P209065_green V a b (lam b0) (lam b) u u' (W b) (W' b) hu1 hu2 hw1 hw2 hua hwa hwb
  rw [slope_def_field, slope_def_field, hub]
  have hI : (∫ x in a..b, u x * W b x) ≠ 0 := hb1.ne'
  field_simp
  linarith

lemma P209065_partB (V : ℝ → ℝ) (hV : Continuous V) (a : ℝ) (lam : ℝ → ℝ)
    (hbr : ∀ b, a < b → ∃ u u' : ℝ → ℝ, IsDirEig V a b (lam b) u u')
    (hcont : ContinuousOn lam (Set.Ioi a)) :
    ∀ b, a < b → ∀ u u' : ℝ → ℝ, IsDirEig V a b (lam b) u u' →
      HasDerivAt lam (-(u' b) ^ 2 / ∫ x in a..b, (u x) ^ 2) b := by
  intro b0 hb0 u u' hu
  obtain ⟨hu1, hu2, hua, hub, hua', _⟩ := hu
  have hbr' : ∀ b, a < b → ∃ w w' : ℝ → ℝ, IsDirEig V a b (lam b) w w' ∧ w' a = 1 := by
    intro b hb
    obtain ⟨w, w', h⟩ := hbr b hb
    exact P209065_normalize V a b (lam b) w w' h
  set c := u' a with hc
  have hcore := P209065_core V hV a lam hbr' hcont b0 hb0 (fun x => u x / c) (fun x => u' x / c)
    (fun x => (hu1 x).div_const _)
    (fun x => by
      have := (hu2 x).div_const c
      refine this.congr_deriv ?_
      ring)
    (by simp [hua]) (by simp [hub]) (div_self hua')
  have hI : ∫ x in a..b0, (u x / c) ^ 2 = (∫ x in a..b0, (u x) ^ 2) / c ^ 2 := by
    simp only [div_pow]
    exact intervalIntegral.integral_div _ _
  rw [hI] at hcore
  convert hcore using 1
  by_cases h0 : (∫ x in a..b0, (u x) ^ 2) = 0
  · simp [h0]
  · field_simp

lemma P209065_refl (V : ℝ → ℝ) (a b l : ℝ) (u u' : ℝ → ℝ) (h : IsDirEig V a b l u u') :
    IsDirEig (fun x => V (-x)) (-b) (-a) l (fun x => u (-x)) (fun x => -u' (-x)) := by
  obtain ⟨h1, h2, h3, h4, h5, h6⟩ := h
  refine ⟨fun x => ?_, fun x => ?_, by simpa using h4, by simpa using h3,
    by simpa using h6, by simpa using h5⟩
  · refine ((h1 (-x)).comp x (hasDerivAt_neg x)).congr_deriv ?_
    ring
  · have := ((h2 (-x)).comp x (hasDerivAt_neg x)).neg
    refine this.congr_deriv ?_
    ring

lemma P209065_partA (V : ℝ → ℝ) (hV : Continuous V) (b : ℝ) (lam : ℝ → ℝ)
    (hbr : ∀ a, a < b → ∃ u u' : ℝ → ℝ, IsDirEig V a b (lam a) u u')
    (hcont : ContinuousOn lam (Set.Iio b)) :
    ∀ a, a < b → ∀ u u' : ℝ → ℝ, IsDirEig V a b (lam a) u u' →
      HasDerivAt lam ((u' a) ^ 2 / ∫ x in a..b, (u x) ^ 2) a := by
  intro a0 ha0 u u' hu
  have hVc : Continuous (fun x => V (-x)) := hV.comp continuous_neg
  have hbr' : ∀ s, -b < s → ∃ w w' : ℝ → ℝ,
      IsDirEig (fun x => V (-x)) (-b) s ((fun t => lam (-t)) s) w w' := by
    intro s hs
    obtain ⟨w, w', h⟩ := hbr (-s) (by linarith)
    have := P209065_refl V (-s) b (lam (-s)) w w' h
    rw [neg_neg] at this
    exact ⟨_, _, this⟩
  have hc' : ContinuousOn (fun t => lam (-t)) (Set.Ioi (-b)) :=
    hcont.comp continuous_neg.continuousOn (fun s hs => by
      simp only [Set.mem_Ioi] at hs
      simp only [Set.mem_Iio]
      linarith)
  have hu' : IsDirEig (fun x => V (-x)) (-b) (-a0) ((fun t => lam (-t)) (-a0))
      (fun x => u (-x)) (fun x => -u' (-x)) := by
    have := P209065_refl V a0 b (lam a0) u u' hu
    show IsDirEig _ _ _ (lam (-(-a0))) _ _
    rw [neg_neg]
    exact this
  have key := P209065_partB (fun x => V (-x)) hVc (-b) (fun t => lam (-t)) hbr' hc' (-a0)
    (by linarith) _ _ hu'
  have key2 := key.comp a0 (hasDerivAt_neg a0)
  have e : ((fun t => lam (-t)) ∘ Neg.neg) = lam := by
    funext x
    simp
  rw [e] at key2
  have hI : ∫ x in -b..-a0, (u (-x)) ^ 2 = ∫ x in a0..b, (u x) ^ 2 := by
    have := intervalIntegral.integral_comp_neg (a := -b) (b := -a0) (fun x => u x ^ 2)
    simpa using this
  refine key2.congr_deriv ?_
  rw [hI, neg_neg]
  ring

theorem OMA.solution : type_of% @OMA.S_mo_209065.main := by
  intro V hV
  exact ⟨fun a lam hbr hcont => P209065_partB V hV a lam hbr hcont,
    fun b lam hbr hcont => P209065_partA V hV b lam hbr hcont⟩
