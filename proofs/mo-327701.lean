import OMAStatements.S_mo_327701

open MeasureTheory Filter Set
open scoped Topology ENNReal NNReal

namespace OMA.X_mo_327701
open OMA.S_mo_327701

noncomputable def w (s : ℝ≥0) : ℝ := max 0 (1 - (s : ℝ))
noncomputable def m (v : ℝ) : ℝ := min 1 |v|

lemma w_nonneg (s : ℝ≥0) : 0 ≤ w s := le_max_left _ _
lemma w_le_one (s : ℝ≥0) : w s ≤ 1 := by
  unfold w; apply max_le zero_le_one; linarith [NNReal.coe_nonneg s]
lemma m_nonneg (v : ℝ) : 0 ≤ m v := le_min zero_le_one (abs_nonneg v)
lemma m_le_one (v : ℝ) : m v ≤ 1 := min_le_left _ _

lemma w_lip (t s : ℝ≥0) : w t ≤ w s + |(t : ℝ) - s| := by
  unfold w
  apply max_le
  · linarith [le_max_left (0 : ℝ) (1 - (s : ℝ)), abs_nonneg ((t : ℝ) - s)]
  · linarith [le_max_right (0 : ℝ) (1 - (s : ℝ)), neg_abs_le ((t : ℝ) - s)]

lemma m_lip (a b : ℝ) : m a ≤ m b + |a - b| := by
  have h1 : |a| ≤ |b| + |a - b| := by
    have := abs_sub_abs_le_abs_sub a b; linarith
  unfold m
  rcases le_total 1 |b| with hb | hb
  · rw [min_eq_left hb]; have := min_le_left 1 |a|; linarith [abs_nonneg (a - b)]
  · rw [min_eq_right hb]; have := min_le_right 1 |a|; linarith

lemma transfer (t s : ℝ≥0) (a b κ η : ℝ) (hκ : 0 ≤ κ) (hη : 0 ≤ η)
    (hts : |(t : ℝ) - s| ≤ 2 * κ) (hab : |a - b| < η) :
    w t * m a ≤ w s * m b + 2 * κ + η := by
  have hw : w t ≤ w s + 2 * κ := by linarith [w_lip t s]
  have hm : m a ≤ m b + η := by linarith [m_lip a b]
  have w0 := w_nonneg t
  have ws0 := w_nonneg s
  have ws1 := w_le_one s
  have ma0 := m_nonneg a
  have ma1 := m_le_one a
  have mb0 := m_nonneg b
  have e1 : w t * m a ≤ (w s + 2 * κ) * m a := mul_le_mul_of_nonneg_right hw ma0
  have e2 : w s * m a ≤ w s * (m b + η) := mul_le_mul_of_nonneg_left hm ws0
  have e3 : 2 * κ * m a ≤ 2 * κ := by nlinarith
  have e4 : w s * η ≤ η := by nlinarith
  nlinarith

abbrev D := {x : ℝ≥0 → ℝ // Cadlag x}

noncomputable def F (z : D) : ℝ := ⨆ s : ℝ≥0, w s * m (z.1 s)

lemma term_nonneg (z : D) (s : ℝ≥0) : 0 ≤ w s * m (z.1 s) :=
  mul_nonneg (w_nonneg s) (m_nonneg _)
lemma term_le_one (z : D) (s : ℝ≥0) : w s * m (z.1 s) ≤ 1 := by
  have := w_le_one s; have := m_le_one (z.1 s); have := w_nonneg s; have := m_nonneg (z.1 s)
  nlinarith
lemma bdd (z : D) : BddAbove (range fun s => w s * m (z.1 s)) :=
  ⟨1, by rintro _ ⟨s, rfl⟩; exact term_le_one z s⟩
lemma le_F (z : D) (s : ℝ≥0) : w s * m (z.1 s) ≤ F z := le_ciSup (bdd z) s
lemma F_nonneg (z : D) : 0 ≤ F z := le_trans (term_nonneg z 0) (le_F z 0)
lemma F_le_one (z : D) : F z ≤ 1 := ciSup_le (fun s => term_le_one z s)

lemma gam_lt (l : ℝ≥0 → ℝ≥0) (κ : ℝ) (hκ : 0 < κ)
    (h : gam l < ENNReal.ofReal (Real.log (1 + κ))) (t s : ℝ≥0) (hts : t < s) :
    |Real.log (((l s : ℝ) - l t) / ((s : ℝ) - t))| < Real.log (1 + κ) := by
  have h1 : ENNReal.ofReal |Real.log (((l s : ℝ) - l t) / ((s : ℝ) - t))| ≤ gam l := by
    unfold gam
    exact le_iSup_of_le s (le_iSup_of_le t (le_iSup_of_le hts le_rfl))
  exact (ENNReal.ofReal_lt_ofReal_iff (Real.log_pos (by linarith))).1 (lt_of_le_of_lt h1 h)

lemma l_zero (l : ℝ≥0 → ℝ≥0) (hl : StrictMono l) (hs : Function.Surjective l) : l 0 = 0 := by
  obtain ⟨a, ha⟩ := hs 0
  rcases eq_or_lt_of_le (show (0 : ℝ≥0) ≤ a from zero_le) with h | h
  · rw [← h] at ha; exact ha
  · have := hl h; rw [ha] at this; exact absurd this (not_lt_of_ge (show (0 : ℝ≥0) ≤ l 0 from zero_le))

lemma ratio (l : ℝ≥0 → ℝ≥0) (hl : StrictMono l) (hs : Function.Surjective l) (κ : ℝ) (hκ : 0 < κ)
    (h : gam l < ENNReal.ofReal (Real.log (1 + κ))) (t : ℝ≥0) :
    (l t : ℝ) ≤ (1 + κ) * t ∧ (t : ℝ) ≤ (1 + κ) * l t := by
  have l0 := l_zero l hl hs
  rcases eq_or_lt_of_le (show (0 : ℝ≥0) ≤ t from zero_le) with h0 | hpos
  · subst h0; rw [l0]; simp
  · have hb := gam_lt l κ hκ h 0 t hpos
    rw [l0] at hb
    simp only [NNReal.coe_zero, sub_zero] at hb
    have tpos : (0 : ℝ) < t := hpos
    have ltpos : (0 : ℝ) < l t := by
      have := hl hpos; rw [l0] at this; exact_mod_cast this
    rw [abs_lt, Real.log_div (ne_of_gt ltpos) (ne_of_gt tpos)] at hb
    obtain ⟨hb1, hb2⟩ := hb
    constructor
    · have h3 : Real.log ((l t : ℝ) / t) < Real.log (1 + κ) := by
        rw [Real.log_div (ne_of_gt ltpos) (ne_of_gt tpos)]; exact hb2
      have h4 : (l t : ℝ) / t < 1 + κ := (Real.log_lt_log_iff (div_pos ltpos tpos) (by linarith)).1 h3
      rw [div_lt_iff₀ tpos] at h4; linarith
    · have h3 : Real.log ((t : ℝ) / l t) < Real.log (1 + κ) := by
        rw [Real.log_div (ne_of_gt tpos) (ne_of_gt ltpos)]; linarith
      have h4 : (t : ℝ) / l t < 1 + κ := (Real.log_lt_log_iff (div_pos tpos ltpos) (by linarith)).1 h3
      rw [div_lt_iff₀ ltpos] at h4; linarith

lemma window (x y : ℝ≥0 → ℝ) (l : ℝ≥0 → ℝ≥0) (η : ℝ) (hη : 0 < η)
    (I : ∫⁻ u in Ioi (0 : ℝ), ENNReal.ofReal (Real.exp (-u)) * dU x y l u.toNNReal <
      ENNReal.ofReal (Real.exp (-3) * η)) :
    ∃ u : ℝ, 2 < u ∧ u < 3 ∧ dU x y l u.toNNReal < ENNReal.ofReal η := by
  by_contra hne
  push Not at hne
  have key : ENNReal.ofReal (Real.exp (-3) * η) ≤
      ∫⁻ u in Ioi (0 : ℝ), ENNReal.ofReal (Real.exp (-u)) * dU x y l u.toNNReal := by
    calc ENNReal.ofReal (Real.exp (-3) * η)
        = ∫⁻ u in Ioo (2 : ℝ) 3, ENNReal.ofReal (Real.exp (-3)) * ENNReal.ofReal η := by
          rw [setLIntegral_const, Real.volume_Ioo, ← ENNReal.ofReal_mul (Real.exp_pos _).le]
          norm_num
      _ ≤ ∫⁻ u in Ioo (2 : ℝ) 3, ENNReal.ofReal (Real.exp (-u)) * dU x y l u.toNNReal := by
          apply setLIntegral_mono' measurableSet_Ioo
          intro u hu
          exact mul_le_mul' (ENNReal.ofReal_le_ofReal (Real.exp_le_exp.2 (by linarith [hu.2])))
            (hne u hu.1 hu.2)
      _ ≤ _ := lintegral_mono_set (fun u hu => show (0 : ℝ) < u by linarith [hu.1])
  exact absurd I (not_lt.2 key)

lemma dist_small (x y : ℝ≥0 → ℝ) (l : ℝ≥0 → ℝ≥0) (u : ℝ≥0) (η : ℝ) (hη : 0 < η) (hη1 : η < 1)
    (hU : dU x y l u < ENNReal.ofReal η) (t : ℝ≥0) :
    dist (x (min t u)) (y (min (l t) u)) < η := by
  have h1 : ENNReal.ofReal (min (dist (x (min t u)) (y (min (l t) u))) 1) ≤ dU x y l u := by
    unfold dU
    exact le_iSup (fun t => ENNReal.ofReal (min (dist (x (min t u)) (y (min (l t) u))) 1)) t
  have h2 := (ENNReal.ofReal_lt_ofReal_iff hη).1 (lt_of_le_of_lt h1 hU)
  rcases min_lt_iff.1 h2 with h | h
  · exact h
  · linarith

lemma key (x y : D) (κ η : ℝ) (hκ : 0 < κ) (hκ1 : κ ≤ 1) (hη : 0 < η) (hη1 : η < 1)
    (h : skDist x.1 y.1 < min (ENNReal.ofReal (Real.log (1 + κ)))
      (ENNReal.ofReal (Real.exp (-3) * η))) :
    F y ≤ F x + 2 * κ + η ∧ F x ≤ F y + 2 * κ + η := by
  unfold skDist at h
  obtain ⟨l, h⟩ := iInf_lt_iff.1 h
  obtain ⟨hl, h⟩ := iInf_lt_iff.1 h
  obtain ⟨hs, h⟩ := iInf_lt_iff.1 h
  have hg : gam l < ENNReal.ofReal (Real.log (1 + κ)) :=
    lt_of_le_of_lt (le_max_left _ _) (lt_of_lt_of_le h (min_le_left _ _))
  have hI := lt_of_le_of_lt (le_max_right _ _) (lt_of_lt_of_le h (min_le_right _ _))
  obtain ⟨u, hu2, hu3, hU⟩ := window x.1 y.1 l η hη hI
  have hd := dist_small x.1 y.1 l u.toNNReal η hη hη1 hU
  have hrb := ratio l hl hs κ hκ hg
  have hmin : ∀ t : ℝ≥0, (t : ℝ) ≤ 2 → min t u.toNNReal = t := by
    intro t ht
    apply min_eq_left
    rw [← NNReal.coe_le_coe, Real.coe_toNNReal _ (by linarith)]
    linarith
  constructor
  · apply ciSup_le
    intro s
    by_cases hs1 : (s : ℝ) < 1
    · obtain ⟨t, rfl⟩ := hs s
      obtain ⟨b1, b2⟩ := hrb t
      have t0 := NNReal.coe_nonneg t
      have lt0 := NNReal.coe_nonneg (l t)
      have e1 : κ * (l t : ℝ) ≤ κ := by nlinarith
      have ht2 : (t : ℝ) ≤ 2 := by nlinarith
      have e2 : κ * (t : ℝ) ≤ 2 * κ := by nlinarith
      have hls2 : (l t : ℝ) ≤ 2 := by linarith
      have hdd := hd t
      rw [hmin t ht2, hmin (l t) hls2, Real.dist_eq] at hdd
      have hts : |(l t : ℝ) - t| ≤ 2 * κ := by
        rw [abs_le]; constructor <;> nlinarith
      have := transfer (l t) t (y.1 (l t)) (x.1 t) κ η hκ.le hη.le hts
        (by rw [abs_sub_comm]; exact hdd)
      linarith [le_F x t]
    · have h0 : w s = 0 := by unfold w; apply max_eq_left; linarith
      rw [h0, zero_mul]; linarith [F_nonneg x]
  · apply ciSup_le
    intro t
    by_cases ht1 : (t : ℝ) < 1
    · obtain ⟨b1, b2⟩ := hrb t
      have t0 := NNReal.coe_nonneg t
      have lt0 := NNReal.coe_nonneg (l t)
      have e1 : κ * (t : ℝ) ≤ κ := by nlinarith
      have hls2 : (l t : ℝ) ≤ 2 := by nlinarith
      have e2 : κ * (l t : ℝ) ≤ 2 * κ := by nlinarith
      have ht2 : (t : ℝ) ≤ 2 := by linarith
      have hdd := hd t
      rw [hmin t ht2, hmin (l t) hls2, Real.dist_eq] at hdd
      have hts : |(t : ℝ) - l t| ≤ 2 * κ := by
        rw [abs_le]; constructor <;> nlinarith
      have := transfer t (l t) (x.1 t) (y.1 (l t)) κ η hκ.le hη.le hts hdd
      linarith [le_F y (l t)]
    · have h0 : w t = 0 := by unfold w; apply max_eq_left; linarith
      rw [h0, zero_mul]; linarith [F_nonneg y]

lemma F_cont : @Continuous _ _ (skorokhodTopology ℝ) _ F := by
  rw [@continuous_def _ _ (skorokhodTopology ℝ) _ F]
  intro V hV x hx
  obtain ⟨δ, hδ, hball⟩ := Metric.isOpen_iff.1 hV (F x) hx
  have hκ : 0 < min (δ / 8) 1 := lt_min (by linarith) one_pos
  have hκ1 : min (δ / 8) 1 ≤ 1 := min_le_right _ _
  have hη : 0 < min (δ / 4) (1 / 2) := lt_min (by linarith) (by norm_num)
  have hη1 : min (δ / 4) (1 / 2) < 1 := lt_of_le_of_lt (min_le_right _ _) (by norm_num)
  refine ⟨min (ENNReal.ofReal (Real.log (1 + min (δ / 8) 1)))
      (ENNReal.ofReal (Real.exp (-3) * min (δ / 4) (1 / 2))), ?_, fun y hy => ?_⟩
  · exact lt_min (ENNReal.ofReal_pos.2 (Real.log_pos (by linarith)))
      (ENNReal.ofReal_pos.2 (mul_pos (Real.exp_pos _) hη))
  · obtain ⟨k1, k2⟩ := key x y _ _ hκ hκ1 hη hη1 hy
    apply hball
    have a1 : min (δ / 8) 1 ≤ δ / 8 := min_le_left _ _
    have a2 : min (δ / 4) (1 / 2) ≤ δ / 4 := min_le_left _ _
    rw [Metric.mem_ball, Real.dist_eq, abs_lt]
    constructor <;> linarith

noncomputable def c (n : ℕ) : ℝ := 1 / 2 + 1 / ((n : ℝ) + 3)

noncomputable def tent (n : ℕ) (t : ℝ≥0) : ℝ := max 0 (1 - ((n : ℝ) + 3) ^ 2 * |(t : ℝ) - c n|)

lemma tent_cont (n : ℕ) : Continuous (tent n) := by
  unfold tent; fun_prop

lemma cad {x : ℝ≥0 → ℝ} (hx : Continuous x) : Cadlag x :=
  ⟨fun _ => hx.continuousAt.continuousWithinAt,
    fun t _ => ⟨x t, hx.continuousAt.tendsto.mono_left nhdsWithin_le_nhds⟩⟩

noncomputable def path (n : ℕ) : D := ⟨tent n, cad (tent_cont n)⟩
noncomputable def zpath : D := ⟨fun _ => 0, cad continuous_const⟩

lemma tent_ev (t : ℝ≥0) : ∀ᶠ n in atTop, tent n t = 0 := by
  have big : ∃ N : ℕ, ∀ n : ℕ, N ≤ n → 1 ≤ ((n : ℝ) + 3) * |(t : ℝ) - c n| := by
    by_cases ht : (t : ℝ) ≤ 1 / 2
    · refine ⟨0, fun n _ => ?_⟩
      have k0 : (0 : ℝ) < (n : ℝ) + 3 := by positivity
      have h1 : c n - t ≤ |(t : ℝ) - c n| := by linarith [neg_abs_le ((t : ℝ) - c n)]
      have h2 : ((n : ℝ) + 3) * (c n - t) ≥ 1 := by
        unfold c; rw [mul_sub, mul_add, mul_one_div_cancel (ne_of_gt k0)]; nlinarith
      nlinarith
    · push Not at ht
      obtain ⟨N, hN⟩ := exists_nat_gt (2 / ((t : ℝ) - 1 / 2))
      refine ⟨N, fun n hn => ?_⟩
      have k0 : (0 : ℝ) < (n : ℝ) + 3 := by positivity
      have d0 : (0 : ℝ) < (t : ℝ) - 1 / 2 := by linarith
      have hn' : (N : ℝ) ≤ n := by exact_mod_cast hn
      have h3 : 2 < ((n : ℝ) + 3) * ((t : ℝ) - 1 / 2) := by
        rw [div_lt_iff₀ d0] at hN; nlinarith
      have h1 : (t : ℝ) - c n ≤ |(t : ℝ) - c n| := le_abs_self _
      have h2 : ((n : ℝ) + 3) * ((t : ℝ) - c n) > 1 := by
        unfold c
        have : ((n : ℝ) + 3) * ((t : ℝ) - (1 / 2 + 1 / ((n : ℝ) + 3)))
            = ((n : ℝ) + 3) * ((t : ℝ) - 1 / 2) - 1 := by
          field_simp; ring
        rw [this]; linarith
      nlinarith
  obtain ⟨N, hN⟩ := big
  filter_upwards [eventually_ge_atTop N] with n hn
  have h := hN n hn
  have k1 : (1 : ℝ) ≤ (n : ℝ) + 3 := by have := Nat.cast_nonneg (α := ℝ) n; linarith
  unfold tent
  apply max_eq_left
  have : ((n : ℝ) + 3) ^ 2 * |(t : ℝ) - c n| = ((n : ℝ) + 3) * (((n : ℝ) + 3) * |(t : ℝ) - c n|) := by
    ring
  rw [this]; nlinarith

lemma F_path (n : ℕ) : 1 / 6 ≤ F (path n) := by
  have k0 : (0 : ℝ) < (n : ℝ) + 3 := by positivity
  have hc0 : 0 ≤ c n := by unfold c; positivity
  have hle := le_F (path n) ⟨c n, hc0⟩
  have ht : (path n).1 ⟨c n, hc0⟩ = 1 := by
    show max 0 (1 - ((n : ℝ) + 3) ^ 2 * |c n - c n|) = 1
    simp
  rw [ht] at hle
  have hm : m 1 = 1 := by unfold m; simp
  rw [hm, mul_one] at hle
  have hw : 1 / 6 ≤ w ⟨c n, hc0⟩ := by
    unfold w
    have : 1 / ((n : ℝ) + 3) ≤ 1 / 3 := by
      apply one_div_le_one_div_of_le (by norm_num); linarith [Nat.cast_nonneg (α := ℝ) n]
    show 1 / 6 ≤ max 0 (1 - c n)
    unfold c
    exact le_trans (by linarith) (le_max_right _ _)
  linarith

lemma F_zero : F zpath = 0 := by
  unfold F
  have : ∀ s : ℝ≥0, w s * m (zpath.1 s) = 0 := by
    intro s; show w s * m 0 = 0; unfold m; simp
  simp only [this, ciSup_const]

end OMA.X_mo_327701

open OMA.X_mo_327701 in
theorem OMA.disproof : ¬ (type_of% @OMA.S_mo_327701.main) := by
  intro h
  have hfdd : ∀ (k : ℕ) (t : Fin (k + 1) → ℝ≥0), t 0 = 0 → StrictMono t →
      ∀ φ : BoundedContinuousFunction (Fin (k + 1) → ℝ) ℝ,
        Tendsto (fun n => ∫ ω, φ (fun i => ((fun (n : ℕ) (_ : Unit) => path n) n ω).1 (t i))
          ∂(Measure.dirac ())) atTop
          (𝓝 (∫ ω, φ (fun i => ((fun (_ : Unit) => zpath) ω).1 (t i)) ∂(Measure.dirac ()))) := by
    intro k t _ _ φ
    have hev : ∀ᶠ n in atTop, (fun i => tent n (t i)) = fun _ => (0 : ℝ) := by
      have := Filter.eventually_all.2 (fun i : Fin (k + 1) => tent_ev (t i))
      filter_upwards [this] with n hn
      funext i; exact hn i
    simp only [integral_const, probReal_univ, one_smul]
    apply tendsto_const_nhds.congr'
    filter_upwards [hev] with n hn
    show φ (fun _ => (0 : ℝ)) = φ (fun i => tent n (t i))
    rw [hn]
  have H := h Unit ℝ (Measure.dirac ()) (fun n _ => path n) (fun _ => zpath)
    (fun _ _ => measurable_const) (fun _ => measurable_const)
    (fun _ => (continuous_const : Continuous fun _ : ℝ≥0 => (0 : ℝ))) hfdd F
    ⟨1, fun y => abs_le.2 ⟨by linarith [F_nonneg y], F_le_one y⟩⟩ F_cont
  simp only [integral_const, probReal_univ, one_smul, F_zero] at H
  have := ge_of_tendsto' H (fun n => F_path n)
  norm_num at this
