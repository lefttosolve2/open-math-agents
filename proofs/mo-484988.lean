import OMAStatements.S_mo_484988

open Real Set intervalIntegral

-- Use a globally smooth arctangent primitive on the integration interval.
private theorem inverse_cos_integral (a b : ℝ) (hab : |b| < a) :
    (∫ t in (0 : ℝ)..π, (a + b * cos t)⁻¹) = π / sqrt (a ^ 2 - b ^ 2) := by
  let d := sqrt (a ^ 2 - b ^ 2)
  have ha : 0 < a := (abs_nonneg b).trans_lt hab
  have hrad : 0 < a ^ 2 - b ^ 2 := by
    nlinarith [sq_abs b, mul_pos (sub_pos.mpr hab) (show 0 < a + |b| by positivity)]
  have hd : 0 < d := sqrt_pos.2 hrad
  have hd2 : d ^ 2 = a ^ 2 - b ^ 2 := sq_sqrt hrad.le
  let F := fun t : ℝ => (t - 2 * arctan (b * sin t / (a + d + b * cos t))) / d
  have hpos (t : ℝ) : 0 < a + b * cos t := by
    have hle := mul_le_mul_of_nonneg_left (abs_cos_le_one t) (abs_nonneg b)
    rw [← abs_mul, mul_one] at hle
    linarith [neg_abs_le (b * cos t)]
  have hF (t : ℝ) : HasDerivAt F (a + b * cos t)⁻¹ t := by
    have hden : 0 < a + d + b * cos t := by linarith [hpos t]
    have hnum := (hasDerivAt_sin t).const_mul b
    have hden' := ((hasDerivAt_cos t).const_mul b).const_add (a + d)
    have hz := hnum.div hden' hden.ne'
    have h := ((hasDerivAt_id t).sub (hz.arctan.const_mul 2)).div_const d
    convert h using 1 <;> try rfl
    let q := a + d + b * cos t
    let num := b * cos t * q + (b * sin t) ^ 2
    have hq : 0 < q := hden
    have htr := sin_sq_add_cos_sq t
    have hsquare : q ^ 2 + (b * sin t) ^ 2 = 2 * (a + d) * (a + b * cos t) := by
      dsimp [q]
      linear_combination hd2 + b ^ 2 * htr
    have hdifference : q ^ 2 + (b * sin t) ^ 2 - 2 * num = 2 * d * (a + d) := by
      dsimp [q, num]
      linear_combination -hd2 - b ^ 2 * htr
    have hinner : (1 / (1 + (b * sin t / q) ^ 2)) * (num / q ^ 2) =
        num / (q ^ 2 + (b * sin t) ^ 2) := by
      field_simp [hq.ne', show 0 < q ^ 2 + (b * sin t) ^ 2 by positivity]
    change (a + b * cos t)⁻¹ =
      (1 - 2 * (1 / (1 + (b * sin t / q) ^ 2) *
        ((b * cos t * q - b * sin t * (b * -sin t)) / q ^ 2))) / d
    rw [show b * cos t * q - b * sin t * (b * -sin t) = num by dsimp [num]; ring, hinner]
    have hsum : 0 < q ^ 2 + (b * sin t) ^ 2 := by positivity
    field_simp [hd.ne', (hpos t).ne', hsum.ne']
    linear_combination d * hsquare - (a + b * cos t) * hdifference
  calc
    _ = F π - F 0 := by
      apply integral_eq_sub_of_hasDerivAt (fun t _ => hF t)
      exact (continuousOn_const.add (continuousOn_const.mul continuous_cos.continuousOn)).inv₀
        (fun t _ => (hpos t).ne') |>.intervalIntegrable
    _ = _ := by simp [F, d]

private theorem sin_ratio_integral (a b : ℝ) (hab : |b| < a) :
    (∫ t in (0 : ℝ)..π, b ^ 2 * sin t ^ 2 / (a + b * cos t)) =
      π * (a - sqrt (a ^ 2 - b ^ 2)) := by
  have ha := (abs_nonneg b).trans_lt hab
  have hrad : 0 < a ^ 2 - b ^ 2 := by
    nlinarith [sq_abs b, mul_pos (sub_pos.mpr hab) (show 0 < a + |b| by positivity)]
  have hpos (t : ℝ) : 0 < a + b * cos t := by
    have hle := mul_le_mul_of_nonneg_left (abs_cos_le_one t) (abs_nonneg b)
    rw [← abs_mul, mul_one] at hle
    linarith [neg_abs_le (b * cos t)]
  have heq (t : ℝ) : b ^ 2 * sin t ^ 2 / (a + b * cos t) =
      (a - b * cos t) - (a ^ 2 - b ^ 2) * (a + b * cos t)⁻¹ := by
    field_simp [(hpos t).ne']
    linear_combination b ^ 2 * sin_sq_add_cos_sq t
  have hi : IntervalIntegrable (fun t : ℝ => a - b * cos t) MeasureTheory.volume 0 π :=
    (by fun_prop : Continuous (fun t : ℝ => a - b * cos t)).intervalIntegrable _ _
  have hj : IntervalIntegrable (fun t : ℝ => (a + b * cos t)⁻¹) MeasureTheory.volume 0 π :=
    ((by fun_prop : Continuous (fun t : ℝ => a + b * cos t)).inv₀
      (fun t => (hpos t).ne')).intervalIntegrable _ _
  simp_rw [heq]
  rw [integral_sub hi (hj.const_mul _), integral_const_mul, inverse_cos_integral a b hab,
      integral_sub (continuous_const.intervalIntegrable _ _)
        ((continuous_cos.const_mul b).intervalIntegrable _ _), integral_const_mul,
      integral_cos, sin_pi, sin_zero, sub_self, mul_zero, sub_zero, integral_const]
  simp only [sub_zero, smul_eq_mul]
  field_simp [(sqrt_pos.2 hrad).ne']
  linear_combination sq_sqrt hrad.le

private noncomputable def weight (u v y : ℝ) : ℝ :=
  sqrt (v ^ 2 - (y - u) ^ 2) / (1 - y ^ 2)

private theorem weight_cont (u v : ℝ) : ContinuousOn (weight u v) (Ioo (-1) 1) := by
  unfold weight
  apply ContinuousOn.div (by fun_prop) (by fun_prop)
  intro y hy
  exact (sub_pos.mpr ((sq_lt_one_iff_abs_lt_one y).2 (abs_lt.mpr hy))).ne'

-- The cosine substitution maps the half-circle onto the height range.
private theorem weight_integral (u v : ℝ) (hv : 0 ≤ v) (h₁ : v < 1 - u) (h₂ : v < 1 + u) :
    (∫ y in (u - v)..(u + v), weight u v y) =
      π * (1 - (sqrt ((1 - u) ^ 2 - v ^ 2) + sqrt ((1 + u) ^ 2 - v ^ 2)) / 2) := by
  let f := fun t : ℝ => u - v * cos t
  have hf (t : ℝ) : HasDerivAt f (v * sin t) t := by
    simpa [f] using (((hasDerivAt_cos t).const_mul v).const_sub u)
  have hfb (t : ℝ) : -1 < f t ∧ f t < 1 := by
    have h := mul_le_mul_of_nonneg_left (cos_le_one t) hv
    have h' := mul_le_mul_of_nonneg_left (neg_one_le_cos t) hv
    constructor <;> dsimp [f] <;> linarith
  have hcont : ContinuousOn (weight u v) (f '' uIcc 0 π) := by
    apply (weight_cont u v).mono
    rintro _ ⟨t, _, rfl⟩
    exact hfb t
  have hsub := integral_comp_mul_deriv' (fun t _ => hf t)
    (continuous_sin.const_mul v).continuousOn hcont
  have hsplit (t : ℝ) (ht : t ∈ uIcc 0 π) :
      (weight u v ∘ f) t * (v * sin t) =
        (1 / 2) * (v ^ 2 * sin t ^ 2 / ((1 - u) + v * cos t) +
          (-v) ^ 2 * sin t ^ 2 / ((1 + u) + (-v) * cos t)) := by
    rw [uIcc_of_le pi_pos.le] at ht
    have hvs : 0 ≤ v * sin t := mul_nonneg hv (sin_nonneg_of_nonneg_of_le_pi ht.1 ht.2)
    have hsq : v ^ 2 - (f t - u) ^ 2 = (v * sin t) ^ 2 := by
      dsimp [f]
      linear_combination -(v ^ 2) * sin_sq_add_cos_sq t
    have hneg : 0 < 1 - u + v * cos t := by linarith [(hfb t).2]
    have hpos : 0 < 1 + u + (-v) * cos t := by linarith [(hfb t).1]
    have hs : 0 < 1 - f t ^ 2 :=
      sub_pos.mpr ((sq_lt_one_iff_abs_lt_one _).2 (abs_lt.mpr (hfb t)))
    simp only [Function.comp_apply, weight, hsq, sqrt_sq hvs]
    rw [show (1 - u) + v * cos t = 1 - f t by dsimp [f]; ring,
      show (1 + u) + (-v) * cos t = 1 + f t by dsimp [f]; ring]
    field_simp [hs.ne', sub_ne_zero.mpr (ne_of_gt (hfb t).2),
      show 1 + f t ≠ 0 by linarith [(hfb t).1]]
    ring
  have hcont₁ : Continuous (fun t : ℝ => v ^ 2 * sin t ^ 2 / ((1 - u) + v * cos t)) := by
    apply Continuous.div (by fun_prop) (by fun_prop)
    intro t
    have h := (hfb t).2
    dsimp [f] at h
    linarith
  have hcont₂ : Continuous (fun t : ℝ => (-v) ^ 2 * sin t ^ 2 / ((1 + u) + (-v) * cos t)) := by
    apply Continuous.div (by fun_prop) (by fun_prop)
    intro t
    have h := (hfb t).1
    dsimp [f] at h
    linarith
  rw [show f 0 = u - v by simp [f], show f π = u + v by simp [f, sub_neg_eq_add]] at hsub
  rw [← hsub, integral_congr hsplit, integral_const_mul,
    integral_add (hcont₁.intervalIntegrable _ _) (hcont₂.intervalIntegrable _ _),
    sin_ratio_integral _ _ (by simpa [abs_of_nonneg hv] using h₁),
    sin_ratio_integral _ _ (by simpa [abs_of_nonneg hv] using h₂), neg_sq]
  ring

-- A closed path has at least twice the absolute variation of any subinterval.
private theorem closed_variation {f : ℝ → ℝ} {L s t : ℝ}
    (hs : 0 ≤ s) (hst : s ≤ t) (ht : t ≤ L)
    (hc : ContinuousOn f (Icc 0 L)) (hclosed : (∫ x in 0..L, f x) = 0) :
    2 * |∫ x in s..t, f x| ≤ ∫ x in 0..L, |f x| := by
  have integrable (a b : ℝ) (ha : 0 ≤ a) (hab : a ≤ b) (hb : b ≤ L) :
      IntervalIntegrable f MeasureTheory.volume a b :=
    (hc.mono (Icc_subset_Icc ha hb)).intervalIntegrable_of_Icc hab
  have h₁ := integrable 0 s le_rfl hs (hst.trans ht)
  have h₂ := integrable s t hs hst ht
  have h₃ := integrable t L (hs.trans hst) ht le_rfl
  have hadd := integral_add_adjacent_intervals (h₁.trans h₂) h₃
  rw [← integral_add_adjacent_intervals h₁ h₂, hclosed] at hadd
  have hadd' := integral_add_adjacent_intervals (h₁.abs.trans h₂.abs) h₃.abs
  rw [← integral_add_adjacent_intervals h₁.abs h₂.abs] at hadd'
  have houtside : |∫ x in s..t, f x| ≤ |∫ x in 0..s, f x| + |∫ x in t..L, f x| := by
    have heq : (∫ x in s..t, f x) = -((∫ x in 0..s, f x) + (∫ x in t..L, f x)) := by linarith
    rw [heq, abs_neg]
    exact abs_add_le _ _
  linarith [abs_integral_le_integral_abs (μ := MeasureTheory.volume) (f := f) hs,
    abs_integral_le_integral_abs (μ := MeasureTheory.volume) (f := f) hst, abs_integral_le_integral_abs (μ := MeasureTheory.volume) (f := f) ht]

private noncomputable def speed (z dz : ℝ) : ℝ :=
  sqrt ((1 - z ^ 2) + dz ^ 2 / (1 - z ^ 2))

-- The chord through the two endpoint latitudes gives a pointwise Cauchy–Schwarz bound.
private theorem calibration (z dz u v K H : ℝ)
    (hz : z ∈ Ioo (-1) 1) (hb : z ∈ Icc (u - v) (u + v))
    (hKH : K * H = u) (hK2 : K ^ 2 + H ^ 2 = 1 + u ^ 2 - v ^ 2)
    (hH : |H| < 1) :
    K + weight u v z * |dz| ≤ H * z + sqrt (1 - H ^ 2) * speed z dz := by
  let q := 1 - z ^ 2
  let w := sqrt (v ^ 2 - (z - u) ^ 2)
  have hq : 0 < q := sub_pos.mpr ((sq_lt_one_iff_abs_lt_one z).mpr (abs_lt.mpr hz))
  have hh : 0 < 1 - H ^ 2 := sub_pos.mpr ((sq_lt_one_iff_abs_lt_one H).mpr hH)
  have hw : 0 ≤ v ^ 2 - (z - u) ^ 2 := by
    nlinarith [mul_nonneg (sub_nonneg.mpr hb.1) (sub_nonneg.mpr hb.2)]
  have hw2 : w ^ 2 = v ^ 2 - (z - u) ^ 2 := sq_sqrt hw
  have hrad : 0 ≤ q + dz ^ 2 / q := by positivity
  have hdot : K - H * z + w * (|dz| / q) ≤ sqrt (1 - H ^ 2) * speed z dz := by
    apply le_of_sq_le_sq _ (mul_nonneg (sqrt_nonneg _) (sqrt_nonneg _))
    calc
      _ ≤ ((K - H * z) ^ 2 + w ^ 2) * (1 + (|dz| / q) ^ 2) := by
        nlinarith [sq_nonneg ((K - H * z) * (|dz| / q) - w)]
      _ = ((1 - H ^ 2) * q) * (1 + (|dz| / q) ^ 2) := by
        congr 1
        dsimp [q]
        linear_combination hw2 + hK2 - 2 * z * hKH
      _ = _ := by
        simp only [← show q = 1 - z ^ 2 from rfl, mul_pow, sq_sqrt hh.le,
          sq_sqrt hrad, div_pow, sq_abs]
        field_simp [hq.ne']
  unfold weight
  dsimp [w, q] at hdot
  linarith [show sqrt (v ^ 2 - (z - u) ^ 2) * (|dz| / (1 - z ^ 2)) =
      sqrt (v ^ 2 - (z - u) ^ 2) / (1 - z ^ 2) * |dz| by ring]

-- Integrate the chord bound and account for the ascent and descent between the extrema.
private theorem graph_inequality (z dz : ℝ → ℝ)
    (hz : ∀ t, HasDerivAt z (dz t) t) (hdz : Continuous dz)
    (hclosed : z 0 = z (2 * π)) (hb : ∀ t, z t ∈ Ioo (-1) 1) :
    (2 * π) ^ 2 ≤ (∫ t in 0..(2 * π), z t) ^ 2 +
      (∫ t in 0..(2 * π), speed (z t) (dz t)) ^ 2 := by
  let L := 2 * π
  have hL : 0 < L := by dsimp [L]; positivity
  have hzc : Continuous z := continuous_iff_continuousAt.mpr fun t => (hz t).continuousAt
  have hI : (Icc 0 L).Nonempty := ⟨0, le_rfl, hL.le⟩
  obtain ⟨s, hs, hsmin⟩ := isCompact_Icc.exists_isMinOn hI hzc.continuousOn
  obtain ⟨t, ht, htmax⟩ := isCompact_Icc.exists_isMaxOn hI hzc.continuousOn
  let u := (z s + z t) / 2
  let v := (z t - z s) / 2
  have hsval : z s = u - v := by dsimp [u, v]; ring
  have htval : z t = u + v := by dsimp [u, v]; ring
  have hv : 0 ≤ v := by dsimp [v]; linarith [(isMinOn_iff.mp hsmin) t ht]
  have h₁ : v < 1 - u := by linarith [(hb t).2]
  have h₂ : v < 1 + u := by linarith [(hb s).1]
  have hu : -1 < u ∧ u < 1 := by constructor <;> linarith
  let d₁ := sqrt ((1 - u) ^ 2 - v ^ 2)
  let d₂ := sqrt ((1 + u) ^ 2 - v ^ 2)
  let K := (d₁ + d₂) / 2
  let H := (d₂ - d₁) / 2
  have hd₁ : d₁ ^ 2 = (1 - u) ^ 2 - v ^ 2 := sq_sqrt (by nlinarith [sq_nonneg v])
  have hd₂ : d₂ ^ 2 = (1 + u) ^ 2 - v ^ 2 := sq_sqrt (by nlinarith [sq_nonneg v])
  have hKH : K * H = u := by
    dsimp only [K, H]
    linear_combination (hd₂ - hd₁) / 4
  have hK2 : K ^ 2 + H ^ 2 = 1 + u ^ 2 - v ^ 2 := by
    dsimp only [K, H]
    linear_combination (hd₂ + hd₁) / 2
  have hH : |H| < 1 := by
    have hd₁le : d₁ ≤ 1 - u := le_of_sq_le_sq (by rw [hd₁]; nlinarith) (by linarith)
    have hd₂le : d₂ ≤ 1 + u := le_of_sq_le_sq (by rw [hd₂]; nlinarith) (by linarith)
    have h₁nn : 0 ≤ d₁ := sqrt_nonneg _
    have h₂nn : 0 ≤ d₂ := sqrt_nonneg _
    apply abs_lt.mpr
    constructor <;> dsimp only [H] <;> linarith [hu.1, hu.2]
  have hb' (x : ℝ) (hx : x ∈ Icc 0 L) : z x ∈ Icc (u - v) (u + v) :=
    ⟨hsval ▸ hsmin hx, htval ▸ htmax hx⟩
  let f := fun x => weight u v (z x) * dz x
  have hwc : Continuous (fun x => weight u v (z x)) := by
    have hc : ContinuousOn (weight u v ∘ z) univ :=
      (weight_cont u v).comp hzc.continuousOn (fun x _ => hb x)
    exact continuousOn_univ.mp hc
  have hc : Continuous f := hwc.mul hdz
  have hsubst (a b : ℝ) : (∫ x in a..b, f x) = ∫ y in (z a)..(z b), weight u v y := by
    change (∫ x in a..b, (weight u v ∘ z) x * dz x) = _
    apply integral_comp_mul_deriv' (fun x _ => hz x) hdz.continuousOn
    exact (weight_cont u v).mono (by rintro _ ⟨x, _, rfl⟩; exact hb x)
  have hclosed' : (∫ x in 0..L, f x) = 0 := by rw [hsubst, hclosed, integral_same]
  have J := weight_integral u v hv h₁ h₂
  have hvar : 2 * π * (1 - K) ≤ ∫ x in 0..L, |f x| := by
    rcases le_total s t with hst | hts
    · have h := closed_variation hs.1 hst ht.2 hc.continuousOn hclosed'
      rw [hsubst, hsval, htval, J] at h
      linarith [le_abs_self (π * (1 - K))]
    · have h := closed_variation ht.1 hts hs.2 hc.continuousOn hclosed'
      rw [hsubst, htval, hsval, integral_symm (u - v) (u + v), abs_neg, J] at h
      linarith [le_abs_self (π * (1 - K))]
  let A := ∫ t in 0..L, z t
  let S := ∫ t in 0..L, speed (z t) (dz t)
  let D := sqrt (1 - H ^ 2)
  have hcS : Continuous (fun x => speed (z x) (dz x)) := by
    have hq : Continuous (fun x => 1 - z x ^ 2) := by fun_prop
    have hq' (x : ℝ) : 1 - z x ^ 2 ≠ 0 :=
      (sub_pos.mpr ((sq_lt_one_iff_abs_lt_one _).mpr (abs_lt.mpr (hb x)))).ne'
    exact (hq.add ((hdz.pow 2).div hq hq')).sqrt
  have hcal (x : ℝ) (hx : x ∈ Icc 0 L) :
      K + |f x| ≤ H * z x + D * speed (z x) (dz x) := by
    have hn : 0 ≤ weight u v (z x) := by
      apply div_nonneg (sqrt_nonneg _)
      exact (sub_pos.mpr ((sq_lt_one_iff_abs_lt_one _).mpr (abs_lt.mpr (hb x)))).le
    simpa [f, abs_mul, abs_of_nonneg hn, D] using calibration _ _ _ _ _ _ (hb x) (hb' x hx) hKH hK2 hH
  have hi₁ : IntervalIntegrable (fun x => K + |f x|) MeasureTheory.volume 0 L :=
    (continuous_const.add hc.abs).intervalIntegrable _ _
  have hi₂ : IntervalIntegrable (fun x => H * z x + D * speed (z x) (dz x))
      MeasureTheory.volume 0 L :=
    ((hzc.const_mul H).add (hcS.const_mul D)).intervalIntegrable _ _
  have hi := integral_mono_on hL.le hi₁ hi₂ hcal
  rw [integral_add (continuous_const.intervalIntegrable _ _) (hc.abs.intervalIntegrable _ _),
    integral_const, integral_add ((hzc.const_mul H).intervalIntegrable _ _)
      ((hcS.const_mul D).intervalIntegrable _ _), integral_const_mul, integral_const_mul] at hi
  simp only [sub_zero, smul_eq_mul] at hi
  change L * K + (∫ x in 0..L, |f x|) ≤ H * A + D * S at hi
  have hcal' : L ≤ H * A + D * S := by linarith [show L * (1 - K) ≤ _ from hvar]
  have hDS : 0 ≤ H * A + D * S := hL.le.trans hcal'
  have hD : H ^ 2 + D ^ 2 = 1 := by
    dsimp [D]
    rw [sq_sqrt (sub_nonneg.mpr ((sq_lt_one_iff_abs_lt_one H).mpr hH).le)]
    ring
  calc
    L ^ 2 ≤ (H * A + D * S) ^ 2 := by gcongr
    _ ≤ (H ^ 2 + D ^ 2) * (A ^ 2 + S ^ 2) := by nlinarith [sq_nonneg (H * S - D * A)]
    _ = _ := by rw [hD, one_mul]

open Filter Topology

-- Contract the height toward the equator, then let the contraction tend to the identity.
theorem OMA.solution : type_of% @OMA.S_mo_484988.main := by
  intro θ hθ hp
  let L := 2 * π
  let A := ∫ t in 0..L, cos (θ t)
  let ℓ := fun t => sqrt (sin (θ t) ^ 2 + deriv θ t ^ 2)
  let S := ∫ t in 0..L, ℓ t
  have hL : 0 ≤ L := by dsimp [L]; positivity
  have hcderiv : Continuous (deriv θ) := (hθ.continuous_deriv (by norm_num))
  have hcℓ : Continuous ℓ := by dsimp [ℓ]; fun_prop
  have hS : 0 ≤ S := integral_nonneg_of_forall hL (fun _ => sqrt_nonneg _)
  have hcontract (p : ℝ) (hp0 : 0 < p) (hp1 : p < 1) :
      L ^ 2 ≤ (p * A) ^ 2 + (S + L * sqrt (1 - p ^ 2)) ^ 2 := by
    let z := fun t => p * cos (θ t)
    let dz := fun t => p * (-sin (θ t) * deriv θ t)
    have h0 : z 0 = z L := by
      have heq := hp 0
      simp only [zero_add] at heq
      simp [z, L, heq]
    have hdc : Continuous dz := by dsimp [dz]; fun_prop
    have hd (t : ℝ) : HasDerivAt z (dz t) t := by
      have ht := (hθ.differentiable (by norm_num) t).hasDerivAt
      exact ((hasDerivAt_cos (θ t)).comp t ht).const_mul p
    have hb (t : ℝ) : z t ∈ Ioo (-1) 1 := by
      apply abs_lt.mp
      dsimp [z]
      rw [abs_mul, abs_of_pos hp0]
      exact (mul_le_of_le_one_right hp0.le (abs_cos_le_one (θ t))).trans_lt hp1
    have hcomp (t : ℝ) : speed (z t) (dz t) ≤ ℓ t + sqrt (1 - p ^ 2) := by
      have hp2 : p ^ 2 ≤ 1 := by nlinarith
      have qpos : 0 < 1 - z t ^ 2 :=
        sub_pos.mpr ((sq_lt_one_iff_abs_lt_one _).mpr (abs_lt.mpr (hb t)))
      have htr := sin_sq_add_cos_sq (θ t)
      have hdiv : dz t ^ 2 / (1 - z t ^ 2) ≤ deriv θ t ^ 2 := by
        rw [div_le_iff₀ qpos]
        dsimp [z, dz]
        nlinarith [congrArg (fun x : ℝ => p ^ 2 * deriv θ t ^ 2 * x) htr,
          mul_nonneg (sub_nonneg.mpr hp2) (sq_nonneg (deriv θ t))]
      have hbase : 1 - z t ^ 2 ≤ sin (θ t) ^ 2 + (1 - p ^ 2) := by
        dsimp [z]
        nlinarith [mul_nonneg (sub_nonneg.mpr hp2) (sq_nonneg (sin (θ t))),
          congrArg (fun x : ℝ => p ^ 2 * x) htr]
      unfold speed
      apply (sqrt_le_sqrt (add_le_add hbase hdiv)).trans
      apply (sqrt_le_left (by dsimp [ℓ]; positivity)).mpr
      have hℓ : 0 ≤ sin (θ t) ^ 2 + deriv θ t ^ 2 := by positivity
      dsimp [ℓ]
      rw [add_sq, sq_sqrt hℓ, sq_sqrt (sub_nonneg.mpr hp2)]
      nlinarith [mul_nonneg (sqrt_nonneg (sin (θ t) ^ 2 + deriv θ t ^ 2))
        (sqrt_nonneg (1 - p ^ 2))]
    have hcz : Continuous z := continuous_iff_continuousAt.mpr fun t => (hd t).continuousAt
    have hq : Continuous (fun t => 1 - z t ^ 2) := by fun_prop
    have hqc (t : ℝ) : 1 - z t ^ 2 ≠ 0 :=
      (sub_pos.mpr ((sq_lt_one_iff_abs_lt_one _).mpr (abs_lt.mpr (hb t)))).ne'
    have hcS : Continuous (fun t => speed (z t) (dz t)) :=
      (hq.add ((hdc.pow 2).div hq hqc)).sqrt
    have hmono := integral_mono (μ := MeasureTheory.volume) hL (hcS.intervalIntegrable _ _)
      ((hcℓ.add continuous_const).intervalIntegrable _ _) hcomp
    change (∫ t in 0..L, speed (z t) (dz t)) ≤
      ∫ t in 0..L, ℓ t + sqrt (1 - p ^ 2) at hmono
    rw [integral_add (hcℓ.intervalIntegrable _ _) (continuous_const.intervalIntegrable _ _),
      integral_const, sub_zero, smul_eq_mul] at hmono
    have hS' : 0 ≤ ∫ t in 0..L, speed (z t) (dz t) :=
      integral_nonneg_of_forall hL (fun _ => sqrt_nonneg _)
    refine (graph_inequality z dz hd hdc h0 hb).trans ?_
    change (∫ t in 0..L, p * cos (θ t)) ^ 2 + (∫ t in 0..L, speed (z t) (dz t)) ^ 2 ≤ _
    rw [integral_const_mul]
    change (p * A) ^ 2 + (∫ t in 0..L, speed (z t) (dz t)) ^ 2 ≤ _
    gcongr
  have hc : Continuous (fun p : ℝ => (p * A) ^ 2 + (S + L * sqrt (1 - p ^ 2)) ^ 2) := by
    fun_prop
  have hlim : Tendsto (fun p : ℝ => (p * A) ^ 2 + (S + L * sqrt (1 - p ^ 2)) ^ 2)
      (𝓝[<] (1 : ℝ)) (𝓝 (A ^ 2 + S ^ 2)) := by
    have hw : ContinuousWithinAt _ (Iio (1 : ℝ)) 1 := hc.continuousAt.continuousWithinAt
    simpa [ContinuousWithinAt] using hw
  have hin : L ^ 2 ≤ A ^ 2 + S ^ 2 := by
    apply le_of_tendsto_of_tendsto tendsto_const_nhds hlim
    filter_upwards [self_mem_nhdsWithin, eventually_nhdsWithin_of_eventually_nhds
      (eventually_gt_nhds (show (0 : ℝ) < 1 by norm_num))] with p hp1 hp0
    exact hcontract p hp0 hp1
  exact (by dsimp [L]; ring : 4 * π ^ 2 = L ^ 2).le.trans hin
