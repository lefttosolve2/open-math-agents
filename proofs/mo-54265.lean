import OMAStatements.S_mo_54265

namespace OMA.S_mo_54265

private lemma hasDerivAt_sqrt_id {a : ℝ} (ha : 0 < a) :
    HasDerivAt Real.sqrt (1 / (2 * Real.sqrt a)) a := by
  have hsa : 0 < Real.sqrt a := Real.sqrt_pos.mpr ha
  rw [hasDerivAt_iff_tendsto_slope]
  have hcont : Filter.Tendsto (fun y : ℝ => (Real.sqrt y + Real.sqrt a)⁻¹)
      (nhdsWithin a {a}ᶜ) (nhds (Real.sqrt a + Real.sqrt a)⁻¹) := by
    have h1 : ContinuousAt (fun y : ℝ => (Real.sqrt y + Real.sqrt a)⁻¹) a := by
      refine ContinuousAt.inv₀ (Real.continuous_sqrt.continuousAt.add continuousAt_const) ?_
      positivity
    exact h1.tendsto.mono_left nhdsWithin_le_nhds
  have heq : (fun y : ℝ => (Real.sqrt y + Real.sqrt a)⁻¹) =ᶠ[nhdsWithin a {a}ᶜ]
      slope Real.sqrt a := by
    have hpos : ∀ᶠ y in nhdsWithin a {a}ᶜ, 0 < y :=
      nhdsWithin_le_nhds (isOpen_Ioi.mem_nhds ha)
    have hne : ∀ᶠ y in nhdsWithin a {a}ᶜ, y ≠ a := self_mem_nhdsWithin
    filter_upwards [hpos, hne] with y hy hyne
    rw [slope_def_field]
    have hsy : 0 < Real.sqrt y := Real.sqrt_pos.mpr hy
    have hdiff : y - a = (Real.sqrt y - Real.sqrt a) * (Real.sqrt y + Real.sqrt a) := by
      have h1 : Real.sqrt y ^ 2 = y := Real.sq_sqrt (le_of_lt hy)
      have h2 : Real.sqrt a ^ 2 = a := Real.sq_sqrt (le_of_lt ha)
      nlinarith
    have hsub_ne : y - a ≠ 0 := sub_ne_zero.mpr hyne
    have hsum_ne : Real.sqrt y + Real.sqrt a ≠ 0 := by positivity
    have hsqrt_sub_ne : Real.sqrt y - Real.sqrt a ≠ 0 := by
      intro h
      apply hsub_ne
      rw [hdiff, h, zero_mul]
    rw [hdiff]
    field_simp [hsqrt_sub_ne, hsum_ne]
  have hlim : (Real.sqrt a + Real.sqrt a)⁻¹ = 1 / (2 * Real.sqrt a) := by
    have : Real.sqrt a + Real.sqrt a = 2 * Real.sqrt a := by ring
    rw [this, one_div]
  rw [← hlim]
  exact hcont.congr' heq

private lemma hasDerivAt_sqrt_pos {g : ℝ → ℝ} {g' x : ℝ}
    (hg : HasDerivAt g g' x) (hpos : 0 < g x) :
    HasDerivAt (fun y => Real.sqrt (g y)) (g' / (2 * Real.sqrt (g x))) x := by
  have h := (hasDerivAt_sqrt_id hpos).comp x hg
  refine h.congr_deriv ?_
  ring

private lemma fermi_transport_wellposed :
    ∀ (H : ℝ → ℝ) (w : ℝ), Continuous H →
      transportSol H w 0 = w ∧
      (∀ t : ℝ, HasDerivAt (transportSol H w) (-(1 / 2 : ℝ) * H t * transportSol H w t) t) ∧
      (∀ (T : ℝ) (z z' : ℝ → ℝ), 0 ≤ T → z 0 = w →
        (∀ t ∈ Set.Icc (0 : ℝ) T, HasDerivAt z (z' t) t) →
        (∀ t ∈ Set.Icc (0 : ℝ) T, z t * H t + 2 * z' t = 0) →
        ∀ t ∈ Set.Icc (0 : ℝ) T, z t = transportSol H w t) ∧
      (∀ (t H' : ℝ), HasDerivAt H H' t →
        HasDerivAt (fun s => -(1 / 2 : ℝ) * H s * transportSol H w s)
          ((1 / 4 : ℝ) * (H t ^ 2 - 2 * H') * transportSol H w t) t) := by
  intro H w hH
  have hI : ∀ t : ℝ, HasDerivAt (fun x => ∫ s in (0 : ℝ)..x, H s) (H t) t := fun t =>
    intervalIntegral.integral_hasDerivAt_right
      (hH.intervalIntegrable 0 t)
      (hH.stronglyMeasurableAtFilter _ _)
      hH.continuousAt
  have h0 : transportSol H w 0 = w := by
    unfold transportSol
    simp
  have hderiv : ∀ t : ℝ,
      HasDerivAt (transportSol H w) (-(1 / 2 : ℝ) * H t * transportSol H w t) t := by
    intro t
    have h1 : HasDerivAt (fun x => -(1 / 2 : ℝ) * ∫ s in (0 : ℝ)..x, H s)
        (-(1 / 2 : ℝ) * H t) t := (hI t).const_mul (-(1 / 2 : ℝ))
    have h2 := (h1.exp).const_mul w
    refine h2.congr_deriv ?_
    unfold transportSol
    ring
  have huniq : ∀ (T : ℝ) (z z' : ℝ → ℝ), 0 ≤ T → z 0 = w →
      (∀ t ∈ Set.Icc (0 : ℝ) T, HasDerivAt z (z' t) t) →
      (∀ t ∈ Set.Icc (0 : ℝ) T, z t * H t + 2 * z' t = 0) →
      ∀ t ∈ Set.Icc (0 : ℝ) T, z t = transportSol H w t := by
    intro T z z' hT hz0 hz_deriv hz_ode t ht
    let E : ℝ → ℝ := fun x => Real.exp ((1 / 2 : ℝ) * ∫ s in (0 : ℝ)..x, H s)
    have hE_deriv : ∀ x : ℝ, HasDerivAt E ((1 / 2 : ℝ) * H x * E x) x := by
      intro x
      have h1 := ((hI x).const_mul (1 / 2 : ℝ)).exp
      refine h1.congr_deriv ?_
      dsimp only [E]
      ring
    have hprod_deriv : ∀ x ∈ Set.uIcc (0 : ℝ) t, HasDerivAt (fun y => z y * E y) 0 x := by
      intro x hx
      rw [Set.uIcc_of_le ht.1] at hx
      have hxT : x ∈ Set.Icc (0 : ℝ) T := ⟨hx.1, le_trans hx.2 ht.2⟩
      have hp := (hz_deriv x hxT).mul (hE_deriv x)
      refine hp.congr_deriv ?_
      have hode := hz_ode x hxT
      calc
        z' x * E x + z x * (1 / 2 * H x * E x) = (1 / 2 : ℝ) * (z x * H x + 2 * z' x) * E x := by
          ring
        _ = 0 := by rw [hode]; ring
    have hzero_int : IntervalIntegrable (fun _ : ℝ => (0 : ℝ)) MeasureTheory.volume 0 t :=
      intervalIntegrable_const
    have hftc := intervalIntegral.integral_eq_sub_of_hasDerivAt hprod_deriv hzero_int
    simp only [intervalIntegral.integral_zero] at hftc
    have hE0 : E 0 = 1 := by
      dsimp only [E]
      simp
    have hprod_eq : z t * E t = w := by
      rw [hz0, hE0, mul_one] at hftc
      linarith
    have hE_pos : 0 < E t := Real.exp_pos _
    have hinv : (E t)⁻¹ = Real.exp (-(1 / 2 : ℝ) * ∫ s in (0 : ℝ)..t, H s) := by
      dsimp only [E]
      rw [← Real.exp_neg]
      congr 1
      ring
    unfold transportSol
    rw [← hinv, ← hprod_eq]
    field_simp [ne_of_gt hE_pos]
  have hsecond : ∀ (t H' : ℝ), HasDerivAt H H' t →
      HasDerivAt (fun s => -(1 / 2 : ℝ) * H s * transportSol H w s)
        ((1 / 4 : ℝ) * (H t ^ 2 - 2 * H') * transportSol H w t) t := by
    intro t H' hH'
    have h := (hH'.const_mul (-(1 / 2 : ℝ))).mul (hderiv t)
    refine h.congr_deriv ?_
    ring
  exact ⟨h0, hderiv, huniq, hsecond⟩

private lemma jacobian_flux_conservation :
    ∀ (H J : ℝ → ℝ) (w T : ℝ), 0 ≤ T → Continuous H →
      J 0 = 1 → (∀ t ∈ Set.Icc (0 : ℝ) T, 0 < J t) →
      (∀ t ∈ Set.Icc (0 : ℝ) T, HasDerivAt J (H t * J t) t) →
      ∀ t ∈ Set.Icc (0 : ℝ) T,
        transportSol H w t = w / Real.sqrt (J t) ∧
        J t * transportSol H w t ^ 2 = w ^ 2 := by
  intro H J w T hT hH hJ0 hJpos hJderiv t ht
  have hI : ∀ x : ℝ, HasDerivAt (fun y => ∫ s in (0 : ℝ)..y, H s) (H x) x := fun x =>
    intervalIntegral.integral_hasDerivAt_right
      (hH.intervalIntegrable 0 x)
      (hH.stronglyMeasurableAtFilter _ _)
      hH.continuousAt
  let Eneg : ℝ → ℝ := fun x => Real.exp (-(∫ s in (0 : ℝ)..x, H s))
  have hEneg_deriv : ∀ x : ℝ, HasDerivAt Eneg (-(H x) * Eneg x) x := by
    intro x
    have h := (hI x).neg.exp
    refine h.congr_deriv ?_
    dsimp only [Eneg, Pi.neg_apply]
    ring
  have hprod : ∀ x ∈ Set.uIcc (0 : ℝ) t, HasDerivAt (fun y => J y * Eneg y) 0 x := by
    intro x hx
    rw [Set.uIcc_of_le ht.1] at hx
    have hxT : x ∈ Set.Icc (0 : ℝ) T := ⟨hx.1, le_trans hx.2 ht.2⟩
    have hp := (hJderiv x hxT).mul (hEneg_deriv x)
    refine hp.congr_deriv ?_
    ring
  have hftc := intervalIntegral.integral_eq_sub_of_hasDerivAt hprod intervalIntegrable_const
  simp only [intervalIntegral.integral_zero] at hftc
  have hEneg0 : Eneg 0 = 1 := by
    dsimp only [Eneg]
    simp
  have hJE : J t * Eneg t = 1 := by
    rw [hJ0, hEneg0, mul_one] at hftc
    linarith
  have hJ_eq : J t = Real.exp (∫ s in (0 : ℝ)..t, H s) := by
    have hmul : (J t * Eneg t) * Real.exp (∫ s in (0 : ℝ)..t, H s) =
        Real.exp (∫ s in (0 : ℝ)..t, H s) := by
      rw [hJE, one_mul]
    rw [mul_assoc] at hmul
    have hcancel : Eneg t * Real.exp (∫ s in (0 : ℝ)..t, H s) = 1 := by
      dsimp only [Eneg]
      rw [← Real.exp_add, neg_add_cancel, Real.exp_zero]
    rw [hcancel, mul_one] at hmul
    exact hmul
  have hsqrt : Real.sqrt (J t) = Real.exp ((1 / 2 : ℝ) * ∫ s in (0 : ℝ)..t, H s) := by
    rw [hJ_eq]
    have hsq : Real.exp (∫ s in (0 : ℝ)..t, H s) =
        Real.exp ((1 / 2 : ℝ) * ∫ s in (0 : ℝ)..t, H s) ^ 2 := by
      rw [sq, ← Real.exp_add]
      congr 1
      ring
    rw [hsq, Real.sqrt_sq (le_of_lt (Real.exp_pos _))]
  have hsol : transportSol H w t = w / Real.sqrt (J t) := by
    unfold transportSol
    rw [hsqrt, eq_div_iff (ne_of_gt (Real.exp_pos _)), mul_assoc, ← Real.exp_add]
    have hzero : -(1 / 2 : ℝ) * (∫ s in (0 : ℝ)..t, H s) +
        (1 / 2 : ℝ) * (∫ s in (0 : ℝ)..t, H s) = 0 := by ring
    rw [hzero, Real.exp_zero, mul_one]
  refine ⟨hsol, ?_⟩
  rw [hsol, div_pow, Real.sq_sqrt (le_of_lt (hJpos t ht))]
  have hJne : J t ≠ 0 := ne_of_gt (hJpos t ht)
  field_simp [hJne]

private lemma exterior_ball_pde :
    ∀ (n : ℕ), 2 ≤ n → ∀ (R : ℝ), 0 < R →
      ∀ (x : Fin n → ℝ), 0 < euclidNorm x →
      ∀ (w : (Fin n → ℝ) → ℝ) (g : Fin n → ℝ),
        (∀ i : Fin n, HasDerivAt (fun s => w (Function.update x i s)) (g i) (x i)) →
        (∑ i : Fin n, x i * g i) = 0 →
        (euclidNorm x = R → exteriorBallSol R w x = w x) ∧
        (∀ i : Fin n,
          HasDerivAt (fun s => exteriorBallDist R (Function.update x i s))
            (x i / euclidNorm x) (x i)) ∧
        (∀ i : Fin n,
          HasDerivAt (fun s => Function.update x i s i / euclidNorm (Function.update x i s))
            ((euclidNorm x ^ 2 - x i ^ 2) / euclidNorm x ^ 3) (x i)) ∧
        (∑ i : Fin n, (euclidNorm x ^ 2 - x i ^ 2) / euclidNorm x ^ 3) =
          (n - 1 : ℝ) / euclidNorm x ∧
        (let Zgrad : Fin n → ℝ := fun i =>
            g i * Real.sqrt ((R / euclidNorm x) ^ (n - 1)) -
              ((n - 1 : ℝ) / 2) * exteriorBallSol R w x * (x i / euclidNorm x ^ 2);
          (∀ i : Fin n,
            HasDerivAt (fun s => exteriorBallSol R w (Function.update x i s))
              (Zgrad i) (x i)) ∧
          exteriorBallSol R w x * ((n - 1 : ℝ) / euclidNorm x) +
            2 * ∑ i : Fin n, (x i / euclidNorm x) * Zgrad i = 0) := by
  intro n hn R hR x hr w g hw heuler
  set r : ℝ := euclidNorm x
  have hr_ne : r ≠ 0 := ne_of_gt hr
  have hsum_nonneg : 0 ≤ ∑ j : Fin n, x j ^ 2 :=
    Finset.sum_nonneg (fun j _ => sq_nonneg (x j))
  have hr_sq : r ^ 2 = ∑ j : Fin n, x j ^ 2 := Real.sq_sqrt hsum_nonneg
  have hsum_pos : 0 < ∑ j : Fin n, x j ^ 2 := by
    rw [← hr_sq]
    positivity
  have hnorm_deriv : ∀ i : Fin n,
      HasDerivAt (fun s => euclidNorm (Function.update x i s)) (x i / r) (x i) := by
    intro i
    have hfun : (fun s => ∑ j : Fin n, Function.update x i s j ^ 2) =
        fun s => s ^ 2 + ∑ j ∈ Finset.univ.erase i, x j ^ 2 := by
      funext s
      rw [← Finset.add_sum_erase Finset.univ (fun j => Function.update x i s j ^ 2)
        (Finset.mem_univ i)]
      rw [Function.update_self]
      congr 1
      refine Finset.sum_congr rfl ?_
      intro j hj
      rw [Function.update_of_ne (Finset.ne_of_mem_erase hj)]
    have hsq_deriv : HasDerivAt (fun s => ∑ j : Fin n, Function.update x i s j ^ 2)
        (2 * x i) (x i) := by
      rw [hfun]
      have h1 : HasDerivAt (fun s : ℝ => s ^ 2) (2 * x i) (x i) :=
        ((hasDerivAt_id (x i)).pow 2).congr_deriv (by dsimp only [id]; ring)
      exact (h1.add (hasDerivAt_const (x i) _)).congr_deriv (by ring)
    have hval_pos : 0 < ∑ j : Fin n, Function.update x i (x i) j ^ 2 := by
      simpa [Function.update_eq_self] using hsum_pos
    have hsqrt_d := hasDerivAt_sqrt_pos hsq_deriv hval_pos
    refine hsqrt_d.congr_deriv ?_
    have hsqrt_val : Real.sqrt (∑ j : Fin n, Function.update x i (x i) j ^ 2) = r := by
      simp [Function.update_eq_self, r, euclidNorm]
    rw [hsqrt_val]
    field_simp [hr_ne]
  have hbc : r = R → exteriorBallSol R w x = w x := by
    intro hreq
    unfold exteriorBallSol
    change w x * Real.sqrt ((R / r) ^ (n - 1)) = w x
    rw [hreq, div_self (ne_of_gt hR), one_pow, Real.sqrt_one, mul_one]
  have hdist_deriv : ∀ i : Fin n,
      HasDerivAt (fun s => exteriorBallDist R (Function.update x i s)) (x i / r) (x i) := by
    intro i
    exact ((hnorm_deriv i).sub (hasDerivAt_const (x i) R)).congr_deriv (by ring)
  have hgrad_deriv : ∀ i : Fin n,
      HasDerivAt (fun s => Function.update x i s i / euclidNorm (Function.update x i s))
        ((r ^ 2 - x i ^ 2) / r ^ 3) (x i) := by
    intro i
    have hfun : (fun s => Function.update x i s i / euclidNorm (Function.update x i s)) =
        fun s => s / euclidNorm (Function.update x i s) := by
      funext s
      rw [Function.update_self]
    rw [hfun]
    have hden_ne : euclidNorm (Function.update x i (x i)) ≠ 0 := by
      simpa [Function.update_eq_self] using hr_ne
    have hq := (hasDerivAt_id (x i)).div (hnorm_deriv i) hden_ne
    refine hq.congr_deriv ?_
    have hval : euclidNorm (Function.update x i (x i)) = r := by
      simp [Function.update_eq_self, r]
    rw [hval]
    dsimp only [id]
    field_simp [hr_ne]
  have hlap : (∑ i : Fin n, (r ^ 2 - x i ^ 2) / r ^ 3) = (n - 1 : ℝ) / r := by
    rw [← Finset.sum_div, Finset.sum_sub_distrib, Finset.sum_const, Finset.card_univ,
      Fintype.card_fin, nsmul_eq_mul, ← hr_sq]
    field_simp [hr_ne]
  refine ⟨hbc, hdist_deriv, hgrad_deriv, hlap, ?_⟩
  dsimp only
  have hn1_cast : ((n - 1 : ℕ) : ℝ) = (n : ℝ) - 1 := by rw [Nat.cast_sub (by omega : 1 ≤ n), Nat.cast_one]
  have hpow_pos : 0 < (R / r) ^ (n - 1) := pow_pos (div_pos hR hr) _
  have hsqrt_pos : 0 < Real.sqrt ((R / r) ^ (n - 1)) := Real.sqrt_pos.mpr hpow_pos
  have hZgrad : ∀ i : Fin n,
      HasDerivAt (fun s => exteriorBallSol R w (Function.update x i s))
        (g i * Real.sqrt ((R / r) ^ (n - 1)) -
          ((n - 1 : ℝ) / 2) * exteriorBallSol R w x * (x i / r ^ 2)) (x i) := by
    intro i
    have hden_ne : euclidNorm (Function.update x i (x i)) ≠ 0 := by
      simpa [Function.update_eq_self] using hr_ne
    have hval : euclidNorm (Function.update x i (x i)) = r := by
      simp [Function.update_eq_self, r]
    have hdiv : HasDerivAt (fun s => R / euclidNorm (Function.update x i s))
        (-(R * (x i / r)) / r ^ 2) (x i) := by
      have hq := (hasDerivAt_const (x i) R).div (hnorm_deriv i) hden_ne
      refine hq.congr_deriv ?_
      rw [hval]
      ring
    have hpow : HasDerivAt (fun s => (R / euclidNorm (Function.update x i s)) ^ (n - 1))
        (-((n - 1 : ℝ) * (R / r) ^ (n - 1) * (x i / r ^ 2))) (x i) := by
      have hp := hdiv.pow (n - 1)
      refine hp.congr_deriv ?_
      rw [hval, hn1_cast]
      have hpow_split : (R / r) ^ (n - 1) = (R / r) ^ (n - 1 - 1) * (R / r) := by
        have hsub : n - 1 = (n - 1 - 1) + 1 := by omega
        conv_lhs => rw [hsub, pow_succ]
      rw [hpow_split]
      field_simp [hr_ne, ne_of_gt hR]
    have hpow_at_pos : 0 < (R / euclidNorm (Function.update x i (x i))) ^ (n - 1) := by
      rw [hval]
      exact hpow_pos
    have hsq_d : HasDerivAt (fun s => Real.sqrt ((R / euclidNorm (Function.update x i s)) ^ (n - 1)))
        (-((n - 1 : ℝ) / 2) * Real.sqrt ((R / r) ^ (n - 1)) * (x i / r ^ 2)) (x i) := by
      have hs := hasDerivAt_sqrt_pos hpow hpow_at_pos
      refine hs.congr_deriv ?_
      rw [hval]
      field_simp [ne_of_gt hsqrt_pos, hr_ne]
      rw [Real.sq_sqrt (le_of_lt hpow_pos)]
      ring
    have hmul := (hw i).mul hsq_d
    refine hmul.congr_deriv ?_
    rw [Function.update_eq_self]
    unfold exteriorBallSol
    change g i * Real.sqrt ((R / r) ^ (n - 1)) +
      w x * (-(((n : ℝ) - 1) / 2) * Real.sqrt ((R / r) ^ (n - 1)) * (x i / r ^ 2)) =
      g i * Real.sqrt ((R / r) ^ (n - 1)) -
      (((n : ℝ) - 1) / 2) * (w x * Real.sqrt ((R / r) ^ (n - 1))) * (x i / r ^ 2)
    ring
  refine ⟨hZgrad, ?_⟩
  have hsum_expand :
      (∑ i : Fin n, (x i / r) *
        (g i * Real.sqrt ((R / r) ^ (n - 1)) -
          ((n - 1 : ℝ) / 2) * exteriorBallSol R w x * (x i / r ^ 2))) =
      (Real.sqrt ((R / r) ^ (n - 1)) / r) * (∑ i : Fin n, x i * g i) -
      (((n - 1 : ℝ) / 2) * exteriorBallSol R w x / r ^ 3) * (∑ i : Fin n, x i ^ 2) := by
    have hterm : ∀ i : Fin n,
        (x i / r) *
          (g i * Real.sqrt ((R / r) ^ (n - 1)) -
            ((n - 1 : ℝ) / 2) * exteriorBallSol R w x * (x i / r ^ 2)) =
        (Real.sqrt ((R / r) ^ (n - 1)) / r) * (x i * g i) -
        (((n - 1 : ℝ) / 2) * exteriorBallSol R w x / r ^ 3) * (x i ^ 2) := by
      intro i
      ring
    simp_rw [hterm, Finset.sum_sub_distrib, ← Finset.mul_sum]
  rw [hsum_expand, heuler, ← hr_sq]
  field_simp [hr_ne]
  ring

private lemma inward_sphere_blowup :
    ∀ (n : ℕ), 2 ≤ n → ∀ (R w : ℝ), 0 < R →
      (∀ t : ℝ, 0 ≤ t → t < R →
        transportSol (inwardSphereMeanCurv n R) w t =
          w / Real.sqrt ((1 - t / R) ^ (n - 1))) ∧
      (w ≠ 0 → ∀ M : ℝ, ∃ δ : ℝ, 0 < δ ∧
        ∀ t : ℝ, 0 ≤ t → R - δ < t → t < R →
          M < |transportSol (inwardSphereMeanCurv n R) w t|) := by
  intro n hn R w hR
  have hformula : ∀ t : ℝ, 0 ≤ t → t < R →
      transportSol (inwardSphereMeanCurv n R) w t =
        w / Real.sqrt ((1 - t / R) ^ (n - 1)) := by
    intro t ht0 htR
    let F : ℝ → ℝ := fun s => (n - 1 : ℝ) * Real.log (R - s)
    have hdF : ∀ s ∈ Set.uIcc (0 : ℝ) t,
        HasDerivAt F (inwardSphereMeanCurv n R s) s := by
      intro s hs
      rw [Set.uIcc_of_le ht0] at hs
      have hpos : 0 < R - s := by linarith [hs.2]
      have hsub : HasDerivAt (fun u : ℝ => R - u) (-1) s := by
        have h := (hasDerivAt_const s R).sub (hasDerivAt_id s)
        exact h.congr_deriv (by ring)
      have hlog : HasDerivAt (fun u : ℝ => Real.log (R - u)) (-1 / (R - s)) s :=
        hsub.log (ne_of_gt hpos)
      have hmul := hlog.const_mul (n - 1 : ℝ)
      refine hmul.congr_deriv ?_
      unfold inwardSphereMeanCurv
      ring
    have hint : IntervalIntegrable (inwardSphereMeanCurv n R) MeasureTheory.volume 0 t := by
      refine ContinuousOn.intervalIntegrable ?_
      rw [Set.uIcc_of_le ht0]
      unfold inwardSphereMeanCurv
      refine ContinuousOn.neg ?_
      refine ContinuousOn.div continuousOn_const (continuousOn_const.sub continuousOn_id) ?_
      intro s hs
      linarith [hs.2]
    have hval := intervalIntegral.integral_eq_sub_of_hasDerivAt hdF hint
    have hpos_t : 0 < R - t := by linarith
    have hratio_pos : 0 < 1 - t / R := by
      have : 1 - t / R = (R - t) / R := by field_simp [ne_of_gt hR]
      rw [this]
      exact div_pos hpos_t hR
    have hint_eq : (∫ s in (0 : ℝ)..t, inwardSphereMeanCurv n R s) =
        (n - 1 : ℝ) * Real.log (1 - t / R) := by
      rw [hval]
      dsimp only [F]
      rw [sub_zero, ← mul_sub, ← Real.log_div (ne_of_gt hpos_t) (ne_of_gt hR)]
      congr 2
      field_simp [ne_of_gt hR]
    have hn1_cast : ((n - 1 : ℕ) : ℝ) = (n : ℝ) - 1 := by rw [Nat.cast_sub (by omega : 1 ≤ n), Nat.cast_one]
    have hsqrt_eq : Real.sqrt ((1 - t / R) ^ (n - 1)) =
        Real.exp ((1 / 2 : ℝ) * ((n - 1 : ℝ) * Real.log (1 - t / R))) := by
      have hsq : (1 - t / R) ^ (n - 1) =
          Real.exp ((1 / 2 : ℝ) * ((n - 1 : ℝ) * Real.log (1 - t / R))) ^ 2 := by
        rw [sq, ← Real.exp_add]
        have harg : (1 / 2 : ℝ) * ((n - 1 : ℝ) * Real.log (1 - t / R)) +
            (1 / 2 : ℝ) * ((n - 1 : ℝ) * Real.log (1 - t / R)) =
            ((n - 1 : ℕ) : ℝ) * Real.log (1 - t / R) := by
          rw [hn1_cast]
          ring
        rw [harg, Real.exp_nat_mul, Real.exp_log hratio_pos]
      rw [hsq, Real.sqrt_sq (le_of_lt (Real.exp_pos _))]
    unfold transportSol
    rw [hint_eq, hsqrt_eq, eq_div_iff (ne_of_gt (Real.exp_pos _)), mul_assoc, ← Real.exp_add]
    have hzero : -(1 / 2 : ℝ) * ((n - 1 : ℝ) * Real.log (1 - t / R)) +
        (1 / 2 : ℝ) * ((n - 1 : ℝ) * Real.log (1 - t / R)) = 0 := by ring
    rw [hzero, Real.exp_zero, mul_one]
  refine ⟨hformula, ?_⟩
  intro hw M
  let K : ℝ := max M 0 + 1
  have hK : 0 < K := by dsimp only [K]; linarith [le_max_right M 0]
  have hMK : M < K := by dsimp only [K]; linarith [le_max_left M 0]
  have hw_pos : 0 < |w| := abs_pos.mpr hw
  let q : ℝ := |w| / (2 * K)
  have hq : 0 < q := by dsimp only [q]; positivity
  let δ : ℝ := R * min (1 / 2 : ℝ) (q ^ 2)
  have hδ : 0 < δ := by
    dsimp only [δ]
    exact mul_pos hR (lt_min (by norm_num) (sq_pos_of_pos hq))
  refine ⟨δ, hδ, ?_⟩
  intro t ht0 ht_lo ht_hi
  rw [hformula t ht0 ht_hi]
  have hu_pos : 0 < 1 - t / R := by
    have : 1 - t / R = (R - t) / R := by field_simp [ne_of_gt hR]
    rw [this]
    exact div_pos (by linarith) hR
  have hu_lt_min : 1 - t / R < min (1 / 2 : ℝ) (q ^ 2) := by
    have h1 : R - t < δ := by linarith
    have h2 : (R - t) / R < δ / R := div_lt_div_of_pos_right h1 hR
    have h3 : 1 - t / R = (R - t) / R := by field_simp [ne_of_gt hR]
    have h4 : δ / R = min (1 / 2 : ℝ) (q ^ 2) := by
      dsimp only [δ]
      field_simp [ne_of_gt hR]
    linarith
  have hu_lt_one : 1 - t / R < 1 := lt_trans (lt_of_lt_of_le hu_lt_min (min_le_left _ _)) (by norm_num)
  have hu_lt_q2 : 1 - t / R < q ^ 2 := lt_of_lt_of_le hu_lt_min (min_le_right _ _)
  have hpow_le : (1 - t / R) ^ (n - 1) ≤ 1 - t / R := by
    have h1 : 1 ≤ n - 1 := by omega
    calc
      (1 - t / R) ^ (n - 1) ≤ (1 - t / R) ^ 1 :=
        pow_le_pow_of_le_one (le_of_lt hu_pos) (le_of_lt hu_lt_one) h1
      _ = 1 - t / R := pow_one _
  have hpow_lt : (1 - t / R) ^ (n - 1) < q ^ 2 := lt_of_le_of_lt hpow_le hu_lt_q2
  have hsqrt_pos : 0 < Real.sqrt ((1 - t / R) ^ (n - 1)) :=
    Real.sqrt_pos.mpr (pow_pos hu_pos _)
  have hsqrt_lt : Real.sqrt ((1 - t / R) ^ (n - 1)) < q := by
    calc
      Real.sqrt ((1 - t / R) ^ (n - 1)) < Real.sqrt (q ^ 2) :=
        Real.sqrt_lt_sqrt (le_of_lt (pow_pos hu_pos _)) hpow_lt
      _ = q := Real.sqrt_sq (le_of_lt hq)
  rw [abs_div, abs_of_pos hsqrt_pos]
  have h2K : 2 * K < |w| / Real.sqrt ((1 - t / R) ^ (n - 1)) := by
    rw [lt_div_iff₀ hsqrt_pos]
    have hmul : 2 * K * Real.sqrt ((1 - t / R) ^ (n - 1)) < 2 * K * q :=
      mul_lt_mul_of_pos_left hsqrt_lt (by linarith)
    have h2Kq : 2 * K * q = |w| := by
      dsimp only [q]
      field_simp [ne_of_gt hK]
    linarith
  linarith

private lemma slab_cut_locus_discontinuity :
    ∀ (L w₀ w₁ : ℝ), 0 < L → w₀ ≠ w₁ →
      (∀ x : ℝ, 0 < x → x < L → HasDerivAt (slabDist L) 1 x) ∧
      (∀ x : ℝ, L < x → x < 2 * L → HasDerivAt (slabDist L) (-1) x) ∧
      (∀ Z : ℝ → ℝ, Z 0 = w₀ → Z (2 * L) = w₁ →
        (∀ x : ℝ, 0 ≤ x → x < L → HasDerivAt Z 0 x) →
        (∀ x : ℝ, L < x → x ≤ 2 * L → HasDerivAt Z 0 x) →
        (∀ x : ℝ, 0 ≤ x → x < L → Z x = w₀) ∧
        (∀ x : ℝ, L < x → x ≤ 2 * L → Z x = w₁) ∧
        ¬ ContinuousAt Z L) := by
  intro L w₀ w₁ hL hne
  have hleft : ∀ x : ℝ, 0 < x → x < L → HasDerivAt (slabDist L) 1 x := by
    intro x hx0 hxL
    have heq : slabDist L =ᶠ[nhds x] (fun y => y) := by
      filter_upwards [isOpen_Iio.mem_nhds hxL] with y hy
      unfold slabDist
      exact min_eq_left (by have := Set.mem_Iio.mp hy; linarith)
    exact (hasDerivAt_id x).congr_of_eventuallyEq heq
  have hright : ∀ x : ℝ, L < x → x < 2 * L → HasDerivAt (slabDist L) (-1) x := by
    intro x hxL hx2L
    have heq : slabDist L =ᶠ[nhds x] (fun y => 2 * L - y) := by
      filter_upwards [isOpen_Ioi.mem_nhds hxL] with y hy
      unfold slabDist
      exact min_eq_right (by have := Set.mem_Ioi.mp hy; linarith)
    have hlin : HasDerivAt (fun y : ℝ => 2 * L - y) (-1) x := by
      have h := (hasDerivAt_const x (2 * L)).sub (hasDerivAt_id x)
      exact h.congr_deriv (by ring)
    exact hlin.congr_of_eventuallyEq heq
  refine ⟨hleft, hright, ?_⟩
  intro Z hZ0 hZ2L hZd_left hZd_right
  have hconst_left : ∀ x : ℝ, 0 ≤ x → x < L → Z x = w₀ := by
    intro x hx0 hxL
    have hd : ∀ s ∈ Set.uIcc (0 : ℝ) x, HasDerivAt Z 0 s := by
      intro s hs
      rw [Set.uIcc_of_le hx0] at hs
      exact hZd_left s hs.1 (lt_of_le_of_lt hs.2 hxL)
    have hftc := intervalIntegral.integral_eq_sub_of_hasDerivAt hd intervalIntegrable_const
    simp only [intervalIntegral.integral_zero] at hftc
    linarith
  have hconst_right : ∀ x : ℝ, L < x → x ≤ 2 * L → Z x = w₁ := by
    intro x hxL hx2L
    have hd : ∀ s ∈ Set.uIcc x (2 * L), HasDerivAt Z 0 s := by
      intro s hs
      rw [Set.uIcc_of_le hx2L] at hs
      exact hZd_right s (lt_of_lt_of_le hxL hs.1) hs.2
    have hftc := intervalIntegral.integral_eq_sub_of_hasDerivAt hd intervalIntegrable_const
    simp only [intervalIntegral.integral_zero] at hftc
    linarith
  refine ⟨hconst_left, hconst_right, ?_⟩
  intro hcont
  let ε : ℝ := |w₁ - w₀| / 2
  have hε : 0 < ε := by
    dsimp only [ε]
    exact half_pos (abs_pos.mpr (sub_ne_zero.mpr hne.symm))
  obtain ⟨δ, hδ, hδ_ball⟩ := Metric.continuousAt_iff.mp hcont ε hε
  let h : ℝ := min (δ / 2) (L / 2)
  have hh_pos : 0 < h := lt_min (half_pos hδ) (half_pos hL)
  have hh_lt_δ : h < δ := lt_of_le_of_lt (min_le_left _ _) (by linarith)
  have hh_lt_L : h < L := lt_of_le_of_lt (min_le_right _ _) (by linarith)
  have h1 : |Z (L - h) - Z L| < ε := by
    have hd : dist (L - h) L < δ := by
      rw [Real.dist_eq]
      have : L - h - L = -h := by ring
      rw [this, abs_neg, abs_of_pos hh_pos]
      exact hh_lt_δ
    simpa [Real.dist_eq] using hδ_ball hd
  have h2 : |Z (L + h) - Z L| < ε := by
    have hd : dist (L + h) L < δ := by
      rw [Real.dist_eq]
      have : L + h - L = h := by ring
      rw [this, abs_of_pos hh_pos]
      exact hh_lt_δ
    simpa [Real.dist_eq] using hδ_ball hd
  rw [hconst_left (L - h) (by linarith) (by linarith)] at h1
  rw [hconst_right (L + h) (by linarith) (by linarith)] at h2
  have htri : |w₁ - w₀| ≤ |w₁ - Z L| + |w₀ - Z L| := by
    have hsub : w₁ - w₀ = (w₁ - Z L) - (w₀ - Z L) := by ring
    rw [hsub]
    exact abs_sub (w₁ - Z L) (w₀ - Z L)
  dsimp only [ε] at h1 h2
  linarith

end OMA.S_mo_54265

theorem OMA.solution : type_of% @OMA.S_mo_54265.main := by
  exact ⟨OMA.S_mo_54265.fermi_transport_wellposed,
    OMA.S_mo_54265.jacobian_flux_conservation,
    OMA.S_mo_54265.exterior_ball_pde,
    OMA.S_mo_54265.inward_sphere_blowup,
    OMA.S_mo_54265.slab_cut_locus_discontinuity⟩
