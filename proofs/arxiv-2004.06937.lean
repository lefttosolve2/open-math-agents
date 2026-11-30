import OMAStatements.S_arxiv_2004_06937

open Filter Complex Set MeasureTheory
open scoped Topology ComplexConjugate
open OMA.S_arxiv_2004_06937

namespace TorusCompleteness

set_option maxHeartbeats 600000 in
lemma incomplete : ¬ ClassicalComplete := by
  intro complete
  let T : ℝ := Real.pi / 2
  have hT : 0 < T := by dsimp [T]; positivity
  let x : ℝ → ℝ := fun t => T - t
  let A : ℝ → ℝ := fun t => 1 - Real.cos (x t)
  let ξ : ℝ → ℝ := fun t => -(A t)⁻¹
  let z : ℝ → ℝ := fun t => ∫ s in 0..t, ξ s
  let p : Path := ⟨x, fun _ => 0, z, ξ, fun _ => 0, fun _ => 1⟩
  have hpos {t : ℝ} (ht : t ∈ Ioo (-T) T) : 0 < A t := by
    have h : - (2 * Real.pi) < x t ∧ x t < 2 * Real.pi := by
      obtain ⟨ht1, ht2⟩ := ht
      dsimp [x, T] at *
      constructor <;> linarith [Real.pi_pos]
    have hne : Real.cos (x t) ≠ 1 := by
      intro he
      exact sub_ne_zero.mpr (ne_of_gt ht.2) ((Real.cos_eq_one_iff_of_lt_of_lt h.1 h.2).mp he)
    exact sub_pos.mpr (lt_of_le_of_ne (Real.cos_le_one _) hne)
  have contA : Continuous A := by
    apply continuous_const.sub
    exact Real.continuous_cos.comp (continuous_const.sub continuous_id)
  have contξ {t : ℝ} (ht : t ∈ Ioo (-T) T) : ContinuousAt ξ t :=
    (contA.continuousAt.inv₀ (hpos ht).ne').neg
  have hpath : Integrates p (Ioo (-T) T) := by
    intro t ht
    have hx : HasDerivAt x (-1) t := by
      simpa only [Pi.sub_apply, id_eq, zero_sub, x] using
        (hasDerivAt_const t T).fun_sub (hasDerivAt_id t)
    have hA : HasDerivAt A (- Real.sin (x t)) t := by
      have hc := (Real.hasDerivAt_cos (x t)).comp t hx
      simpa [A, Function.comp_def, Pi.sub_apply] using (hasDerivAt_const t (1 : ℝ)).fun_sub hc
    have hp : A t ≠ 0 := (hpos ht).ne'
    have hval : coefficient (p.x t) (p.y t) = A t := by
      change 2 - Real.cos (x t) - Real.cos 0 = 1 - Real.cos (x t)
      rw [Real.cos_zero]
      ring
    have hfirst : 2 * coefficient (p.x t) (p.y t) * p.ξ t + p.ζ t = -1 := by
      rw [hval]
      change 2 * A t * (-(A t)⁻¹) + 1 = -1
      field_simp; ring
    have hz : HasDerivAt z (ξ t) t := by
      have hinterval : uIcc 0 t ⊆ Ioo (-T) T := by
        have hz0 : (0 : ℝ) ∈ Ioo (-T) T := ⟨by linarith, hT⟩
        exact ordConnected_Ioo.uIcc_subset hz0 ht
      refine intervalIntegral.integral_hasDerivAt_right ?_ ?_ (contξ ht)
      · exact ContinuousOn.intervalIntegrable (fun s hs => (contξ (hinterval hs)).continuousWithinAt)
      · exact AEStronglyMeasurable.stronglyMeasurableAtFilter
          (contA.measurable.inv.neg.aestronglyMeasurable : AEStronglyMeasurable ξ volume)
    refine ⟨hfirst ▸ hx, hasDerivAt_const t 0, hz, ?_, ?_, hasDerivAt_const t 1⟩
    · have hder := (hA.inv hp).neg
      change HasDerivAt (fun s => -(A s)⁻¹) (-Real.sin (x t) * (-(A t)⁻¹)^2) t
      change HasDerivAt (fun s => -(A s)⁻¹) _ t at hder
      convert hder using 1
      ring
    · simpa [p] using hasDerivAt_const t (0 : ℝ)
  obtain ⟨q, hq, _, _, _, heq, _, _⟩ := complete (-T) T p (by linarith) hpath
  let f : ℝ → ℝ := fun t => A t * q.ξ t
  have contQ : Continuous q.ξ := continuous_iff_continuousAt.mpr fun t =>
    (hq t (mem_univ t)).2.2.2.1.continuousAt
  have hclosed : IsClosed {t : ℝ | f t = -1} := isClosed_eq (contA.mul contQ) continuous_const
  have hsub : Ioo (-T) T ⊆ {t : ℝ | f t = -1} := by
    intro t ht
    change A t * q.ξ t = -1
    rw [← heq ht]
    change A t * (-(A t)⁻¹) = -1
    field_simp [(hpos ht).ne']
  have hmem : T ∈ closure (Ioo (-T) T) := by
    rw [closure_Ioo (by linarith : -T ≠ T)]
    exact ⟨by linarith, le_rfl⟩
  have hbad : f T = -1 := closure_minimal hsub hclosed hmem
  simp [f, A, x] at hbad


private theorem decay_of_recurrence (w : ℕ → ℂ) (R r : ℝ) (N : ℕ)
    (hR : 0 ≤ R) (hr : 0 ≤ r) (hr' : r < 1)
    (hg : ∀ n, ‖w n‖ ≤ (n : ℝ) * R)
    (hstep : ∀ n, N ≤ n → ‖w (n + 1)‖ ≤ r * ((‖w n‖ + ‖w (n + 2)‖) / 2)) :
    Tendsto w atTop (𝓝 0) := by
  have hbound (k : ℕ) : ∀ m, N + k ≤ m → ‖w m‖ ≤ r ^ k * (((m + k : ℕ) : ℝ) * R) := by
    induction k with
    | zero => simpa using fun m (_ : N ≤ m) => hg m
    | succ k ih =>
      intro m hm
      obtain ⟨n, rfl⟩ : ∃ n, m = n + 1 := ⟨m - 1, by omega⟩
      have hbelow := ih n (by omega)
      have habove := ih (n + 2) (by omega)
      refine (hstep n (by omega)).trans ?_
      rw [pow_succ, mul_comm (r ^ k) r, mul_assoc]
      apply mul_le_mul_of_nonneg_left _ hr
      push_cast at hbelow habove ⊢
      apply (div_le_iff₀ (by norm_num : (0 : ℝ) < 2)).2
      calc
        _ ≤ _ := add_le_add hbelow habove
        _ ≤ _ := by nlinarith [mul_nonneg (pow_nonneg hr k) hR]
  have hlim : Tendsto (fun k : ℕ => r ^ k * (((N + k + k : ℕ) : ℝ) * R)) atTop (𝓝 0) := by
    have hgeom := tendsto_pow_atTop_nhds_zero_of_lt_one hr hr'
    have hweighted := tendsto_self_mul_const_pow_of_lt_one hr hr'
    have h := ((hgeom.const_mul (N : ℝ)).add (hweighted.const_mul 2)).mul_const R
    convert h using 1
    · funext k
      push_cast
      ring
    · simp
  have hnorm : Tendsto (fun k : ℕ => ‖w (N + k)‖) atTop (𝓝 0) :=
    squeeze_zero (fun _ => norm_nonneg _) (fun k => hbound k (N + k) le_rfl) hlim
  have hw : Tendsto (fun k : ℕ => w (k + N)) atTop (𝓝 0) := by
    rw [tendsto_zero_iff_norm_tendsto_zero]
    simpa only [Nat.add_comm] using hnorm
  exact (tendsto_add_atTop_iff_nat N).mp hw

/-- A square-summable deficiency solution for a strictly elliptic circle fiber vanishes.
The hypothesis on growth also admits bounded original Fourier coefficients. -/
theorem recurrence_eq_zero (a b ε R : ℝ) (ha : 1 < a) (he : ε ≠ 0) (hR : 0 ≤ R)
    (w : ℕ → ℂ) (hw0 : w 0 = 0) (hg : ∀ n, ‖w n‖ ≤ (n : ℝ) * R)
    (hrec : ∀ n : ℕ,
      ((2 * a + 2 * b / ((n : ℝ) + 1) : ℝ) - (2 * ε / ((n : ℝ) + 1)^2 : ℝ) * I) *
        w (n + 1) = w n + w (n + 2)) : ∀ n, w n = 0 := by
  let r : ℝ := 2 / (a + 1)
  have ha' : 0 < a + 1 := by linarith
  have hr : 0 ≤ r := by positivity
  have hr' : r < 1 := (div_lt_iff₀ ha').2 (by linarith)
  obtain ⟨N, hN⟩ := exists_nat_gt (2 * |b| / (a - 1))
  have hw : Tendsto w atTop (𝓝 0) := by
    refine decay_of_recurrence w R r N hR hr hr' hg ?_
    intro n hn
    let z : ℂ := (2 * a + 2 * b / ((n : ℝ) + 1) : ℝ) -
      (2 * ε / ((n : ℝ) + 1)^2 : ℝ) * I
    have hn' : (N : ℝ) ≤ n := by exact_mod_cast hn
    have hp : 0 < (n : ℝ) + 1 := by positivity
    have hsmall : -(a - 1) < 2 * b / ((n : ℝ) + 1) := by
      apply (lt_div_iff₀ hp).2
      have hn'' := (div_lt_iff₀ (show 0 < a - 1 by linarith)).1 hN
      have habs := neg_abs_le b
      nlinarith
    have hz : a + 1 ≤ ‖z‖ := by
      have hre : z.re = 2 * a + 2 * b / ((n : ℝ) + 1) := by
        simp only [z, sub_re, ofReal_re, mul_re, I_re, I_im, ofReal_im,
          mul_zero, zero_mul, sub_zero]
      have hnorm := Complex.re_le_norm z
      linarith
    have hnorm := norm_add_le (w n) (w (n + 2))
    have hz' : (a + 1) * ‖w (n + 1)‖ ≤ ‖w n‖ + ‖w (n + 2)‖ := by
      calc
        _ ≤ ‖z‖ * ‖w (n + 1)‖ := mul_le_mul_of_nonneg_right hz (norm_nonneg _)
        _ = ‖w n + w (n + 2)‖ := by rw [← norm_mul, hrec n]
        _ ≤ _ := hnorm
    dsimp [r]
    rw [div_mul_eq_mul_div]
    rw [show 2 * ((‖w n‖ + ‖w (n + 2)‖) / 2) = ‖w n‖ + ‖w (n + 2)‖ by ring]
    apply (le_div_iff₀ ha').2
    linarith
  let J₀ : ℕ → ℝ := fun n => (w (n + 1) * conj (w n)).im
  let J : ℕ → ℝ := fun n => ε * J₀ n
  have hcurr₀ (n : ℕ) : J₀ n - J₀ (n + 1) =
      2 * ε / ((n : ℝ) + 1)^2 * normSq (w (n + 1)) := by
    have h := congrArg (fun v : ℂ => (v * conj (w (n + 1))).im) (hrec n)
    simp only [sub_mul, add_mul, sub_im, add_im, mul_im, mul_re, ofReal_re, ofReal_im,
      I_re, I_im, conj_re, conj_im, zero_mul, mul_zero, add_zero, sub_zero, mul_one,
      normSq_apply, J₀] at h ⊢
    field_simp at h ⊢
    linear_combination h
  have hcurr (n : ℕ) : J n - J (n + 1) =
      2 * ε ^ 2 / ((n : ℝ) + 1)^2 * normSq (w (n + 1)) := by
    change ε * J₀ n - ε * J₀ (n + 1) = _
    rw [← mul_sub, hcurr₀]
    ring
  have hmono : Antitone J := antitone_nat_of_succ_le fun n => by
    have hp : 0 ≤ 2 * ε ^ 2 / ((n : ℝ) + 1)^2 * normSq (w (n + 1)) := mul_nonneg (by positivity) (Complex.normSq_nonneg _)
    linarith [hcurr n]
  have hJ : Tendsto J atTop (𝓝 0) := by
    have hnext : Tendsto (fun n : ℕ => w (n + 1)) atTop (𝓝 0) :=
      (tendsto_add_atTop_iff_nat 1).mpr hw
    have hconj : Tendsto (fun n => conj (w n)) atTop (𝓝 0) := by
      simpa [Function.comp_def] using Complex.continuous_conj.continuousAt.tendsto.comp hw
    have hprod := (Complex.continuous_im.continuousAt.tendsto.comp (hnext.mul hconj)).const_mul ε
    simpa [J, J₀] using hprod
  have hJ0 : J 0 = 0 := by simp [J, J₀, hw0]
  have hzero (n : ℕ) : J n = 0 := by
    apply le_antisymm
    · simpa [hJ0] using hmono (Nat.zero_le n)
    · exact le_of_tendsto hJ (eventually_atTop.2 ⟨n, fun m hm => hmono hm⟩)
  intro n
  cases n with
  | zero => exact hw0
  | succ n =>
    have h := hcurr n
    rw [hzero, hzero, sub_self] at h
    have hp : 0 < 2 * ε ^ 2 / ((n : ℝ) + 1)^2 := by positivity
    have hnorm : normSq (w (n + 1)) = 0 :=
      (mul_eq_zero.mp h.symm).resolve_left hp.ne'
    exact normSq_eq_zero.mp hnorm


/-- The symmetry of the tridiagonal equation allows both half-lines to be treated uniformly. -/
private theorem half_eq_zero (a b ε R : ℝ) (ha : 1 < a) (he : ε ≠ 0) (hR : 0 ≤ R)
    (u : ℕ → ℂ) (hbound : ∀ n, ‖u n‖ ≤ R)
    (h : ∀ n : ℕ,
      ((a : ℂ) * ((n : ℂ) + 1)^2 + (b : ℂ) * ((n : ℂ) + 1) - (ε : ℂ) * I) *
        u (n + 1) =
      ((n : ℂ) + 1) * (n : ℂ) / 2 * u n +
      ((n : ℂ) + 1) * ((n : ℂ) + 2) / 2 * u (n + 2)) :
    ∀ n : ℕ, u (n + 1) = 0 := by
  let w (k : ℕ) : ℂ := (k : ℂ) * u k
  have hw0 : w 0 = 0 := by simp [w]
  have hg (k : ℕ) : ‖w k‖ ≤ (k : ℝ) * R := by
    simp only [w, norm_mul, Complex.norm_natCast]
    exact mul_le_mul_of_nonneg_left (hbound k) (Nat.cast_nonneg k)
  have hrec (n : ℕ) :
      (((2 * a + 2 * b / ((n : ℝ) + 1) : ℝ) : ℂ) - (2 * ε / ((n : ℝ) + 1)^2 : ℝ) * I) *
        w (n + 1) = w n + w (n + 2) := by
    have hn : (n : ℂ) + 1 ≠ 0 := by exact_mod_cast (show (n : ℝ) + 1 ≠ 0 by positivity)
    simp only [w, Nat.cast_add, Nat.cast_one, Nat.cast_ofNat]
    push_cast
    field_simp [hn]
    linear_combination 2 * h n
  intro n
  have hz := recurrence_eq_zero a b ε R ha he hR w hw0 hg hrec (n + 1)
  have hn : (↑(n + 1) : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.succ_ne_zero n)
  exact (mul_eq_zero.mp hz).resolve_left hn

private theorem quantumComplete : QuantumComplete := by
  intro ε u he hu hEq
  have hep : ε ≠ 0 := by rcases he with rfl | rfl <;> norm_num
  filter_upwards [ae_restrict_mem (μ := (volume : Measure ℝ)) measurableSet_Ioo,
    hu.2.1, hEq] with y hy hs heq
  have hcos : Real.cos y < 1 := by
    apply lt_of_le_of_ne (Real.cos_le_one y)
    intro hh
    have hy' : -(2 * Real.pi) < y := by linarith [hy.1, Real.pi_pos]
    exact hy.1.ne' ((Real.cos_eq_one_iff_of_lt_of_lt hy' hy.2).mp hh)
  let a := 2 - Real.cos y
  have ha : 1 < a := by dsimp [a]; linarith
  let R := Real.sqrt (∑' k : ℤ × ℤ, ‖u y k.1 k.2‖ ^ 2)
  funext m n
  have hr (n : ℤ) : ‖u y m n‖ ≤ R :=
    Real.le_sqrt_of_sq_le (hs.le_tsum (m, n) (fun k _ => sq_nonneg ‖u y k.1 k.2‖))
  have hzero : u y m 0 = 0 := by
    have e := heq m 0
    simp only [FourierEquation, Int.cast_zero, zero_pow (by decide : (2 : ℕ) ≠ 0),
      mul_zero, zero_add, zero_sub, zero_mul, zero_div, add_zero] at e
    exact (mul_eq_zero.mp e).resolve_left (neg_ne_zero.mpr
      (mul_ne_zero (Complex.ofReal_ne_zero.mpr hep) Complex.I_ne_zero))
  have hpos : ∀ n : ℕ, u y m (↑(n + 1)) = 0 := by
    refine half_eq_zero a (m : ℝ) ε R ha hep (Real.sqrt_nonneg _) (fun k => u y m (k : ℤ))
      (fun n => hr n) ?_
    intro n
    have h := heq m ((n : ℤ) + 1)
    unfold FourierEquation at h
    rw [show (n : ℤ) + 1 - 1 = n by omega,
      show (n : ℤ) + 1 + 1 = (n : ℤ) + 2 by omega] at h
    dsimp only [a]
    push_cast at h ⊢
    linear_combination h
  have hneg : ∀ n : ℕ, u y m (-(↑(n + 1))) = 0 := by
    refine half_eq_zero a (-(m : ℝ)) ε R ha hep (Real.sqrt_nonneg _)
      (fun k => u y m (-(k : ℤ))) (fun n => hr (-n)) ?_
    intro n
    have h := heq m (-((n : ℤ) + 1))
    unfold FourierEquation at h
    rw [show -((n : ℤ) + 1) - 1 = -((n : ℤ) + 2) by omega,
      show -((n : ℤ) + 1) + 1 = -(n : ℤ) by omega] at h
    dsimp only [a]
    push_cast at h ⊢
    linear_combination h
  change u y m n = 0
  cases n using Int.casesOn with
  | ofNat k =>
    cases k with
    | zero => exact hzero
    | succ k => exact hpos k
  | negSucc k => exact hneg k

end TorusCompleteness

open TorusCompleteness in
theorem OMA.disproof : ¬ (type_of% @OMA.S_arxiv_2004_06937.main) := by
  intro h
  exact incomplete (h.mp quantumComplete)
