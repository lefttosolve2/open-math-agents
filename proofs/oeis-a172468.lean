import OMAStatements.S_oeis_a172468

namespace OMA.S_oeis_a172468
open Real Complex
noncomputable abbrev L : ℝ := Real.log 2
noncomputable abbrev R : ℝ := 1 / L
noncomputable abbrev C : ℝ := 7/4 * R - 5/2
noncomputable abbrev W (n : ℕ) (u : ℂ) : ℝ := ((n : ℝ) + 2 - u.im / (2 * π)) * R - 5/2
noncomputable abbrev X (n : ℕ) : ℝ := ((n : ℝ) + 2) * R
noncomputable abbrev F (n : ℕ) : ℝ := Int.fract (X n)
noncomputable abbrev A : ℝ := 13 - 9 * R
noncomputable abbrev B : ℝ := 52 * R - 75

lemma boundsL : (2 : ℝ) / 3 < L ∧ L < 1 := by
  constructor <;> unfold L
  · linarith [Real.log_two_gt_d9]
  · linarith [Real.log_two_lt_d9]

lemma boundR : (1442695 : ℝ) / 1000000 < R ∧ R < (1442696 : ℝ) / 1000000 := by
  have hL : 0 < L := by linarith [boundsL.1]
  unfold R
  constructor
  · apply (lt_div_iff₀ hL).2
    linarith [Real.log_two_lt_d9]
  · apply (div_lt_iff₀ hL).2
    linarith [Real.log_two_gt_d9]

lemma branch_bounds {n : ℕ} {u : ℂ} (hn : 0 < n) (h : IsLambertBranchValue n u) :
    6 * (n : ℝ) < u.im ∧ u.im ≤ (2 * (n : ℝ) + 1) * π ∧
    0 < π / 2 + 2 * (n : ℝ) * π - u.im ∧
    π / 2 + 2 * (n : ℝ) * π - u.im < -u.re / u.im ∧
    π / 2 + 2 * (n : ℝ) * π - u.im < π / 2 ∧
    Real.exp (-u.re) ≤ 3 * (-u.re + u.im) := by
  rcases h with ⟨h, ha⟩
  have hp := Real.pi_gt_three
  have hn' : (1 : ℝ) ≤ n := by exact_mod_cast hn
  have hy : 6 * (n : ℝ) < u.im := by
    nlinarith [Complex.arg_le_pi u, mul_pos (show 0 < (n : ℝ) by linarith) (show 0 < π - 3 by linarith)]
  have hy0 : 0 < u.im := by linarith
  have hL : 0 < L := by linarith [boundsL.1]
  have he := congrArg (fun z : ℂ => ‖z‖) h
  change ‖u * Complex.exp u‖ = ‖Complex.ofReal (-L / 2)‖ at he
  rw [norm_mul, Complex.norm_exp, Complex.norm_real] at he
  change ‖u‖ * Real.exp u.re = |(-L / 2 : ℝ)| at he
  rw [abs_of_neg (by linarith : -L / 2 < 0)] at he
  have hx : u.re < 0 := by
    by_contra! hh
    have hh' := Real.one_le_exp hh
    have hu := Complex.im_le_norm u
    nlinarith [boundsL.2, mul_nonneg (norm_nonneg u) (sub_nonneg.mpr hh')]
  have hn0 : u ≠ 0 := by
    intro hu
    simp [hu] at hy0
  have harglo : π / 2 < u.arg := by
    by_contra! hh
    rcases Complex.arg_le_pi_div_two_iff.mp hh with hh | hh <;> linarith
  have harghi : u.arg < π := Complex.arg_lt_pi_iff.mpr (Or.inr hy0.ne')
  let d := u.arg - π / 2
  have hd : 0 < d := by dsimp [d]; linarith
  have hd' : d < π / 2 := by dsimp [d]; linarith
  have ht := Real.lt_tan hd hd'
  rw [Real.tan_eq_sin_div_cos] at ht
  have hs : Real.sin d = -u.re / ‖u‖ := by
    simp [d, Real.sin_sub, Complex.cos_arg hn0, neg_div]
  have hc : Real.cos d = u.im / ‖u‖ := by
    simp [d, Real.cos_sub, Complex.sin_arg]
  rw [hs, hc, div_div_div_cancel_right₀ (norm_ne_zero_iff.mpr hn0)] at ht
  have hz : π / 2 + 2 * (n : ℝ) * π - u.im = d := by dsimp [d]; linarith
  have he' : ‖u‖ = L / 2 * Real.exp (-u.re) := by
    rw [Real.exp_neg, ← div_eq_mul_inv, eq_div_iff (Real.exp_pos _).ne']
    linarith
  have hb := Complex.norm_le_abs_re_add_abs_im u
  rw [abs_of_neg hx, abs_of_pos hy0, he'] at hb
  refine ⟨hy, ?_, ?_, ?_, ?_, ?_⟩
  · linarith
  · rwa [hz]
  · rwa [hz]
  · rwa [hz]
  · nlinarith [mul_pos (Real.exp_pos (-u.re)) (show 0 < L - 2/3 by linarith [boundsL.1])]

lemma exp_large (k : ℕ) : ((27 : ℝ) / 10)^k ≤ Real.exp k := by
  have he := Real.exp_nat_mul (1 : ℝ) k
  rw [mul_one] at he
  rw [he]
  gcongr
  linarith [Real.exp_one_gt_d9]

lemma linear_exp {s : ℝ} (hs : 7 ≤ s) : 147 * s < Real.exp s := by
  have he : (1030 : ℝ) < Real.exp 7 := by
    have h := exp_large 7
    norm_num at h
    linarith
  have hlin := Real.add_one_le_exp (s - 7)
  rw [show s = 7 + (s - 7) by ring, Real.exp_add]
  nlinarith [mul_pos (sub_pos.mpr he) (Real.exp_pos (s - 7))]

lemma width {n : ℕ} {u : ℂ} (hn : 0 < n) (hu : IsLambertBranchValue n u) :
    C < W n u ∧ W n u < 1 ∧
    (n < 50 → W n u < 1/40 + 7/(24*(n:ℝ))) ∧
    (50 ≤ n → W n u < 1/32) := by
  obtain ⟨hy, hy', hd, hd', hd'', he⟩ := branch_bounds hn hu
  let d := π / 2 + 2 * (n : ℝ) * π - u.im
  change 0 < d at hd
  change d < -u.re / u.im at hd'
  change d < π/2 at hd''
  have hr0 : 0 < R := by linarith [boundR.1]
  have hp := Real.pi_gt_three
  have hnp : (0 : ℝ) < n := by exact_mod_cast hn
  have hy0 : 0 < u.im := by linarith
  have hmul : d * u.im < -u.re := (lt_div_iff₀ hy0).mp hd'
  have hdiv : 0 < 2 * π := by positivity
  have hfour : R / (2 * π) < 1/4 := by
    apply (div_lt_iff₀ hdiv).2
    linarith [boundR.2]
  have hw : W n u = C + (d / (2 * π)) * R := by
    unfold W C d
    field_simp
    ring
  have hc : C < 1/40 := by unfold C; linarith [boundR.2]
  have hgap : (d / (2 * π)) * R < d / 4 := by
    rw [show d / (2 * π) * R = d * (R / (2 * π)) by ring]
    nlinarith [mul_pos hd (sub_pos.mpr hfour)]
  have ht : 7 ≤ -u.re → 48 * (-u.re) < u.im := by
    intro hs
    linarith [linear_exp hs]
  have hs7 (hs : -u.re < 7) : d < 7 / (6 * (n : ℝ)) := by
    apply (lt_div_iff₀ (by positivity : 0 < 6 * (n : ℝ))).2
    nlinarith [mul_pos hd (sub_pos.mpr hy)]
  refine ⟨?_, ?_, ?_, ?_⟩
  · rw [hw]
    linarith [show 0 < d / (2 * π) * R by positivity]
  · rw [hw]
    linarith [Real.pi_lt_d2]
  · intro hn50
    have hn50' : (n : ℝ) ≤ 49 := by exact_mod_cast (show n ≤ 49 by omega)
    have hy312 : u.im < 312 := by
      nlinarith [Real.pi_lt_d2, mul_nonneg (show 0 ≤ 49 - (n : ℝ) by linarith) Real.pi_pos.le]
    have hs : -u.re < 7 := by
      by_contra! hh
      linarith [ht hh]
    rw [hw, show (7 : ℝ) / (24 * (n : ℝ)) = (7 / (6 * (n : ℝ))) / 4 by ring]
    linarith [hs7 hs]
  · intro hn50
    have hn50' : (50 : ℝ) ≤ n := by exact_mod_cast hn50
    have hd25 : d < 1/40 := by
      by_cases hs : -u.re < 7
      · have hh : (7 : ℝ) / (6 * (n : ℝ)) ≤ 1/40 := by
          apply (div_le_iff₀ (by positivity : 0 < 6 * (n : ℝ))).2
          linarith
        exact (hs7 hs).trans_le hh
      · have hh := ht (le_of_not_gt hs)
        by_contra! hcontra
        nlinarith [mul_nonneg (sub_nonneg.mpr hcontra) hy0.le]
    rw [hw]
    linarith

lemma branch_exists (n : ℕ) (hn : 0 < n) : ∃ u : ℂ, IsLambertBranchValue n u := by
  let y : ℝ → ℝ := fun t => 2 * (n : ℝ) * π + t
  let s : ℝ → ℝ := fun t => y t * Real.cos t / Real.sin t
  let f : ℝ → ℝ := fun t => (y t / Real.sin t) / Real.exp (s t)
  have hp := Real.pi_pos
  have hn' : (1 : ℝ) ≤ n := by exact_mod_cast hn
  have hy {t : ℝ} (ht : 0 ≤ t) : 6 < y t := by
    dsimp [y]
    nlinarith [Real.pi_gt_three, mul_nonneg (show 0 ≤ (n : ℝ) - 1 by linarith) hp.le]
  have hsin (t : ℝ) (ht : t ∈ Set.Icc (π / 4) (π / 2)) : 0 < Real.sin t :=
    Real.sin_pos_of_pos_of_lt_pi (by linarith [ht.1]) (by linarith [ht.2])
  have hyc : Continuous y := by dsimp [y]; fun_prop
  have hsc : ContinuousOn s (Set.Icc (π / 4) (π / 2)) :=
    (hyc.continuousOn.mul Real.continuous_cos.continuousOn).div
      Real.continuous_sin.continuousOn (fun t ht => (hsin t ht).ne')
  have hfc : ContinuousOn f (Set.Icc (π / 4) (π / 2)) :=
    (hyc.continuousOn.div Real.continuous_sin.continuousOn (fun t ht => (hsin t ht).ne')).div
      (Real.continuous_exp.comp_continuousOn hsc) (fun t _ => (Real.exp_pos _).ne')
  have hlo : f (π / 4) ≤ L / 2 := by
    have hs : s (π / 4) = y (π / 4) := by
      dsimp [s]
      rw [Real.cos_pi_div_four, Real.sin_pi_div_four]
      exact mul_div_cancel_right₀ _ (by positivity)
    have hys : 7 ≤ y (π / 4) := by
      dsimp [y]
      nlinarith [Real.pi_gt_d2, mul_nonneg (show 0 ≤ (n : ℝ) - 1 by linarith) hp.le]
    have hbig := linear_exp hys
    have hsin4 : (1 : ℝ) / 2 < Real.sin (π / 4) := by
      rw [Real.sin_pi_div_four]
      have h := Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 2)
      nlinarith [Real.sqrt_nonneg 2]
    have hL : (1 : ℝ) / 3 < L / 2 := by linarith [boundsL.1]
    have hab : y (π / 4) / Real.sin (π / 4) ≤ 2 * y (π / 4) := by
      apply (div_le_iff₀ (by linarith : 0 < Real.sin (π / 4))).2
      nlinarith [mul_nonneg (show 0 ≤ y (π / 4) by linarith) (show 0 ≤ Real.sin (π / 4) - 1/2 by linarith)]
    change y (π / 4) / Real.sin (π / 4) / Real.exp (s (π / 4)) ≤ _
    rw [hs]
    apply (div_le_iff₀ (Real.exp_pos _)).2
    nlinarith [mul_nonneg (show 0 ≤ L / 2 - 1/3 by linarith) (Real.exp_pos (y (π / 4))).le]
  have hhi : L / 2 ≤ f (π / 2) := by
    have hh := hy (show 0 ≤ π / 2 by positivity)
    simpa [f, s] using (show L / 2 ≤ y (π / 2) by linarith [boundsL.2])
  rcases intermediate_value_Icc (show π / 4 ≤ π / 2 by linarith) hfc ⟨hlo, hhi⟩ with ⟨t, ht, he⟩
  let r := y t / Real.sin t
  have hr : 0 < r := div_pos (by linarith [hy (show 0 ≤ t by linarith [ht.1])]) (hsin t ht)
  let u : ℂ := (r : ℂ) * Complex.exp ((π - t : ℝ) * Complex.I)
  have hre : u.re = -s t := by
    change ((r : ℂ) * Complex.exp ((π - t : ℝ) * Complex.I)).re = _
    rw [Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im, zero_mul, sub_zero, Complex.exp_ofReal_mul_I_re, Real.cos_pi_sub]
    dsimp [r,s]
    ring
  have him : u.im = y t := by
    change ((r : ℂ) * Complex.exp ((π - t : ℝ) * Complex.I)).im = _
    rw [Complex.mul_im, Complex.ofReal_re, Complex.ofReal_im, zero_mul, add_zero, Complex.exp_ofReal_mul_I_im, Real.sin_pi_sub]
    exact div_mul_cancel₀ _ (hsin t ht).ne'
  have ua : u.arg = π - t := by
    change ((r : ℂ) * Complex.exp ((π - t : ℝ) * Complex.I)).arg = _
    rw [Complex.exp_mul_I]
    exact Complex.arg_mul_cos_add_sin_mul_I hr (θ := π - t) ⟨by linarith [ht.2], by linarith [ht.1]⟩
  refine ⟨u, ?_, ?_⟩
  · have hE : Complex.exp u = (Real.exp (-s t) : ℂ) * Complex.exp ((y t : ℂ) * Complex.I) := by
      conv_lhs => rw [← Complex.re_add_im u, hre, him, Complex.exp_add, ← Complex.ofReal_exp]
    have hangle : ((π - t : ℝ) : ℂ) * Complex.I + (y t : ℂ) * Complex.I =
        (π : ℝ) * Complex.I + (n : ℤ) * (2 * (π : ℝ) * Complex.I) := by
      simp [y]
      ring
    have hx : Complex.exp (((π - t : ℝ) : ℂ) * Complex.I + (y t : ℂ) * Complex.I) = -1 := by
      rw [hangle, ← Complex.exp_pi_mul_I]
      apply Complex.exp_eq_exp_iff_exists_int.mpr
      exact ⟨n, rfl⟩
    have hf : r * Real.exp (-s t) = L / 2 := by simpa [f, r, Real.exp_neg, div_eq_mul_inv] using he
    rw [hE]
    calc
      _ = (r : ℂ) * (Real.exp (-s t) : ℂ) *
          Complex.exp (((π - t : ℝ) : ℂ) * Complex.I + (y t : ℂ) * Complex.I) := by rw [Complex.exp_add]; dsimp [u]; ring
      _ = _ := by rw [hx, ← Complex.ofReal_mul, hf]; push_cast; ring
  · rw [him, ua]
    dsimp [y]
    ring

lemma term_iff_bound {n : ℕ} {u : ℂ} (hW : W n u < 1) :
    (a166986 n : ℝ) / 2 - a167389Value u = 1 ↔ F n < W n u := by
  have hp : 0 < 2 * π := by positivity
  let w := u / Complex.ofReal L
  let a := Complex.arg (Complex.exp (-w))
  have hw : w.im = u.im / L := Complex.div_ofReal_im _ _
  have hE := Complex.exp_log (Complex.exp_ne_zero (-w))
  rcases Complex.exp_eq_exp_iff_exists_int.mp hE with ⟨k, hk⟩
  have hki := congrArg Complex.im hk
  simp [Complex.log_im, Complex.mul_im, Complex.mul_re] at hki
  change a = -w.im + _ at hki
  have hval : a167389Value u = k := by
    change (a + w.im) / (2*π) = _
    apply (div_eq_iff hp.ne').mpr
    linarith
  have hlo := Complex.neg_pi_lt_arg (Complex.exp (-w))
  have hhi := Complex.arg_le_pi (Complex.exp (-w))
  change -π < a at hlo
  change a ≤ π at hhi
  have ha : Int.floor (w.im / (2 * π) + 1/2) = k := by
    apply Int.floor_eq_iff.mpr
    constructor
    · have hh : (k : ℝ) - 1/2 ≤ w.im / (2 * π) := by
        apply (le_div_iff₀ hp).2
        linarith
      linarith
    · have hh : w.im / (2 * π) < (k : ℝ) + 1/2 := by
        apply (div_lt_iff₀ hp).2
        linarith
      linarith
  have hrel : w.im / (2 * π) + 1/2 = X n - W n u - 2 := by
    rw [hw]
    unfold X W R
    ring
  have h166 : (a166986 n : ℝ) / 2 = (Int.floor (X n) : ℝ) - 2 := by
    unfold a166986 X R
    push_cast
    rw [div_eq_mul_one_div]
    ring
  rw [hrel] at ha
  have hb := Int.floor_eq_iff.mp ha
  have hfn := Int.fract_nonneg (X n)
  unfold F Int.fract at *
  rw [hval, h166]
  constructor
  · intro hh
    linarith [hb.2]
  · intro hh
    have he : Int.floor (X n - W n u - 2) = Int.floor (X n) - 3 := by
      apply Int.floor_eq_iff.mpr
      push_cast
      constructor <;> linarith
    rw [ha] at he
    rw [he]
    push_cast
    ring

def Q (k : ℕ) : ℕ := (1442695 * k) / 1000000

lemma small_cert : ∀ j : Fin 49,
    1000000 * Q (j.val + 3) * (120 * (j.val+1)) + 1000000 * (3 * (j.val+1) + 35) ≤
      1442695 * (j.val+3) * (120 * (j.val+1)) ∧
    1442696 * (j.val+3) ≤ 1000000 * (Q (j.val+3) + 1) := by decide

lemma gap_cert : ∀ d : Fin 60, d.val + 1 ≠ 9 → d.val + 1 ≠ 52 →
    32000000 * Q (d.val+1) + 1000000 ≤ 32 * 1442695 * (d.val+1) ∧
    32 * 1442696 * (d.val+1) + 1000000 ≤ 32000000 * (Q (d.val+1) + 1) := by decide

lemma small_num (q j r : ℝ) (jpos : 0 ≤ j)
    (rlo : (1442695 : ℝ) / 1000000 < r) (rhi : r < (1442696 : ℝ) / 1000000)
    (h1 : 1000000 * q * (120 * (j+1)) + 1000000 * (3 * (j+1) + 35) ≤ 1442695 * (j+3) * (120 * (j+1)))
    (h2 : 1442696 * (j+3) ≤ 1000000 * (q + 1)) :
    q + (1/40 + 7/(24*(j+1))) ≤ (j+3)*r ∧ (j+3)*r < q+1 := by
  have hlo := mul_le_mul_of_nonneg_left rlo.le (show 0 ≤ j+3 by linarith)
  have hhi := mul_lt_mul_of_pos_left rhi (show 0 < j+3 by linarith)
  constructor
  · apply le_trans _ hlo
    field_simp
    linarith only [h1]
  · linarith only [h2, hhi]

lemma gap_num (q d r : ℝ) (hd0 : 0 ≤ d)
    (rlo : (1442695 : ℝ) / 1000000 < r) (rhi : r < (1442696 : ℝ) / 1000000)
    (ha : 32000000 * q + 1000000 ≤ 32 * 1442695 * d)
    (hb : 32 * 1442696 * d + 1000000 ≤ 32000000 * (q + 1)) :
    q + 1/32 ≤ d*r ∧ d*r ≤ q+1-1/32 := by
  have hlo := mul_le_mul_of_nonneg_left rlo.le hd0
  have hhi := mul_le_mul_of_nonneg_left rhi.le hd0
  constructor
  · linarith only [ha,hlo]
  · linarith only [hb,hhi]

lemma small_F (n : ℕ) (hn : 0 < n) (hn' : n < 50) : 1/40 + 7/(24 * (n : ℝ)) ≤ F n := by
  obtain ⟨j, rfl⟩ : ∃ j : Fin 49, n = j.val + 1 := ⟨⟨n-1, by omega⟩, by simp; omega⟩
  rcases small_cert j with ⟨h1, h2⟩
  have h1r := (show (1000000 * (Q (j.val + 3) : ℝ) * (120 * ((j.val : ℝ)+1)) + 1000000 * (3 * ((j.val : ℝ)+1) + 35)) ≤
      1442695 * ((j.val : ℝ)+3) * (120 * ((j.val : ℝ)+1)) by exact_mod_cast h1)
  have h2r := (show 1442696 * ((j.val : ℝ)+3) ≤ 1000000 * ((Q (j.val+3) : ℝ) + 1) by exact_mod_cast h2)
  rcases small_num (Q (j.val+3)) j.val R (by positivity) boundR.1 boundR.2 h1r h2r with ⟨hlo, hhi⟩
  have he : X (j.val+1) = ((j.val : ℝ) + 3) * R := by
    simp only [X, Nat.cast_add, Nat.cast_one]
    ring
  have hf : Int.floor (X (j.val+1)) = (Q (j.val+3) : ℤ) := by
    apply Int.floor_eq_iff.mpr
    rw [he]
    push_cast
    constructor
    · have : (0 : ℝ) ≤ 1/40 + 7/(24 * ((j.val : ℝ)+1)) := by positivity
      exact le_trans (le_add_of_nonneg_right this) hlo
    · exact hhi
  unfold F Int.fract
  rw [hf, he]
  push_cast
  exact le_sub_iff_add_le.mpr (by rwa [add_comm])

lemma gap_band (d : ℕ) (hd : 0 < d) (hd' : d < 61) (h9 : d ≠ 9) (h52 : d ≠ 52) :
    (Q d : ℝ) + 1/32 ≤ (d : ℝ)*R ∧ (d : ℝ)*R ≤ (Q d : ℝ) + 1 - 1/32 := by
  have hj : d - 1 + 1 = d := by omega
  have hc := gap_cert ⟨d-1, by omega⟩
  change (d-1+1 ≠ 9 → d-1+1 ≠ 52 → _) at hc
  simp only [hj] at hc
  rcases hc h9 h52 with ⟨ha, hb⟩
  have har : 32000000 * (Q d : ℝ) + 1000000 ≤ 32 * 1442695 * (d : ℝ) := by exact_mod_cast ha
  have hbr : 32 * 1442696 * (d : ℝ) + 1000000 ≤ 32000000 * ((Q d : ℝ) + 1) := by exact_mod_cast hb
  exact gap_num (Q d) d R (by positivity) boundR.1 boundR.2 har hbr

lemma shift_frac (m d : ℕ) (q : ℤ) (v : ℝ) (hv : (d : ℝ)*R = q + v)
    (h0 : 0 ≤ F m + v) (h1 : F m + v < 1) : F (m+d) = F m + v := by
  have he : X (m+d) = X m + (q : ℝ) + v := by
    simp only [X, Nat.cast_add] at *
    calc
      _ = ((m : ℝ) + 2)*R + (d : ℝ)*R := by ring
      _ = _ := by rw [hv]; ring
  have hf : Int.floor (X (m+d)) = Int.floor (X m) + q := by
    apply Int.floor_eq_iff.mpr
    rw [he]
    push_cast
    unfold F Int.fract at h0 h1
    constructor <;> linarith only [h0,h1]
  unfold F Int.fract
  rw [hf,he]
  push_cast
  ring

lemma gap_impossible (m d : ℕ) (q : ℤ)
    (hl : (q : ℝ) + 1/32 ≤ (d : ℝ)*R) (hh : (d : ℝ)*R ≤ (q : ℝ) + 1 - 1/32)
    (hm : F m < 1/32) (hn : F (m+d) < 1/32) : False := by
  have hm0 := Int.fract_nonneg (X m)
  have hn0 := Int.fract_nonneg (X (m+d))
  let k := Int.floor (X (m+d)) - Int.floor (X m)
  have he : (d : ℝ)*R = (k : ℝ) + F (m+d) - F m := by
    unfold k F Int.fract X
    push_cast [Nat.cast_add]
    ring
  have hk1 : (q : ℝ) < (k : ℝ) := by linarith only [hl,he,hm0,hn]
  have hk2 : (k : ℝ) < (q : ℝ) + 1 := by linarith only [hh,he,hn0,hm]
  have hk1' : q < k := by exact_mod_cast hk1
  have hk2' : k < q + 1 := by exact_mod_cast hk2
  omega

lemma next_bound (m : ℕ) (hm : F m < 1/32) : F (m+9) < C ∨ F (m+61) < C := by
  have ha : (157 : ℝ)/10000 < A := by unfold A; linarith [boundR.2]
  have hb : B < 21/1000 := by unfold B; linarith [boundR.2]
  have hc : (24 : ℝ)/1000 < C := by unfold C; linarith [boundR.1]
  have hba : 0 < B - A := by unfold B A; linarith [boundR.1]
  have hm0 := Int.fract_nonneg (X m)
  by_cases h : A ≤ F m
  · have he : F (m+9) = F m + (-A) := by
      apply shift_frac m 9 13 (-A)
      · norm_num [A]
      · linarith only [h]
      · linarith only [ha,hm]
    left
    linarith only [hc,hm,ha,he]
  · have he : F (m+61) = F m + (B - A) := by
      apply shift_frac m 61 88 (B - A)
      · norm_num [B,A]; ring
      · linarith only [hm0,hba]
      · linarith only [h,hb]
    right
    linarith only [hc,h,hb,he]

lemma upper_of_term {n : ℕ} (hn : IsA172468Term n) : F n < 1/32 := by
  rcases hn with ⟨hp, u, hu, ht⟩
  obtain ⟨_, hw, hsmall, hlarge⟩ := width hp hu
  have hf := (term_iff_bound hw).mp ht
  by_cases h : n < 50
  · exact False.elim ((not_lt_of_ge (small_F n hp h)) (hf.trans (hsmall h)))
  · exact hf.trans (hlarge (by omega))

lemma term_of_lower {n : ℕ} (hn : 0 < n) (hf : F n < C) : IsA172468Term n := by
  obtain ⟨u, hu⟩ := branch_exists n hn
  obtain ⟨hl, hh, _, _⟩ := width hn hu
  exact ⟨hn, u, hu, (term_iff_bound hh).mpr (hf.trans hl)⟩

end OMA.S_oeis_a172468

open OMA.S_oeis_a172468

theorem OMA.solution : type_of% @OMA.S_oeis_a172468.main := by
  intro m n hmn hm hn hmid
  have hf := upper_of_term hm
  have hg := upper_of_term hn
  have hn61 : n ≤ m + 61 := by
    by_contra! h
    rcases next_bound m hf with h9 | h61
    · exact hmid (m+9) (by omega) (by omega) (term_of_lower (by omega) h9)
    · exact hmid (m+61) (by omega) h (term_of_lower (by omega) h61)
  by_contra! h
  rcases h with ⟨h9, h52, h61⟩
  let d := n - m
  have he : m + d = n := by dsimp [d]; omega
  have hd : 0 < d := by dsimp [d]; omega
  have hd' : d < 61 := by dsimp [d]; omega
  have hb := gap_band d hd hd' h9 h52
  apply gap_impossible m d (Q d) (by exact_mod_cast hb.1) (by exact_mod_cast hb.2) hf
  rwa [he]