import OMAStatements.S_mo_67506

namespace OMA.S_mo_67506

open NumberField NumberField.InfinitePlace MeasureTheory Set Topology Filter
noncomputable section

variable (K : Type) [Field K] [NumberField K] {s b w : ℝ}

private def coeff (n : ℕ) : ℂ := Nat.card {I : Ideal (𝓞 K) // Ideal.absNorm I = n}

private lemma zetaC (hs : 1 < s) :
    HasSum (fun n : ℕ => ((count K n / ((n+1 : ℕ) : ℝ)^s : ℝ) : ℂ))
      (dedekindZeta K s) := by
  have hR : (dedekindZeta_residue K : ℂ) ≠ 0 :=
    Complex.ofReal_ne_zero.mpr (dedekindZeta_residue_ne_zero K)
  obtain ⟨t,ht,hne⟩ := ((show ∀ᶠ t in 𝓝[>] (1 : ℝ), t < s from
    eventually_nhdsWithin_of_eventually_nhds (gt_mem_nhds hs)).and
      ((tendsto_sub_one_mul_dedekindZeta_nhdsGT K).eventually (eventually_ne_nhds hR))).exists
  have ht' : LSeriesSummable (coeff K) t := by
    by_contra h
    have hz : dedekindZeta K t = 0 := LSeries.eq_zero_of_not_LSeriesSummable (coeff K) _ h
    apply hne
    simp [hz]
  have hsum : LSeriesSummable (coeff K) s :=
    ht'.of_re_le_re (by simpa using ht.le)
  have hh : HasSum (LSeries.term (coeff K) s) (dedekindZeta K s) := Summable.hasSum hsum
  have hr := (hasSum_nat_add_iff' 1).mpr hh
  have eq (n : ℕ) : LSeries.term (coeff K) s (n+1) =
      ((count K n / ((n+1 : ℕ) : ℝ)^s : ℝ) : ℂ) := by
    rw [LSeries.term_def, if_neg (Nat.succ_ne_zero n), Complex.ofReal_div,
      Complex.ofReal_cpow (by positivity), Complex.ofReal_natCast]
    simp only [count, coeff, Complex.ofReal_natCast]
  simpa only [eq, Finset.sum_range_one, LSeries.term_zero, sub_zero] using! hr

private lemma zetaSum (hs : 1 < s) :
    HasSum (fun n : ℕ => count K n / ((n+1 : ℕ) : ℝ)^s) (Z K s) := by
  simpa only [Function.comp_def, Complex.reCLM_apply, Complex.ofReal_re, Z] using!
    (zetaC K hs).map Complex.reCLM Complex.reCLM.continuous

private lemma zetaReal (hs : 1 < s) : (Z K s : ℂ) = dedekindZeta K s :=
  ((zetaSum K hs).map Complex.ofRealCLM Complex.ofRealCLM.continuous).unique (zetaC K hs)

private lemma thetaSum (hw : 0 < w) {t : ℝ} (ht : 0 < t) :
    HasSum (fun n : ℕ => count K n * Real.exp (-(((n+1 : ℕ) : ℝ) ^ w⁻¹ * t)))
      (theta K w t) := by
  obtain ⟨m,hm⟩ := exists_nat_gt w
  have hs : 1 < w⁻¹ * (m : ℝ) := by
    rwa [inv_mul_eq_div, one_lt_div hw]
  have hc := (zetaSum K hs).summable.mul_left ((m.factorial : ℝ) / t^m)
  unfold theta
  suffices Summable (fun n : ℕ => count K n * Real.exp (-(((n+1 : ℕ) : ℝ) ^ w⁻¹ * t))) from
    this.hasSum
  refine Summable.of_nonneg_of_le (fun n => by unfold count; positivity) (fun n => ?_) hc
  let y := ((n+1 : ℕ) : ℝ) ^ w⁻¹
  have hy : 0 < y := by unfold y; positivity
  have hle : Real.exp (-(y*t)) ≤ (m.factorial : ℝ) / (y*t)^m := by
    rw [Real.exp_neg, ← inv_div, inv_le_inv₀ (Real.exp_pos _) (by positivity)]
    exact Real.pow_div_factorial_le_exp (y*t) (by positivity) m
  refine (mul_le_mul_of_nonneg_left hle (by unfold count; positivity : 0 ≤ count K n)).trans_eq ?_
  rw [Real.rpow_mul (by positivity), Real.rpow_natCast, mul_pow]
  change count K n * (↑m.factorial / (y^m * t^m)) = _ * (count K n / y^m)
  ring

private lemma zetaPos (hs : 1 < s) : 0 < Z K s := by
  let _ : Nonempty {I : Ideal (𝓞 K) // Ideal.absNorm I = 0+1} := ⟨⟨1, by simp⟩⟩
  let _ : Finite {I : Ideal (𝓞 K) // Ideal.absNorm I = 0+1} :=
    (Ideal.finite_setOfPred_absNorm_eq (S := 𝓞 K) (0+1)).to_subtype
  have h : 0 < count K 0 := Nat.cast_pos.mpr Nat.card_pos
  exact lt_of_lt_of_le (div_pos h (by positivity))
    (le_hasSum (zetaSum K hs) 0 (fun n _ => by unfold count; positivity))

private lemma thetaMellin (hw : 0 < w) (hs : 1 < s) :
    (∫ t in Ioi (0:ℝ), t^(w*s-1) * theta K w t) = Real.Gamma (w*s) * Z K s := by
  let p := fun n : ℕ => ((n+1 : ℕ) : ℝ) ^ w⁻¹
  let F := fun n t => t^(w*s-1) * (count K n * Real.exp (-(p n * t)))
  have hp (n : ℕ) : 0 < p n := by unfold p; positivity
  have ha : 0 < w*s := mul_pos hw (by linarith)
  have he (n : ℕ) (t : ℝ) : F n t =
      count K n * (t^(w*s-1) * Real.exp (-(p n * t))) := by unfold F; ring
  have hi (n : ℕ) : IntegrableOn (F n) (Ioi (0 : ℝ)) := by
    have ht := integrableOn_rpow_mul_exp_neg_mul_rpow
      (by linarith : -1 < w*s-1) (by norm_num : (0 : ℝ) < 1) (hp n)
    simpa only [Real.rpow_one, neg_mul, ← he] using! ht.const_mul (count K n)
  have hF (n : ℕ) : (∫ t in Ioi (0:ℝ), F n t) =
      Real.Gamma (w*s) * (count K n / ((n+1 : ℕ) : ℝ)^s) := by
    simp_rw [he]
    rw [integral_const_mul, Real.integral_rpow_mul_exp_neg_mul_Ioi ha (hp n),
      one_div, Real.inv_rpow (hp n).le]
    dsimp only [p]
    rw [← Real.rpow_mul (by positivity), inv_mul_cancel_left₀ hw.ne']
    ring
  have hnorm (n : ℕ) : (∫ t in Ioi (0:ℝ), ‖F n t‖) = (∫ t in Ioi (0:ℝ), F n t) := by
    refine setIntegral_congr_fun measurableSet_Ioi fun t (ht : 0 < t) => ?_
    apply Real.norm_of_nonneg
    unfold F count
    positivity
  have hsum := (zetaSum K hs).mul_left (Real.Gamma (w*s))
  have hn : Summable (fun n => ∫ t in Ioi (0:ℝ), ‖F n t‖) := by
    simp_rw [hnorm, hF]
    exact hsum.summable
  have ht := integral_tsum_of_summable_integral_norm hi hn
  simp_rw [hF] at ht
  rw [hsum.tsum_eq] at ht
  rw [ht]
  refine setIntegral_congr_fun measurableSet_Ioi fun t _ => ?_
  rw [theta, ← tsum_mul_left]

private lemma thetaPos (w t : ℝ) : 0 ≤ theta K w t := by
  exact tsum_nonneg fun n => mul_nonneg (Nat.cast_nonneg _) (Real.exp_pos _).le

private lemma scalePos : 0 < scale K := by
  unfold scale
  have h : (discr K : ℝ) ≠ 0 := Int.cast_ne_zero.mpr (discr_ne_zero K)
  positivity

private lemma weightsNe : weights K ≠ [] := by
  have h : 0 < Fintype.card (InfinitePlace K) := Fintype.card_pos
  rw [card_eq_nrRealPlaces_add_nrComplexPlaces] at h
  intro he
  have hl := congrArg List.length he
  simp only [weights, List.length_append, List.length_replicate, List.length_nil] at hl
  exact h.ne' hl

private lemma weightsPos (w : ℝ) (hw : w ∈ weights K) : 0 < w := by
  simp only [weights, List.mem_append, List.mem_replicate] at hw
  rcases hw with ⟨_, rfl⟩ | ⟨_, rfl⟩ <;> norm_num

private lemma singleMoment (H : ℝ → ℝ) (N x C : ℝ) (s b w : ℝ) (hx : 0 < x) :
    (∫ t in Ioi (0:ℝ), (t^(w*b-1) * H t / N) * ((x * t^w)^s * C)) =
      (x^s * C / N) * ∫ t in Ioi (0:ℝ), t^(w*(b+s)-1) * H t := by
  rw [← integral_const_mul]
  refine setIntegral_congr_fun measurableSet_Ioi fun t (ht : 0 < t) => ?_
  rw [Real.mul_rpow hx.le (Real.rpow_nonneg ht.le _), ← Real.rpow_mul ht.le,
    show w*(b+s)-1 = w*b-1 + w*s by ring, Real.rpow_add ht]
  ring

private lemma gammaIntegral (ha : 0 < s) :
    (∫ t in Ioi (0:ℝ), t^(s-1) * Real.exp (-t)) = Real.Gamma s := by
  rw [Real.Gamma_eq_integral ha]
  exact setIntegral_congr_fun measurableSet_Ioi fun _ _ => mul_comm _ _

private lemma gammaLaw (hs : 1 < b+s)
    (ws : List ℝ) (hw : ∀ w ∈ ws, 0 < w) (x : ℝ) (hx : 0 < x) :
    gammaDraws b (fun u => u^s) ws x = x^s * (arch ws (b+s) / arch ws b) := by
  induction ws generalizing x with
  | nil => simp [gammaDraws, arch]
  | cons w ws ih =>
    have hpos := hw w (List.mem_cons_self ..)
    have htail : ∀ w ∈ ws, 0 < w := fun u hu => hw u (List.mem_cons_of_mem _ hu)
    rw [gammaDraws]
    calc
      _ = ∫ t in Ioi (0:ℝ), gammaPDF w b t *
          ((x * t^w)^s * (arch ws (b+s) / arch ws b)) := by
        refine setIntegral_congr_fun measurableSet_Ioi fun t (ht : 0 < t) => ?_
        rw [ih htail _ (by positivity)]
      _ = _ := by
        unfold gammaPDF
        rw [singleMoment (fun t => Real.exp (-t)) _ _ _ _ _ _ hx,
          gammaIntegral (mul_pos hpos (by linarith))]
        simp only [arch, List.map_cons, List.prod_cons, div_eq_mul_inv, mul_inv_rev]
        ring

private lemma archPos (ws : List ℝ) (hw : ∀ w ∈ ws, 0 < w) (hs : 1 < s) :
    0 < arch ws s := by
  induction ws with
  | nil => simp [arch]
  | cons w ws ih =>
    change 0 < Real.Gamma (w*s) * arch ws s
    exact mul_pos (Real.Gamma_pos_of_pos (mul_pos (hw w (List.mem_cons_self ..)) (by linarith)))
      (ih fun u hu => hw u (List.mem_cons_of_mem _ hu))

private lemma completedPos (hs : 1 < s) : 0 < completed K s :=
  mul_pos (mul_pos (Real.rpow_pos_of_pos (scalePos K) _)
    (archPos _ (weightsPos K) hs)) (zetaPos K hs)

private lemma moments (hb : 1 < b) (hs : 1 < b+s) :
    expectation K b (fun x => x^s) = completed K (b+s) / completed K b := by
  have hw := weightsPos K
  unfold expectation completed
  cases he : weights K with
  | nil => exact (weightsNe K he).elim
  | cons w ws =>
    rw [he] at hw
    have hpos := hw w (List.mem_cons_self ..)
    have htail : ∀ w ∈ ws, 0 < w := fun u hu => hw u (List.mem_cons_of_mem _ hu)
    change (∫ t in Ioi (0:ℝ), density K w b t *
      gammaDraws b (fun x => x^s) ws (scale K * t^w)) = _
    calc
      _ = ∫ t in Ioi (0:ℝ), density K w b t *
          ((scale K * t^w)^s * (arch ws (b+s) / arch ws b)) := by
        refine setIntegral_congr_fun measurableSet_Ioi fun t (ht : 0 < t) => ?_
        rw [gammaLaw hs ws htail _ (mul_pos (scalePos K) (Real.rpow_pos_of_pos ht _))]
      _ = _ := by
        unfold density
        rw [singleMoment (theta K w) _ _ _ _ _ _ (scalePos K), thetaMellin K hpos hs,
          Real.rpow_add (scalePos K)]
        have hsc := Real.rpow_pos_of_pos (scalePos K) b
        have hz := zetaPos K hb
        have hg := Real.Gamma_pos_of_pos (mul_pos hpos (show 0 < b by linarith))
        have ha := archPos ws htail hb
        change _ = _ * (Real.Gamma (w*(b+s)) * arch ws (b+s)) * Z K (b+s) /
          ((scale K)^b * (Real.Gamma (w*b) * arch ws b) * Z K b)
        field_simp

private lemma distributions (hw : 0 < w) (hb : 1 < b) :
    (∀ t : ℝ, 0 < t → 0 ≤ density K w b t ∧ 0 ≤ gammaPDF w b t) ∧
    (∫ t in Ioi (0:ℝ), density K w b t) = 1 ∧
    (∫ t in Ioi (0:ℝ), gammaPDF w b t) = 1 := by
  have ha : 0 < w*b := mul_pos hw (by linarith)
  have hz := zetaPos K hb
  have hg := Real.Gamma_pos_of_pos ha
  refine ⟨fun t ht => ?_, ?_, ?_⟩
  · have hp := thetaPos K w t
    unfold density gammaPDF
    constructor <;> positivity
  · unfold density
    rw [integral_div, thetaMellin K hw hb, div_self (mul_pos hg hz).ne']
  · unfold gammaPDF
    rw [integral_div, gammaIntegral ha, div_self hg.ne']

private lemma model : Model K := by
  refine ⟨fun _ => zetaReal K, fun _ _ hw ht => thetaSum K hw ht,
    fun _ _ => thetaMellin K, fun _ _ => distributions K,
    fun b hb => ⟨completedPos K hb, ?_, fun _ hs => moments K hb hs⟩⟩
  simpa only [Real.rpow_zero, add_zero, div_self (completedPos K hb).ne'] using
    moments K hb (s := 0) (by simpa)

end
end OMA.S_mo_67506

open OMA.S_mo_67506 MeasureTheory in
theorem OMA.solution : type_of% @OMA.S_mo_67506.main := by
  refine ⟨fun K _ _ => model K, ?_⟩
  intro Ω m μ hμ X hX hi he
  have hp : ∀ᵐ x ∂μ, 0 < X x ^ (1/2 : ℝ) :=
    hX.mono fun _ hx => Real.rpow_pos_of_pos hx _
  have hz := (integral_eq_zero_iff_of_nonneg_ae (hp.mono fun _ hx => hx.le) hi).mp he
  obtain ⟨x,hp',hz'⟩ := (hp.and hz).exists
  exact hp'.ne' hz'
