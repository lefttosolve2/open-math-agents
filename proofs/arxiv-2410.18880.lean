import OMAStatements.S_arxiv_2410_18880

/-!
The discrete hypercube has focused width at least the mean absolute standard
normal. For every fixed positive radius cutoff, in sufficiently large dimension
the sum of periodic cosines gives a test at every radius above the cutoff.
Every allowed shift reverses this statistic, while its Gaussian mean is
uniformly positive per coordinate and its variance is at most the dimension.
-/

open MeasureTheory ProbabilityTheory
open scoped ENNReal
open OMA.S_arxiv_2410_18880

private noncomputable abbrev normal := gaussianReal 0 1

local instance (n : ℕ) : IsProbabilityMeasure (gauss n) := by
  unfold gauss
  infer_instance

private def cube (n : ℕ) : Set (Vec n) := {t | ∀ i, t i = 1 ∨ t i = -1}

private lemma cubeSymmetric (n : ℕ) : Symmetric (cube n) := by
  intro t ht i
  rcases ht i with h | h <;> simp [h]

private lemma integrableCos (k : ℝ) :
    MemLp (fun x : ℝ => Real.cos (k * x)) 2 normal :=
  MemLp.of_bound (by fun_prop) 1 (Filter.Eventually.of_forall fun x => by
    simpa [Real.norm_eq_abs] using Real.abs_cos_le_one (k * x))

private lemma cosMean (k : ℝ) :
    ∫ x, Real.cos (k * x) ∂normal = Real.exp (-(k ^ 2) / 2) := by
  have hi : Integrable (fun x : ℝ => Complex.exp ((k : ℂ) * (x : ℂ) * Complex.I)) normal := by
    apply Integrable.mono' (integrable_const (1 : ℝ)) (by fun_prop)
    exact Filter.Eventually.of_forall fun x => by simp [Complex.norm_exp]
  have hc := congrArg Complex.re (charFun_gaussianReal (μ := 0) (v := 1) k)
  rw [charFun_apply_real] at hc
  have hre : ∫ x, (Complex.exp ((k : ℂ) * (x : ℂ) * Complex.I)).re ∂normal =
      (∫ x, Complex.exp ((k : ℂ) * (x : ℂ) * Complex.I) ∂normal).re :=
    integral_re hi
  rw [← hre] at hc
  simpa [Complex.exp_re, Complex.mul_re, Complex.mul_im, ← Complex.ofReal_pow,
    Complex.div_re, Complex.div_im, neg_div] using hc

private lemma detectCube {n : ℕ} {ε : ℝ} (hε : 0 < ε)
    (hn : 10 ≤ (n : ℝ) * (Real.exp (-((Real.pi / ε) ^ 2) / 2)) ^ 2)
    {r : ℝ} (hr : ε ≤ r) : detectable (cube n) r := by
  have hr0 := hε.trans_le hr
  let k := Real.pi / r
  let Y (x : Vec n) : ℝ := ∑ i, Real.cos (k * x i)
  let m := Real.exp (-(k ^ 2) / 2)
  let m₀ := Real.exp (-((Real.pi / ε) ^ 2) / 2)
  have hm : 0 < m := Real.exp_pos _
  have hm₀ : 0 < m₀ := Real.exp_pos _
  have hmm : m₀ ≤ m := by
    have h : k ≤ Real.pi / ε :=
      div_le_div_of_nonneg_left Real.pi_pos.le hε hr
    have hk : 0 ≤ k := div_nonneg Real.pi_pos.le hr0.le
    apply Real.exp_le_exp.mpr
    nlinarith [mul_nonneg (sub_nonneg.mpr h) (add_nonneg (hk.trans h) hk)]
  have hn0 : 0 < (n : ℝ) := by
    by_contra! h
    linarith [mul_nonpos_of_nonpos_of_nonneg h (sq_nonneg m₀)]
  have hsize : 10 ≤ (n : ℝ) * m ^ 2 := by
    apply hn.trans
    gcongr
  have hYsum : Y = ∑ i : Fin n, fun x : Vec n => Real.cos (k * x i) := by
    funext x
    simp [Y, Finset.sum_apply]
  have hY : MemLp Y 2 (gauss n) := by
    rw [hYsum]
    exact memLp_finsetSum' _ fun i _ =>
      (integrableCos k).comp_measurePreserving (measurePreserving_eval _ i)
  have hyMean : ∫ x, Y x ∂gauss n = (n : ℝ) * m := by
    unfold Y
    rw [integral_finsetSum]
    · have heval (i : Fin n) :
          ∫ x : Vec n, Real.cos (k * x i) ∂gauss n = m :=
        (integral_comp_eval (μ := fun _ : Fin n => normal) (i := i)
          (integrableCos k).1).trans (cosMean k)
      simp [heval, nsmul_eq_mul]
    · intro i hi
      exact ((integrableCos k).comp_measurePreserving
        (measurePreserving_eval (fun _ : Fin n => normal) i)).integrable (by norm_num)
  have hyVar : variance Y (gauss n) ≤ n := by
    rw [hYsum, gauss, variance_sum_pi (fun _ => integrableCos k)]
    calc
      _ ≤ ∑ _ : Fin n, (1 : ℝ) := by
        apply Finset.sum_le_sum
        intro i hi
        calc
          _ ≤ ((1 - (-1)) / 2 : ℝ) ^ 2 :=
            variance_le_sq_of_bounded
              (Filter.Eventually.of_forall fun x => ⟨Real.neg_one_le_cos _, Real.cos_le_one _⟩)
              (by fun_prop)
          _ = 1 := by norm_num
      _ = n := by simp
  have hbad : gauss n {x | Y x ≤ 0} ≤ ENNReal.ofReal (1 / 10 : ℝ) := by
    have hnm : 0 < (n : ℝ) * m := mul_pos hn0 hm
    have hb := meas_ge_le_variance_div_sq hY hnm
    rw [hyMean] at hb
    refine (measure_mono (fun x hx => ?_)).trans (hb.trans ?_)
    · change (n : ℝ) * m ≤ |Y x - (n : ℝ) * m|
      exact (show (n : ℝ) * m ≤ -(Y x - (n : ℝ) * m) by
        have : Y x ≤ 0 := hx
        linarith).trans (neg_le_abs _)
    · apply ENNReal.ofReal_le_ofReal
      apply (div_le_div_of_nonneg_right hyVar (sq_nonneg _)).trans
      apply (div_le_iff₀ (sq_pos_of_pos hnm)).mpr
      nlinarith [mul_le_mul_of_nonneg_left hsize hn0.le]
  have hmeas : MeasurableSet {x | 0 < Y x} := by
    apply measurableSet_lt measurable_const
    unfold Y
    fun_prop
  refine ⟨{x | 0 < Y x}, hmeas, ?_, ?_⟩
  · have hcompl : ({x | 0 < Y x} : Set (Vec n))ᶜ = {x | Y x ≤ 0} := by
      ext x
      simp
    have hbadReal := (ENNReal.le_ofReal_iff_toReal_le (measure_ne_top _ _) (by norm_num)).mp hbad
    change (gauss n).real {x | Y x ≤ 0} ≤ 1 / 10 at hbadReal
    rw [← hcompl, measureReal_compl hmeas] at hbadReal
    simp at hbadReal
    apply (ENNReal.ofReal_le_iff_le_toReal (measure_ne_top _ _)).mpr
    change 9 / 10 ≤ (gauss n).real {x | 0 < Y x}
    linarith
  · refine (measure_mono (fun x hx => ?_)).trans hbad
    obtain ⟨t, ht, htA⟩ := hx
    have hshift : Y (x + r • t) = -Y x := by
      simp only [Y, ← Finset.sum_neg_distrib]
      apply Finset.sum_congr rfl
      intro i hi
      have hkr : k * r = Real.pi := div_mul_cancel₀ _ hr0.ne'
      change Real.cos (k * (x i + r * t i)) = -Real.cos (k * x i)
      rcases ht i with eq | eq
      · rw [eq, mul_one, mul_add, hkr, Real.cos_add_pi]
      · rw [eq, mul_neg, mul_one, ← sub_eq_add_neg, mul_sub, hkr, Real.cos_sub_pi]
    have hA : 0 < Y (x + r • t) := htA
    rw [hshift] at hA
    exact le_of_lt (neg_pos.mp hA)

private noncomputable def absMean : ℝ := ∫ x, |x| ∂normal

private lemma absNormal : Integrable (fun x : ℝ => |x|) normal :=
  ((memLp_id_gaussianReal (μ := 0) (v := 1) 1).integrable (by simp)).abs

private lemma absMeanPos : 0 < absMean := by
  unfold absMean
  apply (integral_pos_iff_support_of_nonneg (fun x => abs_nonneg x) absNormal).mpr
  have := nullSingletonClass_gaussianReal (μ := 0) (v := 1) (by norm_num)
  have hs : Function.support (fun x : ℝ => |x|) = ({0} : Set ℝ)ᶜ := by
    ext x
    simp [Function.mem_support]
  rw [hs, measure_compl (measurableSet_singleton _) (measure_ne_top _ _)]
  simp

private abbrev Signs (n : ℕ) := Fin n → Bool

private def flipSigns {n : ℕ} (b : Signs n) (x : Vec n) : Vec n :=
  fun i => if b i then -x i else x i

private lemma flipLaw {n : ℕ} (b : Signs n) :
    MeasurePreserving (flipSigns b) (gauss n) (gauss n) := by
  refine measurePreserving_pi (fun _ : Fin n => normal) (fun _ : Fin n => normal)
    (f := fun i x => if b i then -x else x) ?_
  intro i
  cases h : b i
  · change MeasurePreserving id normal normal
    exact MeasurePreserving.id normal
  · change MeasurePreserving (fun x : ℝ => -x) normal normal
    exact ⟨by fun_prop, by simpa using (gaussianReal_map_neg (μ := 0) (v := 1))⟩

private lemma integralFlip {n : ℕ} (b : Signs n) (f : Vec n → ℝ)
    (hf : Measurable f) :
    ∫ x, f (flipSigns b x) ∂gauss n = ∫ x, f x ∂gauss n := by
  have h := flipLaw b
  calc
    _ = ∫ x, f x ∂(gauss n).map (flipSigns b) :=
      (integral_map h.measurable.aemeasurable hf.aestronglyMeasurable).symm
    _ = _ := by rw [h.map_eq]

private lemma sumFlipAbs {n : ℕ} (f : Vec n → ℝ) (x : Vec n) :
    ∑ b : Signs n, f (flipSigns b (fun i => |x i|)) = ∑ b : Signs n, f (flipSigns b x) := by
  let toggle (b : Signs n) : Signs n := fun i => if x i < 0 then !b i else b i
  have inv : Function.Involutive toggle := by
    intro b
    funext i
    by_cases h : x i < 0 <;> simp [toggle, h]
  let e : Signs n ≃ Signs n := ⟨toggle, toggle, inv, inv⟩
  calc
    _ = ∑ b : Signs n, f (flipSigns (e b) x) := by
      apply Finset.sum_congr rfl
      intro b hb
      congr 1
      funext i
      change (if b i then -|x i| else |x i|) = if toggle b i then -x i else x i
      by_cases h : x i < 0 <;> cases hbi : b i <;>
        simp [toggle, h, hbi, abs_of_neg, abs_of_nonneg, le_of_not_gt]
    _ = _ := e.sum_comp (fun b => f (flipSigns b x))

private lemma cubeWidth (n : ℕ) : ENNReal.ofReal absMean ≤ focusedWidth (cube n) := by
  classical
  unfold focusedWidth
  apply le_iInf
  intro S
  have hvertex (b : Signs n) : flipSigns b (1 : Vec n) ∈ cube n := by
    intro i
    cases hb : b i <;> simp [flipSigns, hb]
  choose witness hw hdot using fun b : Signs n => S.property.2 _ (hvertex b)
  let F (b : Signs n) (x : Vec n) : ℝ :=
    |dot x (witness b)|
  let W (x : Vec n) : ℝ := Finset.univ.sup' Finset.univ_nonempty (fun b => F b x)
  have hFW (b : Signs n) (x : Vec n) : F b x ≤ W x :=
    Finset.le_sup' (fun a : Signs n => F a x) (Finset.mem_univ b)
  have hW0 (x : Vec n) : 0 ≤ W x := by
    exact (abs_nonneg _).trans (hFW (fun _ => false) x)
  have hWmeas : Measurable W := by
    apply (Continuous.finset_sup'_apply Finset.univ_nonempty ?_).measurable
    intro b _
    unfold F dot
    fun_prop
  have hcoord (i : Fin n) : Integrable (fun x : Vec n => |x i|) (gauss n) :=
    ((measurePreserving_eval (fun _ : Fin n => normal) i).integrable_comp
      absNormal.1).mpr absNormal
  have hFint (b : Signs n) : Integrable (F b) (gauss n) := by
    unfold F dot
    apply Integrable.abs
    apply integrable_finsetSum
    intro i _
    have h : Integrable (fun x : Vec n => x i) (gauss n) :=
      integrable_eval ((memLp_id_gaussianReal (μ := 0) (v := 1) 1).integrable (by simp))
    exact h.mul_const _
  have hWint : Integrable W (gauss n) := by
    apply (integrable_finsetSum Finset.univ (fun b _ => hFint b)).mono' hWmeas.aestronglyMeasurable
    filter_upwards with x
    rw [Real.norm_eq_abs, abs_of_nonneg (hW0 x)]
    change W x ≤ ∑ b : Signs n, F b x
    apply Finset.sup'_le
    intro b hb
    exact Finset.single_le_sum (f := fun j : Signs n => F j x) (fun j _ => abs_nonneg _) hb
  have hmean : absMean ≤ ∫ x, W x ∂gauss n := by
    let L (b : Signs n) (x : Vec n) := dot (flipSigns b (fun i => |x i|)) (witness b)
    have hLform (b : Signs n) (x : Vec n) :
        L b x = ∑ i, |x i| * (flipSigns b (1 : Vec n) i * witness b i) := by
      unfold L dot
      apply Finset.sum_congr rfl
      intro i _
      cases hi : b i <;> simp [flipSigns, hi]
    have hL (b : Signs n) : Integrable (L b) (gauss n) := by
      have hi : Integrable (fun x : Vec n => ∑ i, |x i| *
          (flipSigns b (1 : Vec n) i * witness b i)) (gauss n) :=
        integrable_finsetSum _ fun i _ => (hcoord i).mul_const _
      simpa only [← hLform b] using hi
    have hLmean (b : Signs n) : absMean ≤ ∫ x, L b x ∂gauss n := by
      calc
        _ ≤ absMean * dot (flipSigns b (1 : Vec n)) (witness b) := by
          simpa using mul_le_mul_of_nonneg_left (hdot b) absMeanPos.le
        _ = _ := by
          simp_rw [hLform, integral_finsetSum _ (fun i _ => (hcoord i).mul_const _),
            integral_mul_const]
          have heval (i : Fin n) : ∫ x : Vec n, |x i| ∂gauss n = absMean :=
            integral_comp_eval (μ := fun _ : Fin n => normal) (i := i) absNormal.1
          simp_rw [heval, dot, Finset.mul_sum]
    have hpoint (x : Vec n) :
        ∑ b : Signs n, L b x ≤ ∑ b : Signs n, W (flipSigns b x) := by
      rw [← sumFlipAbs W x]
      exact Finset.sum_le_sum fun b _ =>
        (le_abs_self _).trans (hFW b _)
    have hWF (b : Signs n) : Integrable (fun x => W (flipSigns b x)) (gauss n) :=
      ((flipLaw b).integrable_comp hWint.1).mpr hWint
    have hsum : ∑ _ : Signs n, absMean ≤ ∑ _ : Signs n, ∫ x, W x ∂gauss n := by
      calc
        _ ≤ ∑ b : Signs n, ∫ x, L b x ∂gauss n :=
          Finset.sum_le_sum fun b _ => hLmean b
        _ = ∫ x, ∑ b : Signs n, L b x ∂gauss n :=
          (integral_finsetSum _ fun b _ => hL b).symm
        _ ≤ ∫ x, ∑ b : Signs n, W (flipSigns b x) ∂gauss n :=
          integral_mono (integrable_finsetSum _ fun b _ => hL b)
            (integrable_finsetSum _ fun b _ => hWF b) hpoint
        _ = _ := by
          rw [integral_finsetSum _ (fun b _ => hWF b)]
          simp_rw [integralFlip _ W hWmeas]
    have hcard : 0 < (Fintype.card (Signs n) : ℝ) := by
      exact_mod_cast Fintype.card_pos
    simp only [Finset.sum_const, Finset.card_univ, nsmul_eq_mul] at hsum
    exact le_of_mul_le_mul_left hsum hcard
  refine (ENNReal.ofReal_le_ofReal hmean).trans ?_
  rw [ofReal_integral_eq_lintegral_ofReal hWint (Filter.Eventually.of_forall hW0)]
  apply lintegral_mono
  intro x
  have hs : ∃ b : Signs n, W x = F b x := by
    obtain ⟨b, _, hb⟩ := Finset.exists_mem_eq_sup' (s := (Finset.univ : Finset (Signs n)))
      Finset.univ_nonempty (fun b => F b x)
    exact ⟨b, hb⟩
  obtain ⟨b, hb⟩ := hs
  change ENNReal.ofReal (W x) ≤ ⨆ s : S.val, ENNReal.ofReal |dot x s.val|
  rw [hb]
  exact le_iSup (fun s : S.val => ENNReal.ofReal |dot x s.val|) ⟨witness b, hw b⟩

theorem OMA.disproof : ¬ (type_of% @OMA.S_arxiv_2410_18880.main) := by
  rintro ⟨c, hc, h⟩
  let ε := c * absMean / 2
  have hε : 0 < ε := div_pos (mul_pos hc absMeanPos) (by norm_num)
  let m := Real.exp (-((Real.pi / ε) ^ 2) / 2)
  have hm : 0 < m := Real.exp_pos _
  obtain ⟨n, hn⟩ := exists_nat_gt (10 / m ^ 2)
  have hsize : 10 ≤ (n : ℝ) * m ^ 2 :=
    (div_le_iff₀ (sq_pos_of_pos hm)).mp hn.le
  have hrad : radius (cube n) ≤ ENNReal.ofReal ε := by
    unfold radius
    apply iSup_le
    intro r
    apply ENNReal.ofReal_le_ofReal
    by_contra! hlt
    exact r.property.2 (detectCube hε hsize hlt.le)
  have hwidth : ENNReal.ofReal c * ENNReal.ofReal absMean ≤
      ENNReal.ofReal c * focusedWidth (cube n) :=
    mul_le_mul_of_nonneg_left (cubeWidth n) bot_le
  rw [← ENNReal.ofReal_mul hc.le] at hwidth
  have hle := hwidth.trans ((h n (cube n) (cubeSymmetric n)).trans hrad)
  have hreal : c * absMean ≤ ε := (ENNReal.ofReal_le_ofReal_iff hε.le).mp hle
  dsimp [ε] at hreal
  linarith [mul_pos hc absMeanPos]
