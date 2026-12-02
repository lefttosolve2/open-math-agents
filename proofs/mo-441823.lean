import OMAStatements.S_mo_441823

namespace SmallNoiseProof
open MeasureTheory ProbabilityTheory Filter Real OMA.S_mo_441823
open scoped NNReal ENNReal Topology

set_option maxHeartbeats 800000 in
private lemma projection_bound {Ω : Type*} [m₀ : MeasurableSpace Ω]
    {μ : Measure Ω} [IsFiniteMeasure μ] {m : MeasurableSpace Ω} (hm : m ≤ m₀)
    (f g : Fin 4 → Ω → ℝ) (hf : ∀ i, MemLp (f i) 2 μ) (hg : ∀ i, MemLp (g i) 2 μ)
    (hmG : ∀ i, StronglyMeasurable[m] (g i)) (B : Ω → ℝ) (hB : MemLp B 2 μ)
    (hfg : ∀ i w, |f i w - g i w| ≤ B w) (i j : Fin 4) :
    |(∫ w, f i w * f j w ∂μ) - (∫ w, μ[f i | m] w * μ[f j | m] w ∂μ)| ≤
      lpNorm B 2 μ * lpNorm B 2 μ := by
  letI : MeasurableSpace Ω := m₀
  letI : Fact (m ≤ m₀) := ⟨hm⟩
  let U := lpMeas ℝ ℝ m 2 μ
  letI : U.HasOrthogonalProjection := by dsimp [U]; infer_instance
  let F (i) := (hf i).toLp (f i)
  let G (i) := (hg i).toLp (g i)
  let P (i) := U.starProjection (F i)
  have hp (i) : ⇑(P i) =ᵐ[μ] μ[f i | m] := (hf i).condExpL2_ae_eq_condExp (𝕜 := ℝ) hm
  have hnear (i) : ‖F i - P i‖ ≤ lpNorm B 2 μ := by
    have hmem : G i ∈ U := mem_lpMeas_iff_aestronglyMeasurable.mpr
      ((hmG i).aestronglyMeasurable.congr (hg i).coeFn_toLp.symm)
    calc
      _ = ⨅ t : U, ‖F i - t‖ := Submodule.starProjection_minimal _
      _ ≤ ‖F i - G i‖ := ciInf_le (f := fun t : U => ‖F i - (t : Lp ℝ 2 μ)‖) ⟨0, Set.forall_mem_range.mpr fun _ => norm_nonneg _⟩ ⟨G i,hmem⟩
      _ = lpNorm (f i - g i) 2 μ := by
        rw [← toReal_eLpNorm ((hf i).sub (hg i)).1]
        exact Lp.norm_toLp _ ((hf i).sub (hg i))
      _ ≤ _ := lpNorm_mono_real hB (fun w => hfg i w)
  have hinner (u v : Lp ℝ 2 μ) (s t : Ω → ℝ)
      (hu : ⇑u =ᵐ[μ] s) (hv : ⇑v =ᵐ[μ] t) :
      inner ℝ u v = ∫ w, s w * t w ∂μ := by
    rw [MeasureTheory.L2.inner_def]
    apply integral_congr_ae
    filter_upwards [hu,hv] with w hw hw'
    simp [hw,hw',Real.inner_apply,mul_comm]
  rw [← hinner _ _ _ _ (hf i).coeFn_toLp (hf j).coeFn_toLp,
    ← hinner _ _ _ _ (hp i) (hp j)]
  change |inner ℝ (F i) (F j) - inner ℝ (P i) (P j)| ≤ _
  have horth (k l : Fin 4) : inner ℝ (F k - P k) (P l) = 0 :=
    U.starProjection_inner_eq_zero _ _ (Submodule.starProjection_apply_mem ..)
  have heq : inner ℝ (F i - P i) (F j - P j) =
      inner ℝ (F i) (F j) - inner ℝ (P i) (P j) := by
    have h1 := horth i j
    have h2 := horth j i
    rw [real_inner_comm,inner_sub_right] at h2
    rw [inner_sub_left] at h1
    simp only [inner_sub_right, inner_sub_left]
    linarith
  rw [← heq]
  exact (abs_real_inner_le_norm _ _).trans (mul_le_mul (hnear i) (hnear j) (norm_nonneg _) lpNorm_nonneg)

private def envelope (w : ℕ × ℝ) : ℝ := (1 + w.1) * (1 + |w.2|)^5

set_option maxHeartbeats 800000 in
private lemma envelope_mem (r : ℝ≥0) : MemLp envelope 2 (law r) := by
  have hY : Integrable (fun n : ℕ => (1+(n:ℝ))^2) (poissonMeasure r) := by
    apply integrable_poissonMeasure_iff.mpr
    have h : Summable (fun n : ℕ => exp (-r) * ((4*(r:ℝ))^n / (n.factorial:ℝ))) := (NormedSpace.expSeries_div_hasSum_exp (4*(r:ℝ))).summable.mul_left (exp (-r))
    refine h.of_nonneg_of_le (fun n => by positivity) (fun n => ?_)
    have h2 : 1+(n:ℝ) ≤ 2^n := by exact_mod_cast (show 1+n ≤ 2^n by have := n.lt_two_pow_self; omega)
    have h4 : (1+(n:ℝ))^2 ≤ (4:ℝ)^n := by
      calc _ ≤ (2^n : ℝ)^2 := by gcongr
           _ = _ := by rw [← pow_mul, Nat.mul_comm, pow_mul]; norm_num
    rw [Real.norm_eq_abs, abs_of_nonneg (sq_nonneg _), mul_pow]
    calc exp (-r) * (r:ℝ)^n / n.factorial * (1+(n:ℝ))^2
        ≤ exp (-r) * (r:ℝ)^n / n.factorial * 4^n := by gcongr
      _ = _ := by ring
  have hz : MemLp (fun z : ℝ => 1 + |z|) (10:ℝ≥0∞) (gaussianReal 0 1) :=
    (memLp_const (μ := gaussianReal 0 1) (p := (10:ℝ≥0∞)) (1:ℝ)).add (memLp_id_gaussianReal' (μ := 0) (v := 1) 10 (by norm_num)).norm
  have hZ : Integrable (fun z : ℝ => ‖1+|z|‖^10) (gaussianReal 0 1) := hz.integrable_norm_pow' (p := 10)
  have hZ' : Integrable (fun z : ℝ => (1+|z|)^10) (gaussianReal 0 1) := by
    convert hZ using 1
    funext z
    rw [Real.norm_eq_abs,abs_of_nonneg (show 0 ≤ 1+|z| by positivity)]
  apply (memLp_two_iff_integrable_sq (by unfold envelope; fun_prop)).mpr
  unfold law
  convert hY.mul_prod hZ' using 1 with w
  simp [envelope,mul_pow,← pow_mul]

private noncomputable def decodedY (a b x : ℝ) : ℝ := round (a*(x-b))
private noncomputable def decodedZ (a b e x : ℝ) : ℝ := (x-b-decodedY a b x/a)/e

private noncomputable def cst (r a : ℝ) : ℝ := 2 + |r⁻¹| + |(a^2)⁻¹|

private lemma basic_bound (r a e y z : ℝ) (he : 0 < e) (he' : e ≤ 1) (i : Fin 4) :
    e * |scoreAt r a e y z i| ≤ cst r a * (1+|y|) * (1+|z|)^2 := by
  have hK : 1 ≤ cst r a := by unfold cst; linarith [abs_nonneg r⁻¹, abs_nonneg ((a^2)⁻¹)]
  have hy : 1 ≤ 1+|y| := by linarith [abs_nonneg y]
  have hz : 1 ≤ (1+|z|)^2 := by nlinarith [abs_nonneg z,sq_nonneg |z|]
  have hz' : |z| ≤ (1+|z|)^2 := by nlinarith [abs_nonneg z,sq_nonneg |z|]
  have hK' : |r⁻¹|+1 ≤ cst r a := by unfold cst; linarith [abs_nonneg ((a^2)⁻¹)]
  have hK'' : |(a^2)⁻¹| ≤ cst r a := by unfold cst; linarith [abs_nonneg r⁻¹]
  fin_cases i
  · change e*|y/r-1| ≤ _
    calc _ ≤ 1*(|y/r|+1) := by
              gcongr
              simpa using abs_sub (y/r) 1
         _ ≤ cst r a*(1+|y|)*1 := by
              rw [div_eq_mul_inv,abs_mul]
              nlinarith [mul_le_mul_of_nonneg_right hK' (abs_nonneg y),abs_nonneg r⁻¹]
         _ ≤ _ := by gcongr
  · change e*|-(y*z)/(a^2*e)| ≤ _
    rw [abs_div,abs_neg,abs_mul,abs_mul,abs_of_pos he]
    have h : e*(|y| * |z| / (|a^2| * e)) = |(a^2)⁻¹| * |y| * |z| := by
      rw [abs_inv,div_eq_mul_inv,mul_inv_rev]
      calc _ = (e*e⁻¹) * (|a^2|⁻¹ * |y| * |z|) := by ring
           _ = _ := by rw [mul_inv_cancel₀ he.ne',one_mul]
    rw [h]
    gcongr <;> linarith
  · change e*|z/e| ≤ _
    rw [abs_div,abs_of_pos he,mul_div_cancel₀ _ he.ne']
    calc _ ≤ 1*1*(1+|z|)^2 := by simpa using hz'
         _ ≤ _ := by gcongr
  · change e*|(z^2-1)/e| ≤ _
    rw [abs_div,abs_of_pos he,mul_div_cancel₀ _ he.ne']
    calc _ ≤ |z^2|+1 := by simpa only [abs_one] using abs_sub (z^2) 1
         _ ≤ 1*1*(1+|z|)^2 := by rw [abs_pow]; nlinarith [abs_nonneg z]
         _ ≤ _ := by gcongr

private lemma decoding (a b e : ℝ) (ha : a ≠ 0) (he : 0 < e) (w : ℕ × ℝ) :
    |decodedZ a b e (observation a b e w)| ≤ |w.2| ∧
    |decodedY a b (observation a b e w)| ≤ w.1 + 2*|a| * e*|w.2| ∧
    ((decodedY a b (observation a b e w) = w.1 ∧ decodedZ a b e (observation a b e w) = w.2) ∨
      1 ≤ 2*|a| * e*|w.2|) := by
  let t := a*e*w.2
  have harg : a*(observation a b e w - b) = w.1 + t := by
    unfold observation t
    field_simp; ring
  have hY : decodedY a b (observation a b e w) = w.1 + (round t : ℝ) := by
    simp [decodedY,harg]
  have hZ : decodedZ a b e (observation a b e w) = (t-(round t : ℝ))/(a*e) := by
    unfold decodedZ
    rw [hY]; unfold observation t
    field_simp; ring
  have habs : |t| = |a| * e*|w.2| := by simp [t,abs_mul,abs_of_pos he]
  have hres : |t-(round t : ℝ)| ≤ |t| := by simpa using round_le t 0
  have hround : |(round t : ℝ)| ≤ 2*|t| := by
    have h := abs_sub (t-(round t : ℝ)) t
    rw [sub_sub_cancel_left,abs_neg] at h
    linarith
  refine ⟨?_,?_,?_⟩
  · rw [hZ,abs_div,abs_mul,abs_of_pos he]
    apply (div_le_iff₀ (mul_pos (abs_pos.mpr ha) he)).mpr
    rw [habs] at hres
    linarith
  · rw [hY]
    calc _ ≤ |(w.1:ℝ)| + |(round t : ℝ)| := abs_add_le .. 
         _ ≤ _ := by rw [abs_of_nonneg (Nat.cast_nonneg _)]; rw [habs] at hround; linarith
  · by_cases h : round t = 0
    · left
      simp only [hY,hZ,h,Int.cast_zero,add_zero,sub_zero]
      exact ⟨trivial, by dsimp [t]; field_simp⟩
    · right
      have h' : ¬ t ∈ Set.Ico (-(1/2:ℝ)) (1/2) := fun hi => h (round_eq_zero_iff.mpr hi)
      have : 1/2 ≤ |t| := by
        by_contra! hh
        exact h' ⟨(abs_lt.mp hh).1.le, (abs_lt.mp hh).2⟩
      rw [habs] at this
      linarith

private noncomputable def surrogate (r : ℝ≥0) (a b e : ℝ) (i : Fin 4) (x : ℝ) : ℝ :=
  scoreAt r a e (decodedY a b x) (decodedZ a b e x) i

private lemma sur_meas (r : ℝ≥0) (a b e : ℝ) (i : Fin 4) : Measurable (surrogate r a b e i) := by
  unfold surrogate
  fin_cases i <;> simp [scoreAt,decodedZ,decodedY,round_eq] <;> fun_prop

private noncomputable def major (r a : ℝ) : ℝ := cst r a * (1 + 2*|a|)

private lemma estimate (r : ℝ≥0) (a b e : ℝ) (ha : a ≠ 0) (he : 0 < e) (he' : e ≤ 1)
    (i : Fin 4) (w : ℕ × ℝ) :
    |score r a e i w| ≤ (major r a / e) * envelope w ∧
    |score r a e i w - surrogate r a b e i (observation a b e w)| ≤
      (e * (2 * major r a * (2*|a|)^2)) * envelope w := by
  let X := observation a b e w
  let y := decodedY a b X
  let z := decodedZ a b e X
  let Y : ℝ := w.1
  let Z := |w.2|
  have hY : 0 ≤ Y := Nat.cast_nonneg _
  have hZ : 0 ≤ Z := abs_nonneg _
  have hR : 0 ≤ cst r a := by unfold cst; positivity
  have hC : 0 ≤ major r a := by unfold major; positivity
  have hC' : cst r a ≤ major r a := by
    unfold major
    exact le_mul_of_one_le_right hR (by linarith [abs_nonneg a])
  have hC1 : 1 ≤ 1+2*|a| := by linarith [abs_nonneg a]
  obtain ⟨hz,hy,heither⟩ := decoding a b e ha he w
  change |z| ≤ Z at hz
  change |y| ≤ Y + 2*|a| * e * Z at hy
  have hsmall : 2*|a| * e * Z ≤ 2*|a| * 1 * Z := by gcongr
  have hy' : 1+|y| ≤ ((1+2*|a|)*(1+Y))*(1+Z) := by
    nlinarith [mul_nonneg hY hZ,mul_nonneg (abs_nonneg a) hY,
      mul_nonneg (mul_nonneg (abs_nonneg a) hY) hZ]
  let M := major r a * (1+Y)*(1+Z)^3
  have hM : 0 ≤ M := by dsimp [M]; positivity
  have h31 : (1+Z)^2 ≤ (1+Z)^3 := by gcongr <;> linarith
  have h53 : (1+Z)^3 ≤ (1+Z)^5 := by gcongr <;> linarith
  have hs : e*|score r a e i w| ≤ M := by
    have h := basic_bound r a e Y w.2 he he' i
    rw [abs_of_nonneg hY] at h
    exact h.trans (mul_le_mul (mul_le_mul_of_nonneg_right hC' (by positivity)) h31 (by positivity) (by positivity))
  have hg : e*|surrogate r a b e i X| ≤ M := by
    calc _ ≤ cst r a * (1+|y|) * (1+|z|)^2 := basic_bound r a e y z he he' i 
         _ ≤ cst r a * (((1+2*|a|)*(1+Y))*(1+Z)) * (1+Z)^2 := by gcongr
         _ = M := by dsimp [M,major]; ring
  constructor
  · apply (mul_le_mul_iff_right₀ he).mp
    calc _ ≤ M := hs
         _ ≤ major r a * (1+Y)*(1+Z)^5 := by dsimp [M]; gcongr
         _ = _ := by change _ = e*(major r a / e * ((1+Y)*(1+Z)^5)); field_simp
  · rcases heither with hh|ht
    · obtain ⟨hy0,hz0⟩ := hh
      simp [surrogate,score,hy0,hz0]
      unfold envelope
      positivity
    · change 1 ≤ 2*|a| * e*Z at ht
      have ht2 : 1 ≤ (2*|a| * e*Z)^2 := by nlinarith [sq_nonneg (2*|a| * e*Z-1)]
      have hd : e*|score r a e i w - surrogate r a b e i X| ≤ 2*M := by
        calc _ ≤ e*(|score r a e i w|+|surrogate r a b e i X|) :=
                      mul_le_mul_of_nonneg_left (abs_sub ..) he.le
             _ ≤ _ := by linarith
      have hm : 2*M ≤ 2*M*(2*|a| * e*Z)^2 := le_mul_of_one_le_right (by positivity) ht2
      have hz2 : Z^2 ≤ (1+Z)^2 := by gcongr <;> linarith
      apply (mul_le_mul_iff_right₀ he).mp
      calc e*|score r a e i w - surrogate r a b e i X| ≤ 2*M*(2*|a| * e*Z)^2 := hd.trans hm
           _ = (e^2 * (2*major r a*(2*|a|)^2)*(1+Y)*(1+Z)^3) * Z^2 := by dsimp [M]; ring
           _ ≤ (e^2 * (2*major r a*(2*|a|)^2)*(1+Y)*(1+Z)^3) * (1+Z)^2 := by gcongr
           _ = _ := by change _ = e*(e*(2*major r a*(2*|a|)^2)*((1+Y)*(1+Z)^5)); ring

end SmallNoiseProof

open SmallNoiseProof OMA.S_mo_441823 MeasureTheory ProbabilityTheory Filter in
open scoped NNReal ENNReal Topology in
theorem OMA.solution : type_of% @OMA.S_mo_441823.main := by
  intro r a b hr ha i j
  let μ := law r
  letI : IsProbabilityMeasure μ := by dsimp [μ,law]; infer_instance
  let K := 2 * major r a * (2*|a|)^2
  have hK : 0 ≤ K := by dsimp [K,major,cst]; positivity
  let B := envelope
  have hB : MemLp B 2 μ := envelope_mem r
  rw [tendsto_zero_iff_norm_tendsto_zero]
  apply squeeze_zero' (Eventually.of_forall fun _ => norm_nonneg _)
      (g := fun e : ℝ => (e * K * lpNorm B 2 μ)^2)
  · filter_upwards [self_mem_nhdsWithin, (eventually_le_nhds (show (0:ℝ) < 1 by norm_num)).filter_mono nhdsWithin_le_nhds] with e he he'
    change 0 < e at he
    let X := observation a b e
    have hcast : Measurable (fun w : ℕ × ℝ => (w.1:ℝ)) := (Measurable.of_discrete : Measurable (Nat.cast : ℕ → ℝ)).comp measurable_fst
    have hX : Measurable X := by change Measurable (fun w : ℕ × ℝ => (w.1:ℝ)/a+b+e*w.2); fun_prop
    let m := MeasurableSpace.comap X inferInstance
    letI : MeasurableSpace (ℕ × ℝ) := Prod.instMeasurableSpace
    have hm : m ≤ (inferInstance : MeasurableSpace (ℕ × ℝ)) := hX.comap_le
    let f := score r a e
    let g (k : Fin 4) := surrogate r a b e k ∘ X
    have hfM (k) : Measurable (f k) := by
      dsimp [f]
      unfold score
      fin_cases k <;> simp [scoreAt] <;> fun_prop
    have hgM (k) : Measurable[m] (g k) := (sur_meas ..).comp (Measurable.of_comap_le le_rfl)
    have hf (k) : MemLp (f k) 2 μ :=
      (hB.const_smul (major r a / e)).mono' (hfM k).aestronglyMeasurable
        (ae_of_all _ (fun w => (estimate r a b e ha he he' k w).1))
    have herr (k) : MemLp (f k - g k) 2 μ :=
      (hB.const_smul (e*K)).mono' (((hfM k).sub ((hgM k).mono hm le_rfl)).aestronglyMeasurable)
        (ae_of_all _ (fun w => (estimate r a b e ha he he' k w).2))
    have hg (k) : MemLp (g k) 2 μ := by
      simpa only [sub_sub_cancel] using (hf k).sub (herr k)
    have h := projection_bound hm f g hf hg (fun k => (hgM k).stronglyMeasurable)
      ((e*K) • B) (hB.const_smul _) (fun k w => (estimate r a b e ha he he' k w).2) i j
    rw [lpNorm_const_smul,coe_nnnorm,Real.norm_eq_abs,abs_of_nonneg (mul_nonneg he.le hK)] at h
    exact h.trans_eq (sq _).symm
  · have he : Tendsto (fun e : ℝ => e) (𝓝[>] 0) (𝓝 0) := tendsto_nhdsWithin_of_tendsto_nhds tendsto_id
    have h := (he.mul_const K).mul_const (lpNorm B 2 μ)
    simpa using h.pow 2
