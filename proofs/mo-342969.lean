import OMAStatements.S_mo_342969

/-!
First compute the variance by summing the diagonal and off-diagonal
terms. To control dependence on any finite rectangle, average the
centered indicator over arbitrarily many indices outside the rectangle.
The diagonal terms grow linearly, while the off-diagonal terms and
the squared correlation grow quadratically. This avoids any assumption
on the existence of a regular conditional distribution for the atoms.
-/

open MeasureTheory

namespace OMA.S_mo_342969

private lemma weighted_norm_le {Ω : Type} (Y : ℕ → Ω → ℝ)
    (hb : ∀ i ω, |Y i ω| ≤ 1) (w : ℕ → ℝ) (hw : ∀ i, 0 < w i)
    (ω : Ω) (i : ℕ) : ‖w i * Y i ω‖ ≤ w i := by
  rw [Real.norm_eq_abs, abs_mul, abs_of_pos (hw i)]
  exact mul_le_of_le_one_right (hw i).le (hb i ω)

private lemma fixed_inner {Ω : Type} [MeasurableSpace Ω] {μ : Measure Ω}
    [IsProbabilityMeasure μ] (Y : ℕ → Ω → ℝ) (hY : ∀ i, Measurable (Y i))
    (hb : ∀ i ω, |Y i ω| ≤ 1) (w : ℕ → ℝ) (hw : ∀ i, 0 < w i) (hs : HasSum w 1)
    (Z : Ω → ℝ) (hZ : Measurable Z) (hz : ∀ ω, |Z ω| ≤ 1) :
    HasSum (fun i => w i * (∫ ω, Z ω * Y i ω ∂μ))
      (∫ ω, (∑' i, w i * Y i ω) * Z ω ∂μ) := by
  let F (i : ℕ) (ω : Ω) := w i * (Z ω * Y i ω)
  have h : HasSum (fun i => ∫ ω, F i ω ∂μ)
      (∫ ω, (∑' i, w i * Y i ω) * Z ω ∂μ) := by
    refine hasSum_integral_of_dominated_convergence (F := F) (fun i _ => w i)
      (fun i => (measurable_const.mul (hZ.mul (hY i))).aestronglyMeasurable)
      (fun i => ae_of_all _ fun ω => ?_) (ae_of_all _ fun _ => hs.summable)
      (integrable_const _) (ae_of_all _ fun ω => ?_)
    · dsimp [F]
      rw [abs_mul, abs_of_pos (hw i), abs_mul]
      exact mul_le_of_le_one_right (hw i).le
        ((mul_le_of_le_one_right (abs_nonneg _) (hb i ω)).trans (hz ω))
    · have hsum : Summable (fun i => w i * Y i ω) :=
        hs.summable.of_norm_bounded (weighted_norm_le Y hb w hw ω)
      refine (hsum.hasSum.mul_right (Z ω)).congr_fun fun i => ?_
      dsimp [F]
      ring
  simpa only [F, integral_const_mul] using h

lemma fixed_var {Ω : Type} [MeasurableSpace Ω] {μ : Measure Ω} [IsProbabilityMeasure μ]
    (Y : ℕ → Ω → ℝ) (hY : ∀ i, Measurable (Y i)) (hb : ∀ i ω, |Y i ω| ≤ 1)
    (v c : ℝ) (hpair : ∀ i j, (∫ ω, Y i ω * Y j ω ∂μ) = if i = j then v else c)
    (w : ℕ → ℝ) (hw : ∀ i, 0 < w i) (hs : HasSum w 1) :
    (∫ ω, (∑' i, w i * Y i ω) ^ 2 ∂μ) =
      (∑' i, w i ^ 2) * v + (1 - ∑' i, w i ^ 2) * c := by
  let X (ω : Ω) := ∑' i, w i * Y i ω
  have hX : Measurable X :=
    Measurable.tsum (f := fun i ω => w i * Y i ω) fun i => measurable_const.mul (hY i)
  have hx (ω : Ω) : |X ω| ≤ 1 := by
    rw [← Real.norm_eq_abs]
    exact tsum_of_norm_bounded hs (weighted_norm_le Y hb w hw ω)
  have hrow (i : ℕ) : (∫ ω, X ω * Y i ω ∂μ) = c + w i * (v - c) := by
    refine (fixed_inner (μ := μ) Y hY hb w hw hs (Y i) (hY i) (hb i)).unique ?_
    have h := (hs.mul_right c).add (hasSum_ite_eq' i (w i * (v - c)))
    rw [one_mul] at h
    refine h.congr_fun fun j => ?_
    rw [hpair i j]
    by_cases hij : i = j
    · subst j
      rw [if_pos rfl, if_pos rfl]
      ring
    · simp [hij]
  have hsq : Summable (fun i => w i ^ 2) := by
    refine Summable.of_nonneg_of_le (fun i => sq_nonneg _) ?_ hs.summable
    intro i
    have hi : w i ≤ 1 :=
      (hs.summable.le_tsum i (fun j _ => (hw j).le)).trans_eq hs.tsum_eq
    rw [sq]
    exact mul_le_of_le_one_right (hw i).le hi
  have h : (∫ ω, X ω * X ω ∂μ) = 1 * c + (∑' i, w i ^ 2) * (v - c) := by
    refine (fixed_inner (μ := μ) Y hY hb w hw hs X hX hx).unique ?_
    refine ((hs.mul_right c).add (hsq.hasSum.mul_right (v - c))).congr_fun fun i => ?_
    rw [hrow i]
    ring
  calc
    (∫ ω, (∑' i, w i * Y i ω) ^ 2 ∂μ) = 1 * c + (∑' i, w i ^ 2) * (v - c) := by
      simpa only [sq, X] using h
    _ = _ := by ring

end OMA.S_mo_342969

namespace OMA.S_mo_342969

open MeasureTheory

lemma tail_cov {Ω : Type} [MeasurableSpace Ω] {μ : Measure Ω} [IsProbabilityMeasure μ]
    (Y : ℕ → Ω → ℝ) (hY : ∀ i, Measurable (Y i)) (hb : ∀ i ω, |Y i ω| ≤ 1)
    (v c : ℝ) (hpair : ∀ i j, (∫ ω, Y i ω * Y j ω ∂μ) = if i = j then v else c)
    (B : Ω → ℝ) (hB : Measurable B) (hbB : ∀ ω, |B ω| ≤ 1)
    (d : ℝ) (hd : ∀ i, (∫ ω, Y i ω * B ω ∂μ) = d) : d ^ 2 ≤ c := by
  by_contra! h
  obtain ⟨n, hn⟩ := exists_nat_gt (max 0 ((v - c) / (d ^ 2 - c)))
  obtain ⟨hn0, hn1⟩ := max_lt_iff.mp hn
  have hstrict := mul_lt_mul_of_pos_left ((div_lt_iff₀ (sub_pos.mpr h)).mp hn1) hn0
  let s := Finset.range n
  have hs : s.card = n := Finset.card_range n
  have hmul (i : ℕ) (X : Ω → ℝ) (hm : Measurable X) (hx : ∀ ω, |X ω| ≤ 1) :
      Integrable (fun ω => Y i ω * X ω) μ := by
    apply Integrable.of_bound ((hY i).mul hm).aestronglyMeasurable 1
    exact Filter.Eventually.of_forall fun ω => by
      rw [Real.norm_eq_abs, Pi.mul_apply, abs_mul]
      simpa using mul_le_mul (hb i ω) (hx ω) (abs_nonneg _) zero_le_one
  have hcross (i : ℕ) := hmul i B hB hbB
  have hprod (i j : ℕ) := hmul i (Y j) (hY j) (hb j)
  have hrow (i : ℕ) := integrable_finsetSum s (fun j _ => hprod i j)
  have hsum := integrable_finsetSum s (fun i _ => hrow i)
  have hmixed := integrable_finsetSum s (fun i _ => hcross i)
  have hrow_eq (i : ℕ) (hi : i ∈ s) :
      (∫ ω, ∑ j ∈ s, Y i ω * Y j ω ∂μ) = v - c + n * c := by
    rw [integral_finsetSum s (fun j _ => hprod i j)]
    have hentry (j : ℕ) : (∫ ω, Y i ω * Y j ω ∂μ) = (if i = j then v - c else 0) + c := by
      rw [hpair]
      split <;> simp
    simp only [hentry, Finset.sum_add_distrib, Finset.sum_ite_eq, if_pos hi, Finset.sum_const,
      hs, nsmul_eq_mul]
  have hbound : (∫ ω, 2 * (n * d) * (∑ i ∈ s, Y i ω * B ω) ∂μ) ≤
      (∫ ω, (∑ i ∈ s, ∑ j ∈ s, Y i ω * Y j ω) + (n * d) ^ 2 ∂μ) := by
    apply integral_mono (hmixed.const_mul _) (hsum.add (integrable_const _))
    intro ω
    simp only [Pi.add_apply, ← Finset.mul_sum, ← Finset.sum_mul]
    have hsq := mul_le_mul_of_nonneg_left ((sq_le_one_iff_abs_le_one _).mpr (hbB ω))
      (sq_nonneg ((n : ℝ) * d))
    linarith only [hsq, sq_nonneg ((∑ i ∈ s, Y i ω) - n * d * B ω)]
  rw [integral_const_mul, integral_finsetSum s (fun i _ => hcross i),
    integral_add hsum (integrable_const _), integral_finsetSum s (fun i _ => hrow i),
    Finset.sum_congr rfl hrow_eq] at hbound
  simp only [hd, Finset.sum_const, hs, nsmul_eq_mul, integral_const, probReal_univ,
    one_smul] at hbound
  linarith only [hbound, hstrict]

end OMA.S_mo_342969

namespace OMA.S_mo_342969
open MeasureTheory

lemma random_var {Λ : Type} [MeasurableSpace Λ] {ν : Measure Λ} [IsProbabilityMeasure ν]
    (w : ℕ → Λ → ℝ) (hw : ∀ i, Measurable (w i))
    (hp : ∀ᵐ l ∂ν, (∀ i, 0 < w i l) ∧ HasSum (fun i => w i l) 1)
    (V : Λ → ℝ) (v c : ℝ)
    (hV : ∀ᵐ l ∂ν, V l = (∑' i, (w i l) ^ 2) * v + (1 - ∑' i, (w i l) ^ 2) * c) :
    let k := ∫ l, (∑' i, (w i l) ^ 2) ∂ν
    k < 1 ∧ (∫ l, V l ∂ν) = k * v + (1 - k) * c := by
  let s : Λ → ℝ := fun l => ∑' i, (w i l) ^ 2
  have hs : Measurable s :=
    Measurable.tsum (f := fun i l => (w i l) ^ 2) (fun i => (hw i).pow_const 2)
  have hlt : ∀ᵐ l ∂ν, s l < 1 := by
    filter_upwards [hp] with l hl
    obtain ⟨hpos, hsum⟩ := hl
    have hsq (i : ℕ) : (w i l) ^ 2 < w i l := by
      have hi : w i l < 1 := lt_hasSum hsum i (fun j _ => (hpos j).le)
        (i + 1) (Nat.succ_ne_self i) (hpos (i + 1))
      simpa only [sq, mul_one] using mul_lt_mul_of_pos_left hi (hpos i)
    have hsum' : Summable (fun i => (w i l) ^ 2) :=
      Summable.of_nonneg_of_le (fun i => sq_nonneg _) (fun i => (hsq i).le) hsum.summable
    exact hasSum_lt (fun i => (hsq i).le) (hsq 0) hsum'.hasSum hsum
  have hsint : Integrable s ν := by
    refine Integrable.of_bound hs.aestronglyMeasurable 1 ?_
    filter_upwards [hlt] with l hl
    have hnn : 0 ≤ s l := tsum_nonneg (fun i => sq_nonneg _)
    rw [Real.norm_eq_abs, abs_of_nonneg hnn]
    exact hl.le
  have h1 : Integrable (fun _ : Λ => (1 : ℝ)) ν := integrable_const _
  have h1eq : (∫ _ : Λ, (1 : ℝ) ∂ν) = 1 := by simp
  constructor
  · have hle : s ≤ᵐ[ν] (fun _ => (1 : ℝ)) := hlt.mono fun _ h => h.le
    have hne : ¬ s =ᵐ[ν] (fun _ => (1 : ℝ)) := by
      intro heq
      obtain ⟨l, hll, hel⟩ := (hlt.and heq).exists
      exact hll.ne hel
    have hstrict := lt_of_le_of_ne (integral_mono_ae hsint h1 hle)
      ((integral_eq_iff_of_ae_le hsint h1 hle).not.mpr hne)
    rw [h1eq] at hstrict
    exact hstrict
  · change (∫ l, V l ∂ν) = (∫ l, s l ∂ν) * v + (1 - ∫ l, s l ∂ν) * c
    have hv : V =ᵐ[ν] (fun l => s l * v + (1 - s l) * c) := hV
    have hsub : Integrable (fun l => 1 - s l) ν := h1.sub hsint
    rw [integral_congr_ae hv, integral_add (hsint.mul_const v) (hsub.mul_const c),
      integral_mul_const, integral_mul_const, integral_sub h1 hsint, h1eq]

end OMA.S_mo_342969

open MeasureTheory ProbabilityTheory

namespace OMA.S_mo_342969

variable {Ω Λ E : Type} [MeasurableSpace Ω] [MeasurableSpace Λ] [MeasurableSpace E]
  {μ : Measure Ω} {ν : Measure Λ} [IsProbabilityMeasure μ] [IsProbabilityMeasure ν]
  {X : ℕ → Ω → E} {w : ℕ → Λ → ℝ}

omit [IsProbabilityMeasure μ] in
private lemma marginal (h : Exchangeable μ X) {A : Set E} (ha : MeasurableSet A) (i : ℕ) :
    μ.real (X i ⁻¹' A) = marg μ X A := by
  simpa [rect, marg] using h ∅ (fun _ => A) (fun _ _ => ha) A ha i 0 (by simp) (by simp)

omit [IsProbabilityMeasure μ] in
private lemma two_hits (h : Exchangeable μ X) {A : Set E} (ha : MeasurableSet A)
    (i j : ℕ) (hij : i ≠ j) :
    μ.real ((X i ⁻¹' A) ∩ (X j ⁻¹' A)) = μ.real ((X 0 ⁻¹' A) ∩ (X 1 ⁻¹' A)) := by
  have changeLeft (p q k : ℕ) (hp : p ≠ k) (hq : q ≠ k) :
      μ.real ((X p ⁻¹' A) ∩ (X k ⁻¹' A)) = μ.real ((X q ⁻¹' A) ∩ (X k ⁻¹' A)) := by
    simpa [rect] using h {k} (fun _ => A) (fun _ _ => ha) A ha p q
      (by simpa using hp) (by simpa using hq)
  by_cases hj : j = 0
  · subst j
    rw [Set.inter_comm (X 0 ⁻¹' A) (X 1 ⁻¹' A)]
    exact changeLeft i 1 0 hij one_ne_zero
  rw [changeLeft i 0 j hij (Ne.symm hj), Set.inter_comm, Set.inter_comm (X 0 ⁻¹' A) (X 1 ⁻¹' A)]
  exact changeLeft j 1 0 hj one_ne_zero

private noncomputable def dep (μ : Measure Ω) (X : ℕ → Ω → E) (A : Set E) : ℝ :=
  μ.real ((X 0 ⁻¹' A) ∩ (X 1 ⁻¹' A)) - marg μ X A ^ 2

private noncomputable def ctr (μ : Measure Ω) (X : ℕ → Ω → E) (A : Set E) (i : ℕ) (ω : Ω) :=
  hit X A i ω - marg μ X A

omit [MeasurableSpace Ω] [MeasurableSpace E] in
private lemma hit_bds (X : ℕ → Ω → E) (A : Set E) (i : ℕ) (ω : Ω) :
    hit X A i ω ∈ Set.Icc (0 : ℝ) 1 := by
  by_cases h : ω ∈ X i ⁻¹' A <;> simp [hit, Set.indicator, h]

omit [MeasurableSpace E] in
private lemma ctr_bds (μ : Measure Ω) [IsProbabilityMeasure μ]
    (X : ℕ → Ω → E) (A : Set E) (i : ℕ) (ω : Ω) : |ctr μ X A i ω| ≤ 1 := by
  have h := hit_bds X A i ω
  have hp : 0 ≤ marg μ X A := measureReal_nonneg
  have hq : marg μ X A ≤ 1 := measureReal_le_one
  unfold ctr
  rw [abs_le]
  constructor <;> linarith [h.1, h.2]

private lemma ctr_meas (μ : Measure Ω) (hx : ∀ i, Measurable (X i))
    {A : Set E} (ha : MeasurableSet A) (i : ℕ) : Measurable (ctr μ X A i) :=
  (measurable_const.indicator (ha.preimage (hx i))).sub measurable_const

omit [IsProbabilityMeasure μ] in
private lemma mean_hit (hx : ∀ i, Measurable (X i)) (h : Exchangeable μ X)
    {A : Set E} (ha : MeasurableSet A) (i : ℕ) :
    (∫ ω, hit X A i ω ∂μ) = marg μ X A := by
  unfold hit
  rw [integral_indicator (ha.preimage (hx i)), setIntegral_const, smul_eq_mul, mul_one,
      marginal h ha i]

private lemma ctr_event (hx : ∀ i, Measurable (X i)) (μ : Measure Ω)
    [IsProbabilityMeasure μ] {A : Set E} (ha : MeasurableSet A) (i : ℕ)
    {B : Set Ω} (hb : MeasurableSet B) :
    (∫ ω, ctr μ X A i ω * B.indicator (fun _ => (1 : ℝ)) ω ∂μ) =
      μ.real ((X i ⁻¹' A) ∩ B) - marg μ X A * μ.real B := by
  have eq : ∀ ω, ctr μ X A i ω * B.indicator (fun _ => (1 : ℝ)) ω =
      ((X i ⁻¹' A) ∩ B).indicator (fun _ => (1 : ℝ)) ω -
        marg μ X A * B.indicator (fun _ => (1 : ℝ)) ω := by
    intro ω
    by_cases hB : ω ∈ B <;> by_cases hA : ω ∈ X i ⁻¹' A <;>
      simp [ctr, hit, Set.indicator, hA, hB]
  have hi := (ha.preimage (hx i)).inter hb
  simp_rw [eq]
  rw [integral_sub ((integrable_const _).indicator hi)
      (((integrable_const _).indicator hb).const_mul _),
    integral_const_mul, integral_indicator hi, integral_indicator hb,
    setIntegral_const, setIntegral_const, smul_eq_mul, smul_eq_mul, mul_one, mul_one]

private lemma ctr_pair (hx : ∀ i, Measurable (X i)) (h : Exchangeable μ X)
    {A : Set E} (ha : MeasurableSet A) (i j : ℕ) :
    (∫ ω, ctr μ X A i ω * ctr μ X A j ω ∂μ) =
      if i = j then marg μ X A * (1 - marg μ X A) else dep μ X A := by
  have hi : Integrable (ctr μ X A i) μ :=
    .of_bound (ctr_meas μ hx ha i).aestronglyMeasurable 1
      (ae_of_all _ fun ω => by simpa using ctr_bds μ X A i ω)
  have hz : (∫ ω, ctr μ X A i ω ∂μ) = 0 := by
    change (∫ ω, hit X A i ω - marg μ X A ∂μ) = 0
    rw [integral_sub ((integrable_const _).indicator (ha.preimage (hx i))) (integrable_const _),
        mean_hit hx h ha i]
    simp
  have e : ∀ ω, ctr μ X A i ω * ctr μ X A j ω =
      ctr μ X A i ω * hit X A j ω - ctr μ X A i ω * marg μ X A :=
    fun _ => mul_sub _ _ _
  simp_rw [e]
  have hint : Integrable (fun ω => ctr μ X A i ω * hit X A j ω) μ := by
    refine .of_bound ((ctr_meas μ hx ha i).mul
      (measurable_const.indicator (ha.preimage (hx j)))).aestronglyMeasurable 1 ?_
    refine ae_of_all _ fun ω => ?_
    change ‖ctr μ X A i ω * hit X A j ω‖ ≤ 1
    rw [Real.norm_eq_abs, abs_mul, abs_of_nonneg (hit_bds X A j ω).1]
    exact (mul_le_of_le_one_right (abs_nonneg _) (hit_bds X A j ω).2).trans (ctr_bds μ X A i ω)
  rw [integral_sub hint (hi.mul_const _), integral_mul_const, hz, zero_mul, sub_zero]
  unfold hit
  rw [ctr_event hx μ ha i (ha.preimage (hx j)), marginal h ha j]
  split
  · subst j
    rw [Set.inter_self, marginal h ha i]
    ring
  · rename_i hne
    rw [two_hits h ha i j hne, dep, sq]

private lemma mean_mass (hx : ∀ i, Measurable (X i)) (h : Exchangeable μ X)
    (hp : ∀ᵐ l ∂ν, (∀ i, 0 < w i l) ∧ HasSum (fun i => w i l) 1)
    {A : Set E} (ha : MeasurableSet A) :
    (∫ l, ∫ ω, mass X w A l ω ∂μ ∂ν) = marg μ X A := by
  have he : (fun l => ∫ ω, mass X w A l ω ∂μ) =ᵐ[ν] fun _ => marg μ X A := by
    filter_upwards [hp] with l hl
    have hb : ∀ i ω, |hit X A i ω| ≤ 1 := by
      intro i ω
      rw [abs_of_nonneg (hit_bds X A i ω).1]
      exact (hit_bds X A i ω).2
    have ht := fixed_inner (μ := μ) (hit X A)
      (fun i => measurable_const.indicator (ha.preimage (hx i))) hb
      (fun i => w i l) hl.1 hl.2 (fun _ => 1) measurable_const (by simp)
    simp only [one_mul, mul_one, mean_hit hx h ha] at ht
    exact ht.unique (by simpa only [one_mul] using hl.2.mul_right (marg μ X A))
  rw [integral_congr_ae he]
  simp

private lemma var_eq (hx : ∀ i, Measurable (X i)) (h : Exchangeable μ X)
    (hw : ∀ i, Measurable (w i))
    (hp : ∀ᵐ l ∂ν, (∀ i, 0 < w i l) ∧ HasSum (fun i => w i l) 1)
    {A : Set E} (ha : MeasurableSet A) :
    collision ν w < 1 ∧ excess μ ν X w A = (1 - collision ν w) * dep μ X A := by
  let V := fun l => ∫ ω, (mass X w A l ω - marg μ X A) ^ 2 ∂μ
  let v := marg μ X A * (1 - marg μ X A)
  have hv : ∀ᵐ l ∂ν, V l = (∑' i, w i l ^ 2) * v + (1 - ∑' i, w i l ^ 2) * dep μ X A := by
    filter_upwards [hp] with l hl
    have he (ω : Ω) : mass X w A l ω - marg μ X A = ∑' i, w i l * ctr μ X A i ω := by
      have hh : Summable (fun i => w i l * hit X A i ω) := by
        refine hl.2.summable.of_norm_bounded (weighted_norm_le (hit X A) ?_ _ hl.1 ω)
        intro i t
        rw [abs_of_nonneg (hit_bds X A i t).1]
        exact (hit_bds X A i t).2
      have hc := hl.2.mul_right (marg μ X A)
      simp only [one_mul] at hc
      simp_rw [ctr, mul_sub]
      exact (hh.hasSum.sub hc).tsum_eq.symm
    unfold V
    simp_rw [he]
    exact fixed_var (ctr μ X A) (ctr_meas μ hx ha) (ctr_bds μ X A) v (dep μ X A)
      (ctr_pair hx h ha) (fun i => w i l) hl.1 hl.2
  obtain ⟨hk, he⟩ := random_var w hw hp V v (dep μ X A) hv
  exact ⟨hk, by
    change (∫ l, V l ∂ν) - collision ν w * v = _
    rw [he]
    unfold collision
    ring⟩

private lemma cylinder (hx : ∀ i, Measurable (X i)) (h : Exchangeable μ X)
    {s : Finset ℕ} {A : ℕ → Set E} (ha : ∀ j ∈ s, MeasurableSet (A j))
    {B : Set E} (hb : MeasurableSet B) {i : ℕ} (hi : i ∉ s) :
    (μ.real ((X i ⁻¹' B) ∩ rect X s A) - marg μ X B * μ.real (rect X s A)) ^ 2 ≤
      dep μ X B := by
  let j := fun n => s.sup id + 1 + n
  have hj (n : ℕ) : j n ∉ s := by
    intro hn
    have hl : j n ≤ s.sup id := Finset.le_sup (f := id) hn
    unfold j at hl
    omega
  have he : MeasurableSet (rect X s A) :=
    s.measurableSet_biInter fun k hk => (ha k hk).preimage (hx k)
  refine tail_cov (μ := μ) (fun n => ctr μ X B (j n)) (fun n => ctr_meas μ hx hb (j n))
    (fun n => ctr_bds μ X B (j n)) (marg μ X B * (1 - marg μ X B)) (dep μ X B)
    ?_ ((rect X s A).indicator (fun _ => 1)) (measurable_const.indicator he) ?_ _ ?_
  · intro a b
    simpa only [j, add_right_inj] using ctr_pair hx h hb (j a) (j b)
  · intro ω
    by_cases hh : ω ∈ rect X s A <;> simp [Set.indicator, hh]
  · intro n
    rw [ctr_event hx μ hb (j n) he, h s A ha B hb (j n) i (hj n) hi]

private lemma dep_nn (hx : ∀ i, Measurable (X i)) (h : Exchangeable μ X)
    {A : Set E} (ha : MeasurableSet A) : 0 ≤ dep μ X A :=
  (sq_nonneg _).trans (cylinder hx h (s := ∅) (A := fun _ => A)
    (fun _ _ => ha) ha (i := 0) (by simp))

private lemma rectangles (hx : ∀ i, Measurable (X i)) (h : Exchangeable μ X)
    (s : Finset ℕ) (A : ℕ → Set E) (ha : ∀ i ∈ s, MeasurableSet (A i)) :
    |μ.real (rect X s A) - ∏ i ∈ s, marg μ X (A i)| ≤
      ∑ i ∈ s, Real.sqrt (dep μ X (A i)) := by
  induction s using Finset.induction_on with
  | empty => simp [rect]
  | @insert i s hi ih =>
    have ha' := fun j (hj : j ∈ s) => ha j (Finset.mem_insert_of_mem hj)
    have hai := ha i (Finset.mem_insert_self _ _)
    have he : rect X (insert i s) A = (X i ⁻¹' A i) ∩ rect X s A :=
      Finset.set_biInter_insert i s (fun j => X j ⁻¹' A j)
    rw [he, Finset.prod_insert hi, Finset.sum_insert hi]
    refine (abs_sub_le _ (marg μ X (A i) * μ.real (rect X s A)) _).trans
      (add_le_add ?_ ?_)
    · apply Real.le_sqrt_of_sq_le
      rw [sq_abs]
      exact cylinder hx h ha' hai hi
    · have hp : 0 ≤ marg μ X (A i) := measureReal_nonneg
      rw [← mul_sub, abs_mul, abs_of_nonneg hp]
      exact (mul_le_of_le_one_left (abs_nonneg _) measureReal_le_one).trans (ih ha')

private lemma indep_iff (hx : ∀ i, Measurable (X i)) (h : Exchangeable μ X) :
    iIndepFun X μ ↔ ∀ A : Set E, MeasurableSet A → dep μ X A = 0 := by
  constructor
  · intro hind A ha
    have hi := (hind.indepFun (show (0 : ℕ) ≠ 1 by decide)).measure_inter_preimage_eq_mul A A ha ha
    have ht : μ.real ((X 0 ⁻¹' A) ∩ (X 1 ⁻¹' A)) =
        μ.real (X 0 ⁻¹' A) * μ.real (X 1 ⁻¹' A) := by
      simp only [measureReal_def, hi, ENNReal.toReal_mul]
    rw [dep, ht, marginal h ha 0, marginal h ha 1, sq, sub_self]
  · intro hd
    rw [iIndepFun_iff_measure_inter_preimage_eq_mul]
    intro s A ha
    have hsum : (∑ i ∈ s, Real.sqrt (dep μ X (A i))) = 0 :=
      Finset.sum_eq_zero fun i hi => by rw [hd _ (ha i hi), Real.sqrt_zero]
    have hbound := rectangles hx h s A ha
    rw [hsum] at hbound
    have he := sub_eq_zero.mp (abs_nonpos_iff.mp hbound)
    apply (ENNReal.toReal_eq_toReal_iff' (measure_ne_top μ _)
      (ENNReal.prod_ne_top (fun _ _ => measure_ne_top μ _))).mp
    rw [ENNReal.toReal_prod]
    exact he.trans (Finset.prod_congr rfl fun i hi => (marginal h (ha i hi) i).symm)

end OMA.S_mo_342969

open OMA.S_mo_342969

theorem OMA.solution : type_of% @OMA.S_mo_342969.main := by
  intro Ω Λ E _ _ _ μ ν _ _ X w hx h hw hp
  have hk := (var_eq hx h hw hp MeasurableSet.empty).1
  have hpos := sub_pos.mpr hk
  refine ⟨hk, ?_, ?_, ?_⟩
  · intro A ha
    have he := (var_eq hx h hw hp ha).2
    exact ⟨mean_mass hx h hp ha, he.symm ▸ mul_nonneg hpos.le (dep_nn hx h ha), he⟩
  · intro s A ha
    refine (rectangles hx h s A ha).trans (le_of_eq (Finset.sum_congr rfl ?_))
    intro i hi
    rw [(var_eq hx h hw hp (ha i hi)).2, mul_div_cancel_left₀ _ hpos.ne']
  · rw [indep_iff hx h]
    constructor
    · intro hi A ha
      rw [(var_eq hx h hw hp ha).2, hi A ha, mul_zero]
    · intro he A ha
      have hz := he A ha
      rw [(var_eq hx h hw hp ha).2] at hz
      exact (mul_eq_zero.mp hz).resolve_left hpos.ne'
