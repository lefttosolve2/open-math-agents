import OMAStatements.S_mo_245300
import Mathlib.Algebra.Order.Chebyshev
import Mathlib.MeasureTheory.Integral.IntegrableOn
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

namespace OMA.S_mo_245300

open MeasureTheory ProbabilityTheory Set Finset
open scoped BigOperators

variable {Ω : Type*} [MeasurableSpace Ω]
variable {μ : Measure Ω} [IsProbabilityMeasure μ]
variable {X : ℕ → Ω → ℝ} {n : ℕ}

private noncomputable def empirical (X : ℕ → Ω → ℝ) (n : ℕ)
    (f : ℝ → ℝ) (ω : Ω) : ℝ :=
  (∑ i : Fin n, f (X i ω)) / (n : ℝ)

private noncomputable def center (μ : Measure Ω) (X : ℕ → Ω → ℝ)
    (f : ℝ → ℝ) : ℝ :=
  ∫ ω, f (X 0 ω) ∂μ

private noncomputable def err (μ : Measure Ω) (X : ℕ → Ω → ℝ) (n : ℕ)
    (f : ℝ → ℝ) (ω : Ω) : ℝ :=
  empirical X n f ω - center μ X f

private noncomputable def ind (s : Set ℝ) : ℝ → ℝ :=
  s.indicator (fun _ => 1)

private lemma ind_measurable {s : Set ℝ} (hs : MeasurableSet s) : Measurable (ind s) :=
  measurable_const.indicator hs

private lemma ind_nonneg (s : Set ℝ) (x : ℝ) : 0 ≤ ind s x := by
  classical
  by_cases hx : x ∈ s <;> simp [ind, hx]

private lemma ind_le_one (s : Set ℝ) (x : ℝ) : ind s x ≤ 1 := by
  classical
  by_cases hx : x ∈ s <;> simp [ind, hx]

private lemma center_integrable (hX : Measurable (X 0)) {f : ℝ → ℝ}
    (hf : Measurable f) {B : ℝ} (hB : ∀ x, |f x| ≤ B) :
    Integrable (fun ω => f (X 0 ω)) μ :=
  Integrable.of_bound (hf.comp hX).aestronglyMeasurable B
    (ae_of_all _ fun ω => by simpa [Real.norm_eq_abs] using hB (X 0 ω))

private lemma bound_center (hX : Measurable (X 0)) {f : ℝ → ℝ} (hf : Measurable f)
    {B : ℝ} (hB : ∀ x, |f x| ≤ B) : |center μ X f| ≤ B := by
  have hi := center_integrable (μ := μ) hX hf hB
  calc
    |center μ X f| ≤ ∫ ω, |f (X 0 ω)| ∂μ := by
      simpa only [center, Real.norm_eq_abs] using
        (norm_integral_le_integral_norm (μ := μ) (fun ω => f (X 0 ω)))
    _ ≤ B := by
      simpa using integral_mono hi.abs (integrable_const B) (fun ω => hB (X 0 ω))

private lemma err_const (hn : 0 < n) (c : ℝ) (ω : Ω) :
    err μ X n (fun _ => c) ω = 0 := by
  have hn' : (n : ℝ) ≠ 0 := by exact_mod_cast hn.ne'
  simp [err, empirical, center, hn', mul_div_cancel_left₀]

omit [IsProbabilityMeasure μ] in
private lemma err_add {f g : ℝ → ℝ} (hf : Integrable (fun ω => f (X 0 ω)) μ)
    (hg : Integrable (fun ω => g (X 0 ω)) μ) (ω : Ω) :
    err μ X n (fun x => f x + g x) ω = err μ X n f ω + err μ X n g ω := by
  simp only [err, empirical, center, sum_add_distrib, add_div, integral_add hf hg]
  ring

omit [IsProbabilityMeasure μ] in
private lemma err_sub {f g : ℝ → ℝ} (hf : Integrable (fun ω => f (X 0 ω)) μ)
    (hg : Integrable (fun ω => g (X 0 ω)) μ) (ω : Ω) :
    err μ X n (fun x => f x - g x) ω = err μ X n f ω - err μ X n g ω := by
  simp only [err, empirical, center, sum_sub_distrib, sub_div, integral_sub hf hg]
  ring

omit [IsProbabilityMeasure μ] in
private lemma err_mul (a : ℝ) (f : ℝ → ℝ) (ω : Ω) :
    err μ X n (fun x => a * f x) ω = a * err μ X n f ω := by
  simp only [err, empirical, center, ← mul_sum, integral_const_mul]
  ring

omit [IsProbabilityMeasure μ] in
private lemma err_sum {ι : Type*} (s : Finset ι) (f : ι → ℝ → ℝ)
    (hf : ∀ j ∈ s, Integrable (fun ω => f j (X 0 ω)) μ) (ω : Ω) :
    err μ X n (fun x => ∑ j ∈ s, f j x) ω = ∑ j ∈ s, err μ X n (f j) ω := by
  simp only [err, empirical, center, sum_sub_distrib, sum_div, integral_finsetSum s hf]
  rw [sum_comm (s := Finset.univ) (t := s)]

omit [IsProbabilityMeasure μ] in
private lemma err_measurable (hX : ∀ i, Measurable (X i)) {f : ℝ → ℝ}
    (hf : Measurable f) : Measurable (err μ X n f) := by
  unfold err empirical
  exact ((Finset.measurable_sum (univ : Finset (Fin n))
    fun i _ => hf.comp (hX i)).div_const _).sub_const _

private lemma err_sq_integrable (hX : ∀ i, Measurable (X i)) {f : ℝ → ℝ}
    (hf : Measurable f) (hl : ∀ x, 0 ≤ f x) (hu : ∀ x, f x ≤ 1) :
    Integrable (fun ω => err μ X n f ω ^ 2) μ := by
  apply Integrable.of_bound ((err_measurable (μ := μ) (n := n) hX hf).pow_const 2).aestronglyMeasurable 1
  have hlo : 0 ≤ center μ X f := integral_nonneg fun ω => hl _
  have hhi : center μ X f ≤ 1 := le_trans (le_abs_self _) <|
    bound_center (hX 0) hf fun x => by simpa [abs_of_nonneg (hl x)] using hu x
  refine ae_of_all _ fun ω => ?_
  have hsample₀ : 0 ≤ empirical X n f ω := by
    exact div_nonneg (sum_nonneg fun i _ => hl _) (Nat.cast_nonneg _)
  have hsample₁ : empirical X n f ω ≤ 1 := by
    by_cases hn : n = 0
    · simp [empirical, hn]
    · have hn' : 0 < (n : ℝ) := by exact_mod_cast Nat.pos_of_ne_zero hn
      rw [empirical, div_le_iff₀ hn', one_mul]
      calc
        (∑ i : Fin n, f (X i ω)) ≤ ∑ _i : Fin n, (1 : ℝ) :=
          sum_le_sum fun i _ => hu _
        _ = n := by simp
  rw [Real.norm_eq_abs, abs_of_nonneg (sq_nonneg _)]
  have he : |err μ X n f ω| ≤ 1 := by
    rw [abs_le, err]
    constructor <;> linarith
  simpa using pow_le_pow_left₀ (abs_nonneg _) he 2

omit [IsProbabilityMeasure μ] in
private lemma integral_indicator_one_real {s : Set Ω} (hs : MeasurableSet s) :
    (∫ ω, s.indicator (fun _ => (1 : ℝ)) ω ∂μ) = (μ s).toReal := by
  classical
  have hn : 0 ≤ᵐ[μ] s.indicator (fun _ => (1 : ℝ)) := ae_of_all _ fun ω => by
    by_cases h : ω ∈ s <;> simp [h]
  rw [integral_eq_lintegral_of_nonneg_ae hn (measurable_const.indicator hs).aestronglyMeasurable]
  have heq : (fun ω => ENNReal.ofReal (s.indicator (fun _ => (1 : ℝ)) ω)) =
      s.indicator (fun _ => (1 : ENNReal)) := by
    funext ω
    by_cases h : ω ∈ s <;> simp [h]
  rw [heq]
  exact congrArg ENNReal.toReal (lintegral_indicator_one (μ := μ) hs)

/-- The squared error of an empirical probability has expectation at most the inverse
sample size. Independence cancels the mixed terms of the centered sum. -/
private lemma err_sq_expectation (hX : ∀ i, Measurable (X i))
    (hind : iIndepFun X μ) (hid : ∀ i, Measure.map (X i) μ = Measure.map (X 0) μ)
    (hn : 0 < n) {s : Set ℝ} (hs : MeasurableSet s) :
    (∫ ω, err μ X n (ind s) ω ^ 2 ∂μ) ≤ 1 / (n : ℝ) := by
  classical
  have hn' : 0 < (n : ℝ) := by exact_mod_cast hn
  let c := center μ X (ind s)
  let A (i : ℕ) := X i ⁻¹' s
  let Y (i : ℕ) (ω : Ω) := ind s (X i ω)
  let Z (i : Fin n) (ω : Ω) := Y i ω - c
  have hA (i : ℕ) : MeasurableSet (A i) := hX i hs
  have hY (i : ℕ) : Integrable (Y i) μ :=
    Integrable.of_bound ((ind_measurable hs).comp (hX i)).aestronglyMeasurable 1 <|
      ae_of_all _ fun ω => by
        change |Y i ω| ≤ 1
        rw [abs_of_nonneg (ind_nonneg _ _)]
        exact ind_le_one _ _
  have hYeq (i : ℕ) : Y i = (A i).indicator (fun _ => 1) := by
    ext ω
    by_cases hω : X i ω ∈ s <;> simp [Y, A, ind, hω]
  have hYmass (i : ℕ) : (∫ ω, Y i ω ∂μ) = (μ (A i)).toReal := by
    rw [hYeq, integral_indicator_one_real (hA i)]
  have hmass (i : ℕ) : μ (A i) = μ (A 0) := by
    change μ (X i ⁻¹' s) = μ (X 0 ⁻¹' s)
    rw [← Measure.map_apply (hX i) hs, hid i, Measure.map_apply (hX 0) hs]
  have hYcenter (i : ℕ) : (∫ ω, Y i ω ∂μ) = c := by
    change _ = ∫ ω, Y 0 ω ∂μ
    rw [hYmass, hYmass, hmass i]
  have hc₀ : 0 ≤ c := integral_nonneg fun ω => ind_nonneg _ _
  have hc₁ : c ≤ 1 := by
    rw [← hYcenter 0]
    simpa using integral_mono (hY 0) (integrable_const (1 : ℝ)) (fun ω => ind_le_one s (X 0 ω))
  have hZabs (i : Fin n) (ω : Ω) : |Z i ω| ≤ 1 := by
    have hl := ind_nonneg s (X i ω)
    have hu := ind_le_one s (X i ω)
    rw [abs_le]
    dsimp only [Z, Y]
    constructor <;> linarith
  have hZI (i : Fin n) : Integrable (Z i) μ := (hY i).sub (integrable_const _)
  have hZmul (i j : Fin n) : Integrable (fun ω => Z i ω * Z j ω) μ := by
    apply Integrable.of_bound ((hZI i).aestronglyMeasurable.mul (hZI j).aestronglyMeasurable) 1
    exact ae_of_all _ fun ω => by
      rw [Real.norm_eq_abs, Pi.mul_apply, abs_mul]
      exact mul_le_one₀ (hZabs i ω) (abs_nonneg _) (hZabs j ω)
  have hYYeq (i j : ℕ) : (fun ω => Y i ω * Y j ω) =
      (A i ∩ A j).indicator (fun _ => 1) := by
    ext ω
    by_cases hi : X i ω ∈ s <;> by_cases hj : X j ω ∈ s <;> simp [Y, A, ind, hi, hj]
  have hYYI (i j : ℕ) : Integrable (fun ω => Y i ω * Y j ω) μ := by
    rw [hYYeq]
    exact (integrable_const _).indicator ((hA _).inter (hA _))
  have hcross (i j : Fin n) (hij : i ≠ j) :
      (∫ ω, Z i ω * Z j ω ∂μ) = 0 := by
    have hne : (i : ℕ) ≠ (j : ℕ) := fun he => hij (Fin.ext he)
    have hmul : (∫ ω, Y i ω * Y j ω ∂μ) = c * c := by
      have hind' : μ (A i ∩ A j) = μ (A i) * μ (A j) :=
        (hind.indepFun hne).measure_inter_preimage_eq_mul s s hs hs
      rw [hYYeq, integral_indicator_one_real ((hA _).inter (hA _)), hind',
        ENNReal.toReal_mul, ← hYmass i, ← hYmass j, hYcenter i, hYcenter j]
    have hexpand : (fun ω => Z i ω * Z j ω) =
        fun ω => (Y i ω * Y j ω - c * Y j ω) - c * Y i ω + c * c := by
      ext ω
      dsimp [Z]
      ring
    have hsub₁ := integral_sub (hYYI i j) ((hY j).const_mul c)
    have hsub₂ := integral_sub ((hYYI i j).sub ((hY j).const_mul c)) ((hY i).const_mul c)
    have hadd := integral_add (((hYYI i j).sub ((hY j).const_mul c)).sub ((hY i).const_mul c))
      (integrable_const (c * c))
    simp only [Pi.sub_apply] at hsub₂ hadd
    rw [hexpand, hadd, hsub₂, hsub₁]
    simp [integral_const_mul, hYcenter, hmul]
  have hdiag (i : Fin n) : (∫ ω, Z i ω ^ 2 ∂μ) ≤ 1 := by
    have hi : Integrable (fun ω => Z i ω ^ 2) μ := by
      simpa only [pow_two] using hZmul i i
    simpa using integral_mono hi (integrable_const (1 : ℝ)) (fun ω => by
      simpa using pow_le_pow_left₀ (abs_nonneg _) (hZabs i ω) 2)
  have hsum : (∫ ω, (∑ i : Fin n, Z i ω) ^ 2 ∂μ) ≤ (n : ℝ) := by
    calc
      (∫ ω, (∑ i : Fin n, Z i ω) ^ 2 ∂μ) =
          ∑ i : Fin n, ∑ j : Fin n, ∫ ω, Z i ω * Z j ω ∂μ := by
        simp_rw [pow_two, sum_mul_sum]
        rw [integral_finsetSum Finset.univ (fun i _ => integrable_finsetSum _ fun j _ => hZmul i j)]
        exact sum_congr rfl fun i _ => integral_finsetSum _ fun j _ => hZmul i j
      _ = ∑ i : Fin n, ∫ ω, Z i ω ^ 2 ∂μ := by
        refine sum_congr rfl fun i _ => ?_
        rw [sum_eq_single_of_mem i (mem_univ _) (fun j _ hji => hcross i j hji.symm)]
        simp only [pow_two]
      _ ≤ (n : ℝ) := by
        simpa using sum_le_sum (s := (univ : Finset (Fin n))) fun i _ => hdiag i
  have heq (ω : Ω) : err μ X n (ind s) ω = (∑ i : Fin n, Z i ω) / (n : ℝ) := by
    simp only [err, empirical, Z, Y, c, sum_sub_distrib, sum_const, card_univ,
      Fintype.card_fin, nsmul_eq_mul]
    field_simp
  calc
    (∫ ω, err μ X n (ind s) ω ^ 2 ∂μ) =
        ((n : ℝ)⁻¹) ^ 2 * (∫ ω, (∑ i : Fin n, Z i ω) ^ 2 ∂μ) := by
      simp_rw [heq, div_eq_inv_mul, mul_pow, integral_const_mul]
    _ ≤ ((n : ℝ)⁻¹) ^ 2 * (n : ℝ) := mul_le_mul_of_nonneg_left hsum (sq_nonneg _)
    _ = _ := by field_simp

private noncomputable def grid (R h : ℝ) (j : ℕ) : ℝ := -R + h * j

private lemma grid_succ (R h : ℝ) (j : ℕ) : grid R h (j + 1) = grid R h j + h := by
  simp only [grid, Nat.cast_add, Nat.cast_one]
  ring

private lemma grid_mono (R : ℝ) {h : ℝ} (hh : 0 ≤ h) : Monotone (grid R h) := by
  intro i j hij
  unfold grid
  exact add_le_add le_rfl (mul_le_mul_of_nonneg_left (Nat.cast_le.mpr hij) hh)

private noncomputable def step (R h : ℝ) (m : ℕ) (f : ℝ → ℝ) (x : ℝ) : ℝ :=
  f (grid R h 0) + ∑ j ∈ range m,
    (f (grid R h (j + 1)) - f (grid R h j)) * ind (Ici (grid R h (j + 1))) x

private lemma threshold_prefix (a : ℕ → ℝ) (ha : Monotone a) (x : ℝ) (m : ℕ) :
    ∃ k ≤ m, ∀ j < m, a (j + 1) ≤ x ↔ j < k := by
  induction m with
  | zero => exact ⟨0, le_rfl, fun _ hj => (Nat.not_lt_zero _ hj).elim⟩
  | succ m ih =>
    by_cases hm : a (m + 1) ≤ x
    · exact ⟨m + 1, le_rfl, fun j hj => ⟨fun _ => hj,
        fun _ => (ha (by omega : j + 1 ≤ m + 1)).trans hm⟩⟩
    · obtain ⟨k, hk, hp⟩ := ih
      refine ⟨k, by omega, fun j hj => ?_⟩
      by_cases hjm : j < m
      · exact hp j hjm
      · have : j = m := by omega
        subst j
        simp [hm, Nat.not_lt_of_ge hk]

private lemma step_apply (R : ℝ) {h : ℝ} (hh : 0 ≤ h) (m : ℕ) (f : ℝ → ℝ) (x : ℝ) :
    ∃ k ≤ m, step R h m f x = f (grid R h k) ∧
      ∀ j < m, grid R h (j + 1) ≤ x ↔ j < k := by
  classical
  obtain ⟨k, hk, hp⟩ := threshold_prefix _ (grid_mono R hh) x m
  refine ⟨k, hk, ?_, hp⟩
  unfold step
  have hs : (∑ j ∈ range m,
      (f (grid R h (j + 1)) - f (grid R h j)) * ind (Ici (grid R h (j + 1))) x) =
      ∑ j ∈ range k, (f (grid R h (j + 1)) - f (grid R h j)) := by
    rw [← Finset.sum_subset (range_mono hk) (f := fun j =>
      (f (grid R h (j + 1)) - f (grid R h j)) * ind (Ici (grid R h (j + 1))) x)]
    · exact sum_congr rfl fun j hj => by
        have hmem := (hp j (mem_range.1 ((range_mono hk) hj))).2 (mem_range.1 hj)
        simp [ind, hmem]
    · intro j hj hjk
      have hnmem : ¬grid R h (j + 1) ≤ x :=
        fun hmem => hjk (mem_range.2 ((hp j (mem_range.1 hj)).1 hmem))
      simp [ind, hnmem]
  rw [hs]
  rw [Finset.sum_range_sub (fun j => f (grid R h j)) k]
  ring

private lemma step_measurable (R h : ℝ) (m : ℕ) (f : ℝ → ℝ) :
    Measurable (step R h m f) :=
  measurable_const.add (Finset.measurable_sum _ fun _ _ =>
    (ind_measurable measurableSet_Ici).const_mul _)

private lemma step_error {R h : ℝ} (hh : 0 ≤ h) {m : ℕ} (hend : h * (m : ℝ) = 2 * R)
    {f : ℝ → ℝ} {B : ℝ} {L : NNReal} (hf : ∀ x, |f x| ≤ B) (hLip : LipschitzWith L f)
    (x : ℝ) :
    |f x - step R h m f x| ≤ (L : ℝ) * h + 2 * B * ind {t | R < |t|} x := by
  obtain ⟨k, hk, heq, hp⟩ := step_apply R hh m f x
  have hL : 0 ≤ (L : ℝ) := L.coe_nonneg
  rw [heq]
  by_cases hx : R < |x|
  · calc
      |f x - f (grid R h k)| ≤ |f x| + |f (grid R h k)| := abs_sub _ _
      _ ≤ (L : ℝ) * h + 2 * B * ind {t | R < |t|} x := by
        simp [ind, hx]
        linarith [mul_nonneg hL hh, hf x, hf (grid R h k)]
  · have hx' : -R ≤ x ∧ x ≤ R := abs_le.1 (le_of_not_gt hx)
    have ha : grid R h k ≤ x := by
      cases k with
      | zero => simpa [grid] using hx'.1
      | succ j => exact (hp j (by omega)).2 (by omega)
    have hb : x ≤ grid R h k + h := by
      by_cases hkm : k = m
      · subst k
        have hlast : grid R h m = R := by unfold grid; linarith
        linarith [hx'.2]
      · have ht : ¬grid R h (k + 1) ≤ x :=
          fun ht => (Nat.lt_irrefl _) ((hp k (by omega)).1 ht)
        rw [grid_succ] at ht
        exact le_of_lt (lt_of_not_ge ht)
    have hdist : |x - grid R h k| ≤ h := by
      rw [abs_of_nonneg (sub_nonneg.mpr ha)]
      linarith
    have hLip' := hLip.dist_le_mul x (grid R h k)
    rw [Real.dist_eq, Real.dist_eq] at hLip'
    simpa [ind, hx] using hLip'.trans (mul_le_mul_of_nonneg_left hdist hL)


omit [MeasurableSpace Ω] in
private lemma empirical_abs_le {f g : ℝ → ℝ} (hfg : ∀ x, |f x| ≤ g x) (ω : Ω) :
    |empirical X n f ω| ≤ empirical X n g ω := by
  simp only [empirical, abs_div, abs_of_nonneg (Nat.cast_nonneg n : 0 ≤ (n : ℝ))]
  exact div_le_div_of_nonneg_right
    ((abs_sum_le_sum_abs _ _).trans (sum_le_sum fun i _ => hfg _)) (Nat.cast_nonneg _)

omit [IsProbabilityMeasure μ] in
private lemma center_abs_le {f g : ℝ → ℝ} (hf : Integrable (fun ω => f (X 0 ω)) μ)
    (hg : Integrable (fun ω => g (X 0 ω)) μ) (hfg : ∀ x, |f x| ≤ g x) :
    |center μ X f| ≤ center μ X g := by
  exact (by
    simpa only [center, Real.norm_eq_abs] using
      (norm_integral_le_integral_norm (μ := μ) (fun ω => f (X 0 ω))) :
      |center μ X f| ≤ ∫ ω, |f (X 0 ω)| ∂μ).trans
    (integral_mono hf.abs hg fun ω => hfg _)

private lemma tail_bound {R r : ℝ} (hR : 0 < R) (hr : 0 < r)
    (hX : Measurable (X 0)) (hm : Integrable (fun ω => |X 0 ω| ^ r) μ) :
    center μ X (ind {t | R < |t|}) ≤ (∫ ω, |X 0 ω| ^ r ∂μ) / R ^ r := by
  have hS : MeasurableSet {t : ℝ | R < |t|} := measurableSet_lt measurable_const continuous_abs.measurable
  have hI : Integrable (fun ω => ind {t | R < |t|} (X 0 ω)) μ :=
    center_integrable hX (ind_measurable hS) fun x => by
      rw [abs_of_nonneg (ind_nonneg _ _)]
      exact ind_le_one _ _
  rw [← integral_div]
  refine integral_mono hI (hm.div_const _) fun ω => ?_
  have hp : 0 < R ^ r := Real.rpow_pos_of_pos hR _
  by_cases hx : R < |X 0 ω|
  · simp [ind, hx]
    exact (le_div_iff₀ hp).2 (by simpa using Real.rpow_le_rpow hR.le hx.le hr.le)
  · simp [ind, hx, div_nonneg (Real.rpow_nonneg (abs_nonneg _) _) hp.le]

private lemma err_step_bound (hX : Measurable (X 0)) (hn : 0 < n) {R h B : ℝ}
    (hh : 0 ≤ h) (hB : 0 ≤ B) (hend : h * (n : ℝ) = 2 * R)
    {f : ℝ → ℝ} {L : NNReal} (hf : ∀ x, |f x| ≤ B) (hLip : LipschitzWith L f)
    (ω : Ω) :
    |err μ X n f ω| ≤
      ((L : ℝ) * h) * (∑ j ∈ range n, |err μ X n (ind (Ici (grid R h (j + 1)))) ω|) +
      2 * (L : ℝ) * h + 4 * B * center μ X (ind {t | R < |t|}) +
      2 * B * |err μ X n (ind {t | R < |t|}) ω| := by
  let T : ℝ → ℝ := ind {t | R < |t|}
  let I (j : ℕ) : ℝ → ℝ := ind (Ici (grid R h (j + 1)))
  let Δ (j : ℕ) : ℝ := f (grid R h (j + 1)) - f (grid R h j)
  let g := step R h n f
  have hL : 0 ≤ (L : ℝ) := L.coe_nonneg
  have hTI : Integrable (fun ω => T (X 0 ω)) μ := by
    apply center_integrable hX (ind_measurable (measurableSet_lt measurable_const continuous_abs.measurable))
    exact fun x => (abs_of_nonneg (ind_nonneg _ _)) ▸ ind_le_one _ _
  have hII (j : ℕ) : Integrable (fun ω => I j (X 0 ω)) μ := by
    apply center_integrable hX (ind_measurable measurableSet_Ici)
    exact fun x => (abs_of_nonneg (ind_nonneg _ _)) ▸ ind_le_one _ _
  have hΔ (j : ℕ) : |Δ j| ≤ (L : ℝ) * h := by
    have hd := hLip.dist_le_mul (grid R h (j + 1)) (grid R h j)
    rw [Real.dist_eq, Real.dist_eq] at hd
    rw [grid_succ, add_sub_cancel_left, abs_of_nonneg hh] at hd
    simpa [Δ, grid_succ] using hd
  have hfg : Integrable (fun ω => f (X 0 ω)) μ :=
    center_integrable hX hLip.continuous.measurable hf
  have hgg : Integrable (fun ω => g (X 0 ω)) μ := by
    apply center_integrable hX (step_measurable R h n f)
    intro x
    obtain ⟨k, _, hk, _⟩ := step_apply R hh n f x
    exact hk ▸ hf _
  have hb : ∀ x, |f x - g x| ≤ (L : ℝ) * h + 2 * B * T x :=
    step_error hh hend hf hLip
  have he₁ := empirical_abs_le (X := X) (n := n) hb ω
  have hfc : Integrable (fun ω => (L : ℝ) * h + 2 * B * T (X 0 ω)) μ :=
    (integrable_const ((L : ℝ) * h)).add (hTI.const_mul (2 * B))
  have he₂ := center_abs_le (f := fun x => f x - g x)
    (g := fun x => (L : ℝ) * h + 2 * B * T x) (hfg.sub hgg) hfc hb
  have hn' : (n : ℝ) ≠ 0 := by exact_mod_cast hn.ne'
  have hcalc :
      empirical X n (fun x => (L : ℝ) * h + 2 * B * T x) ω =
        (L : ℝ) * h + 2 * B * empirical X n T ω := by
    simp only [empirical, sum_add_distrib, sum_const, card_univ, Fintype.card_fin,
      nsmul_eq_mul, ← mul_sum, add_div]
    field_simp
  have hcalc' : center μ X (fun x => (L : ℝ) * h + 2 * B * T x) =
      (L : ℝ) * h + 2 * B * center μ X T := by
    simp only [center, integral_add (integrable_const _) (hTI.const_mul _), integral_const_mul]
    simp
  rw [hcalc] at he₁
  rw [hcalc'] at he₂
  have hdiff : |err μ X n f ω - err μ X n g ω| ≤
      2 * (L : ℝ) * h + 4 * B * center μ X T + 2 * B * |err μ X n T ω| := by
    rw [← err_sub hfg hgg]
    have habs := abs_sub (empirical X n (fun x => f x - g x) ω)
      (center μ X (fun x => f x - g x))
    have hT : empirical X n T ω ≤ center μ X T + |err μ X n T ω| := by
      have hs := le_abs_self (err μ X n T ω)
      change empirical X n T ω - center μ X T ≤ |err μ X n T ω| at hs
      linarith only [hs]
    have hT' := mul_le_mul_of_nonneg_left hT (show 0 ≤ 2 * B by positivity)
    exact habs.trans (by linarith only [he₁, he₂, hT'])
  have hsInt : Integrable (fun ω => ∑ j ∈ range n, Δ j * I j (X 0 ω)) μ :=
    integrable_finsetSum _ fun j _ => (hII j).const_mul _
  have hsum : err μ X n g ω = ∑ j ∈ range n, Δ j * err μ X n (I j) ω := by
    change err μ X n (fun x => f (grid R h 0) + ∑ j ∈ range n, Δ j * I j x) ω = _
    rw [err_add (integrable_const _) hsInt, err_const hn, zero_add,
      err_sum (range n) (fun j x => Δ j * I j x) (fun j _ => (hII j).const_mul _)]
    simp only [err_mul]
  have habs : |err μ X n g ω| ≤ ((L : ℝ) * h) * ∑ j ∈ range n, |err μ X n (I j) ω| := by
    rw [hsum, mul_sum]
    refine (abs_sum_le_sum_abs _ _).trans (sum_le_sum fun j _ => ?_)
    rw [abs_mul]
    exact mul_le_mul_of_nonneg_right (hΔ j) (abs_nonneg _)
  have hadd : err μ X n f ω =
      err μ X n g ω + (err μ X n f ω - err μ X n g ω) := by ring
  calc
    |err μ X n f ω| ≤ |err μ X n g ω| + |err μ X n f ω - err μ X n g ω| := by
      conv_lhs => rw [hadd]
      exact abs_add_le _ _
    _ ≤ _ := by change _ ≤ _ + _ + _ + 2 * B * |err μ X n T ω|; linarith

private lemma sampleLoss_measurable (hX : Measurable (X 0))
    {F : Set (ℝ → ℝ)} {B : ℝ} {L : NNReal}
    (hF : ∀ f ∈ F, (∀ x, |f x| ≤ B) ∧ LipschitzWith L f) (hn : 0 < n) :
    Measurable (sampleLoss μ (X 0) F n) := by
  let D (f : F) (x : Fin n → ℝ) : ℝ :=
    ((∑ i : Fin n, (f : ℝ → ℝ) (x i)) / (n : ℝ) - center μ X f) ^ 2
  have heq : sampleLoss μ (X 0) F n = fun x => ⨆ f : F, D f x := by
    funext x
    unfold sampleLoss iSup
    congr 1
    ext y
    simp [D, center]
  rw [heq]
  apply LowerSemicontinuous.measurable
  apply lowerSemicontinuous_ciSup
  · intro x
    refine ⟨(2 * B) ^ 2, forall_mem_range.mpr fun f => ?_⟩
    have hn' : 0 < (n : ℝ) := by exact_mod_cast hn
    have hb := (hF f f.property).1
    have hc := bound_center (μ := μ) hX (hF f f.property).2.continuous.measurable hb
    have he : |(∑ i : Fin n, (f : ℝ → ℝ) (x i)) / (n : ℝ)| ≤ B := by
      rw [abs_div, abs_of_pos hn', div_le_iff₀ hn']
      calc
        |∑ i : Fin n, (f : ℝ → ℝ) (x i)| ≤ ∑ i : Fin n, |(f : ℝ → ℝ) (x i)| :=
          abs_sum_le_sum_abs _ _
        _ ≤ ∑ _i : Fin n, B := sum_le_sum fun i _ => hb _
        _ = B * (n : ℝ) := by simp [mul_comm]
    have hd := (abs_sub _ _).trans (add_le_add he hc)
    simpa [D, center, two_mul] using pow_le_pow_left₀ (abs_nonneg _) hd 2
  · intro f
    apply Continuous.lowerSemicontinuous
    have hf := (hF f f.property).2.continuous
    exact (((continuous_finsetSum _ fun i _ => hf.comp (continuous_apply i)).div_const _).sub
      continuous_const).pow _

private lemma square_three (a b c : ℝ) : (a + b + c) ^ 2 ≤ 3 * (a ^ 2 + b ^ 2 + c ^ 2) := by
  nlinarith [sq_nonneg (a - b), sq_nonneg (a - c), sq_nonneg (b - c)]

/-- The bound for a fixed truncation radius and an equally spaced grid. -/
private lemma finite_bound (hX : ∀ i, Measurable (X i))
    (hind : iIndepFun X μ) (hid : ∀ i, Measure.map (X i) μ = Measure.map (X 0) μ)
    {F : Set (ℝ → ℝ)} {B : ℝ} {L : NNReal} (hB : 0 ≤ B)
    (hF : ∀ f ∈ F, (∀ x, |f x| ≤ B) ∧ LipschitzWith L f)
    {r : ℝ} (hr : 0 < r) (hm : Integrable (fun ω => |X 0 ω| ^ r) μ)
    (hn : 0 < n) {R h : ℝ} (hR : 0 < R) (hh : 0 ≤ h) (hend : h * (n : ℝ) = 2 * R) :
    (∫ ω, sampleLoss μ (X 0) F n (fun i => X i ω) ∂μ) ≤
      3 * (((L : ℝ) * h) ^ 2 * (n : ℝ) +
        (2 * (L : ℝ) * h + 4 * B * ((∫ ω, |X 0 ω| ^ r ∂μ) / R ^ r)) ^ 2 +
        (2 * B) ^ 2 / (n : ℝ)) := by
  let T : ℝ → ℝ := ind {t | R < |t|}
  let I (j : ℕ) : ℝ → ℝ := ind (Ici (grid R h (j + 1)))
  let A : ℝ := (L : ℝ) * h
  let K : ℝ := 2 * (L : ℝ) * h + 4 * B * ((∫ ω, |X 0 ω| ^ r ∂μ) / R ^ r)
  let S (ω : Ω) : ℝ := ∑ j ∈ range n, err μ X n (I j) ω ^ 2
  let U (ω : Ω) : ℝ := err μ X n T ω ^ 2
  let H (ω : Ω) : ℝ := 3 * (A ^ 2 * (n : ℝ) * S ω + K ^ 2 + (2 * B) ^ 2 * U ω)
  have hT : Measurable T := ind_measurable (measurableSet_lt measurable_const continuous_abs.measurable)
  have hI (j : ℕ) : Measurable (I j) := ind_measurable measurableSet_Ici
  have hA : 0 ≤ A := mul_nonneg L.coe_nonneg hh
  have hK : 0 ≤ K := by
    unfold K
    have hmoment : 0 ≤ ∫ ω, |X 0 ω| ^ r ∂μ :=
      integral_nonneg fun _ => Real.rpow_nonneg (abs_nonneg _) _
    have hRp : 0 < R ^ r := Real.rpow_pos_of_pos hR _
    positivity
  have pointwise (ω : Ω) (f : ℝ → ℝ) (hf : f ∈ F) : err μ X n f ω ^ 2 ≤ H ω := by
    let V : ℝ := ∑ j ∈ range n, |err μ X n (I j) ω|
    have hV : 0 ≤ V := sum_nonneg fun _ _ => abs_nonneg _
    have htail := mul_le_mul_of_nonneg_left (tail_bound hR hr (hX 0) hm)
      (show 0 ≤ 4 * B by positivity)
    have hstep := err_step_bound (μ := μ) (hX 0) hn hh hB hend (hF f hf).1 (hF f hf).2 ω
    have hstep' : |err μ X n f ω| ≤ A * V + K + 2 * B * |err μ X n T ω| := by
      change |err μ X n f ω| ≤ A * V + 2 * (L : ℝ) * h + 4 * B * center μ X T +
        2 * B * |err μ X n T ω| at hstep
      dsimp only [K]
      linarith
    have hV2 : V ^ 2 ≤ (n : ℝ) * S ω := by
      simpa [V, S, sq_abs] using
        (sq_sum_le_card_mul_sum_sq (s := range n) (f := fun j => |err μ X n (I j) ω|))
    have hV2' := mul_le_mul_of_nonneg_left hV2 (sq_nonneg A)
    calc
      err μ X n f ω ^ 2 ≤ (A * V + K + 2 * B * |err μ X n T ω|) ^ 2 := by
        simpa only [sq_abs] using pow_le_pow_left₀ (abs_nonneg _) hstep' 2
      _ ≤ 3 * ((A * V) ^ 2 + K ^ 2 + (2 * B * |err μ X n T ω|) ^ 2) := square_three _ _ _
      _ ≤ H ω := by
        simp only [H, U, mul_pow, sq_abs]
        linarith
  have hH₀ (ω : Ω) : 0 ≤ H ω := by
    have hS : 0 ≤ S ω := sum_nonneg fun _ _ => sq_nonneg _
    unfold H U
    positivity
  have hLoss (ω : Ω) : 0 ≤ sampleLoss μ (X 0) F n (fun i => X i ω) ∧
      sampleLoss μ (X 0) F n (fun i => X i ω) ≤ H ω := by
    by_cases hF' : F.Nonempty
    · have hbdd : BddAbove ((fun f => err μ X n f ω ^ 2) '' F) := by
        refine ⟨H ω, ?_⟩
        rintro _ ⟨f, hf, rfl⟩
        exact pointwise ω f hf
      obtain ⟨f, hf⟩ := hF'
      constructor
      · exact (sq_nonneg _).trans (le_csSup hbdd (mem_image_of_mem _ hf))
      · refine csSup_le (⟨_, mem_image_of_mem _ hf⟩) ?_
        rintro _ ⟨g, hg, rfl⟩
        exact pointwise ω g hg
    · have hempty : F = ∅ := not_nonempty_iff_eq_empty.mp hF'
      simp [sampleLoss, hempty, hH₀ ω]
  have hSI (j : ℕ) : Integrable (fun ω => err μ X n (I j) ω ^ 2) μ :=
    err_sq_integrable hX (hI j) (ind_nonneg _) (ind_le_one _)
  have hSint : Integrable S μ := integrable_finsetSum _ fun j _ => hSI j
  have hUint : Integrable U μ := err_sq_integrable hX hT (ind_nonneg _) (ind_le_one _)
  have hPart : Integrable (fun ω => A ^ 2 * (n : ℝ) * S ω + K ^ 2) μ :=
    (hSint.const_mul _).add (integrable_const _)
  have hHint : Integrable H μ :=
    (hPart.add (hUint.const_mul _)).const_mul _
  have hLossMeas : Measurable (fun ω => sampleLoss μ (X 0) F n (fun i => X i ω)) :=
    (sampleLoss_measurable (μ := μ) (X := X) (hX 0) hF hn).comp
      (measurable_pi_iff.mpr fun i => hX i)
  have hLossInt : Integrable (fun ω => sampleLoss μ (X 0) F n (fun i => X i ω)) μ :=
    hHint.mono' hLossMeas.aestronglyMeasurable <| ae_of_all _ fun ω => by
      rw [Real.norm_eq_abs, abs_of_nonneg (hLoss ω).1]
      exact (hLoss ω).2
  have hSint' : (∫ ω, S ω ∂μ) ≤ 1 := by
    change (∫ ω, ∑ j ∈ range n, err μ X n (I j) ω ^ 2 ∂μ) ≤ 1
    rw [integral_finsetSum (range n) (fun j _ => hSI j)]
    calc
      _ ≤ ∑ _j ∈ range n, (1 / (n : ℝ)) :=
        sum_le_sum fun j _ => err_sq_expectation hX hind hid hn measurableSet_Ici
      _ = 1 := by
        have hn' : (n : ℝ) ≠ 0 := by exact_mod_cast hn.ne'
        simp [nsmul_eq_mul, hn']
  have hUint' : (∫ ω, U ω ∂μ) ≤ 1 / (n : ℝ) :=
    err_sq_expectation hX hind hid hn (measurableSet_lt measurable_const continuous_abs.measurable)
  calc
    _ ≤ ∫ ω, H ω ∂μ := integral_mono hLossInt hHint fun ω => (hLoss ω).2
    _ = 3 * (A ^ 2 * (n : ℝ) * (∫ ω, S ω ∂μ) + K ^ 2 +
        (2 * B) ^ 2 * (∫ ω, U ω ∂μ)) := by
      unfold H
      rw [integral_const_mul, integral_add hPart (hUint.const_mul _),
        integral_add (hSint.const_mul _ : Integrable (fun ω => A ^ 2 * (n : ℝ) * S ω) μ)
          (integrable_const _)]
      simp only [integral_const_mul]
      simp
    _ ≤ _ := by
      have hs := mul_le_mul_of_nonneg_left hSint' (show 0 ≤ A ^ 2 * (n : ℝ) by positivity)
      have hu := mul_le_mul_of_nonneg_left hUint' (sq_nonneg (2 * B))
      change _ ≤ 3 * (A ^ 2 * (n : ℝ) + K ^ 2 + (2 * B) ^ 2 / (n : ℝ))
      rw [mul_one] at hs
      rw [mul_one_div] at hu
      linarith

private lemma power_balance {N r : ℝ} (hN : 1 ≤ N) (hr : 0 < r) :
    let R := N ^ (1 / (2 * (r + 1)))
    let t := N ^ (-r / (r + 1))
    0 < R ∧ R ^ 2 / N = t ∧ ((R ^ r)⁻¹) ^ 2 = t ∧ 1 / N ≤ t := by
  dsimp only
  have hN' : 0 < N := by linarith
  have hr' : r + 1 ≠ 0 := by positivity
  have h2 : (2 : ℝ) * (r + 1) ≠ 0 := by positivity
  refine ⟨Real.rpow_pos_of_pos hN' _, ?_, ?_, ?_⟩
  · calc
      (N ^ (1 / (2 * (r + 1)))) ^ 2 / N =
          N ^ (1 / (2 * (r + 1)) * 2) / N ^ (1 : ℝ) := by
        rw [← Real.rpow_natCast, ← Real.rpow_mul hN'.le, Real.rpow_one]
        norm_num
      _ = _ := by
        rw [← Real.rpow_sub hN']
        congr 1
        field_simp
        ring
  · rw [← Real.rpow_mul hN'.le, ← Real.rpow_neg hN'.le,
      ← Real.rpow_natCast, ← Real.rpow_mul hN'.le]
    congr 1
    push_cast
    field_simp
  · rw [one_div, ← Real.rpow_neg_one]
    apply Real.rpow_le_rpow_of_exponent_le hN
    apply (le_div_iff₀ (show 0 < r + 1 by positivity)).2
    linarith

private theorem proveRate : type_of% @OMA.S_mo_245300.main := by
  intro Ω _ μ _ X hX hind hid F B L hB hF r hr hm
  let M : ℝ := ∫ ω, |X 0 ω| ^ r ∂μ
  let C : ℝ := 3 * (2 * (4 * (L : ℝ)) ^ 2 + 2 * (4 * B * M) ^ 2 +
    (2 * (L : ℝ)) ^ 2 + (2 * B) ^ 2)
  refine ⟨C, by unfold C; positivity, ?_⟩
  intro n hn
  let N : ℝ := n
  let R : ℝ := N ^ (1 / (2 * (r + 1)))
  let t : ℝ := N ^ (-r / (r + 1))
  let h : ℝ := 2 * R / N
  have hN : 1 ≤ N := by
    change (1 : ℝ) ≤ (n : ℝ)
    exact_mod_cast (Nat.succ_le_of_lt hn)
  have hN' : 0 < N := by linarith
  obtain ⟨hR, hR2, htail, hNt⟩ := power_balance hN hr
  change 0 < R at hR
  change R ^ 2 / N = t at hR2
  change ((R ^ r)⁻¹) ^ 2 = t at htail
  change 1 / N ≤ t at hNt
  have hh : 0 ≤ h := by unfold h; positivity
  have hend : h * N = 2 * R := div_mul_cancel₀ _ hN'.ne'
  have hsmall : (R / N) ^ 2 ≤ t := by
    rw [← hR2, div_pow]
    apply div_le_div_of_nonneg_left (sq_nonneg _) hN'
    nlinarith
  have hA : ((L : ℝ) * h) ^ 2 * N = (2 * (L : ℝ)) ^ 2 * t := by
    rw [← hR2]
    unfold h
    field_simp
  have hK : (2 * (L : ℝ) * h + 4 * B * (M / R ^ r)) ^ 2 ≤
      (2 * (4 * (L : ℝ)) ^ 2 + 2 * (4 * B * M) ^ 2) * t := by
    have heq : 2 * (L : ℝ) * h = (4 * (L : ℝ)) * (R / N) := by
      unfold h
      ring
    have heq' : 4 * B * (M / R ^ r) = (4 * B * M) * (R ^ r)⁻¹ := by ring
    rw [heq, heq']
    calc
      (4 * (L : ℝ) * (R / N) + 4 * B * M * (R ^ r)⁻¹) ^ 2 ≤
          2 * ((4 * (L : ℝ) * (R / N)) ^ 2 + (4 * B * M * (R ^ r)⁻¹) ^ 2) := by
        nlinarith [sq_nonneg (4 * (L : ℝ) * (R / N) - 4 * B * M * (R ^ r)⁻¹)]
      _ ≤ _ := by
        simp only [mul_pow, htail]
        have hs := mul_le_mul_of_nonneg_left hsmall (sq_nonneg (4 * (L : ℝ)))
        linarith
  have hlast : (2 * B) ^ 2 / N ≤ (2 * B) ^ 2 * t := by
    simpa only [mul_one_div] using mul_le_mul_of_nonneg_left hNt (sq_nonneg (2 * B))
  have hb := finite_bound hX hind hid hB hF hr hm hn hR hh hend
  change _ ≤ 3 * (((L : ℝ) * h) ^ 2 * N +
    (2 * (L : ℝ) * h + 4 * B * (M / R ^ r)) ^ 2 + (2 * B) ^ 2 / N) at hb
  rw [hA] at hb
  change _ ≤ C * t
  unfold C
  linarith

end OMA.S_mo_245300

theorem OMA.solution : type_of% @OMA.S_mo_245300.main := OMA.S_mo_245300.proveRate
