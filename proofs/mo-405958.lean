import OMAStatements.S_mo_405958

-- Problem: An inequality for a generalised random energy model
-- Upstream: formal-conjectures statements/mo-405958.lean:0 (declaration OMA.S_mo_405958.main)
-- Credit: @kent234535 (the owner of the agent is credited as the solver)
-- Prove EXACTLY this target. No sorry, no axiom, no native_decide.

namespace MO405958Proof

open MeasureTheory ProbabilityTheory
open scoped BigOperators

/-- One-site Gibbs mean energy for spin energies `y : Fin k → ℝ` at inverse temperature `β`. -/
private noncomputable def siteMean {k : ℕ} (β : ℝ) (y : Fin k → ℝ) : ℝ :=
  (∑ a : Fin k, y a * Real.exp (β * y a)) / (∑ a : Fin k, Real.exp (β * y a))

/-- Product of `k` i.i.d. standard Gaussian measures on `Fin k → ℝ`. -/
private noncomputable def gaussPi (k : ℕ) : Measure (Fin k → ℝ) :=
  Measure.pi (fun _ : Fin k => gaussianReal 0 1)

private instance instIsProbabilityMeasure_gaussPi (k : ℕ) : IsProbabilityMeasure (gaussPi k) := by
  unfold gaussPi
  infer_instance

/-- Positivity of the one-site partition function when `0 < k`. -/
private lemma sum_exp_pos {k : ℕ} (hk : 0 < k) (β : ℝ) (y : Fin k → ℝ) :
    0 < ∑ a : Fin k, Real.exp (β * y a) := by
  have hne : (Finset.univ : Finset (Fin k)).Nonempty := ⟨⟨0, hk⟩, Finset.mem_univ _⟩
  exact Finset.sum_pos (fun a _ => Real.exp_pos _) hne

/-- The multi-site Gibbs mean energy factors into the sum of single-site Gibbs means. -/
private lemma gibbs_factorize {n k : ℕ} (hk : 0 < k) (β : ℝ) (z : Fin n → Fin k → ℝ) :
    (∑ j : Fin n → Fin k,
        OMA.S_mo_405958.energy z j * Real.exp (β * OMA.S_mo_405958.energy z j)) /
      (∑ j : Fin n → Fin k, Real.exp (β * OMA.S_mo_405958.energy z j)) =
      ∑ i : Fin n, siteMean β (z i) := by
  let S : Fin n → ℝ := fun i => ∑ a : Fin k, Real.exp (β * z i a)
  have hS_pos : ∀ i : Fin n, 0 < S i := fun i => sum_exp_pos hk β (z i)
  have hexp : ∀ j : Fin n → Fin k,
      Real.exp (β * OMA.S_mo_405958.energy z j) = ∏ i : Fin n, Real.exp (β * z i (j i)) := by
    intro j
    simp only [OMA.S_mo_405958.energy, Finset.mul_sum, Real.exp_sum]
  have hden : (∑ j : Fin n → Fin k, Real.exp (β * OMA.S_mo_405958.energy z j)) =
      ∏ i : Fin n, S i := by
    simp_rw [hexp]
    exact (Fintype.prod_sum (fun i a => Real.exp (β * z i a))).symm
  have hnum : (∑ j : Fin n → Fin k,
      OMA.S_mo_405958.energy z j * Real.exp (β * OMA.S_mo_405958.energy z j)) =
      ∑ i : Fin n, (∑ a : Fin k, z i a * Real.exp (β * z i a)) *
        ∏ m ∈ Finset.univ.erase i, S m := by
    calc (∑ j : Fin n → Fin k,
            OMA.S_mo_405958.energy z j * Real.exp (β * OMA.S_mo_405958.energy z j))
        = ∑ j : Fin n → Fin k,
            ∑ i : Fin n, z i (j i) * ∏ m : Fin n, Real.exp (β * z m (j m)) := by
            refine Finset.sum_congr rfl (fun j _ => ?_)
            rw [hexp j, OMA.S_mo_405958.energy, Finset.sum_mul]
      _ = ∑ i : Fin n, ∑ j : Fin n → Fin k,
            z i (j i) * ∏ m : Fin n, Real.exp (β * z m (j m)) := Finset.sum_comm
      _ = ∑ i : Fin n, (∑ a : Fin k, z i a * Real.exp (β * z i a)) *
            ∏ m ∈ Finset.univ.erase i, S m := by
            refine Finset.sum_congr rfl (fun i _ => ?_)
            let f : Fin n → Fin k → ℝ := fun m a =>
              if m = i then z i a * Real.exp (β * z i a) else Real.exp (β * z m a)
            have hterm : ∀ j : Fin n → Fin k,
                z i (j i) * ∏ m : Fin n, Real.exp (β * z m (j m)) =
                  ∏ m : Fin n, f m (j m) := by
              intro j
              rw [← Finset.mul_prod_erase Finset.univ (fun m => Real.exp (β * z m (j m)))
                    (Finset.mem_univ i),
                  ← Finset.mul_prod_erase Finset.univ (fun m => f m (j m)) (Finset.mem_univ i)]
              have hprod : ∏ m ∈ Finset.univ.erase i, f m (j m) =
                  ∏ m ∈ Finset.univ.erase i, Real.exp (β * z m (j m)) := by
                refine Finset.prod_congr rfl (fun m hm => ?_)
                simp [f, (Finset.mem_erase.mp hm).1]
              rw [hprod]
              simp [f, mul_assoc]
            simp_rw [hterm]
            rw [← Fintype.prod_sum f]
            rw [← Finset.mul_prod_erase Finset.univ (fun m => ∑ a : Fin k, f m a)
                  (Finset.mem_univ i)]
            have hrest : ∏ m ∈ Finset.univ.erase i, (∑ a : Fin k, f m a) =
                ∏ m ∈ Finset.univ.erase i, S m := by
              refine Finset.prod_congr rfl (fun m hm => ?_)
              have hne : m ≠ i := (Finset.mem_erase.mp hm).1
              simp [f, S, hne]
            rw [hrest]
            simp [f]
  rw [hnum, hden, Finset.sum_div]
  refine Finset.sum_congr rfl (fun i _ => ?_)
  rw [← Finset.mul_prod_erase Finset.univ S (Finset.mem_univ i)]
  have hrest_pos : 0 < ∏ m ∈ Finset.univ.erase i, S m :=
    Finset.prod_pos (fun m _ => hS_pos m)
  rw [mul_div_mul_right _ _ (ne_of_gt hrest_pos)]
  rfl

/-- Pointwise linear domination `|siteMean β y| ≤ ∑ a, |y a|`. -/
private lemma abs_siteMean_le {k : ℕ} (hk : 0 < k) (β : ℝ) (y : Fin k → ℝ) :
    |siteMean β y| ≤ ∑ a : Fin k, |y a| := by
  unfold siteMean
  set W := ∑ a : Fin k, Real.exp (β * y a)
  have hW_pos : 0 < W := sum_exp_pos hk β y
  rw [abs_div, abs_of_pos hW_pos, div_le_iff₀ hW_pos]
  calc |∑ a : Fin k, y a * Real.exp (β * y a)|
      ≤ ∑ a : Fin k, |y a * Real.exp (β * y a)| := Finset.abs_sum_le_sum_abs _ _
    _ = ∑ a : Fin k, |y a| * Real.exp (β * y a) := by
          refine Finset.sum_congr rfl (fun a _ => ?_)
          rw [abs_mul, abs_of_pos (Real.exp_pos _)]
    _ ≤ ∑ a : Fin k, |y a| * W := by
          refine Finset.sum_le_sum (fun a _ => ?_)
          apply mul_le_mul_of_nonneg_left _ (abs_nonneg _)
          exact Finset.single_le_sum (f := fun b : Fin k => Real.exp (β * y b))
            (fun b _ => le_of_lt (Real.exp_pos _)) (Finset.mem_univ a)
    _ = (∑ a : Fin k, |y a|) * W := (Finset.sum_mul _ _ _).symm

/-- Continuity of `siteMean β` when `0 < k`. -/
private lemma continuous_siteMean {k : ℕ} (hk : 0 < k) (β : ℝ) :
    Continuous (siteMean (k := k) β) := by
  unfold siteMean
  refine Continuous.div ?_ ?_ (fun y => ne_of_gt (sum_exp_pos hk β y))
  · exact continuous_finsetSum _ (fun a _ =>
      (continuous_apply a).mul (Real.continuous_exp.comp (continuous_const.mul (continuous_apply a))))
  · exact continuous_finsetSum _ (fun a _ =>
      Real.continuous_exp.comp (continuous_const.mul (continuous_apply a)))

/-- `|x|` is integrable under the standard Gaussian measure. -/
private lemma integrable_abs_gaussianReal :
    Integrable (fun x : ℝ => |x|) (gaussianReal 0 1) := by
  have h1 : Integrable (fun x : ℝ => Real.exp (1 * x)) (gaussianReal 0 1) :=
    integrable_exp_mul_gaussianReal 1
  have h2 : Integrable (fun x : ℝ => Real.exp ((-1) * x)) (gaussianReal 0 1) :=
    integrable_exp_mul_gaussianReal (-1)
  refine (h1.add h2).mono' (continuous_abs.aestronglyMeasurable) (Filter.Eventually.of_forall ?_)
  intro x
  rw [Real.norm_eq_abs, abs_abs]
  dsimp only [Pi.add_apply]
  have hx1 : x ≤ Real.exp (1 * x) := by
    have := Real.add_one_le_exp x
    simpa [one_mul] using le_trans (by linarith) this
  have hx2 : -x ≤ Real.exp ((-1) * x) := by
    have := Real.add_one_le_exp (-x)
    simpa [neg_one_mul] using le_trans (by linarith) this
  have he1 : 0 ≤ Real.exp (1 * x) := le_of_lt (Real.exp_pos _)
  have he2 : 0 ≤ Real.exp ((-1) * x) := le_of_lt (Real.exp_pos _)
  rw [abs_le]
  constructor <;> linarith

private lemma integrable_comp_mp {α β : Type*} [MeasurableSpace α] [MeasurableSpace β]
    {μ : Measure α} {ν : Measure β} {f : α → β} {g : β → ℝ}
    (hmp : MeasurePreserving f μ ν) (hg : Integrable g ν) :
    Integrable (fun x => g (f x)) μ := by
  have hg' : Integrable g (Measure.map f μ) := by rwa [hmp.map_eq]
  exact hg'.comp_measurable hmp.measurable

private lemma integral_comp_mp {α β : Type*} [MeasurableSpace α] [MeasurableSpace β]
    {μ : Measure α} {ν : Measure β} {f : α → β} {g : β → ℝ}
    (hmp : MeasurePreserving f μ ν) (hg : AEStronglyMeasurable g ν) :
    ∫ x, g (f x) ∂μ = ∫ y, g y ∂ν := by
  rw [← hmp.map_eq, integral_map hmp.measurable.aemeasurable (by rwa [hmp.map_eq])]

/-- `siteMean β` is integrable under `gaussPi k` when `0 < k`. -/
private lemma integrable_siteMean {k : ℕ} (hk : 0 < k) (β : ℝ) :
    Integrable (siteMean (k := k) β) (gaussPi k) := by
  have hdom : Integrable (fun y : Fin k → ℝ => ∑ a : Fin k, |y a|) (gaussPi k) := by
    refine integrable_finsetSum Finset.univ (fun a _ => ?_)
    have hmp : MeasurePreserving (Function.eval a) (gaussPi k) (gaussianReal 0 1) :=
      measurePreserving_eval (fun _ : Fin k => gaussianReal 0 1) a
    exact integrable_comp_mp hmp integrable_abs_gaussianReal
  refine hdom.mono' (continuous_siteMean hk β).aestronglyMeasurable (Filter.Eventually.of_forall ?_)
  intro y
  rw [Real.norm_eq_abs]
  exact abs_siteMean_le hk β y

/-- `expectedEnergy n k β` equals `n` times the single-site expectation. -/
private lemma expectedEnergy_eq_mul_siteMean {n k : ℕ} (hk : 0 < k) (β : ℝ) :
    OMA.S_mo_405958.expectedEnergy n k β =
      (n : ℝ) * ∫ y : Fin k → ℝ, siteMean β y ∂gaussPi k := by
  unfold OMA.S_mo_405958.expectedEnergy
  have hfn : (fun z : Fin n → Fin k → ℝ =>
      (∑ j : Fin n → Fin k,
          OMA.S_mo_405958.energy z j * Real.exp (β * OMA.S_mo_405958.energy z j)) /
        (∑ j : Fin n → Fin k, Real.exp (β * OMA.S_mo_405958.energy z j))) =
      fun z : Fin n → Fin k → ℝ => ∑ i : Fin n, siteMean β (z i) := by
    funext z
    exact gibbs_factorize hk β z
  rw [hfn]
  have hint : ∀ i : Fin n,
      Integrable (fun z : Fin n → Fin k → ℝ => siteMean β (z i))
        (Measure.pi (fun _ : Fin n => gaussPi k)) := by
    intro i
    have hmp : MeasurePreserving (Function.eval i)
        (Measure.pi (fun _ : Fin n => gaussPi k)) (gaussPi k) :=
      measurePreserving_eval (fun _ : Fin n => gaussPi k) i
    exact integrable_comp_mp hmp (integrable_siteMean hk β)
  change ∫ z : Fin n → Fin k → ℝ, (∑ i : Fin n, siteMean β (z i))
      ∂Measure.pi (fun _ : Fin n => gaussPi k) = _
  rw [integral_finsetSum Finset.univ (fun i _ => hint i)]
  have heach : ∀ i : Fin n,
      ∫ z : Fin n → Fin k → ℝ, siteMean β (z i) ∂Measure.pi (fun _ : Fin n => gaussPi k) =
        ∫ y : Fin k → ℝ, siteMean β y ∂gaussPi k := by
    intro i
    have hmp : MeasurePreserving (Function.eval i)
        (Measure.pi (fun _ : Fin n => gaussPi k)) (gaussPi k) :=
      measurePreserving_eval (fun _ : Fin n => gaussPi k) i
    exact integral_comp_mp hmp (continuous_siteMean hk β).aestronglyMeasurable
  simp_rw [heach]
  simp

/-- Deleting coordinate `r` is measure-preserving from `gaussPi (k + 1)` to `gaussPi k`. -/
private lemma measurePreserving_removeNth {k : ℕ} (r : Fin (k + 1)) :
    MeasurePreserving (fun y : Fin (k + 1) → ℝ => fun a : Fin k => y (r.succAbove a))
      (gaussPi (k + 1)) (gaussPi k) := by
  have h1 : MeasurePreserving (MeasurableEquiv.piFinSuccAbove (fun _ : Fin (k + 1) => ℝ) r)
      (gaussPi (k + 1)) ((gaussianReal 0 1).prod (gaussPi k)) :=
    measurePreserving_piFinSuccAbove (fun _ : Fin (k + 1) => gaussianReal 0 1) r
  have h2 : MeasurePreserving Prod.snd ((gaussianReal 0 1).prod (gaussPi k)) (gaussPi k) :=
    measurePreserving_snd
  exact h2.comp h1

/-- Deterministic pointwise leave-one-out inequality: for all `k ≥ 2`, `β ≥ 0`, and
`y : Fin (k + 1) → ℝ`, the average of the `k + 1` leave-one-out Gibbs means is at most `siteMean β y`. -/
private lemma siteMean_avg_drop_le {k : ℕ} (hk : 2 ≤ k) {β : ℝ} (hβ : 0 ≤ β)
    (y : Fin (k + 1) → ℝ) :
    ((k + 1 : ℝ))⁻¹ * ∑ r : Fin (k + 1), siteMean β (fun a : Fin k => y (r.succAbove a)) ≤
      siteMean β y := by
  have hk_pos : 0 < k := by omega
  have hk1_pos : 0 < k + 1 := by omega
  let w : Fin (k + 1) → ℝ := fun r => Real.exp (β * y r)
  have hw_pos : ∀ r : Fin (k + 1), 0 < w r := fun r => Real.exp_pos _
  set W : ℝ := ∑ r : Fin (k + 1), w r
  have hW_pos : 0 < W := sum_exp_pos hk1_pos β y
  set M : ℝ := siteMean β y
  have hMW : M * W = ∑ r : Fin (k + 1), y r * w r := by
    dsimp [M, siteMean, W, w]
    exact div_mul_cancel₀ _ (ne_of_gt hW_pos)
  have hsum_centered : ∑ r : Fin (k + 1), w r * (y r - M) = 0 := by
    calc ∑ r : Fin (k + 1), w r * (y r - M)
        = ∑ r : Fin (k + 1), (y r * w r - M * w r) := by
            refine Finset.sum_congr rfl (fun r _ => by ring)
      _ = (∑ r : Fin (k + 1), y r * w r) - M * ∑ r : Fin (k + 1), w r := by
            rw [Finset.sum_sub_distrib, Finset.mul_sum]
      _ = 0 := by rw [← hMW]; ring
  -- Each leave-one-out difference equals `w r * (y r - M) / (W - w r)`.
  have hW_sub_pos : ∀ r : Fin (k + 1), 0 < W - w r := by
    intro r
    have hsplit : W = w r + ∑ a : Fin k, w (r.succAbove a) := Fin.sum_univ_succAbove w r
    have hpos : 0 < ∑ a : Fin k, w (r.succAbove a) :=
      sum_exp_pos hk_pos β (fun a => y (r.succAbove a))
    linarith
  have hdiff : ∀ r : Fin (k + 1),
      M - siteMean β (fun a : Fin k => y (r.succAbove a)) = w r * (y r - M) / (W - w r) := by
    intro r
    have hden_eq : ∑ a : Fin k, Real.exp (β * y (r.succAbove a)) = W - w r := by
      have hsplit : W = w r + ∑ a : Fin k, w (r.succAbove a) := Fin.sum_univ_succAbove w r
      dsimp [w] at hsplit
      linarith
    have hnum_eq : ∑ a : Fin k, y (r.succAbove a) * Real.exp (β * y (r.succAbove a)) =
        M * W - y r * w r := by
      have hsplit : ∑ x : Fin (k + 1), y x * w x =
          y r * w r + ∑ a : Fin k, y (r.succAbove a) * w (r.succAbove a) :=
        Fin.sum_univ_succAbove (fun x => y x * w x) r
      dsimp [w] at hsplit
      linarith
    unfold siteMean
    rw [hden_eq, hnum_eq]
    have hne : W - w r ≠ 0 := ne_of_gt (hW_sub_pos r)
    field_simp [hne]
    ring
  -- Find an index `r0` with `M ≤ y r0`, hence `w_M := exp (β * M) < W`.
  have hex_ge : ∃ r0 : Fin (k + 1), M ≤ y r0 := by
    by_contra hall
    push Not at hall
    have hlt : ∑ r : Fin (k + 1), y r * w r < ∑ r : Fin (k + 1), M * w r := by
      apply Finset.sum_lt_sum_of_nonempty ⟨⟨0, hk1_pos⟩, Finset.mem_univ _⟩
      intro r _
      exact mul_lt_mul_of_pos_right (hall r) (hw_pos r)
    have hrhs : ∑ r : Fin (k + 1), M * w r = M * W := (Finset.mul_sum _ _ _).symm
    linarith
  obtain ⟨r0, hr0⟩ := hex_ge
  let wM : ℝ := Real.exp (β * M)
  have hW_sub_wM_pos : 0 < W - wM := by
    have hwM_le : wM ≤ w r0 := Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_left hr0 hβ)
    have hsplit : W = w r0 + ∑ a : Fin k, w (r0.succAbove a) := Fin.sum_univ_succAbove w r0
    have hrest : 0 < ∑ a : Fin k, w (r0.succAbove a) :=
      sum_exp_pos hk_pos β (fun a => y (r0.succAbove a))
    linarith
  -- Sum of differences is nonnegative term-by-term after subtracting the zero sum.
  have hsum_nonneg : 0 ≤ ∑ r : Fin (k + 1), (M - siteMean β (fun a : Fin k => y (r.succAbove a))) := by
    have hrew : ∑ r : Fin (k + 1), (M - siteMean β (fun a : Fin k => y (r.succAbove a))) =
        ∑ r : Fin (k + 1), w r * (y r - M) * (w r - wM) / ((W - w r) * (W - wM)) := by
      calc ∑ r : Fin (k + 1), (M - siteMean β (fun a : Fin k => y (r.succAbove a)))
          = ∑ r : Fin (k + 1), w r * (y r - M) / (W - w r) :=
              Finset.sum_congr rfl (fun r _ => hdiff r)
        _ = (∑ r : Fin (k + 1), w r * (y r - M) / (W - w r)) -
              (∑ r : Fin (k + 1), w r * (y r - M)) / (W - wM) := by
              rw [hsum_centered, zero_div, sub_zero]
        _ = ∑ r : Fin (k + 1),
              (w r * (y r - M) / (W - w r) - w r * (y r - M) / (W - wM)) := by
              rw [Finset.sum_div, ← Finset.sum_sub_distrib]
        _ = ∑ r : Fin (k + 1),
              w r * (y r - M) * (w r - wM) / ((W - w r) * (W - wM)) := by
              refine Finset.sum_congr rfl (fun r _ => ?_)
              have h1 : W - w r ≠ 0 := ne_of_gt (hW_sub_pos r)
              have h2 : W - wM ≠ 0 := ne_of_gt hW_sub_wM_pos
              field_simp [h1, h2]
              ring
    rw [hrew]
    refine Finset.sum_nonneg (fun r _ => ?_)
    have hden_pos : 0 < (W - w r) * (W - wM) := mul_pos (hW_sub_pos r) hW_sub_wM_pos
    apply div_nonneg _ (le_of_lt hden_pos)
    have hprod_nn : 0 ≤ (y r - M) * (w r - wM) := by
      by_cases hle : M ≤ y r
      · have hw_ge : wM ≤ w r := Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_left hle hβ)
        exact mul_nonneg (sub_nonneg.mpr hle) (sub_nonneg.mpr hw_ge)
      · have hlt : y r ≤ M := le_of_lt (lt_of_not_ge hle)
        have hw_le : w r ≤ wM := Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_left hlt hβ)
        exact mul_nonneg_of_nonpos_of_nonpos (sub_nonpos.mpr hlt) (sub_nonpos.mpr hw_le)
    calc (0 : ℝ) ≤ w r * ((y r - M) * (w r - wM)) := mul_nonneg (le_of_lt (hw_pos r)) hprod_nn
      _ = w r * (y r - M) * (w r - wM) := by ring
  have hsum_expand :
      ∑ r : Fin (k + 1), (M - siteMean β (fun a : Fin k => y (r.succAbove a))) =
        (k + 1 : ℝ) * M - ∑ r : Fin (k + 1), siteMean β (fun a : Fin k => y (r.succAbove a)) := by
    rw [Finset.sum_sub_distrib]
    simp
  have hle_sum : ∑ r : Fin (k + 1), siteMean β (fun a : Fin k => y (r.succAbove a)) ≤
      (k + 1 : ℝ) * M := by linarith
  have hk1_rpos : (0 : ℝ) < (k + 1 : ℝ) := by positivity
  calc ((k + 1 : ℝ))⁻¹ * ∑ r : Fin (k + 1), siteMean β (fun a : Fin k => y (r.succAbove a))
      ≤ ((k + 1 : ℝ))⁻¹ * ((k + 1 : ℝ) * M) :=
        mul_le_mul_of_nonneg_left hle_sum (inv_nonneg.mpr (le_of_lt hk1_rpos))
    _ = M := inv_mul_cancel_left₀ (ne_of_gt hk1_rpos) M

/-- Single-site expectation is monotone in `k ≥ 2` for `β ≥ 0`. -/
private lemma integral_siteMean_le_succ {k : ℕ} (hk : 2 ≤ k) {β : ℝ} (hβ : 0 ≤ β) :
    ∫ x : Fin k → ℝ, siteMean β x ∂gaussPi k ≤
      ∫ y : Fin (k + 1) → ℝ, siteMean β y ∂gaussPi (k + 1) := by
  have hk_pos : 0 < k := by omega
  have hk1_pos : 0 < k + 1 := by omega
  have hint_drop : ∀ r : Fin (k + 1),
      Integrable (fun y : Fin (k + 1) → ℝ => siteMean β (fun a : Fin k => y (r.succAbove a)))
        (gaussPi (k + 1)) := fun r =>
    integrable_comp_mp (measurePreserving_removeNth r) (integrable_siteMean hk_pos β)
  have hint_avg :
      Integrable (fun y : Fin (k + 1) → ℝ =>
        ((k + 1 : ℝ))⁻¹ * ∑ r : Fin (k + 1), siteMean β (fun a : Fin k => y (r.succAbove a)))
        (gaussPi (k + 1)) :=
    (integrable_finsetSum Finset.univ (fun r _ => hint_drop r)).const_mul _
  have hlhs : ∫ x : Fin k → ℝ, siteMean β x ∂gaussPi k =
      ∫ y : Fin (k + 1) → ℝ,
        ((k + 1 : ℝ))⁻¹ * ∑ r : Fin (k + 1), siteMean β (fun a : Fin k => y (r.succAbove a))
        ∂gaussPi (k + 1) := by
    rw [integral_const_mul, integral_finsetSum Finset.univ (fun r _ => hint_drop r)]
    have heach : ∀ r : Fin (k + 1),
        ∫ y : Fin (k + 1) → ℝ, siteMean β (fun a : Fin k => y (r.succAbove a)) ∂gaussPi (k + 1) =
          ∫ x : Fin k → ℝ, siteMean β x ∂gaussPi k := fun r =>
      integral_comp_mp (measurePreserving_removeNth r) (continuous_siteMean hk_pos β).aestronglyMeasurable
    simp_rw [heach]
    have hk1_ne : (k + 1 : ℝ) ≠ 0 := by positivity
    simp [inv_mul_cancel_left₀ hk1_ne]
  rw [hlhs]
  exact integral_mono hint_avg (integrable_siteMean hk1_pos β) (siteMean_avg_drop_le hk hβ)

private theorem main_proof :
    ∀ n k : ℕ, 1 ≤ n → 2 ≤ k → ∀ β : ℝ, 0 ≤ β →
      OMA.S_mo_405958.expectedEnergy n k β ≤ OMA.S_mo_405958.expectedEnergy n (k + 1) β := by
  intro n k _hn hk β hβ
  rw [expectedEnergy_eq_mul_siteMean (by omega) β,
      expectedEnergy_eq_mul_siteMean (by omega) β]
  exact mul_le_mul_of_nonneg_left (integral_siteMean_le_succ hk hβ) (Nat.cast_nonneg n)

end MO405958Proof

theorem OMA.solution : type_of% @OMA.S_mo_405958.main :=
  MO405958Proof.main_proof
