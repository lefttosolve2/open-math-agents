import OMAStatements.S_mo_462430

open Filter MeasureTheory ProbabilityTheory
open scoped Topology ProbabilityTheory

namespace OMA.Mo462430

lemma sum_sq_le (a : ℝ) (n : ℕ) :
    (∑ k ∈ Finset.Icc 1 n, ((2 : ℝ) ^ k * a) ^ 2) ≤
      2 * ((2 : ℝ) ^ n * a) ^ 2 := by
  induction n with
  | zero => simp; positivity
  | succ n ih =>
    have hi : insert (n + 1) (Finset.Icc 1 n) = Finset.Icc 1 (n + 1) :=
      Finset.insert_Icc_right_eq_Icc_succ (Nat.succ_le_succ (Nat.zero_le n))
    have hn : n + 1 ∉ Finset.Icc 1 n := by simp
    rw [← hi, Finset.sum_insert hn]
    simp only [pow_succ (2 : ℝ) n]
    nlinarith [sq_nonneg ((2 : ℝ) ^ n * a)]

lemma ratio_not_tendsto (a : ℝ) (ha : 0 < a) :
    ¬ Tendsto (fun n : ℕ => (2 : ℝ) ^ n * a /
      Real.sqrt (∑ k ∈ Finset.Icc 1 n, ((2 : ℝ) ^ k * a) ^ 2)) atTop (𝓝 0) := by
  intro h
  have hl : ∀ᶠ n : ℕ in atTop, (1 / 2 : ℝ) ≤ (2 : ℝ) ^ n * a /
      Real.sqrt (∑ k ∈ Finset.Icc 1 n, ((2 : ℝ) ^ k * a) ^ 2) := by
    filter_upwards [eventually_ge_atTop (1 : ℕ)] with n hn
    have hx : (0 : ℝ) < 2 ^ n * a := by positivity
    have hm : n ∈ Finset.Icc (1 : ℕ) n := Finset.mem_Icc.mpr ⟨hn, le_rfl⟩
    have hsum : ((2 : ℝ) ^ n * a) ^ 2 ≤ (∑ k ∈ Finset.Icc 1 n, ((2 : ℝ) ^ k * a) ^ 2) :=
      Finset.single_le_sum (fun k _ => sq_nonneg ((2 : ℝ) ^ k * a)) hm
    have hs : 0 < Real.sqrt (∑ k ∈ Finset.Icc 1 n, ((2 : ℝ) ^ k * a) ^ 2) :=
      Real.sqrt_pos.2 ((by positivity : 0 < ((2 : ℝ) ^ n * a) ^ 2).trans_le hsum)
    have hu : Real.sqrt (∑ k ∈ Finset.Icc 1 n, ((2 : ℝ) ^ k * a) ^ 2) ≤
        2 * ((2 : ℝ) ^ n * a) := by
      refine Real.sqrt_le_iff.mpr ⟨by positivity, (sum_sq_le a n).trans ?_⟩
      nlinarith [sq_nonneg ((2 : ℝ) ^ n * a)]
    exact (le_div_iff₀ hs).mpr (by linarith)
  have hzero := ge_of_tendsto h hl
  norm_num at hzero

end OMA.Mo462430

open OMA.Mo462430

theorem OMA.disproof : ¬ (type_of% @OMA.S_mo_462430.main) := by
  intro h
  let P : Measure ℝ := volume.restrict (Set.Ioc 0 1)
  let inst : IsProbabilityMeasure P := ⟨by simp [P, Real.volume_Ioc]⟩
  let F : Filtration ℕ (inferInstance : MeasurableSpace ℝ) := ⊤
  let f : ℝ → ℝ := fun x => if x ∈ Set.Ioc 0 1 then x⁻¹ else 1
  let X : ℕ → ℝ → ℝ := fun n x => (2 : ℝ) ^ n * f x
  have hf : Measurable f := measurable_inv.ite measurableSet_Ioc measurable_const
  have hf1 (x : ℝ) : 1 ≤ f x := by
    by_cases hx : x ∈ Set.Ioc (0 : ℝ) 1
    · simpa only [f, if_pos hx] using (one_le_inv₀ hx.1).2 hx.2
    · change 1 ≤ (if x ∈ Set.Ioc 0 1 then x⁻¹ else 1)
      rw [if_neg hx]
  have hXf (n : ℕ) (x : ℝ) : f x ≤ X n x :=
    le_mul_of_one_le_left (by linarith [hf1 x]) (one_le_pow₀ (by norm_num))
  have hX1 (n : ℕ) (x : ℝ) : 1 ≤ X n x := (hf1 x).trans (hXf n x)
  have hnonint (n : ℕ) : ¬ Integrable (fun x => X n x ^ (2 + (1 : ℝ))) P := by
    intro hi
    have hi' : Integrable (fun x => X n x ^ (3 : ℕ)) P := by
      simpa only [show (2 + (1 : ℝ)) = (↑(3 : ℕ) : ℝ) by norm_num, Real.rpow_natCast] using hi
    have hinv : Integrable (fun x : ℝ => x⁻¹) P := by
      apply hi'.mono' measurable_inv.aestronglyMeasurable
      filter_upwards [ae_restrict_mem (μ := volume) (measurableSet_Ioc (a := (0 : ℝ)) (b := 1))]
        with x hx
      rw [Real.norm_eq_abs, abs_of_nonneg (inv_nonneg.mpr hx.1.le)]
      calc
        x⁻¹ = f x := (if_pos hx).symm
        _ ≤ X n x := hXf n x
        _ ≤ X n x ^ (3 : ℕ) := le_self_pow₀ (hX1 n x) (by decide)
    have hsmall : IntegrableOn (fun x : ℝ => x⁻¹) (Set.Ioo 0 1) volume :=
      (show IntegrableOn (fun x : ℝ => x⁻¹) (Set.Ioc 0 1) volume from hinv).mono_set
        Set.Ioo_subset_Ioc_self
    have hpow : IntegrableOn (fun x : ℝ => x ^ (-1 : ℝ)) (Set.Ioo 0 1) volume := by
      simpa only [Real.rpow_neg_one] using hsmall
    have := (intervalIntegral.integrableOn_Ioo_rpow_iff zero_lt_one).mp hpow
    exact (lt_irrefl _ this)
  have hadapted : Adapted F X := fun n => hf.const_mul _
  have hpos : ∀ n : ℕ, 0 < n → ∀ x : ℝ, 0 < X n x :=
    fun n _ x => zero_lt_one.trans_le (hX1 n x)
  have hmoment : ∃ ε σ : ℝ, 0 < ε ∧ 0 < σ ∧ ∀ n : ℕ, 1 ≤ n →
      P[fun x => (X n x) ^ (2 + ε) | F (n - 1)] ≤ᵐ[P] fun _ => σ := by
    refine ⟨1, 1, zero_lt_one, zero_lt_one, fun n _ => ?_⟩
    rw [condExp_of_not_integrable (hnonint n)]
    exact Eventually.of_forall fun _ => zero_le_one
  have hdiv : ∀ᵐ x ∂P, Tendsto (fun n => ∑ k ∈ Finset.Icc 1 n, (X k x) ^ 2) atTop atTop := by
    apply Eventually.of_forall
    intro x
    refine tendsto_atTop_mono (f := fun n : ℕ => (n : ℝ)) ?_ tendsto_natCast_atTop_atTop
    intro n
    calc
      (n : ℝ) = ∑ _k ∈ Finset.Icc 1 n, (1 : ℝ) := by simp
      _ ≤ ∑ k ∈ Finset.Icc 1 n, (X k x) ^ 2 :=
        Finset.sum_le_sum fun k _ => by nlinarith [hX1 k x, sq_nonneg (X k x - 1)]
  have hlim := h ℝ P F X hadapted hpos hmoment hdiv
  have hfalse : ∀ᵐ _ ∂P, False :=
    hlim.mono fun x hx => ratio_not_tendsto (f x) (zero_lt_one.trans_le (hf1 x)) hx
  exact (eventually_false_iff_eq_bot.mp hfalse ▸ (inferInstance : NeBot (ae P))).ne rfl
