import OMAStatements.S_mo_207228

open OMA.S_mo_207228
open ProbabilityTheory MeasureTheory Set Filter Function
open scoped NNReal ENNReal Topology ProbabilityTheory

namespace OMA.P_mo_207228

lemma noLimit {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
    {B : ℝ≥0 → Ω → ℝ} (hb : IsBrownianReal B P) (c : ℝ) (t : ℝ≥0) :
    ∀ᵐ ω ∂P, ∀ a : ℝ, ¬ Tendsto (fun h => quotient B c t h ω) (𝓝[>] 0) (𝓝 a) := by
  let r (n : ℕ) : ℝ≥0 := 1 / (↑n + 1)
  have hr (n : ℕ) : 0 < r n := by dsimp [r]; positivity
  have hr0 : Tendsto (fun n => (r n : ℝ)) atTop (𝓝 0) := by
    simpa [r] using (tendsto_one_div_add_atTop_nhds_zero_nat :
      Tendsto (fun n : ℕ => 1 / ((n : ℝ) + 1)) atTop (𝓝 0))
  have hs : Tendsto (fun n => r n ^ 2) atTop (𝓝[>] (0 : ℝ≥0)) := by
    refine tendsto_nhdsWithin_iff.mpr ⟨?_, Eventually.of_forall fun n => pow_pos (hr n) _⟩
    apply NNReal.tendsto_coe.mp
    simpa only [NNReal.coe_pow, NNReal.coe_zero, zero_pow (by decide : 2 ≠ 0)] using hr0.pow 2
  let Z (n : ℕ) (ω : Ω) := (r n : ℝ)⁻¹ * (B (t + r n ^ 2) ω - B t ω)
  let G := gaussianReal 0 1
  have law (n : ℕ) : HasLaw (Z n) G P := by
    have hl := (((hb.shift t).smul (pow_ne_zero 2 (hr n).ne')).toIsPreBrownianReal.hasLaw_eval 1)
    simpa [Z, G, Real.sqrt_sq (NNReal.coe_nonneg (r n))] using hl
  let C (k : ℕ) := Icc (-(r k : ℝ)) (r k : ℝ)
  let D (k N : ℕ) := ⋂ n ≥ N, Z n ⁻¹' C k
  let A (k : ℕ) := ⋃ N, D k N
  have hA (k : ℕ) : P (A k) ≤ G (C k) := by
    have hm : Monotone (D k) := by
      intro i j hij ω
      simp only [D, mem_iInter]
      exact fun h n hn => h n (hij.trans hn)
    change P (⋃ N, D k N) ≤ G (C k)
    rw [hm.measure_iUnion]
    refine iSup_le fun N => (measure_mono (iInter₂_subset N le_rfl)).trans_eq ?_
    rw [← Measure.map_apply_of_aemeasurable (law N).aemeasurable measurableSet_Icc, (law N).map_eq]
  have hC : Antitone C := by
    intro i j hij
    have h : (r j : ℝ) ≤ (r i : ℝ) := by
      simp only [r, NNReal.coe_div, NNReal.coe_one, NNReal.coe_add, NNReal.coe_natCast]
      exact one_div_le_one_div_of_le (by positivity) (by gcongr)
    exact Icc_subset_Icc (neg_le_neg h) h
  have hC0 : (⋂ k, C k) = {0} := by
    ext x
    simp only [mem_iInter, mem_singleton_iff]
    constructor
    · intro hx
      have h := ge_of_tendsto' hr0 (fun k => (hx k).2)
      have hn : Tendsto (fun k => -(r k : ℝ)) atTop (𝓝 0) := by simpa using hr0.neg
      have h' := le_of_tendsto' hn (fun k => (hx k).1)
      exact le_antisymm h h'
    · rintro rfl k
      exact ⟨by simp, NNReal.coe_nonneg _⟩
  have hz : P (⋂ k, A k) = 0 := by
    apply le_antisymm _ bot_le
    calc
      P (⋂ k, A k) ≤ ⨅ k, G (C k) :=
        le_iInf fun k => (measure_mono (iInter_subset A k)).trans (hA k)
      _ = G (⋂ k, C k) :=
        (hC.measure_iInter (fun _ => measurableSet_Icc.nullMeasurableSet)
          ⟨0, measure_ne_top _ _⟩).symm
      _ = 0 := by rw [hC0]; exact gaussianReal_absolutelyContinuous 0 one_ne_zero (by simp)
  have ha : ∀ᵐ ω ∂P, ω ∉ ⋂ k, A k := by
    rw [ae_iff]; simpa only [not_not, setOf_mem_eq] using hz
  filter_upwards [ha] with ω hω a h
  have hZ : Tendsto (fun n => Z n ω) atTop (𝓝 0) := by
    have he (n : ℕ) : Z n ω = (quotient B c t (r n ^ 2) ω - c) * (r n : ℝ) := by
      have hn : (r n : ℝ) ≠ 0 := ne_of_gt (hr n)
      simp only [Z, quotient, X, NNReal.coe_add, NNReal.coe_pow]
      field_simp
      ring
    simpa only [he, mul_zero, comp_apply] using ((h.comp hs).sub tendsto_const_nhds).mul hr0
  apply hω
  refine mem_iInter.mpr fun k => ?_
  have ev : ∀ᶠ n in atTop, Z n ω ∈ C k :=
    hZ.eventually (Icc_mem_nhds (neg_lt_zero.mpr (hr k)) (hr k))
  obtain ⟨N, hN⟩ := eventually_atTop.1 ev
  exact mem_iUnion.mpr ⟨N, mem_iInter.mpr fun n => mem_iInter.mpr fun hn => hN n hn⟩

lemma normBound {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
    {B : ℝ≥0 → Ω → ℝ} (hb : IsPreBrownianReal B P) (u : ℝ≥0) :
    (∫ ω, ‖B u ω‖ ∂P) ≤ (u : ℝ) + 1 := by
  have hs := (hb.hasLaw_eval u).hasGaussianLaw.memLp_two.integrable_sq
  have he : (∫ ω, B u ω ^ 2 ∂P) = (u : ℝ) := by
    simpa [variance_eq_integral (hb.aemeasurable u), hb.integral_eval] using
      ((hb.hasLaw_eval u).variance_eq.trans variance_id_gaussianReal)
  calc
    _ ≤ ∫ ω, (B u ω ^ 2 + 1) ∂P :=
      integral_mono (hb.integrable_eval u).norm (hs.add (integrable_const 1)) (fun ω => by
        rw [Real.norm_eq_abs]
        nlinarith [sq_nonneg (|B u ω| - 1), sq_abs (B u ω)])
    _ = _ := by rw [integral_add hs (integrable_const 1), he]; simp

lemma payoffClaim {Ω : Type*} [m : MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
    {B : ℝ≥0 → Ω → ℝ} (hb : IsPreBrownianReal B P) (c : ℝ) (t : ℝ≥0)
    (F : Filtration ℝ≥0 m) (hm : Martingale B F P) (hB : Measurable (uncurry B)) :
    Integrable (payoff B c t) P ∧ P[payoff B c t | F t] =ᵐ[P] X B c t := by
  let ν := (volume : Measure ℝ).restrict (Ioi 0)
  let u (s : ℝ) := t + s.toNNReal
  let d (s : ℝ) := c * (u s : ℝ) - c
  let e (s : ℝ) := Real.exp (-s)
  let f (s : ℝ) (ω : Ω) := e s * (B (u s) ω + d s)
  have hp : payoff B c t = fun ω => ∫ s, f s ω ∂ν := by
    funext ω
    apply integral_congr_ae
    filter_upwards with s
    dsimp [f, d, u, e, X]
    ring
  have hmeas : Measurable (uncurry f) := by
    have hu : Measurable (fun z : ℝ × Ω => (u z.1, z.2)) := by dsimp [u]; fun_prop
    have hf := hB.comp hu
    change Measurable (fun z : ℝ × Ω => B (u z.1) z.2) at hf
    change Measurable (fun z : ℝ × Ω => e z.1 * (B (u z.1) z.2 + d z.1))
    dsimp [e, d, u] at *
    fun_prop
  have h0 : Integrable e ν := integrableOn_exp_neg_Ioi 0
  have h1 : Integrable (fun s => s * e s) ν := by
    simpa [e, ν, IntegrableOn] using (integrableOn_rpow_mul_exp_neg_rpow (p := 1) (s := 1)
      (by norm_num) (by norm_num))
  have i1 : (∫ s, s * e s ∂ν) = 1 := by
    have h := Real.integral_rpow_mul_exp_neg_mul_Ioi
      (a := 2) (r := 1) (by norm_num) (by norm_num)
    norm_num [Real.Gamma_two] at h
    exact h
  have hs (s : ℝ) : Integrable (fun ω => B (u s) ω + d s) P :=
    (hm.integrable _).add (integrable_const _)
  have hi : Integrable (uncurry f) (ν.prod P) := by
    refine (integrable_prod_iff hmeas.aestronglyMeasurable).2 ⟨Eventually.of_forall fun s =>
      (hs s).const_mul (e s), ?_⟩
    let k := (t : ℝ) + 1 + |c| * ((t : ℝ) + 1)
    have hG : Integrable (fun s => k * e s + (1 + |c|) * (s * e s)) ν :=
      (h0.const_mul k).add (h1.const_mul (1 + |c|))
    refine hG.mono' hmeas.aestronglyMeasurable.norm.integral_prod_right' ?_
    filter_upwards [ae_restrict_mem measurableSet_Ioi (μ := (volume : Measure ℝ))] with s hs0
    have hs0' : 0 ≤ s := le_of_lt (show 0 < s from hs0)
    have hu : (u s : ℝ) = (t : ℝ) + s := by simp [u, Real.coe_toNNReal, hs0']
    change ‖∫ ω, ‖f s ω‖ ∂P‖ ≤ k * e s + (1 + |c|) * (s * e s)
    rw [Real.norm_eq_abs, abs_of_nonneg (integral_nonneg fun _ => norm_nonneg _)]
    have he : 0 < e s := Real.exp_pos _
    simp only [f, norm_mul, Real.norm_eq_abs (e s), abs_of_pos he, integral_const_mul]
    have hbnd : (∫ ω, ‖B (u s) ω + d s‖ ∂P) ≤ (u s : ℝ) + 1 + |d s| := calc
      _ ≤ ∫ ω, (‖B (u s) ω‖ + |d s|) ∂P :=
        integral_mono (hs s).norm ((hm.integrable _).norm.add (integrable_const _))
          (fun ω => by simpa [Real.norm_eq_abs] using norm_add_le (B (u s) ω) (d s))
      _ ≤ _ := by
        rw [integral_add (hm.integrable _).norm (integrable_const _)]
        simpa using add_le_add_right (normBound hb (u s)) |d s|
    have hd : |d s| ≤ |c| * (u s : ℝ) + |c| := by
      simpa [d, abs_mul, abs_of_nonneg (NNReal.coe_nonneg (u s))] using abs_sub_le (c * (u s : ℝ)) 0 c
    calc
      _ ≤ e s * ((u s : ℝ) + 1 + (|c| * (u s : ℝ) + |c|)) :=
        mul_le_mul_of_nonneg_left (hbnd.trans (add_le_add_right hd _)) (Real.exp_pos _).le
      _ = _ := by rw [hu]; dsimp [k] <;> ring
  have hpay : Integrable (payoff B c t) P := hp ▸ hi.integral_prod_right
  have hx : Integrable (X B c t) P := (hm.integrable _).add (integrable_const _)
  refine ⟨hpay, (ae_eq_condExp_of_forall_setIntegral_eq (F.le _) hpay
    (fun _ _ _ => hx.integrableOn) ?_ ((hm.stronglyMeasurable t).add
      stronglyMeasurable_const).aestronglyMeasurable).symm⟩
  intro S hS _
  have hif : Integrable (uncurry f) (ν.prod (P.restrict S)) := by
    rw [← Measure.restrict_univ (μ := ν), Measure.prod_restrict]
    exact hi.integrableOn
  rw [hp, ← integral_integral_swap hif]
  let z := ∫ ω in S, X B c t ω ∂P
  have hz (s : ℝ) (hs0 : s ∈ Ioi (0 : ℝ)) :
      (∫ ω in S, f s ω ∂P) = e s * z + c * (P.real S) * (s * e s - e s) := by
    have hu : (u s : ℝ) = (t : ℝ) + s := by simp [u, Real.coe_toNNReal, le_of_lt (show 0 < s from hs0)]
    have hst : t ≤ u s := le_add_right le_rfl
    rw [show (fun ω => f s ω) = (fun ω => e s * (B (u s) ω + d s)) from rfl,
      integral_const_mul, integral_add (hm.integrable _).integrableOn (integrable_const _),
      ← hm.setIntegral_eq hst hS]
    dsimp [z, X, d]
    rw [integral_add (hm.integrable _).integrableOn (integrable_const _)]
    simp only [setIntegral_const, smul_eq_mul]
    rw [hu]
    ring
  change z = ∫ s, (∫ ω in S, f s ω ∂P) ∂ν
  rw [show (∫ s, (∫ ω in S, f s ω ∂P) ∂ν) =
    ∫ s, (e s * z + c * P.real S * (s * e s - e s)) ∂ν from
      setIntegral_congr_fun measurableSet_Ioi hz]
  have hdiff : Integrable (fun s => s * e s - e s) ν := h1.sub h0
  rw [integral_add (h0.mul_const z) (hdiff.const_mul (c * P.real S)), integral_mul_const,
    integral_const_mul, integral_sub h1 h0, i1]
  have i0 : (∫ s, e s ∂ν) = 1 := integral_exp_neg_Ioi_zero
  rw [i0]; ring

end OMA.P_mo_207228

theorem OMA.solution : type_of% @OMA.S_mo_207228.main := by
  intro Ω m P inst B hb c t
  refine ⟨?_, OMA.P_mo_207228.noLimit hb c t, ?_⟩
  · intro h n p h0 hn ω
    have H (j : ℕ) : (∑ i ∈ Finset.range j,
        (X B c (p (i + 1)) ω - X B c (p i) ω)) = X B c (p j) ω - X B c (p 0) ω := by
      induction j with
      | zero => simp
      | succ j ih => rw [Finset.sum_range_succ, ih]; ring
    simpa [h0, hn] using H n
  · intro F hm hB
    obtain ⟨hi, he⟩ := OMA.P_mo_207228.payoffClaim hb.toIsPreBrownianReal c t F hm hB
    refine ⟨hi, he, fun h hh => ?_⟩
    have hq : quotient B c t h = fun ω => (h : ℝ)⁻¹ * (B (t + h) ω - B t ω) + c := by
      funext ω
      have hn : (h : ℝ) ≠ 0 := ne_of_gt hh
      simp only [quotient, X, NNReal.coe_add]
      field_simp
      ring
    have hd := (hm.integrable (t + h)).sub (hm.integrable t)
    rw [hq]
    refine (condExp_add (hd.const_mul _) (integrable_const _) _).trans ?_
    have hs := condExp_smul (μ := P) (m := F t) ((h : ℝ)⁻¹) (B (t + h) - B t)
    have hu := condExp_sub (hm.integrable (t + h)) (hm.integrable t) (F t)
    filter_upwards [hs, hu, hm.condExp_ae_eq (show t ≤ t + h from le_add_right le_rfl),
      hm.condExp_ae_eq (le_refl t)] with ω hs hu ht ht'
    change P[((h : ℝ)⁻¹ • (B (t + h) - B t)) | F t] ω + P[(fun _ => c) | F t] ω = c
    rw [hs, condExp_const (F.le _)]
    simp only [Pi.smul_apply, Pi.sub_apply, smul_eq_mul] at hu ⊢
    rw [hu, ht, ht']; ring
