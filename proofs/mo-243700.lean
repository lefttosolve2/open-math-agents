import OMAStatements.S_mo_243700

/-!
# Strict monotonicity of the payoff in the reserve-price auction game

Concavity of `b` on `[0, L]` with `b 0 = 0`, `b L = L`, and `b x ≤ x` forces `b x = x`
for every `x ∈ [0, L]`. By `InvOn` and `MapsTo`, `φ x = x` on `[0, L]` as well, so
`m := φ bhat = ∫ y, y ∂μ ∈ [0, L)`. Using full support `μ.support = [0, L]`, every
piecewise-linear integrand is bounded almost everywhere and hence integrable, simplifying
the payoff difference `payoff μ b m s₂ - payoff μ b m s₁` (`0 ≤ s₁ < s₂ ≤ m`) into a sum
of three nonnegative terms whose third term strictly exceeds `((s₂ - s₁) / 2) * μ.real (Ioo s₁ ((s₁ + s₂) / 2)) > 0`.
-/

namespace OMA.P_mo_243700

open MeasureTheory Set Filter
open scoped Topology

lemma b_eq_id_on_Icc {L : ℝ} {b : ℝ → ℝ} (hL : 0 < L)
    (hconc : ConcaveOn ℝ (Icc 0 L) b) (hb0 : b 0 = 0) (hbL : b L = L)
    (hble : ∀ x ∈ Icc 0 L, b x ≤ x) :
    ∀ x ∈ Icc 0 L, b x = x := by
  intro x hx
  apply le_antisymm (hble x hx)
  let t : ℝ := x / L
  let s : ℝ := 1 - t
  have ht0 : 0 ≤ t := div_nonneg hx.1 hL.le
  have ht1 : t ≤ 1 := (div_le_one hL).mpr hx.2
  have hs0 : 0 ≤ s := sub_nonneg.mpr ht1
  have hst : s + t = 1 := by ring
  have h0_mem : (0 : ℝ) ∈ Icc 0 L := ⟨le_rfl, hL.le⟩
  have hL_mem : L ∈ Icc 0 L := ⟨hL.le, le_rfl⟩
  have hcomb : s • (0 : ℝ) + t • L = x := by
    simp only [s, t, smul_eq_mul, mul_zero, zero_add]
    exact div_mul_cancel₀ x hL.ne'
  have hineq := hconc.2 h0_mem hL_mem hs0 ht0 hst
  rw [hcomb, hb0, hbL, smul_eq_mul, smul_eq_mul, mul_zero, zero_add] at hineq
  rw [show t * L = x from div_mul_cancel₀ x hL.ne'] at hineq
  exact hineq

lemma phi_eq_id_on_Icc {L : ℝ} {b φ : ℝ → ℝ}
    (hb : ∀ x ∈ Icc 0 L, b x = x)
    (hphi_maps : MapsTo φ (Icc 0 L) (Icc 0 L))
    (hinv : InvOn b φ (Icc 0 L) (Icc 0 L)) :
    ∀ x ∈ Icc 0 L, φ x = x := by
  intro x hx
  have h1 : b (φ x) = x := hinv.1 hx
  rw [hb (φ x) (hphi_maps hx)] at h1
  exact h1

lemma ae_mem_Icc {L : ℝ} {μ : Measure ℝ} (hsupp : μ.support = Icc 0 L) :
    ∀ᵐ x ∂μ, x ∈ Icc 0 L := by
  have h : μ.support ∈ ae μ := Measure.support_mem_ae
  rwa [hsupp] at h

lemma integrable_of_bounded_on_Icc {L C : ℝ} {μ : Measure ℝ} [IsProbabilityMeasure μ]
    (hsupp : μ.support = Icc 0 L) {f : ℝ → ℝ}
    (hf : AEStronglyMeasurable f μ) (hbdd : ∀ x ∈ Icc 0 L, ‖f x‖ ≤ C) :
    Integrable f μ := by
  refine Integrable.of_bound hf C ?_
  exact (ae_mem_Icc hsupp).mono fun x hx => hbdd x hx

lemma integrable_id_of_support {L : ℝ} {μ : Measure ℝ} [IsProbabilityMeasure μ]
    (hsupp : μ.support = Icc 0 L) :
    Integrable (fun y : ℝ => y) μ := by
  refine integrable_of_bounded_on_Icc hsupp continuous_id.aestronglyMeasurable (C := L) ?_
  intro y hy
  rw [Real.norm_eq_abs, abs_of_nonneg hy.1]
  exact hy.2

lemma integrable_max_sub_of_support {L : ℝ} {μ : Measure ℝ} [IsProbabilityMeasure μ]
    (hsupp : μ.support = Icc 0 L) (x : ℝ) :
    Integrable (fun y : ℝ => max (y - x) 0) μ := by
  have hcont : Continuous fun y : ℝ => max (y - x) 0 :=
    (continuous_id.sub continuous_const).max continuous_const
  refine integrable_of_bounded_on_Icc hsupp hcont.aestronglyMeasurable (C := L + |x|) ?_
  intro y hy
  have h0 : 0 ≤ max (y - x) 0 := le_max_right _ _
  rw [Real.norm_eq_abs, abs_of_nonneg h0]
  refine max_le ?_ ?_
  · have hx : -x ≤ |x| := neg_le_abs x
    linarith [hy.2]
  · linarith [hy.1, hy.2, abs_nonneg x]

noncomputable def g (μ : Measure ℝ) (x : ℝ) : ℝ := ∫ y, max (y - x) 0 ∂μ

lemma g_lipschitz {L : ℝ} {μ : Measure ℝ} [IsProbabilityMeasure μ]
    (hsupp : μ.support = Icc 0 L) (x₁ x₂ : ℝ) :
    |g μ x₁ - g μ x₂| ≤ |x₁ - x₂| := by
  dsimp [g]
  rw [← integral_sub (integrable_max_sub_of_support hsupp x₁)
    (integrable_max_sub_of_support hsupp x₂)]
  rw [← Real.norm_eq_abs]
  refine (norm_integral_le_integral_norm _).trans ?_
  have hpt : ∀ y : ℝ, ‖max (y - x₁) 0 - max (y - x₂) 0‖ ≤ |x₁ - x₂| := by
    intro y
    rw [Real.norm_eq_abs, abs_le]
    constructor
    · by_cases h1 : y - x₁ ≤ 0 <;> by_cases h2 : y - x₂ ≤ 0
      · simp [max_eq_right h1, max_eq_right h2]
      · have h2' : 0 ≤ y - x₂ := le_of_not_ge h2
        rw [max_eq_right h1, max_eq_left h2', zero_sub]
        have : -|x₁ - x₂| ≤ -(x₁ - x₂) := neg_le_neg (le_abs_self _)
        linarith
      · have h1' : 0 ≤ y - x₁ := le_of_not_ge h1
        rw [max_eq_left h1', max_eq_right h2, sub_zero]
        linarith [abs_nonneg (x₁ - x₂)]
      · have h1' : 0 ≤ y - x₁ := le_of_not_ge h1
        have h2' : 0 ≤ y - x₂ := le_of_not_ge h2
        rw [max_eq_left h1', max_eq_left h2']
        have : -|x₁ - x₂| ≤ x₂ - x₁ := by
          have h := le_abs_self (x₁ - x₂)
          linarith
        linarith
    · by_cases h1 : y - x₁ ≤ 0 <;> by_cases h2 : y - x₂ ≤ 0
      · simp [max_eq_right h1, max_eq_right h2]
      · have h2' : 0 ≤ y - x₂ := le_of_not_ge h2
        rw [max_eq_right h1, max_eq_left h2', zero_sub]
        linarith [abs_nonneg (x₁ - x₂)]
      · have h1' : 0 ≤ y - x₁ := le_of_not_ge h1
        rw [max_eq_left h1', max_eq_right h2, sub_zero]
        have : x₂ - x₁ ≤ |x₁ - x₂| := by
          have h := neg_le_abs (x₁ - x₂)
          linarith
        linarith
      · have h1' : 0 ≤ y - x₁ := le_of_not_ge h1
        have h2' : 0 ≤ y - x₂ := le_of_not_ge h2
        rw [max_eq_left h1', max_eq_left h2']
        have : x₂ - x₁ ≤ |x₁ - x₂| := by
          have h := neg_le_abs (x₁ - x₂)
          linarith
        linarith
  have hint_norm : Integrable (fun y : ℝ => ‖max (y - x₁) 0 - max (y - x₂) 0‖) μ :=
    ((integrable_max_sub_of_support hsupp x₁).sub
      (integrable_max_sub_of_support hsupp x₂)).norm
  calc
    ∫ y, ‖max (y - x₁) 0 - max (y - x₂) 0‖ ∂μ
      ≤ ∫ _y : ℝ, |x₁ - x₂| ∂μ := integral_mono hint_norm (integrable_const _) hpt
    _ = |x₁ - x₂| := by
          rw [integral_const, smul_eq_mul]
          simp

lemma g_continuous {L : ℝ} {μ : Measure ℝ} [IsProbabilityMeasure μ]
    (hsupp : μ.support = Icc 0 L) :
    Continuous (g μ) := by
  rw [Metric.continuous_iff]
  intro x ε hε
  refine ⟨ε, hε, fun y hy => ?_⟩
  rw [Real.dist_eq] at hy ⊢
  exact lt_of_le_of_lt (g_lipschitz hsupp y x) hy

lemma integrable_g_of_support {L : ℝ} {μ : Measure ℝ} [IsProbabilityMeasure μ]
    (hL : 0 < L) (hsupp : μ.support = Icc 0 L) :
    Integrable (g μ) μ := by
  refine integrable_of_bounded_on_Icc hsupp (g_continuous hsupp).aestronglyMeasurable (C := L) ?_
  intro x hx
  have h0 : 0 ≤ g μ x := integral_nonneg fun y => le_max_right _ _
  have hle : g μ x ≤ L := by
    dsimp [g]
    have hae : ∀ᵐ y ∂μ, max (y - x) 0 ≤ L := by
      refine (ae_mem_Icc hsupp).mono fun y hy => ?_
      exact max_le (by linarith [hx.1, hy.2]) hL.le
    calc
      ∫ y, max (y - x) 0 ∂μ ≤ ∫ _y : ℝ, L ∂μ :=
        integral_mono_ae (integrable_max_sub_of_support hsupp x) (integrable_const L) hae
      _ = L := by rw [integral_const, smul_eq_mul]; simp
  rw [Real.norm_eq_abs, abs_of_nonneg h0]
  exact hle

lemma m_sub_le_g {L : ℝ} {μ : Measure ℝ} [IsProbabilityMeasure μ]
    (hsupp : μ.support = Icc 0 L) (x : ℝ) :
    (∫ y, y ∂μ) - x ≤ g μ x := by
  have hint_sub : Integrable (fun y : ℝ => y - x) μ :=
    (integrable_id_of_support hsupp).sub (integrable_const x)
  have hsub_eq : ∫ y, (y - x) ∂μ = (∫ y, y ∂μ) - x := by
    rw [integral_sub (integrable_id_of_support hsupp) (integrable_const x),
      integral_const, smul_eq_mul]
    simp
  rw [← hsub_eq]
  exact integral_mono hint_sub (integrable_max_sub_of_support hsupp x) fun y => le_max_left _ _

lemma payoff_eq {L : ℝ} {μ : Measure ℝ} [IsProbabilityMeasure μ]
    {b : ℝ → ℝ} (hsupp : μ.support = Icc 0 L)
    (hb : ∀ x ∈ Icc 0 L, b x = x) (s : ℝ) :
    let m := ∫ y, y ∂μ
    OMA.S_mo_243700.payoff μ b m s =
      (∫ x in Iic s, ((m - x) + g μ x) ∂μ) + μ.real (Ioc s m) * (∫ x in Ioc s m, (m - x) ∂μ) := by
  intro m
  dsimp [OMA.S_mo_243700.payoff]
  have hid := integrable_id_of_support hsupp
  have h1 : (∫ x in Iic s, ∫ y, (if x < y then 2 * y - b x - x else y - b x) ∂μ ∂μ) =
      ∫ x in Iic s, ((m - x) + g μ x) ∂μ := by
    refine setIntegral_congr_ae measurableSet_Iic ?_
    refine (ae_mem_Icc hsupp).mono fun x hx _ => ?_
    have hbx : b x = x := hb x hx
    have hinner_pt : ∀ y : ℝ, (if x < y then 2 * y - b x - x else y - b x) =
        (y - x) + max (y - x) 0 := by
      intro y
      rw [hbx]
      by_cases hxy : x < y
      · have h0 : 0 ≤ y - x := sub_nonneg.mpr hxy.le
        rw [if_pos hxy, max_eq_left h0]
        ring
      · have h0 : y - x ≤ 0 := sub_nonpos.mpr (le_of_not_gt hxy)
        rw [if_neg hxy, max_eq_right h0]
        ring
    simp_rw [hinner_pt]
    have hsub_int : Integrable (fun y : ℝ => y - x) μ := hid.sub (integrable_const x)
    rw [integral_add hsub_int (integrable_max_sub_of_support hsupp x)]
    rw [integral_sub hid (integrable_const x), integral_const, smul_eq_mul]
    simp [m, g]
  have h2 : (∫ _t in Ioc s m, ∫ x in Ioc s m, ∫ y, (y - x) ∂μ ∂μ ∂μ) =
      μ.real (Ioc s m) * ∫ x in Ioc s m, (m - x) ∂μ := by
    have hinner : ∀ x : ℝ, (∫ y, (y - x) ∂μ) = m - x := fun x => by
      rw [integral_sub hid (integrable_const x), integral_const, smul_eq_mul]
      simp [m]
    simp_rw [hinner]
    rw [setIntegral_const, smul_eq_mul]
  rw [h1, h2]

lemma payoff_strictMonoOn_aux {L : ℝ} {μ : Measure ℝ} [IsProbabilityMeasure μ]
    {b : ℝ → ℝ} (hL : 0 < L) (hsupp : μ.support = Icc 0 L)
    (hb : ∀ x ∈ Icc 0 L, b x = x) (hm_lt : (∫ y, y ∂μ) < L) :
    let m := ∫ y, y ∂μ
    StrictMonoOn (fun s => OMA.S_mo_243700.payoff μ b m s) (Icc 0 m) := by
  intro m s₁ hs₁ s₂ hs₂ hs₁₂
  dsimp only
  rw [← sub_pos]
  rw [payoff_eq hsupp hb s₂, payoff_eq hsupp hb s₁]
  let A : Set ℝ := Ioc s₁ s₂
  let B : Set ℝ := Ioc s₂ m
  let p : ℝ := μ.real A
  let q : ℝ := μ.real B
  let I_A : ℝ := ∫ x in A, (m - x) ∂μ
  let I_B : ℝ := ∫ x in B, (m - x) ∂μ
  let J_A : ℝ := ∫ x in A, g μ x ∂μ
  have hid := integrable_id_of_support hsupp
  have hint_m : Integrable (fun x : ℝ => m - x) μ := (integrable_const m).sub hid
  have hint_g : Integrable (g μ) μ := integrable_g_of_support hL hsupp
  have hint_mg : Integrable (fun x : ℝ => (m - x) + g μ x) μ := hint_m.add hint_g
  have hIic_eq : Iic s₁ ∪ A = Iic s₂ := Iic_union_Ioc_eq_Iic hs₁₂.le
  have hIic_disj : Disjoint (Iic s₁) A :=
    Set.disjoint_left.mpr fun _ hx1 hx2 => absurd hx1 (not_le_of_gt hx2.1)
  have hIoc_eq : A ∪ B = Ioc s₁ m := Ioc_union_Ioc_eq_Ioc hs₁₂.le hs₂.2
  have hIoc_disj : Disjoint A B :=
    Set.disjoint_left.mpr fun _ hx1 hx2 => absurd hx1.2 (not_le_of_gt hx2.1)
  have hdiff1 : (∫ x in Iic s₂, ((m - x) + g μ x) ∂μ) - (∫ x in Iic s₁, ((m - x) + g μ x) ∂μ) =
      I_A + J_A := by
    rw [← hIic_eq, setIntegral_union hIic_disj measurableSet_Ioc hint_mg.integrableOn
      hint_mg.integrableOn]
    rw [add_sub_cancel_left]
    exact integral_add hint_m.integrableOn hint_g.integrableOn
  have hmeas_union : μ.real (Ioc s₁ m) = p + q := by
    rw [← hIoc_eq]
    exact measureReal_union hIoc_disj measurableSet_Ioc
  have hIoc_int : (∫ x in Ioc s₁ m, (m - x) ∂μ) = I_A + I_B := by
    rw [← hIoc_eq]
    exact setIntegral_union hIoc_disj measurableSet_Ioc hint_m.integrableOn hint_m.integrableOn
  have hdecomp :
      ((∫ x in Iic s₂, ((m - x) + g μ x) ∂μ) + μ.real (Ioc s₂ m) * ∫ x in Ioc s₂ m, (m - x) ∂μ) -
      ((∫ x in Iic s₁, ((m - x) + g μ x) ∂μ) + μ.real (Ioc s₁ m) * ∫ x in Ioc s₁ m, (m - x) ∂μ) =
      (1 - p - q) * I_A + (J_A - I_A) + (I_A - p * I_B) := by
    have hdiff_calc :
        ((∫ x in Iic s₂, ((m - x) + g μ x) ∂μ) + q * I_B) -
        ((∫ x in Iic s₁, ((m - x) + g μ x) ∂μ) + (p + q) * (I_A + I_B)) =
        ((∫ x in Iic s₂, ((m - x) + g μ x) ∂μ) - (∫ x in Iic s₁, ((m - x) + g μ x) ∂μ)) +
        q * I_B - (p + q) * (I_A + I_B) := by ring
    change ((∫ x in Iic s₂, ((m - x) + g μ x) ∂μ) + q * I_B) -
        ((∫ x in Iic s₁, ((m - x) + g μ x) ∂μ) + μ.real (Ioc s₁ m) * ∫ x in Ioc s₁ m, (m - x) ∂μ) = _
    rw [hmeas_union, hIoc_int, hdiff_calc, hdiff1]
    ring
  rw [hdecomp]
  have hp_nonneg : 0 ≤ p := measureReal_nonneg
  have hq_nonneg : 0 ≤ q := measureReal_nonneg
  have hpq_le : p + q ≤ 1 := by
    rw [← hmeas_union]
    calc
      μ.real (Ioc s₁ m) ≤ μ.real univ := measureReal_mono (subset_univ _)
      _ = 1 := by simp
  have hI_A_nonneg : 0 ≤ I_A := by
    refine setIntegral_nonneg measurableSet_Ioc fun x hx => ?_
    linarith [hx.2, hs₂.2]
  have hterm1 : 0 ≤ (1 - p - q) * I_A := mul_nonneg (by linarith) hI_A_nonneg
  have hterm2 : 0 ≤ J_A - I_A := by
    have hle : I_A ≤ J_A := setIntegral_mono hint_m.integrableOn hint_g.integrableOn
      (m_sub_le_g hsupp)
    linarith
  have hI_B_le : I_B ≤ m - s₂ := by
    have hle1 : I_B ≤ ∫ _x in B, (m - s₂) ∂μ := by
      refine setIntegral_mono_on hint_m.integrableOn (integrable_const (m - s₂)).integrableOn
        measurableSet_Ioc fun x hx => ?_
      linarith [hx.1]
    rw [setIntegral_const, smul_eq_mul] at hle1
    have hms₂ : 0 ≤ m - s₂ := sub_nonneg.mpr hs₂.2
    have hle2 : q * (m - s₂) ≤ 1 * (m - s₂) := mul_le_mul_of_nonneg_right (by linarith) hms₂
    linarith
  have hpIB : p * I_B ≤ ∫ _x in A, (m - s₂) ∂μ := by
    rw [setIntegral_const, smul_eq_mul]
    exact mul_le_mul_of_nonneg_left hI_B_le hp_nonneg
  have hsub_A : ∫ x in A, (s₂ - x) ∂μ ≤ I_A - p * I_B := by
    have heq : I_A - ∫ _x in A, (m - s₂) ∂μ = ∫ x in A, (s₂ - x) ∂μ := by
      rw [← integral_sub hint_m.integrableOn (integrable_const (m - s₂)).integrableOn]
      refine setIntegral_congr_fun measurableSet_Ioc fun x _ => by ring
    linarith
  let s_mid : ℝ := (s₁ + s₂) / 2
  let U : Set ℝ := Ioo s₁ s_mid
  have hs_mid1 : s₁ < s_mid := by dsimp [s_mid]; linarith
  have hs_mid2 : s_mid < s₂ := by dsimp [s_mid]; linarith
  have hU_sub : U ⊆ A := fun x hx => ⟨hx.1, (hx.2.trans hs_mid2).le⟩
  have hint_s2x : Integrable (fun x : ℝ => s₂ - x) μ := (integrable_const s₂).sub hid
  have hmono_set : ∫ x in U, (s₂ - x) ∂μ ≤ ∫ x in A, (s₂ - x) ∂μ := by
    refine setIntegral_mono_set hint_s2x.integrableOn ?_ hU_sub.eventuallyLE
    refine ae_restrict_of_forall_mem measurableSet_Ioc fun x hx => ?_
    exact sub_nonneg.mpr hx.2
  have hmono_U : ((s₂ - s₁) / 2) * μ.real U ≤ ∫ x in U, (s₂ - x) ∂μ := by
    have hconst_eq : ((s₂ - s₁) / 2) * μ.real U = ∫ _x in U, ((s₂ - s₁) / 2) ∂μ := by
      rw [setIntegral_const, smul_eq_mul, mul_comm]
    rw [hconst_eq]
    refine setIntegral_mono_on (integrable_const _).integrableOn hint_s2x.integrableOn
      measurableSet_Ioo fun x hx => ?_
    dsimp [U, s_mid] at hx
    linarith [hx.2]
  have hU_pos : 0 < μ.real U := by
    let x₀ : ℝ := (s₁ + s_mid) / 2
    have hx₀_mem_U : x₀ ∈ U := by
      dsimp [x₀, U, s_mid]
      constructor <;> linarith
    have hx₀_supp : x₀ ∈ μ.support := by
      rw [hsupp]
      dsimp [x₀, s_mid]
      constructor <;> linarith [hs₁.1, hs₂.2]
    have hU_nhds : U ∈ 𝓝 x₀ := Ioo_mem_nhds hx₀_mem_U.1 hx₀_mem_U.2
    have hμU_pos : 0 < μ U := (Measure.mem_support_iff_forall x₀).mp hx₀_supp U hU_nhds
    exact ENNReal.toReal_pos (ne_of_gt hμU_pos) (measure_ne_top μ U)
  have hterm3 : 0 < I_A - p * I_B := by
    have hpos_half : 0 < (s₂ - s₁) / 2 := by linarith
    have hpos_prod : 0 < ((s₂ - s₁) / 2) * μ.real U := mul_pos hpos_half hU_pos
    linarith
  linarith

end OMA.P_mo_243700

open OMA.P_mo_243700

theorem OMA.solution : type_of% @OMA.S_mo_243700.main := by
  intro L bhat μ hprob b φ hL hbhat0 hbhatL hsupp hconc hb0 hbL hble _ hphi_maps hinv hm_eq
  have hb := b_eq_id_on_Icc hL hconc hb0 hbL hble
  have hphi := phi_eq_id_on_Icc hb hphi_maps hinv
  have hm_lt : (∫ y, y ∂μ) < L := by
    rw [← hm_eq, hphi bhat ⟨hbhat0, hbhatL.le⟩]
    exact hbhatL
  have hmono := payoff_strictMonoOn_aux hL hsupp hb hm_lt
  intro s₁ hs₁ s₂ hs₂ hs₁₂
  have hs₁_Icc : s₁ ∈ Set.Icc 0 L := ⟨hs₁.1, hs₁.2.trans hbhatL.le⟩
  have hs₂_Icc : s₂ ∈ Set.Icc 0 L := ⟨hs₂.1, hs₂.2.trans hbhatL.le⟩
  have hbhat_Icc : bhat ∈ Set.Icc 0 L := ⟨hbhat0, hbhatL.le⟩
  have hs₁_m : s₁ ∈ Set.Icc 0 (∫ y, y ∂μ) := by
    refine ⟨hs₁.1, ?_⟩
    rw [← hm_eq, hphi bhat hbhat_Icc]
    exact hs₁.2
  have hs₂_m : s₂ ∈ Set.Icc 0 (∫ y, y ∂μ) := by
    refine ⟨hs₂.1, ?_⟩
    rw [← hm_eq, hphi bhat hbhat_Icc]
    exact hs₂.2
  change OMA.S_mo_243700.payoff μ b (φ bhat) (φ s₁) <
      OMA.S_mo_243700.payoff μ b (φ bhat) (φ s₂)
  rw [hm_eq, hphi s₁ hs₁_Icc, hphi s₂ hs₂_Icc]
  exact hmono hs₁_m hs₂_m hs₁₂
