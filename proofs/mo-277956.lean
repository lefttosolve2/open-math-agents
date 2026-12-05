import OMAStatements.S_mo_277956

/-!
# Maximum of `x * E₁(x)` and uniqueness of the solution to `E₁(x) = e^{-x}`

Proves both parts of `OMA.S_mo_277956.main`:
1. For every `a > 0`, `t ↦ exp(-t) / t` is integrable on `Set.Ioi a` (by comparison with `exp(-t)`),
   and `E1` has derivative `-exp(-u) / u` at every `u > 0` by splitting `Set.Ioi (u / 2)` at `v`.
2. Setting `g u = E1 u - exp(-u)`, we have `g' u = exp(-u) * (1 - 1 / u) < 0` on `(0, 1)` so `g` is
   strictly decreasing on `(0, 1]`, while splitting `Set.Ioi x` at `x + 1` gives `g x < 0` for `x ≥ 1`.
3. Hence any positive root `x₀` of `g` lies in `(0, 1)`, is unique, and satisfies `g ≥ 0` on
   `(0, x₀]` and `g ≤ 0` on `[x₀, ∞)`. Since `(x * E1 x)' = g x`, `x * E1 x` is nondecreasing on
   `(0, x₀]` and nonincreasing on `[x₀, ∞)`, attaining its global maximum on `(0, ∞)` at `x₀`.
-/

open MeasureTheory

namespace OMA.P_mo_277956

private lemma integrableOn_exp_neg_Ioi (a : ℝ) :
    IntegrableOn (fun t : ℝ => Real.exp (-t)) (Set.Ioi a) := by
  simpa [neg_one_mul] using integrableOn_exp_mul_Ioi (by norm_num : (-1 : ℝ) < 0) a

private lemma integral_exp_neg_Ioi (a : ℝ) :
    ∫ t in Set.Ioi a, Real.exp (-t) = Real.exp (-a) := by
  have h := integral_exp_mul_Ioi (by norm_num : (-1 : ℝ) < 0) a
  simpa [neg_one_mul] using h

private lemma integrableOn_integrand_Ioi {a : ℝ} (ha : 0 < a) :
    IntegrableOn (fun t : ℝ => Real.exp (-t) / t) (Set.Ioi a) := by
  have hdom : IntegrableOn (fun t : ℝ => Real.exp (-t) / a) (Set.Ioi a) :=
    (integrableOn_exp_neg_Ioi a).div_const a
  have hcont : ContinuousOn (fun t : ℝ => Real.exp (-t) / t) (Set.Ioi a) :=
    (Real.continuous_exp.comp continuous_neg).continuousOn.div continuousOn_id
      (fun t ht => ne_of_gt (lt_trans ha ht))
  refine hdom.mono' (hcont.aestronglyMeasurable measurableSet_Ioi) ?_
  filter_upwards [ae_restrict_mem measurableSet_Ioi] with t ht
  have ht0 : 0 < t := lt_trans ha ht
  rw [Real.norm_of_nonneg (div_nonneg (Real.exp_nonneg _) ht0.le)]
  exact div_le_div_of_nonneg_left (Real.exp_nonneg _) ha (le_of_lt ht)

private lemma hasDerivAt_E1 {u : ℝ} (hu : 0 < u) :
    HasDerivAt OMA.S_mo_277956.E1 (-(Real.exp (-u) / u)) u := by
  let a : ℝ := u / 2
  have ha : 0 < a := by positivity
  have hau : a < u := half_lt_self hu
  have hint_a : IntegrableOn (fun t : ℝ => Real.exp (-t) / t) (Set.Ioi a) :=
    integrableOn_integrand_Ioi ha
  let g0 : ℝ → ℝ := fun t => Real.exp (-t) / max t a
  have hg0_cont : Continuous g0 :=
    (Real.continuous_exp.comp continuous_neg).div (continuous_id.max continuous_const)
      (fun t => ne_of_gt (lt_of_lt_of_le ha (le_max_right t a)))
  have hg0_u : g0 u = Real.exp (-u) / u := by
    simp only [g0, max_eq_left hau.le]
  have hderiv_g0 : HasDerivAt (fun v : ℝ => ∫ t in a..v, g0 t) (Real.exp (-u) / u) u := by
    rw [← hg0_u]
    exact intervalIntegral.integral_hasDerivAt_right
      (hg0_cont.intervalIntegrable a u)
      hg0_cont.stronglyMeasurable.stronglyMeasurableAtFilter
      hg0_cont.continuousAt
  have hderiv_sub : HasDerivAt (fun v : ℝ => OMA.S_mo_277956.E1 a - ∫ t in a..v, g0 t)
      (-(Real.exp (-u) / u)) u := by
    simpa using hderiv_g0.const_sub (OMA.S_mo_277956.E1 a)
  refine hderiv_sub.congr_of_eventuallyEq ?_
  filter_upwards [isOpen_Ioi.mem_nhds hau] with v hv
  have hv_le : a ≤ v := le_of_lt hv
  have hunion : Set.Ioi a = Set.Ioc a v ∪ Set.Ioi v := (Set.Ioc_union_Ioi_eq_Ioi hv_le).symm
  have hdisj : Disjoint (Set.Ioc a v) (Set.Ioi v) :=
    Set.disjoint_left.mpr fun _ h1 h2 => not_lt_of_ge h1.2 h2
  have hsplit : OMA.S_mo_277956.E1 a =
      (∫ t in Set.Ioc a v, Real.exp (-t) / t) + OMA.S_mo_277956.E1 v := by
    unfold OMA.S_mo_277956.E1
    rw [hunion, setIntegral_union hdisj measurableSet_Ioi
      (hint_a.mono_set Set.Ioc_subset_Ioi_self) (hint_a.mono_set (Set.Ioi_subset_Ioi hv_le))]
  have hIoc : ∫ t in Set.Ioc a v, Real.exp (-t) / t = ∫ t in a..v, Real.exp (-t) / t :=
    (intervalIntegral.integral_of_le hv_le).symm
  have hcongr : ∫ t in a..v, Real.exp (-t) / t = ∫ t in a..v, g0 t := by
    refine intervalIntegral.integral_congr fun t ht => ?_
    rw [Set.uIcc_of_le hv_le] at ht
    simp only [g0, max_eq_left ht.1]
  linarith

private lemma E1_lt_exp_of_one_le {x : ℝ} (hx : 1 ≤ x) :
    OMA.S_mo_277956.E1 x < Real.exp (-x) := by
  have hx0 : 0 < x := by linarith
  have hx1 : 0 < x + 1 := by linarith
  have hint_x : IntegrableOn (fun t : ℝ => Real.exp (-t) / t) (Set.Ioi x) :=
    integrableOn_integrand_Ioi hx0
  have hint_x1 : IntegrableOn (fun t : ℝ => Real.exp (-t) / t) (Set.Ioi (x + 1)) :=
    integrableOn_integrand_Ioi hx1
  have hint_exp_x : IntegrableOn (fun t : ℝ => Real.exp (-t)) (Set.Ioi x) :=
    integrableOn_exp_neg_Ioi x
  have hint_exp_x1 : IntegrableOn (fun t : ℝ => Real.exp (-t)) (Set.Ioi (x + 1)) :=
    integrableOn_exp_neg_Ioi (x + 1)
  have hunion : Set.Ioi x = Set.Ioc x (x + 1) ∪ Set.Ioi (x + 1) :=
    (Set.Ioc_union_Ioi_eq_Ioi (by linarith)).symm
  have hdisj : Disjoint (Set.Ioc x (x + 1)) (Set.Ioi (x + 1)) :=
    Set.disjoint_left.mpr fun _ h1 h2 => not_lt_of_ge h1.2 h2
  have hE1_split : OMA.S_mo_277956.E1 x =
      (∫ t in Set.Ioc x (x + 1), Real.exp (-t) / t) +
        ∫ t in Set.Ioi (x + 1), Real.exp (-t) / t := by
    unfold OMA.S_mo_277956.E1
    rw [hunion, setIntegral_union hdisj measurableSet_Ioi
      (hint_x.mono_set Set.Ioc_subset_Ioi_self) hint_x1]
  have hexp_split : Real.exp (-x) =
      (∫ t in Set.Ioc x (x + 1), Real.exp (-t)) +
        ∫ t in Set.Ioi (x + 1), Real.exp (-t) := by
    rw [← integral_exp_neg_Ioi x, hunion, setIntegral_union hdisj measurableSet_Ioi
      (hint_exp_x.mono_set Set.Ioc_subset_Ioi_self) hint_exp_x1]
  have hle1 : ∫ t in Set.Ioc x (x + 1), Real.exp (-t) / t ≤
      ∫ t in Set.Ioc x (x + 1), Real.exp (-t) := by
    refine setIntegral_mono_on (hint_x.mono_set Set.Ioc_subset_Ioi_self)
      (hint_exp_x.mono_set Set.Ioc_subset_Ioi_self) measurableSet_Ioc fun t ht => ?_
    have ht1 : 1 ≤ t := le_trans hx (le_of_lt ht.1)
    exact div_le_self (Real.exp_nonneg _) ht1
  have hle2 : ∫ t in Set.Ioi (x + 1), Real.exp (-t) / t ≤
      (1 / 2 : ℝ) * ∫ t in Set.Ioi (x + 1), Real.exp (-t) := by
    rw [← integral_const_mul]
    refine setIntegral_mono_on hint_x1 (hint_exp_x1.const_mul (1 / 2)) measurableSet_Ioi fun t ht => ?_
    have ht' : x + 1 < t := ht
    have ht2 : 2 ≤ t := by linarith
    exact (div_le_div_of_nonneg_left (Real.exp_nonneg _) (by norm_num) ht2).trans_eq (by ring)
  have hpos_tail : 0 < ∫ t in Set.Ioi (x + 1), Real.exp (-t) := by
    rw [integral_exp_neg_Ioi]
    exact Real.exp_pos _
  linarith

private noncomputable def g (x : ℝ) : ℝ :=
  OMA.S_mo_277956.E1 x - Real.exp (-x)

private lemma hasDerivAt_g {u : ℝ} (hu : 0 < u) :
    HasDerivAt g (Real.exp (-u) * (1 - 1 / u)) u := by
  have hE : HasDerivAt OMA.S_mo_277956.E1 (-(Real.exp (-u) / u)) u := hasDerivAt_E1 hu
  have hexp : HasDerivAt (fun t : ℝ => Real.exp (-t)) (-Real.exp (-u)) u := by
    simpa using (hasDerivAt_neg u).exp
  have hval : -(Real.exp (-u) / u) - -Real.exp (-u) = Real.exp (-u) * (1 - 1 / u) := by
    rw [div_eq_mul_inv, one_div]
    ring
  rw [← hval]
  exact hE.sub hexp

private lemma strictAntiOn_g_Ioc : StrictAntiOn g (Set.Ioc 0 1) := by
  refine strictAntiOn_of_deriv_neg (convex_Ioc 0 1) ?_ ?_
  · intro x hx
    exact (hasDerivAt_g hx.1).continuousAt.continuousWithinAt
  · intro x hx
    rw [interior_Ioc] at hx
    rw [(hasDerivAt_g hx.1).deriv]
    have h1 : 1 - 1 / x < 0 := sub_neg.mpr (one_lt_one_div hx.1 hx.2)
    exact mul_neg_of_pos_of_neg (Real.exp_pos _) h1

private lemma g_lt_one_of_eq_zero {x₀ : ℝ} (_hx₀ : 0 < x₀) (hroot : g x₀ = 0) : x₀ < 1 := by
  by_contra hge
  push Not at hge
  have hlt : g x₀ < 0 := sub_neg.mpr (E1_lt_exp_of_one_le hge)
  linarith

private lemma main_aux :
    (∀ x₀ : ℝ, 0 < x₀ → OMA.S_mo_277956.E1 x₀ = Real.exp (-x₀) →
      ∀ x : ℝ, 0 < x → x * OMA.S_mo_277956.E1 x ≤ x₀ * OMA.S_mo_277956.E1 x₀) ∧
    ∀ x₀ x₁ : ℝ, 0 < x₀ → 0 < x₁ →
      OMA.S_mo_277956.E1 x₀ = Real.exp (-x₀) →
      OMA.S_mo_277956.E1 x₁ = Real.exp (-x₁) →
      x₀ = x₁ := by
  refine ⟨?_, ?_⟩
  · intro x₀ hx₀ hEq x hx
    have hg0 : g x₀ = 0 := sub_eq_zero.mpr hEq
    have hx₀1 : x₀ < 1 := g_lt_one_of_eq_zero hx₀ hg0
    let f : ℝ → ℝ := fun t => t * OMA.S_mo_277956.E1 t
    have hf_deriv : ∀ u : ℝ, 0 < u → HasDerivAt f (g u) u := by
      intro u hu
      have hd : HasDerivAt (fun t => t * OMA.S_mo_277956.E1 t)
          (1 * OMA.S_mo_277956.E1 u + u * (-(Real.exp (-u) / u))) u :=
        (hasDerivAt_id u).mul (hasDerivAt_E1 hu)
      convert hd using 1
      have hu0 : u ≠ 0 := ne_of_gt hu
      unfold g
      field_simp [hu0]
      ring
    rcases le_total x x₀ with hle | hge
    · have hmono : MonotoneOn f (Set.Ioc 0 x₀) := by
        refine monotoneOn_of_deriv_nonneg (convex_Ioc 0 x₀) ?_ ?_ ?_
        · intro u hu
          exact (hf_deriv u hu.1).continuousAt.continuousWithinAt
        · intro u hu
          rw [interior_Ioc] at hu
          exact (hf_deriv u hu.1).differentiableAt.differentiableWithinAt
        · intro u hu
          rw [interior_Ioc] at hu
          rw [(hf_deriv u hu.1).deriv]
          have hmem_u : u ∈ Set.Ioc 0 1 := ⟨hu.1, le_trans hu.2.le hx₀1.le⟩
          have hmem_0 : x₀ ∈ Set.Ioc 0 1 := ⟨hx₀, hx₀1.le⟩
          have hle_g := strictAntiOn_g_Ioc.antitoneOn hmem_u hmem_0 hu.2.le
          linarith
      exact hmono ⟨hx, hle⟩ ⟨hx₀, le_rfl⟩ hle
    · have hanti : AntitoneOn f (Set.Ici x₀) := by
        refine antitoneOn_of_deriv_nonpos (convex_Ici x₀) ?_ ?_ ?_
        · intro u hu
          exact (hf_deriv u (lt_of_lt_of_le hx₀ hu)).continuousAt.continuousWithinAt
        · intro u hu
          rw [interior_Ici] at hu
          exact (hf_deriv u (lt_trans hx₀ hu)).differentiableAt.differentiableWithinAt
        · intro u hu
          rw [interior_Ici] at hu
          have hu_pos : 0 < u := lt_trans hx₀ hu
          rw [(hf_deriv u hu_pos).deriv]
          rcases le_total u 1 with hu1 | hu1
          · have hmem_0 : x₀ ∈ Set.Ioc 0 1 := ⟨hx₀, hx₀1.le⟩
            have hmem_u : u ∈ Set.Ioc 0 1 := ⟨hu_pos, hu1⟩
            have hle_g := strictAntiOn_g_Ioc.antitoneOn hmem_0 hmem_u hu.le
            linarith
          · exact le_of_lt (sub_neg.mpr (E1_lt_exp_of_one_le hu1))
      exact hanti (Set.mem_Ici.mpr le_rfl) (Set.mem_Ici.mpr hge) hge
  · intro x₀ x₁ hx₀ hx₁ hEq₀ hEq₁
    have hg0 : g x₀ = 0 := sub_eq_zero.mpr hEq₀
    have hg1 : g x₁ = 0 := sub_eq_zero.mpr hEq₁
    have hx₀1 : x₀ < 1 := g_lt_one_of_eq_zero hx₀ hg0
    have hx₁1 : x₁ < 1 := g_lt_one_of_eq_zero hx₁ hg1
    exact strictAntiOn_g_Ioc.injOn ⟨hx₀, hx₀1.le⟩ ⟨hx₁, hx₁1.le⟩ (hg0.trans hg1.symm)

end OMA.P_mo_277956

theorem OMA.solution : type_of% @OMA.S_mo_277956.main := OMA.P_mo_277956.main_aux
