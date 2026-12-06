import OMAStatements.S_mo_75581

noncomputable section

/-!
# Counterexample to persistence of irreducibility of holomorphic germs

We disprove Huybrechts's Proposition 1.1.35 (`OMA.S_mo_75581.main`) using the Whitney umbrella
`f(x₀, x₁, x₂) = x₀² - x₁² x₂` on `ℂ³`:
1. `[f]_0` is irreducible in `𝒪_{ℂ³, 0}`: any factorization `[f]_0 = a * b` into non-units
   gives linear terms at `0` whose product equals `x₀²`, forcing `Da(0)` and `Db(0)` to
   vanish on `{x₀ = 0}`; restricting to `t ↦ (0, t, t)` then forces `t ↦ -t³` to vanish
   to order `≥ 4`, contradiction.
2. For every `r > 0`, at `w = (0, 0, r / 2)` we have `dist w 0 < r` and `f(w) = 0`, yet
   `w₂ = r / 2 ∈ slitPlane` admits a holomorphic square root `s(x) = exp((1/2) * log(x₂))`,
   so `f(x) = (x₀ - x₁ s(x)) (x₀ + x₁ s(x))` is a nontrivial factorization into non-units
   in `𝒪_{ℂ³, w}`.
-/

open scoped Topology
open Filter

namespace OMA.P_mo_75581

open OMA.S_mo_75581

/-- Evaluation of a holomorphic germ `γ ∈ 𝒪_{ℂ^n, z}` at the base point `z`. -/
private def germEval {n : ℕ} (z : Fin n → ℂ) (γ : HolomorphicGerm n z) : ℂ :=
  γ.1.liftOn (fun f => f z) (fun _ _ h => h.eq_of_nhds)

@[simp]
private theorem germEval_mkGerm {n : ℕ} (z : Fin n → ℂ) (f : (Fin n → ℂ) → ℂ)
    (hf : AnalyticAt ℂ f z) : germEval z (mkGerm z f hf) = f z :=
  rfl

private def germEvalHom {n : ℕ} (z : Fin n → ℂ) : HolomorphicGerm n z →+* ℂ where
  toFun := germEval z
  map_one' := rfl
  map_mul' a b := by
    obtain ⟨ga, ha⟩ := a
    obtain ⟨gb, hb⟩ := b
    induction ga using Filter.Germ.inductionOn with
    | h fa =>
      induction gb using Filter.Germ.inductionOn with
      | h fb => rfl
  map_zero' := rfl
  map_add' a b := by
    obtain ⟨ga, ha⟩ := a
    obtain ⟨gb, hb⟩ := b
    induction ga using Filter.Germ.inductionOn with
    | h fa =>
      induction gb using Filter.Germ.inductionOn with
      | h fb => rfl

private theorem isUnit_iff_germEval_ne_zero {n : ℕ} {z : Fin n → ℂ} {γ : HolomorphicGerm n z} :
    IsUnit γ ↔ germEval z γ ≠ 0 := by
  refine ⟨fun h => (h.map (germEvalHom z)).ne_zero, fun hnz => ?_⟩
  obtain ⟨g, hg⟩ := γ
  induction g using Filter.Germ.inductionOn with
  | h f =>
    change AnalyticAt ℂ f z at hg
    change f z ≠ 0 at hnz
    let invF : (Fin n → ℂ) → ℂ := fun x => (f x)⁻¹
    have hinv : AnalyticAt ℂ invF z := hg.inv hnz
    refine ⟨⟨⟨(f : Filter.Germ (𝓝 z) ℂ), hg⟩, mkGerm z invF hinv, ?_, ?_⟩, rfl⟩
    · apply Subtype.ext
      change (f : Filter.Germ (𝓝 z) ℂ) * (invF : Filter.Germ (𝓝 z) ℂ) = 1
      rw [← Filter.Germ.coe_mul, ← Filter.Germ.coe_one, Filter.Germ.coe_eq]
      filter_upwards [hg.continuousAt.eventually_ne hnz] with x hx
      simp [invF, hx]
    · apply Subtype.ext
      change (invF : Filter.Germ (𝓝 z) ℂ) * (f : Filter.Germ (𝓝 z) ℂ) = 1
      rw [← Filter.Germ.coe_mul, ← Filter.Germ.coe_one, Filter.Germ.coe_eq]
      filter_upwards [hg.continuousAt.eventually_ne hnz] with x hx
      simp [invF, hx]

/-- Whitney umbrella polynomial `f(x₀, x₁, x₂) = x₀² - x₁² x₂` on `ℂ³`. -/
private def whitneyFn (x : Fin 3 → ℂ) : ℂ :=
  x 0 ^ 2 - x 1 ^ 2 * x 2

private theorem coord_analyticAt {n : ℕ} (i : Fin n) (x : Fin n → ℂ) :
    AnalyticAt ℂ (fun y : Fin n → ℂ => y i) x :=
  (ContinuousLinearMap.proj (R := ℂ) (φ := fun _ : Fin n => ℂ) i).analyticAt x

private theorem whitneyFn_analyticOnNhd : AnalyticOnNhd ℂ whitneyFn Set.univ := by
  intro x _
  exact ((coord_analyticAt 0 x).pow 2).sub
    (((coord_analyticAt 1 x).pow 2).mul (coord_analyticAt 2 x))

private theorem line_analyticAt {n : ℕ} (v : Fin n → ℂ) :
    AnalyticAt ℂ (fun t : ℂ => t • v) 0 :=
  ((ContinuousLinearMap.id ℂ ℂ).smulRight v).analyticAt 0

private theorem line_hasDerivAt {n : ℕ} {F : (Fin n → ℂ) → ℂ} (hF : AnalyticAt ℂ F 0)
    (v : Fin n → ℂ) :
    HasDerivAt (fun t : ℂ => F (t • v)) (fderiv ℂ F 0 v) 0 := by
  have h1 : HasFDerivAt F (fderiv ℂ F 0) 0 := hF.differentiableAt.hasFDerivAt
  have h2 : HasDerivAt (fun t : ℂ => t • v) ((1 : ℂ) • v) 0 :=
    (hasDerivAt_id (0 : ℂ)).smul_const v
  simpa using! h1.comp_hasDerivAt_of_eq (0 : ℂ) h2 (by simp)

private theorem whitneyFn_irreducible_at_zero :
    Irreducible (mkGerm 0 whitneyFn (whitneyFn_analyticOnNhd 0 (Set.mem_univ _))) := by
  refine ⟨?_, fun a b hprod => ?_⟩
  · rw [isUnit_iff_germEval_ne_zero, germEval_mkGerm]
    simp [whitneyFn]
  · by_contra hboth
    have ha_nu : ¬ IsUnit a := fun h => hboth (.inl h)
    have hb_nu : ¬ IsUnit b := fun h => hboth (.inr h)
    obtain ⟨ga, ha⟩ := a
    obtain ⟨gb, hb⟩ := b
    induction ga using Filter.Germ.inductionOn with
    | h A =>
      induction gb using Filter.Germ.inductionOn with
      | h B =>
        change AnalyticAt ℂ A 0 at ha
        change AnalyticAt ℂ B 0 at hb
        have hA0 : A 0 = 0 := by
          by_contra hne
          exact ha_nu (isUnit_iff_germEval_ne_zero.mpr hne)
        have hB0 : B 0 = 0 := by
          by_contra hne
          exact hb_nu (isUnit_iff_germEval_ne_zero.mpr hne)
        have hEq : (fun x => A x * B x) =ᶠ[𝓝 (0 : Fin 3 → ℂ)] whitneyFn := by
          have hval := congrArg Subtype.val hprod.symm
          change (A : Filter.Germ (𝓝 (0 : Fin 3 → ℂ)) ℂ) *
              (B : Filter.Germ (𝓝 (0 : Fin 3 → ℂ)) ℂ) =
            (whitneyFn : Filter.Germ (𝓝 (0 : Fin 3 → ℂ)) ℂ) at hval
          rw [← Filter.Germ.coe_mul, Filter.Germ.coe_eq] at hval
          exact hval
        let LA := fderiv ℂ A 0
        let LB := fderiv ℂ B 0
        have hquad : ∀ v : Fin 3 → ℂ, LA v * LB v = v 0 ^ 2 := fun v => by
          have hsA : Tendsto (fun t : ℂ => t⁻¹ * A (t • v)) (𝓝[≠] 0) (𝓝 (LA v)) := by
            have h := (line_hasDerivAt ha v).tendsto_slope_zero
            simpa [hA0, smul_eq_mul] using h
          have hsB : Tendsto (fun t : ℂ => t⁻¹ * B (t • v)) (𝓝[≠] 0) (𝓝 (LB v)) := by
            have h := (line_hasDerivAt hb v).tendsto_slope_zero
            simpa [hB0, smul_eq_mul] using h
          have hsProd : Tendsto (fun t : ℂ => (t⁻¹ * A (t • v)) * (t⁻¹ * B (t • v)))
              (𝓝[≠] 0) (𝓝 (LA v * LB v)) := hsA.mul hsB
          have hline_cont : ContinuousAt (fun t : ℂ => t • v) 0 :=
            (line_analyticAt v).continuousAt
          have hEqLine : ∀ᶠ t : ℂ in 𝓝[≠] 0,
              (t⁻¹ * A (t • v)) * (t⁻¹ * B (t • v)) = v 0 ^ 2 - t * (v 1 ^ 2 * v 2) := by
            have ht0 : Tendsto (fun t : ℂ => t • v) (𝓝 0) (𝓝 0) := by
              simpa using hline_cont.tendsto
            have hpull := ht0.eventually hEq
            filter_upwards [nhdsWithin_le_nhds hpull, self_mem_nhdsWithin] with t ht hne
            have hne' : t ≠ 0 := hne
            calc
              (t⁻¹ * A (t • v)) * (t⁻¹ * B (t • v))
                  = (t⁻¹) ^ 2 * (A (t • v) * B (t • v)) := by ring
              _ = (t⁻¹) ^ 2 * whitneyFn (t • v) := by rw [ht]
              _ = (t⁻¹) ^ 2 * ((t * v 0) ^ 2 - (t * v 1) ^ 2 * (t * v 2)) := by
                simp [whitneyFn]
              _ = v 0 ^ 2 - t * (v 1 ^ 2 * v 2) := by
                field_simp [hne']
          have hrhs : Tendsto (fun t : ℂ => v 0 ^ 2 - t * (v 1 ^ 2 * v 2))
              (𝓝[≠] 0) (𝓝 (v 0 ^ 2)) := by
            refine tendsto_nhdsWithin_of_tendsto_nhds ?_
            have hlim : Tendsto (fun t : ℂ => v 0 ^ 2 - t * (v 1 ^ 2 * v 2))
                (𝓝 (0 : ℂ)) (𝓝 (v 0 ^ 2 - 0 * (v 1 ^ 2 * v 2))) :=
              (tendsto_const_nhds.sub (tendsto_id.mul tendsto_const_nhds))
            simpa using hlim
          exact tendsto_nhds_unique hsProd (hrhs.congr' (hEqLine.mono fun _ h => h.symm))
        let e0 : Fin 3 → ℂ := ![1, 0, 0]
        let v : Fin 3 → ℂ := ![0, 1, 1]
        have he0 : LA e0 * LB e0 = 1 := by simpa [e0] using hquad e0
        have hLA0 : LA e0 ≠ 0 := left_ne_zero_of_mul_eq_one he0
        have hLB0 : LB e0 ≠ 0 := right_ne_zero_of_mul_eq_one he0
        have hvv : LA v * LB v = 0 := by simpa [v] using hquad v
        have hplus : (LA e0 + LA v) * (LB e0 + LB v) = 1 := by
          have hp : LA (e0 + v) * LB (e0 + v) = 1 := by
            simpa [e0, v] using hquad (e0 + v)
          simpa [LA.map_add, LB.map_add] using hp
        have hminus : (LA e0 - LA v) * (LB e0 - LB v) = 1 := by
          have hm : LA (e0 - v) * LB (e0 - v) = 1 := by
            simpa [e0, v] using hquad (e0 - v)
          simpa [LA.map_sub, LB.map_sub] using hm
        have hcross : LA e0 * LB v + LA v * LB e0 = 0 := by
          have hsub : (LA e0 + LA v) * (LB e0 + LB v) - (LA e0 - LA v) * (LB e0 - LB v) = 0 := by
            rw [hplus, hminus, sub_self]
          linear_combination (1 / 2 : ℂ) * hsub
        have hLAv : LA v = 0 := by
          rcases mul_eq_zero.mp hvv with h | h
          · exact h
          · have : LA v * LB e0 = 0 := by simpa [h] using hcross
            exact (mul_eq_zero.mp this).resolve_right hLB0
        have hLBv : LB v = 0 := by
          have : LA e0 * LB v = 0 := by simpa [hLAv] using hcross
          exact (mul_eq_zero.mp this).resolve_left hLA0
        have hgA : AnalyticAt ℂ (fun t : ℂ => A (t • v)) 0 :=
          ha.comp_of_eq (line_analyticAt v) (by simp)
        have hgB : AnalyticAt ℂ (fun t : ℂ => B (t • v)) 0 :=
          hb.comp_of_eq (line_analyticAt v) (by simp)
        obtain ⟨FA, hFA, hFAeq⟩ := hgA.exists_eventuallyEq_sum_add_pow_mul 2
        obtain ⟨FB, hFB, hFBeq⟩ := hgB.exists_eventuallyEq_sum_add_pow_mul 2
        have hFAeq' : ∀ᶠ t : ℂ in 𝓝 0, A (t • v) = t ^ 2 * FA t := by
          filter_upwards [hFAeq] with t ht
          rw [ht]
          have hdv : deriv (fun t : ℂ => A (t • v)) 0 = 0 := by
            rw [(line_hasDerivAt ha v).deriv]
            exact hLAv
          simp [Finset.sum_range_succ, iteratedDeriv_zero, iteratedDeriv_one, hA0, hdv]
        have hFBeq' : ∀ᶠ t : ℂ in 𝓝 0, B (t • v) = t ^ 2 * FB t := by
          filter_upwards [hFBeq] with t ht
          rw [ht]
          have hdv : deriv (fun t : ℂ => B (t • v)) 0 = 0 := by
            rw [(line_hasDerivAt hb v).deriv]
            exact hLBv
          simp [Finset.sum_range_succ, iteratedDeriv_zero, iteratedDeriv_one, hB0, hdv]
        have hline_cont : ContinuousAt (fun t : ℂ => t • v) 0 :=
          (line_analyticAt v).continuousAt
        have ht0 : Tendsto (fun t : ℂ => t • v) (𝓝 0) (𝓝 0) := by
          simpa using hline_cont.tendsto
        have hcontr : ∀ᶠ t : ℂ in 𝓝[≠] 0, (-1 : ℂ) = t * (FA t * FB t) := by
          filter_upwards [nhdsWithin_le_nhds (ht0.eventually hEq),
            nhdsWithin_le_nhds hFAeq', nhdsWithin_le_nhds hFBeq',
            self_mem_nhdsWithin] with t ht htA htB hne
          have hne' : t ≠ 0 := hne
          have hmul : t ^ 4 * (FA t * FB t) = -t ^ 3 := by
            calc
              t ^ 4 * (FA t * FB t) = (t ^ 2 * FA t) * (t ^ 2 * FB t) := by ring
              _ = A (t • v) * B (t • v) := by rw [← htA, ← htB]
              _ = whitneyFn (t • v) := ht
              _ = -t ^ 3 := by simp [whitneyFn, v]; ring
          have hpow : t ^ 3 ≠ 0 := pow_ne_zero 3 hne'
          apply mul_left_cancel₀ hpow
          calc
            t ^ 3 * (-1 : ℂ) = -t ^ 3 := by ring
            _ = t ^ 4 * (FA t * FB t) := hmul.symm
            _ = t ^ 3 * (t * (FA t * FB t)) := by ring
        have hlhs : Tendsto (fun _ : ℂ => (-1 : ℂ)) (𝓝[≠] 0) (𝓝 (-1 : ℂ)) :=
          tendsto_const_nhds
        have hrhs : Tendsto (fun t : ℂ => t * (FA t * FB t)) (𝓝[≠] 0) (𝓝 (0 : ℂ)) := by
          refine tendsto_nhdsWithin_of_tendsto_nhds ?_
          have hlim : Tendsto (fun t : ℂ => t * (FA t * FB t)) (𝓝 (0 : ℂ))
              (𝓝 (0 * (FA 0 * FB 0))) :=
            tendsto_id.mul (hFA.continuousAt.tendsto.mul hFB.continuousAt.tendsto)
          simpa using hlim
        have heq_neg1_zero : (-1 : ℂ) = 0 :=
          tendsto_nhds_unique (hlhs.congr' hcontr) hrhs
        norm_num at heq_neg1_zero

private theorem whitneyFn_reducible_at (r : ℝ) (hr : 0 < r) :
    ∃ w : Fin 3 → ℂ, dist w 0 < r ∧ whitneyFn w = 0 ∧
      ¬ Irreducible (mkGerm w whitneyFn (whitneyFn_analyticOnNhd w (Set.mem_univ _))) := by
  let w : Fin 3 → ℂ := fun i => if i = 2 then ((r / 2 : ℝ) : ℂ) else 0
  have hw_dist : dist w 0 < r := by
    rw [dist_zero_right, pi_norm_lt_iff hr]
    intro i
    by_cases hi : i = 2
    · subst hi
      simp only [w, ↓reduceIte, Complex.norm_real, Real.norm_of_nonneg (by linarith : 0 ≤ r / 2)]
      linarith
    · simp [w, hi, hr]
  have hw_zero : whitneyFn w = 0 := by
    simp [whitneyFn, w]
  have hw_slit : w 2 ∈ Complex.slitPlane := by
    rw [Complex.mem_slitPlane_iff]
    left
    simp [w]
    linarith
  let s : (Fin 3 → ℂ) → ℂ := fun x => Complex.exp ((1 / 2 : ℂ) * Complex.log (x 2))
  have hs : AnalyticAt ℂ s w :=
    (analyticAt_const.mul ((coord_analyticAt 2 w).clog hw_slit)).cexp'
  let uF : (Fin 3 → ℂ) → ℂ := fun x => x 0 - x 1 * s x
  let vF : (Fin 3 → ℂ) → ℂ := fun x => x 0 + x 1 * s x
  have hu : AnalyticAt ℂ uF w :=
    (coord_analyticAt 0 w).sub ((coord_analyticAt 1 w).mul hs)
  have hv : AnalyticAt ℂ vF w :=
    (coord_analyticAt 0 w).add ((coord_analyticAt 1 w).mul hs)
  refine ⟨w, hw_dist, hw_zero, fun hirr => ?_⟩
  have hfact : mkGerm w whitneyFn (whitneyFn_analyticOnNhd w (Set.mem_univ _)) =
      mkGerm w uF hu * mkGerm w vF hv := by
    apply Subtype.ext
    change (whitneyFn : Filter.Germ (𝓝 w) ℂ) =
      (uF : Filter.Germ (𝓝 w) ℂ) * (vF : Filter.Germ (𝓝 w) ℂ)
    rw [← Filter.Germ.coe_mul, Filter.Germ.coe_eq]
    have hw2_ne : w 2 ≠ 0 := Complex.slitPlane_ne_zero hw_slit
    filter_upwards [(coord_analyticAt 2 w).continuousAt.eventually_ne hw2_ne] with x hx2
    have hs_sq : s x ^ 2 = x 2 := by
      calc
        s x ^ 2 = Complex.exp (↑(2 : ℕ) * ((1 / 2 : ℂ) * Complex.log (x 2))) := by
          simpa [s] using (Complex.exp_nat_mul ((1 / 2 : ℂ) * Complex.log (x 2)) 2).symm
        _ = Complex.exp (Complex.log (x 2)) := by ring_nf
        _ = x 2 := Complex.exp_log hx2
    calc
      whitneyFn x = x 0 ^ 2 - x 1 ^ 2 * x 2 := rfl
      _ = x 0 ^ 2 - x 1 ^ 2 * s x ^ 2 := by rw [hs_sq]
      _ = uF x * vF x := by simp [uF, vF]; ring
  rcases hirr.isUnit_or_isUnit hfact with hu_unit | hv_unit
  · apply (isUnit_iff_germEval_ne_zero.mp hu_unit)
    simp [uF, w]
  · apply (isUnit_iff_germEval_ne_zero.mp hv_unit)
    simp [vF, w]

theorem disproof_impl : ¬ (type_of% @OMA.S_mo_75581.main) := by
  intro hclaim
  obtain ⟨r, hr, hball⟩ :=
    hclaim 3 (by decide) Set.univ isOpen_univ (Set.mem_univ _)
      whitneyFn whitneyFn_analyticOnNhd whitneyFn_irreducible_at_zero
  obtain ⟨w, hw_dist, hw_zero, hw_not_irr⟩ := whitneyFn_reducible_at r hr
  exact hw_not_irr (hball w (Set.mem_univ _) hw_dist hw_zero)

end OMA.P_mo_75581

theorem OMA.disproof : ¬ (type_of% @OMA.S_mo_75581.main) :=
  OMA.P_mo_75581.disproof_impl
