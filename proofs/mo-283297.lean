import OMAStatements.S_mo_283297
import Mathlib.Analysis.Calculus.Deriv.Prod

namespace OMA.S_mo_283297

open Set Filter Function MeasureTheory intervalIntegral
open scoped Topology NNReal Interval

private instance : Nonempty Span := ⟨zeroEnd⟩

private lemma continuous_field (η α μ : ℝ) : Continuous (uncurry (field η α μ)) :=
  (fieldMap η α μ).continuous

private lemma continuous_extend (z : C(Span, Jet)) : Continuous (extend z) :=
  (extendMap z).continuous

private lemma extend_val (z : C(Span, Jet)) (x : Span) : extend z x = z x := by
  simp [extend, projIcc_of_mem _ x.property]

private lemma field_sub (η α μ x : ℝ) (z w : Jet) :
    field η α μ x z - field η α μ x w = field η α μ x (z - w) := by
  ext i
  fin_cases i <;> simp [field, Pi.sub_apply]
  ring

private lemma field_combo (η α μ x a c : ℝ) (z w : Jet) :
    field η α μ x (a • z + c • w) =
      a • field η α μ x z + c • field η α μ x w := by
  ext i
  fin_cases i <;> simp [field, Pi.add_apply, Pi.smul_apply, smul_eq_mul]
  ring

private lemma uniform_bound (η α μ : ℝ) :
    ∃ K : ℝ≥0, ∀ x ∈ Span, ∀ z w,
      dist (field η α μ x z) (field η α μ x w) ≤ (K : ℝ) * dist z w := by
  let M (x : ℝ) := (‖b α x‖ + ‖x + α‖ + ‖μ‖) * ‖η⁻¹‖
  have hM : Continuous M := by unfold M b; fun_prop
  obtain ⟨r, hr, hmax⟩ := isCompact_Icc.exists_isMaxOn
    (show (Span : Set ℝ).Nonempty from ⟨0, zeroEnd.property⟩) hM.continuousOn
  let K : ℝ≥0 := ⟨max 1 (M r), zero_le_one.trans (le_max_left _ _)⟩
  have hK : (1 : ℝ) ≤ K := le_max_left _ _
  refine ⟨K, fun x hx z w => ?_⟩
  rw [dist_eq_norm, dist_eq_norm, field_sub]
  generalize z - w = y
  have hcoord (i : Fin 4) : ‖y i‖ ≤ ‖y‖ := norm_le_pi_norm y i
  have hbasic : ‖y‖ ≤ (K : ℝ) * ‖y‖ := by
    simpa using mul_le_mul_of_nonneg_right hK (norm_nonneg y)
  apply (pi_norm_le_iff_of_nonneg (by positivity)).2
  intro i
  fin_cases i
  · simpa [field] using (hcoord 1).trans hbasic
  · simpa [field] using (hcoord 2).trans hbasic
  · simpa [field] using (hcoord 3).trans hbasic
  · change ‖(b α x * y 2 - (x + α) * y 1 + μ * y 0) / η‖ ≤ _
    calc
      _ ≤ ((‖b α x * y 2‖ + ‖(x + α) * y 1‖) + ‖μ * y 0‖) * ‖η⁻¹‖ := by
        rw [div_eq_mul_inv, norm_mul]
        exact mul_le_mul_of_nonneg_right
          ((norm_add_le _ _).trans (add_le_add (norm_sub_le _ _) le_rfl)) (norm_nonneg _)
      _ ≤ ((‖b α x‖ * ‖y‖ + ‖x + α‖ * ‖y‖) + ‖μ‖ * ‖y‖) * ‖η⁻¹‖ := by
        simp only [norm_mul]
        gcongr <;> apply hcoord
      _ = M x * ‖y‖ := by dsimp [M]; ring
      _ ≤ K * ‖y‖ :=
        mul_le_mul_of_nonneg_right ((hmax hx).trans (le_max_right _ _)) (norm_nonneg _)

private lemma integrand_cont (η α μ : ℝ) (z : C(Span, Jet)) :
    Continuous (fun t => field η α μ t (extend z t)) :=
  (continuous_field η α μ).comp (continuous_id.prodMk (continuous_extend z))

-- Each integration contributes one power of time and one factorial factor.
private lemma iterate_bound (η α μ : ℝ) (v : Jet) {K : ℝ≥0}
    (hK : ∀ x ∈ Span, ∀ z w,
      dist (field η α μ x z) (field η α μ x w) ≤ (K : ℝ) * dist z w)
    (z w : C(Span, Jet)) (n : ℕ) (x : Span) :
    dist (((step η α μ v)^[n] z) x) (((step η α μ v)^[n] w) x) ≤
      (K : ℝ)^n * (x : ℝ)^n / n.factorial * dist z w := by
  induction n generalizing x with
  | zero => simpa using ContinuousMap.dist_apply_le_dist (f := z) (g := w) x
  | succ n ih =>
    let F := step η α μ v
    let f := fun t => field η α μ t (extend (F^[n] z) t)
    let g := fun t => field η α μ t (extend (F^[n] w) t)
    have hf : Continuous f := integrand_cont _ _ _ _
    have hg : Continuous g := integrand_cont _ _ _ _
    have hx := x.property
    have hi {t : ℝ} (ht : t ∈ Icc 0 (x : ℝ)) : t ∈ Span := ⟨ht.1, ht.2.trans hx.2⟩
    let A : ℝ := (K : ℝ)^(n+1) / n.factorial * dist z w
    have hA : Continuous (fun t : ℝ => A * t^n) := by fun_prop
    simp only [iterate_succ_apply']
    change dist (v + ∫ t in 0..(x : ℝ), f t) (v + ∫ t in 0..(x : ℝ), g t) ≤ _
    rw [dist_eq_norm, add_sub_add_left_eq_sub,
      ← integral_sub (hf.intervalIntegrable _ _) (hg.intervalIntegrable _ _)]
    calc
      _ ≤ ∫ t in 0..(x : ℝ), ‖f t - g t‖ := norm_integral_le_integral_norm hx.1
      _ ≤ ∫ t in 0..(x : ℝ), A * t^n := by
        apply integral_mono_on hx.1 ((hf.sub hg).norm.intervalIntegrable _ _)
          (hA.intervalIntegrable _ _)
        intro t ht
        change ‖f t - g t‖ ≤ _
        rw [← dist_eq_norm]
        refine (hK t (hi ht) _ _).trans ?_
        change (K : ℝ) * dist (extend (F^[n] z) (↑(⟨t, hi ht⟩ : Span)))
          (extend (F^[n] w) (↑(⟨t, hi ht⟩ : Span))) ≤ _
        rw [extend_val _ ⟨t, hi ht⟩, extend_val _ ⟨t, hi ht⟩]
        calc
          _ ≤ (K : ℝ) * ((K : ℝ)^n * t^n / n.factorial * dist z w) :=
            mul_le_mul_of_nonneg_left (ih ⟨t, hi ht⟩) K.property
          _ = A * t^n := by dsimp [A]; ring
      _ = _ := by
        rw [intervalIntegral.integral_const_mul, integral_pow, zero_pow (Nat.succ_ne_zero _), sub_zero,
          Nat.factorial_succ, Nat.cast_mul, Nat.cast_succ]
        dsimp [A]
        have hn : (0 : ℝ) < n.factorial := by positivity
        have hs : (0 : ℝ) < (n : ℝ) + 1 := by positivity
        field_simp

private lemma iterate_sup_bound (η α μ : ℝ) (v : Jet) {K : ℝ≥0}
    (hK : ∀ x ∈ Span, ∀ z w,
      dist (field η α μ x z) (field η α μ x w) ≤ (K : ℝ) * dist z w)
    (z w : C(Span, Jet)) (n : ℕ) :
    dist ((step η α μ v)^[n] z) ((step η α μ v)^[n] w) ≤
      (K : ℝ)^n / n.factorial * dist z w := by
  apply ContinuousMap.dist_le_iff_of_nonempty.2
  intro x
  apply (iterate_bound η α μ v hK z w n x).trans
  have hxp : (x : ℝ)^n ≤ 1 := pow_le_one₀ x.property.1 x.property.2
  calc
    _ ≤ (K : ℝ)^n * 1 / n.factorial * dist z w := by gcongr
    _ = _ := by rw [mul_one]

private lemma picard_solve (η α μ : ℝ) (v : Jet) :
    ∃ z : C(Span, Jet), IsFixedPt (step η α μ v) z ∧
      (∀ w, IsFixedPt (step η α μ v) w → w = z) ∧
      Tendsto (fun n => (step η α μ v)^[n] (ContinuousMap.const _ v)) atTop (𝓝 z) := by
  obtain ⟨K, hK⟩ := uniform_bound η α μ
  let F := step η α μ v
  have hlim := FloorSemiring.tendsto_pow_div_factorial_atTop (K : ℝ)
  obtain ⟨m, hm⟩ := (hlim.eventually (gt_mem_nhds zero_lt_one)).exists
  let C : ℝ≥0 := ⟨(K : ℝ)^m / m.factorial, by positivity⟩
  have hc : ContractingWith C F^[m] :=
    ⟨hm, LipschitzWith.of_dist_le_mul (fun z w => iterate_sup_bound η α μ v hK z w m)⟩
  let z := hc.fixedPoint F^[m]
  have hz : IsFixedPt F z := hc.isFixedPt_fixedPoint_iterate
  refine ⟨z, hz, fun w hw => hc.fixedPoint_unique (hw.iterate m), ?_⟩
  apply tendsto_iff_dist_tendsto_zero.2
  have hb (n : ℕ) :
      dist (F^[n] (ContinuousMap.const _ v)) z ≤
        (K : ℝ)^n / n.factorial * dist (ContinuousMap.const _ v) z := by
    conv_lhs => rw [← (hz.iterate n).eq]
    apply iterate_sup_bound η α μ v hK
  exact squeeze_zero (fun _ => dist_nonneg) hb (by simpa using
    (Tendsto.mul_const (dist (ContinuousMap.const _ v) z) hlim))

private lemma span_unique : UniqueDiffOn ℝ Span :=
  uniqueDiffOn_Icc (by norm_num)

private lemma moment_deriv {α x : ℝ} {u : ℝ → Jet} (hx : x ∈ Span)
    (hu : HasDerivWithinAt (fun t => u t 1) (u x 2) Span x) :
    derivWithin (fun t => b α t * u t 1) Span x =
      b α x * u x 2 - (x + α) * u x 1 := by
  have h : HasDerivAt (b α) (-(x + α)) x := by
    unfold b
    convert (((hasDerivAt_const x (1 : ℝ)).sub ((hasDerivAt_id x).pow 2)).div_const 2).add
      ((hasDerivAt_const x α).mul ((hasDerivAt_const x (1 : ℝ)).sub (hasDerivAt_id x))) using 1
    all_goals first | rfl | (funext t; rfl) | (norm_num [id, Pi.sub_apply] <;> ring)
  have hh : HasDerivWithinAt (fun t => b α t * u t 1)
      (-(x + α) * u x 1 + b α x * u x 2) Span x := h.hasDerivWithinAt.mul hu
  rw [hh.derivWithin (span_unique x hx)]
  ring

private lemma jet_equiv {η α μ x : ℝ} {u : ℝ → Jet} (hx : x ∈ Span) :
    (HasDerivWithinAt (fun t => u t 0) (u x 1) Span x ∧
      HasDerivWithinAt (fun t => u t 1) (u x 2) Span x ∧
      HasDerivWithinAt (fun t => u t 2) (u x 3) Span x ∧
      HasDerivWithinAt (fun t => u t 3)
        ((derivWithin (fun t => b α t * u t 1) Span x + μ * u x 0) / η) Span x) ↔
    HasDerivWithinAt u (field η α μ x (u x)) Span x := by
  rw [hasDerivWithinAt_pi]
  constructor
  · rintro ⟨h0, h1, h2, h3⟩ i
    rw [moment_deriv hx h1] at h3
    fin_cases i <;> simpa [field] using ‹HasDerivWithinAt _ _ _ _›
  · intro h
    have h0 := h 0
    have h1 : HasDerivWithinAt (fun t => u t 1) (u x 2) Span x := h 1
    have h2 := h 2
    have h3 := h 3
    rw [moment_deriv hx h1]
    exact ⟨h0, h1, h2, h3⟩

private lemma solve_deriv {η α μ : ℝ} {v : Jet} {z : C(Span, Jet)}
    (hz : IsFixedPt (step η α μ v) z) :
    extend z 0 = v ∧ ∀ x ∈ Span,
      HasDerivWithinAt (extend z) (field η α μ x (extend z x)) Span x := by
  have heq : EqOn (extend z) (ODE.picard (field η α μ) 0 v (extend z)) Span := by
    intro x hx
    rw [extend_val z ⟨x, hx⟩]
    exact congrArg (fun w : C(Span, Jet) => w ⟨x, hx⟩) hz.eq.symm
  refine ⟨(heq zeroEnd.property).trans (ODE.picard_apply₀), fun x hx => ?_⟩
  exact (ODE.hasDerivWithinAt_picard_Icc zeroEnd.property
    (continuous_field η α μ).continuousOn (continuous_extend z).continuousOn
    (fun _ _ => mem_univ _) v hx).congr heq (heq hx)

private lemma ode_unique {η α μ : ℝ} {u w : ℝ → Jet}
    (hu : ∀ x ∈ Span, HasDerivWithinAt u (field η α μ x (u x)) Span x)
    (hw : ∀ x ∈ Span, HasDerivWithinAt w (field η α μ x (w x)) Span x)
    (h0 : u 0 = w 0) : EqOn u w Span := by
  obtain ⟨z, _, huniq, _⟩ := picard_solve η α μ (u 0)
  have aux (a : ℝ → Jet)
      (ha : ∀ x ∈ Span, HasDerivWithinAt a (field η α μ x (a x)) Span x)
      (ha0 : a 0 = u 0) (x : Span) : a x = z x := by
    let c : C(Span, Jet) :=
      ⟨fun t => a t, continuousOn_iff_continuous_domRestrict.mp (HasDerivWithinAt.continuousOn ha)⟩
    have heq : EqOn (extend c) a Span := fun t ht => extend_val c ⟨t, ht⟩
    have hfix : IsFixedPt (step η α μ (u 0)) c := by
      apply ContinuousMap.ext
      intro t
      change ODE.picard (field η α μ) 0 (u 0) (extend c) t = a t
      have ht : [[(0 : ℝ), (t : ℝ)]] ⊆ Span :=
        uIcc_subset_Icc zeroEnd.property t.property
      have heq0 : extend c 0 = a 0 := heq zeroEnd.property
      rw [← ha0, ← heq0, ← heq t.property]
      apply ODE.picard_eq_of_hasDerivAt (continuous_field η α μ).continuousOn _
        (fun _ _ => mem_univ _)
      intro y hy
      rw [heq (ht hy)]
      exact ((ha y (ht hy)).congr heq (heq (ht hy))).mono ht
    exact congrArg (fun k : C(Span, Jet) => k x) (huniq c hfix)
  intro x hx
  exact (aux u hu rfl ⟨x, hx⟩).trans (aux w hw h0.symm ⟨x, hx⟩).symm

private lemma combo_deriv (η α μ a c : ℝ) {u w : ℝ → Jet}
    (hu : ∀ x ∈ Span, HasDerivWithinAt u (field η α μ x (u x)) Span x)
    (hw : ∀ x ∈ Span, HasDerivWithinAt w (field η α μ x (w x)) Span x)
    (x : ℝ) (hx : x ∈ Span) :
    HasDerivWithinAt (fun t => a • u t + c • w t)
      (field η α μ x (a • u x + c • w x)) Span x := by
  rw [field_combo]
  exact ((hu x hx).const_smul a).add ((hw x hx).const_smul c)

private lemma kernel_iff (p q : Jet) :
    shootingDet p q = 0 ↔
      ∃ a c : ℝ, (a ≠ 0 ∨ c ≠ 0) ∧
        a * p 2 + c * q 2 = 0 ∧ a * p 3 + c * q 3 = 0 := by
  constructor
  · intro h
    unfold shootingDet at h
    by_cases h2 : p 2 = 0
    · by_cases h3 : p 3 = 0
      · exact ⟨1, 0, Or.inl one_ne_zero, by simp [h2], by simp [h3]⟩
      · refine ⟨-q 3, p 3, Or.inr h3, ?_, by ring⟩
        linear_combination -h
    · refine ⟨-q 2, p 2, Or.inr h2, by ring, ?_⟩
      linear_combination h
  · rintro ⟨a, c, h, h2, h3⟩
    rcases h with ha | hc
    · apply (mul_eq_zero.mp (show a * shootingDet p q = 0 by
        unfold shootingDet
        linear_combination q 3 * h2 - q 2 * h3)).resolve_left ha
    · apply (mul_eq_zero.mp (show c * shootingDet p q = 0 by
        unfold shootingDet
        linear_combination p 2 * h3 - p 3 * h2)).resolve_left hc

private lemma only_zero_of_zero_displacement {η α μ : ℝ} {u : ℝ → Jet}
    (hu : ∀ x ∈ Span, HasDerivWithinAt u (field η α μ x (u x)) Span x)
    (h0 : ∀ x ∈ Span, u x 0 = 0) (x : ℝ) (hx : x ∈ Span) : u x = 0 := by
  have aux {i j : Fin 4} (hi : ∀ t ∈ Span, u t i = 0)
      (hd : ∀ t ∈ Span, HasDerivWithinAt (fun y => u y i) (u t j) Span t) :
      ∀ t ∈ Span, u t j = 0 := by
    intro t ht
    have hconst := (hasDerivWithinAt_const t Span (0 : ℝ)).congr hi (hi t ht)
    exact ((hd t ht).derivWithin (span_unique t ht)).symm.trans
      (hconst.derivWithin (span_unique t ht))
  have h1 : ∀ t ∈ Span, u t 1 = 0 :=
    aux h0 (fun t ht => (hasDerivWithinAt_pi.mp (hu t ht)) 0)
  have h2 : ∀ t ∈ Span, u t 2 = 0 :=
    aux h1 (fun t ht => (hasDerivWithinAt_pi.mp (hu t ht)) 1)
  have h3 : ∀ t ∈ Span, u t 3 = 0 :=
    aux h2 (fun t ht => (hasDerivWithinAt_pi.mp (hu t ht)) 2)
  ext i
  fin_cases i
  exacts [h0 x hx, h1 x hx, h2 x hx, h3 x hx]

private lemma shooting (η α μ : ℝ) {p q : C(Span, Jet)}
    (hp : IsFixedPt (step η α μ curvature) p) (hq : IsFixedPt (step η α μ shear) q) :
    IsMode η α μ ↔ shootingDet (p oneEnd) (q oneEnd) = 0 := by
  obtain ⟨hp0, hpd⟩ := solve_deriv hp
  obtain ⟨hq0, hqd⟩ := solve_deriv hq
  rw [kernel_iff]
  let combine (a c : ℝ) (t : ℝ) := a • extend p t + c • extend q t
  have hinit (a c : ℝ) : combine a c 0 = ![0, 0, a, c] := by
    unfold combine
    rw [hp0, hq0]
    ext i
    fin_cases i <;> simp [curvature, shear, Pi.add_apply, smul_eq_mul]
  have hd (a c : ℝ) : ∀ x ∈ Span,
      HasDerivWithinAt (combine a c) (field η α μ x (combine a c x)) Span x :=
    combo_deriv η α μ a c hpd hqd
  have hend (a c : ℝ) (i : Fin 4) :
      combine a c 1 i = a * p oneEnd i + c * q oneEnd i := by
    change (a • extend p (↑oneEnd : ℝ) + c • extend q (↑oneEnd : ℝ)) i = _
    rw [extend_val p oneEnd, extend_val q oneEnd]
    rfl
  constructor
  · rintro ⟨u, ⟨x, hx, hn⟩, h0, h1, h2, h3, hu⟩
    have hud : ∀ t ∈ Span, HasDerivWithinAt u (field η α μ t (u t)) Span t :=
      fun t ht => (jet_equiv ht).1 (hu t ht)
    let a := u 0 2
    let c := u 0 3
    have hi : u 0 = combine a c 0 := by
      rw [hinit]
      ext i
      fin_cases i <;> simp [a, c, h0, h1]
    have he := ode_unique hud (hd a c) hi
    have he1 : u 1 = combine a c 1 := he oneEnd.property
    refine ⟨a, c, ?_, ?_, ?_⟩
    · by_contra! h
      apply hn
      rw [he hx]
      simp [combine, h.1, h.2]
    · rw [← hend, ← he1]; exact h2
    · rw [← hend, ← he1]; exact h3
  · rintro ⟨a, c, h, h2, h3⟩
    refine ⟨combine a c, ?_, ?_, ?_, (hend a c 2).trans h2, (hend a c 3).trans h3,
      fun x hx => (jet_equiv hx).2 (hd a c x hx)⟩
    · by_contra! hall
      have hz := only_zero_of_zero_displacement (hd a c) hall 0 zeroEnd.property
      rw [hinit] at hz
      exact h.elim (fun ha => ha (congrFun hz 2)) (fun hc => hc (congrFun hz 3))
    · rw [hinit]; rfl
    · rw [hinit]; rfl

end OMA.S_mo_283297

open OMA.S_mo_283297

theorem OMA.solution : type_of% @OMA.S_mo_283297.main := by
  intro η α μ _
  obtain ⟨p, hp, _, hpconv⟩ := picard_solve η α μ curvature
  obtain ⟨q, hq, _, hqconv⟩ := picard_solve η α μ shear
  exact ⟨p, q, hpconv, hqconv, shooting η α μ hp hq⟩
