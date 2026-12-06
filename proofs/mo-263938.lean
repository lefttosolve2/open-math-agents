import OMAStatements.S_mo_263938

/-!
The bounded substitution `arctan` conjugates the nonlinear equation to heat flow.
A quadratic parabolic barrier gives exterior-independent control. For the
propagation witness, the second finite difference of a Gaussian primitive
smooths triangular initial data having support away from the observation ball.
-/

open scoped BigOperators Topology
open Set Filter MeasureTheory

namespace OMA.S_mo_263938

noncomputable section

@[simp] theorem coordinateLine_zero {n : ℕ} (x : Point n) (i : Fin n) :
    coordinateLine x i 0 = x := by
  simp [coordinateLine]

theorem coordinateLine_apply {n : ℕ} (x : Point n) (i j : Fin n) (s : ℝ) :
    coordinateLine x i s j = x j + if j = i then s else 0 := by
  by_cases h : j = i
  · subst j
    simp [coordinateLine]
  · simp [coordinateLine, h]

def transformed {n : ℕ} (u : ℝ → Point n → ℝ) : ℝ → Point n → ℝ :=
  fun t x => Real.arctan (u t x)

private theorem arctan_first (f : ℝ → ℝ) (x : ℝ) (h : DifferentiableAt ℝ f x) :
    deriv (fun s => Real.arctan (f s)) x = (1 + f x ^ 2)⁻¹ * deriv f x :=
  ((Real.hasDerivAt_arctan' (f x)).comp x h.hasDerivAt).deriv

private theorem arctan_second (f : ℝ → ℝ) (x : ℝ) (hf : Differentiable ℝ f)
    (hdf : DifferentiableAt ℝ (deriv f) x) :
    HasDerivAt (deriv (fun s => Real.arctan (f s)))
      ((1 + f x ^ 2)⁻¹ * (deriv (deriv f) x -
        2 * f x / (1 + f x ^ 2) * deriv f x ^ 2)) x := by
  have heq : deriv (fun s => Real.arctan (f s)) =
      fun s => (1 + f s ^ 2)⁻¹ * deriv f s := by
    funext s
    exact arctan_first f s (hf s)
  have hne : 1 + f x ^ 2 ≠ 0 := by positivity
  rw [heq]
  have hinv : HasDerivAt (fun s => (1 + f s ^ 2)⁻¹)
      (-(2 * f x * deriv f x) / (1 + f x ^ 2) ^ 2) x := by
    convert (((hf x).hasDerivAt.pow 2).const_add 1).inv hne using 1 <;>
      first | rfl | simp [pow_one]
  convert hinv.mul hdf.hasDerivAt using 1 <;> first | rfl | (field_simp [hne] <;> ring)

theorem transformed_regular {n : ℕ} {u : ℝ → Point n → ℝ} {t : ℝ} {x : Point n}
    (h : RegularAt u t x) : RegularAt (transformed u) t x := by
  refine ⟨((Real.hasDerivAt_arctan' (u t x)).comp t h.1.hasDerivAt).differentiableAt, ?_⟩
  intro i
  obtain ⟨hi, hii⟩ := h.2 i
  constructor
  · intro s
    exact ((Real.hasDerivAt_arctan' (slice u t x i s)).comp s (hi s).hasDerivAt).differentiableAt
  · exact (arctan_second (slice u t x i) 0 hi hii).differentiableAt

theorem transformed_heat_iff {n : ℕ} {u : ℝ → Point n → ℝ} {t : ℝ} {x : Point n}
    (h : RegularAt u t x) :
    deriv (fun s => transformed u s x) t = laplacian (transformed u) t x ↔
      deriv (fun s => u s x) t = laplacian u t x -
        (2 * u t x / (1 + u t x ^ 2)) * gradientNormSq u t x := by
  have hsum : laplacian (transformed u) t x =
      (1 + u t x ^ 2)⁻¹ * (laplacian u t x -
        2 * u t x / (1 + u t x ^ 2) * gradientNormSq u t x) := by
    unfold laplacian gradientNormSq
    rw [Finset.mul_sum, ← Finset.sum_sub_distrib, Finset.mul_sum]
    apply Finset.sum_congr rfl
    intro i _
    obtain ⟨hi, hii⟩ := h.2 i
    have hc := (arctan_second (slice u t x i) 0 hi hii).deriv
    change deriv (deriv (fun s => Real.arctan (slice u t x i s))) 0 = _
    rw [hc]
    simp [slice, spatialD]
  have htime := arctan_first (fun s => u s x) t h.1
  change deriv (fun s => transformed u s x) t = _ at htime
  rw [htime, hsum]
  constructor
  · exact mul_left_cancel₀ (by positivity : (1 + u t x ^ 2)⁻¹ ≠ 0)
  · intro he
    rw [he]

private theorem second_nonpos_at_local_max {f : ℝ → ℝ} {s : ℝ}
    (hmax : IsLocalMax f s) (hcts : ContinuousAt f s) : deriv (deriv f) s ≤ 0 := by
  by_contra! hpos
  have hmin : IsLocalMin f s := isLocalMin_of_deriv_deriv_pos hpos hmax.deriv_eq_zero hcts
  have heq : f =ᶠ[𝓝 s] fun _ => f s :=
    (hmax.and hmin).mono fun _ hy => le_antisymm hy.1 hy.2
  have hz : deriv (deriv f) s = 0 := by
    rw [heq.deriv.deriv_eq]
    have hd : deriv (fun _ : ℝ => f s) = fun _ => 0 := by
      funext z
      exact deriv_const z (f s)
    rw [hd, deriv_const]
  exact (ne_of_gt hpos) hz

private theorem time_deriv_nonneg_at_max {f : ℝ → ℝ} {s : ℝ}
    (hs : 0 < s) (hmax : IsMaxOn f (Icc 0 s) s) (hdf : DifferentiableAt ℝ f s) :
    0 ≤ deriv f s := by
  have hlocal : IsLocalMaxOn f (Iic s) s := by
    change ∀ᶠ t in 𝓝[Iic s] s, f t ≤ f s
    rw [← nhdsWithin_Icc_eq_nhdsLE hs]
    have hmem : ∀ᶠ t in 𝓝[Icc 0 s] s, t ∈ Icc 0 s := self_mem_nhdsWithin
    exact hmem.mono fun _ ht => hmax ht
  have htangent : (-1 : ℝ) ∈ posTangentConeAt (Iic s) s := by
    apply mem_posTangentConeAt_of_segment_subset
    exact (convex_Iic s).segment_subset (by simp) (by simp)
  have hineq := hlocal.hasFDerivWithinAt_nonpos
      hdf.hasDerivAt.hasFDerivAt.hasFDerivWithinAt htangent
  simpa using hineq

private theorem strict_maximum_principle {n : ℕ} (w : ℝ → Point n → ℝ)
    (x : Point n) (r stop : ℝ) (hr : 0 < r) (ht : 0 < stop)
    (hc : ContinuousOn (Function.uncurry w) (Icc 0 stop ×ˢ Metric.closedBall x r))
    (hb : ∀ y ∈ Metric.closedBall x r, w 0 y ≤ 0)
    (hs : ∀ t ∈ Icc 0 stop, ∀ y ∈ Metric.sphere x r, w t y ≤ 0)
    (hp : ∀ t ∈ Ioc 0 stop, ∀ y ∈ Metric.ball x r,
      RegularAt w t y ∧ deriv (fun s => w s y) t - laplacian w t y < 0) :
    w stop x ≤ 0 := by
  by_contra! hpos
  have hx : x ∈ Metric.closedBall x r := Metric.mem_closedBall_self hr.le
  have htx : (stop, x) ∈ Icc 0 stop ×ˢ Metric.closedBall x r := ⟨⟨ht.le, le_rfl⟩, hx⟩
  have hcompact : IsCompact (Icc 0 stop ×ˢ Metric.closedBall x r) :=
    isCompact_Icc.prod (isCompact_closedBall x r)
  obtain ⟨⟨t, y⟩, ⟨htr, hyr⟩, hm⟩ := hcompact.exists_isMaxOn ⟨_, htx⟩ hc
  have hmy : 0 < w t y := hpos.trans_le (hm htx)
  have htp : 0 < t := by
    rcases htr.1.eq_or_lt with heq | hlt
    · exact False.elim ((not_lt_of_ge (hb y hyr)) (heq ▸ hmy))
    · exact hlt
  have hyr' : y ∈ Metric.ball x r := by
    rcases (Metric.mem_closedBall.mp hyr).lt_or_eq with hlt | heq
    · exact Metric.mem_ball.mpr hlt
    · exact False.elim ((not_lt_of_ge (hs t htr y (Metric.mem_sphere.mpr heq))) hmy)
  obtain ⟨hreg, hstrict⟩ := hp t ⟨htp, htr.2⟩ y hyr'
  have htime : 0 ≤ deriv (fun s => w s y) t := by
    apply time_deriv_nonneg_at_max htp _ hreg.1
    intro s hst
    exact hm (show (s, y) ∈ Icc 0 stop ×ˢ Metric.closedBall x r from
      ⟨⟨hst.1, hst.2.trans htr.2⟩, hyr⟩)
  have hspace : laplacian w t y ≤ 0 := by
    unfold laplacian
    apply Finset.sum_nonpos
    intro i _
    apply second_nonpos_at_local_max _ ((hreg.2 i).1 0).continuousAt
    have hline : ContinuousAt (coordinateLine y i) 0 := by
      unfold coordinateLine
      fun_prop
    have hball : ∀ᶠ s in 𝓝 (0 : ℝ), coordinateLine y i s ∈ Metric.ball x r :=
      hline.eventually (Metric.isOpen_ball.mem_nhds (by simpa using hyr'))
    filter_upwards [hball] with s hsb
    have hsprod : (t, coordinateLine y i s) ∈ Icc 0 stop ×ˢ Metric.closedBall x r :=
      ⟨htr, Metric.ball_subset_closedBall hsb⟩
    simpa [slice] using hm hsprod
  linarith

private theorem coord_norm_sq {n : ℕ} (x y : Point n) (i : Fin n) (s : ℝ) :
    ‖coordinateLine y i s - x‖ ^ 2 = ‖y - x‖ ^ 2 + (2 * (y i - x i) * s + s ^ 2) := by
  rw [EuclideanSpace.real_norm_sq_eq, EuclideanSpace.real_norm_sq_eq (y - x)]
  simp only [PiLp.sub_apply, coordinateLine_apply]
  have hsum : (∑ j : Fin n, if j = i then 2 * (y i - x i) * s + s ^ 2 else 0) =
      2 * (y i - x i) * s + s ^ 2 := by simp
  rw [← hsum, ← Finset.sum_add_distrib]
  apply Finset.sum_congr rfl
  intro j _
  by_cases h : j = i
  · simp [h]
    ring
  · simp [h]

private theorem quad_deriv (a b c : ℝ) :
    deriv (fun s : ℝ => a + b * s + c * s ^ 2) = fun s => b + c * (2 * s) := by
  funext s
  convert
    (((hasDerivAt_id s).const_mul b).const_add a).add
      (((hasDerivAt_id s).pow 2).const_mul c) |>.deriv using 1 <;>
    first | rfl | simp [pow_one]

private theorem barrier_comparison {n : ℕ} (v : ℝ → Point n → ℝ)
    (x : Point n) (r stop a b : ℝ) (hr : 0 < r) (ht : 0 < stop) (hab : a < b)
    (hc : ContinuousOn (Function.uncurry v) (Icc 0 stop ×ˢ Metric.closedBall x r))
    (hb : ∀ y ∈ Metric.closedBall x r, v 0 y ≤ a)
    (hs : ∀ t ∈ Icc 0 stop, ∀ y ∈ Metric.sphere x r, v t y ≤ b)
    (hp : ∀ t ∈ Ioc 0 stop, ∀ y ∈ Metric.ball x r,
      RegularAt v t y ∧ deriv (fun s => v s y) t = laplacian v t y) :
    v stop x ≤ a + ((b - a) / r ^ 2) * (2 * (n : ℝ) * stop) := by
  by_contra! hpos
  let c := (b - a) / r ^ 2
  let ε := (v stop x - (a + c * (2 * (n : ℝ) * stop))) / (2 * stop)
  have hcpos : 0 < c := div_pos (sub_pos.mpr hab) (by positivity)
  have hepos : 0 < ε := div_pos (sub_pos.mpr hpos) (by positivity)
  let w (s : ℝ) (y : Point n) := v s y - (a + c * (‖y - x‖ ^ 2 + 2 * (n : ℝ) * s) + ε * s)
  have hwcts : ContinuousOn (Function.uncurry w) (Icc 0 stop ×ˢ Metric.closedBall x r) := by
    change ContinuousOn (fun p : ℝ × Point n => v p.1 p.2 -
      (a + c * (‖p.2 - x‖ ^ 2 + 2 * (n : ℝ) * p.1) + ε * p.1)) _
    exact hc.sub (by fun_prop)
  have hwbot : ∀ y ∈ Metric.closedBall x r, w 0 y ≤ 0 := by
    intro y hy
    have hineq := hb y hy
    have hmul : 0 ≤ c * ‖y - x‖ ^ 2 := by positivity
    simp [w]
    linarith
  have hwside : ∀ s ∈ Icc 0 stop, ∀ y ∈ Metric.sphere x r, w s y ≤ 0 := by
    intro s hst y hy
    have hrn : ‖y - x‖ = r := by simpa [dist_eq_norm] using Metric.mem_sphere.mp hy
    have hmul : c * r ^ 2 = b - a := div_mul_cancel₀ _ (by positivity)
    have hspos := hst.1
    have htime1 : 0 ≤ c * (2 * (n : ℝ) * s) := by positivity
    have htime2 : 0 ≤ ε * s := by positivity
    have hineq := hs s hst y hy
    dsimp [w]
    rw [hrn, mul_add, hmul]
    linarith
  have hwreg : ∀ s ∈ Ioc 0 stop, ∀ y ∈ Metric.ball x r,
      RegularAt w s y ∧ deriv (fun t => w t y) s - laplacian w s y < 0 := by
    intro s hst y hy
    obtain ⟨hreg, hv⟩ := hp s hst y hy
    have htbar : HasDerivAt (fun t : ℝ => a + c * (‖y - x‖ ^ 2 + 2 * (n : ℝ) * t) + ε * t)
        (c * (2 * (n : ℝ)) + ε) s := by
      convert
        (((((hasDerivAt_id s).const_mul (2 * (n : ℝ))).const_add (‖y - x‖ ^ 2)).const_mul c).const_add a).add
          ((hasDerivAt_id s).const_mul ε) using 1 <;> first | rfl | simp
    have htfull := hreg.1.hasDerivAt.sub htbar
    have hsl (i : Fin n) : slice w s y i = fun z => slice v s y i z -
        ((a + c * (‖y - x‖ ^ 2 + 2 * (n : ℝ) * s) + ε * s) +
          (c * (2 * (y i - x i))) * z + c * z ^ 2) := by
      funext z
      simp only [slice, w, coord_norm_sq]
      ring
    have hd (i : Fin n) : deriv (slice w s y i) = fun z => deriv (slice v s y i) z -
        (c * (2 * (y i - x i)) + c * (2 * z)) := by
      funext z
      rw [hsl]
      change deriv (slice v s y i - (fun z : ℝ =>
        (a + c * (‖y - x‖ ^ 2 + 2 * (n : ℝ) * s) + ε * s) +
          (c * (2 * (y i - x i))) * z + c * z ^ 2)) z = _
      rw [deriv_sub ((hreg.2 i).1 z) (by fun_prop)]
      exact congrArg (fun m => deriv (slice v s y i) z - m)
        (congrFun (quad_deriv _ _ _) z)
    have hdd (i : Fin n) : HasDerivAt (deriv (slice w s y i))
        (deriv (deriv (slice v s y i)) 0 - c * 2) 0 := by
      rw [hd]
      convert (hreg.2 i).2.hasDerivAt.sub
        ((((hasDerivAt_id (0 : ℝ)).const_mul 2).const_mul c).const_add (c * (2 * (y i - x i))))
          using 1 <;> first | rfl | simp
    constructor
    · refine ⟨htfull.differentiableAt, fun i => ⟨?_, (hdd i).differentiableAt⟩⟩
      rw [hsl]
      exact (hreg.2 i).1.sub (by fun_prop)
    · have hlap : laplacian w s y = laplacian v s y - (n : ℝ) * (c * 2) := by
        unfold laplacian
        simp only [(hdd _).deriv, Finset.sum_sub_distrib, Finset.sum_const, Finset.card_univ,
          Fintype.card_fin, nsmul_eq_mul]
      change deriv ((fun t : ℝ => v t y) - (fun t : ℝ =>
        a + c * (‖y - x‖ ^ 2 + 2 * (n : ℝ) * t) + ε * t)) s - laplacian w s y < 0
      rw [htfull.deriv, hlap, hv]
      nlinarith
  have hres := strict_maximum_principle w x r stop hr ht hwcts hwbot hwside hwreg
  have hdenom : 2 * stop ≠ 0 := by positivity
  have hmul : ε * (2 * stop) = v stop x - (a + c * (2 * (n : ℝ) * stop)) :=
    div_mul_cancel₀ _ hdenom
  simp [w] at hres
  linarith

theorem arctan_pseudolocality {n : ℕ} {u : ℝ → Point n → ℝ} {T : ℝ}
    (hu : Solves u T) {x₀ x : Point n} {R K t : ℝ}
    (hR : 0 < R) (hK : 0 ≤ K) (ht : t ∈ Ioo 0 T)
    (hx : x ∈ Metric.ball x₀ (R / 2)) (htime : 16 * (n : ℝ) * t ≤ R ^ 2)
    (hinit : ∀ y ∈ Metric.ball x₀ R, |u 0 y| ≤ K) :
    |u t x| ≤ Real.tan ((Real.arctan K + Real.pi / 2) / 2) := by
  let a := Real.arctan K
  let b := Real.pi / 2
  have hab : a < b := Real.arctan_lt_pi_div_two K
  have ha : 0 ≤ a := Real.arctan_nonneg.mpr hK
  have hb : 0 < b := ha.trans_lt hab
  have hbound (σ : ℝ) (hσ : |σ| ≤ 1) : σ * transformed u t x ≤ (a + b) / 2 := by
    let v (s : ℝ) (y : Point n) := σ * transformed u s y
    have hcts : ContinuousOn (Function.uncurry v) (Icc 0 t ×ˢ Metric.closedBall x (R / 2)) := by
      have hsub : Icc 0 t ×ˢ Metric.closedBall x (R / 2) ⊆ Ico 0 T ×ˢ (univ : Set (Point n)) := by
        intro p hp
        exact ⟨⟨hp.1.1, hp.1.2.trans_lt ht.2⟩, mem_univ _⟩
      change ContinuousOn (fun p : ℝ × Point n => σ * Real.arctan (Function.uncurry u p)) _
      exact (Real.continuous_arctan.comp_continuousOn (hu.1.mono hsub)).const_mul σ
    have habs (s : ℝ) (y : Point n) : |transformed u s y| ≤ b :=
      abs_le.2 ⟨(Real.neg_pi_div_two_lt_arctan _).le, (Real.arctan_lt_pi_div_two _).le⟩
    have hσle (q m : ℝ) (hm : |q| ≤ m) : σ * q ≤ m := by
      calc
        σ * q ≤ |σ * q| := le_abs_self _
        _ = |σ| * |q| := abs_mul _ _
        _ ≤ 1 * |q| := mul_le_mul_of_nonneg_right hσ (abs_nonneg _)
        _ ≤ m := by simpa using hm
    have hbot : ∀ y ∈ Metric.closedBall x (R / 2), v 0 y ≤ a := by
      intro y hy
      have hy' : y ∈ Metric.ball x₀ R := by
        rw [Metric.mem_ball] at hx ⊢
        have htri := dist_triangle y x x₀
        have hyd := Metric.mem_closedBall.mp hy
        linarith
      have hinit' := abs_le.mp (hinit y hy')
      apply hσle
      apply abs_le.mpr
      refine ⟨?_, Real.arctan_le_arctan_iff.mpr hinit'.2⟩
      simpa [a, Real.arctan_neg, transformed] using Real.arctan_le_arctan_iff.mpr hinit'.1
    have hside : ∀ s ∈ Icc 0 t, ∀ y ∈ Metric.sphere x (R / 2), v s y ≤ b := by
      intro s _ y _
      exact hσle _ _ (habs s y)
    have hheat : ∀ s ∈ Ioc 0 t, ∀ y ∈ Metric.ball x (R / 2),
        RegularAt v s y ∧ deriv (fun z => v z y) s = laplacian v s y := by
      intro s hs y _
      obtain ⟨hreg, hEq⟩ := hu.2 s ⟨hs.1, hs.2.trans_lt ht.2⟩ y
      have hf := transformed_regular hreg
      have hEq' := (transformed_heat_iff hreg).2 hEq
      have hder (i : Fin n) : deriv (slice v s y i) = fun z =>
          σ * deriv (slice (transformed u) s y i) z := by
        funext z
        change deriv (fun z => σ * slice (transformed u) s y i z) z = _
        exact ((hf.2 i).1 z).hasDerivAt.const_mul σ |>.deriv
      constructor
      · refine ⟨hf.1.const_mul σ, fun i => ⟨(hf.2 i).1.const_mul σ, ?_⟩⟩
        rw [hder]
        exact (hf.2 i).2.const_mul σ
      · have hlap : laplacian v s y = σ * laplacian (transformed u) s y := by
          unfold laplacian
          rw [Finset.mul_sum]
          apply Finset.sum_congr rfl
          intro i _
          rw [hder]
          exact (hf.2 i).2.hasDerivAt.const_mul σ |>.deriv
        change deriv (fun z => σ * transformed u z y) s = _
        rw [hf.1.hasDerivAt.const_mul σ |>.deriv, hEq', hlap]
    have hcomp := barrier_comparison v x (R / 2) t a b (by positivity) ht.1 hab hcts hbot hside hheat
    have hineq : (b - a) / (R / 2) ^ 2 * (2 * (n : ℝ) * t) ≤ (b - a) / 2 := by
      have hpos : 0 < (R / 2) ^ 2 := by positivity
      rw [div_mul_eq_mul_div, div_le_iff₀ hpos]
      have hh := mul_le_mul_of_nonneg_left htime (sub_nonneg.mpr hab.le)
      linarith only [show (b - a) * (16 * (n : ℝ) * t) ≤ (b - a) * R ^ 2 from hh]
    change v t x ≤ _
    linarith
  have hplus : transformed u t x ≤ (a + b) / 2 := by simpa using hbound 1 (by norm_num)
  have hminus : -transformed u t x ≤ (a + b) / 2 := by simpa using hbound (-1) (by norm_num)
  have hmid : (a + b) / 2 ∈ Ioo (-(Real.pi / 2)) (Real.pi / 2) :=
    ⟨by change -b < _; linarith, by change _ < b; linarith⟩
  rw [abs_le]
  constructor
  · apply Real.arctan_le_arctan_iff.mp
    rw [Real.arctan_neg, Real.arctan_tan hmid.1 hmid.2]
    change -((a + b) / 2) ≤ transformed u t x
    linarith
  · apply Real.arctan_le_arctan_iff.mp
    rw [Real.arctan_tan hmid.1 hmid.2]
    exact hplus

private def gauss (z : ℝ) : ℝ := Real.exp (-z ^ 2)

private def gaussPrim (z : ℝ) : ℝ := ∫ s in 0..z, gauss s

private def gaussHalf : ℝ := ∫ s in Ioi (0 : ℝ), gauss s

private theorem gauss_continuous : Continuous gauss := by
  unfold gauss
  fun_prop

private theorem gaussIntegrable : Integrable gauss := by
  convert integrable_exp_neg_mul_sq (b := (1 : ℝ)) one_pos using 1
  funext x
  simp [gauss]

private theorem gaussPrim_deriv (z : ℝ) : HasDerivAt gaussPrim (gauss z) z :=
  intervalIntegral.integral_hasDerivAt_right (gauss_continuous.intervalIntegrable 0 z)
    gauss_continuous.stronglyMeasurable.stronglyMeasurableAtFilter gauss_continuous.continuousAt

private theorem gaussPrim_limit : Tendsto gaussPrim atTop (𝓝 gaussHalf) :=
  intervalIntegral_tendsto_integral_Ioi 0 gaussIntegrable.integrableOn tendsto_id

private theorem gaussPrim_neg (z : ℝ) : gaussPrim (-z) = -gaussPrim z := by
  unfold gaussPrim
  have h := intervalIntegral.integral_comp_neg (f := gauss) (a := 0) (b := z)
  have hneg (s : ℝ) : gauss (-s) = gauss s := by simp [gauss]
  simp only [hneg, neg_zero] at h
  rw [intervalIntegral.integral_symm (-z) 0, ← h]

private theorem gaussPrim_mono : Monotone gaussPrim := by
  apply (strictMono_of_deriv_pos (f := gaussPrim) ?_).monotone
  intro z
  rw [(gaussPrim_deriv z).deriv]
  exact Real.exp_pos _

private theorem gaussPrim_le (z : ℝ) : gaussPrim z ≤ gaussHalf :=
  ge_of_tendsto gaussPrim_limit ((eventually_ge_atTop z).mono fun _ h => gaussPrim_mono h)

private theorem gaussHalf_nonneg : 0 ≤ gaussHalf := by
  simpa [gaussPrim] using gaussPrim_le 0

private theorem abs_gaussPrim_le (z : ℝ) : |gaussPrim z| ≤ gaussHalf := by
  refine abs_le.mpr ⟨?_, gaussPrim_le z⟩
  have h := gaussPrim_le (-z)
  rw [gaussPrim_neg] at h
  linarith

private theorem gauss_deriv (z : ℝ) : HasDerivAt gauss (-(2 * z) * gauss z) z := by
  convert ((hasDerivAt_id z).pow 2).neg.exp using 1 <;>
    first | rfl | simp [pow_one, mul_comm, gauss]

private theorem gauss_tail_bound {z : ℝ} (hz : 0 ≤ z) :
    z * (gaussHalf - gaussPrim z) ≤ gauss z / 2 := by
  have hdiff : Tendsto (fun q => z * (gaussPrim q - gaussPrim z)) atTop
      (𝓝 (z * (gaussHalf - gaussPrim z))) :=
    (gaussPrim_limit.sub_const _).const_mul z
  apply le_of_tendsto hdiff
  filter_upwards [eventually_ge_atTop z] with q hq
  have hgi : IntervalIntegrable gauss volume z q := gauss_continuous.intervalIntegrable z q
  have hmul : IntervalIntegrable (fun s => s * gauss s) volume z q :=
    (continuous_id.mul gauss_continuous).intervalIntegrable z q
  have hsplit : gaussPrim q - gaussPrim z = ∫ s in z..q, gauss s := by
    have h := intervalIntegral.integral_add_adjacent_intervals
      (gauss_continuous.intervalIntegrable 0 z) hgi
    unfold gaussPrim
    linarith
  have hle : (∫ s in z..q, z * gauss s) ≤ ∫ s in z..q, s * gauss s :=
    intervalIntegral.integral_mono_on hq (gauss_continuous.const_mul z |>.intervalIntegrable z q)
      hmul (fun s hs => mul_le_mul_of_nonneg_right hs.1 (Real.exp_pos _).le)
  have hint : (∫ s in z..q, s * gauss s) = gauss z / 2 - gauss q / 2 := by
    have hcalc (s : ℝ) : HasDerivAt (fun q => (-1 / 2 : ℝ) * gauss q) (s * gauss s) s := by
      convert (gauss_deriv s).const_mul (-1 / 2 : ℝ) using 1 <;> first | rfl | ring
    rw [intervalIntegral.integral_eq_sub_of_hasDerivAt (fun s _ => hcalc s) hmul]
    ring
  rw [hsplit, ← intervalIntegral.integral_const_mul]
  exact hle.trans (by rw [hint]; have hp : 0 < gauss q := Real.exp_pos _; linarith)

private def gaussSecond (z : ℝ) : ℝ := z * gaussPrim z + gauss z / 2

private theorem gaussSecond_deriv (z : ℝ) : HasDerivAt gaussSecond (gaussPrim z) z := by
  convert ((hasDerivAt_id z).mul (gaussPrim_deriv z)).add ((gauss_deriv z).div_const 2) using 1 <;>
    first | rfl | (simp only [id_eq]; ring)

private theorem gaussSecond_approx (z : ℝ) :
    0 ≤ gaussSecond z - gaussHalf * |z| ∧ gaussSecond z - gaussHalf * |z| ≤ 1 / 2 := by
  have hne : gaussSecond (-z) = gaussSecond z := by
    simp [gaussSecond, gaussPrim_neg, gauss]
  have hpos (s : ℝ) (hs : 0 ≤ s) :
      0 ≤ gaussSecond s - gaussHalf * s ∧ gaussSecond s - gaussHalf * s ≤ 1 / 2 := by
    have h1 := gauss_tail_bound hs
    have h2 := mul_nonneg hs (sub_nonneg.mpr (gaussPrim_le s))
    have h3 : gauss s ≤ 1 := Real.exp_le_one_iff.mpr (neg_nonpos.mpr (sq_nonneg s))
    unfold gaussSecond
    constructor <;> linarith
  rcases le_or_gt 0 z with hz | hz
  · simpa [abs_of_nonneg hz] using hpos z hz
  · simpa [abs_of_neg hz, hne] using hpos (-z) (by linarith)

private def heatRamp (t z : ℝ) : ℝ :=
  if 0 < t then (2 * Real.sqrt t) * gaussSecond (z / (2 * Real.sqrt t)) else gaussHalf * |z|

private theorem heatRamp_approx (t z : ℝ) :
    |heatRamp t z - gaussHalf * (|z|)| ≤ Real.sqrt t := by
  by_cases ht : 0 < t
  · let d := 2 * Real.sqrt t
    have hp : 0 < d := by dsimp [d]; positivity
    have heq : d * (gaussHalf * |z / d|) = gaussHalf * |z| := by
      rw [abs_div, abs_of_pos hp]
      field_simp [hp.ne']
    have h := gaussSecond_approx (z / d)
    rw [heatRamp, if_pos ht]
    change |d * gaussSecond (z / d) - gaussHalf * (|z|)| ≤ _
    rw [← heq, ← mul_sub, abs_of_nonneg (mul_nonneg hp.le h.1)]
    calc
      d * (gaussSecond (z / d) - gaussHalf * |z / d|) ≤ d * (1 / 2) :=
        mul_le_mul_of_nonneg_left h.2 hp.le
      _ = Real.sqrt t := by dsimp [d]; ring
  · simp [heatRamp, ht, Real.sqrt_nonneg]

private theorem heatRamp_continuous : Continuous (Function.uncurry heatRamp) := by
  rw [continuous_iff_continuousAt]
  rintro ⟨t, z⟩
  have hbase : Continuous (fun p : ℝ × ℝ => gaussHalf * |p.2|) := by fun_prop
  rcases lt_trichotomy 0 t with ht | ht | ht
  · have hpos : ∀ᶠ p : ℝ × ℝ in 𝓝 (t, z), 0 < p.1 :=
      continuous_fst.continuousAt.eventually (Ioi_mem_nhds ht)
    have hs : ContinuousAt (fun p : ℝ × ℝ => p.2 / (2 * Real.sqrt p.1)) (t, z) := by
      fun_prop (disch := positivity)
    have hg : Continuous gaussSecond :=
      continuous_iff_continuousAt.mpr (fun q => (gaussSecond_deriv q).continuousAt)
    have hcts : ContinuousAt (fun p : ℝ × ℝ => (2 * Real.sqrt p.1) *
        gaussSecond (p.2 / (2 * Real.sqrt p.1))) (t, z) :=
      (by fun_prop : ContinuousAt (fun p : ℝ × ℝ => 2 * Real.sqrt p.1) (t, z)).mul
        (hg.continuousAt.comp (f := fun p : ℝ × ℝ => p.2 / (2 * Real.sqrt p.1)) hs)
    apply hcts.congr
    filter_upwards [hpos] with p hp
    exact (if_pos hp).symm
  · subst t
    have hlim : Tendsto (fun p : ℝ × ℝ => heatRamp p.1 p.2 - gaussHalf * |p.2|)
        (𝓝 (0, z)) (𝓝 0) := by
      have hs : Tendsto (fun p : ℝ × ℝ => Real.sqrt p.1) (𝓝 (0, z)) (𝓝 0) := by
        have hsc : ContinuousAt (fun p : ℝ × ℝ => Real.sqrt p.1) (0, z) := by fun_prop
        simpa only [Real.sqrt_zero] using hsc.tendsto
      exact squeeze_zero_norm' (Eventually.of_forall (fun p : ℝ × ℝ => by
          simpa only [Real.norm_eq_abs] using heatRamp_approx p.1 p.2)) hs
    change Tendsto (fun p : ℝ × ℝ => heatRamp p.1 p.2) _ (𝓝 (heatRamp 0 z))
    convert hlim.add hbase.continuousAt using 1
    · funext p
      ring
    · simp [heatRamp]
  · have hneg : ∀ᶠ p : ℝ × ℝ in 𝓝 (t, z), p.1 < 0 :=
      continuous_fst.continuousAt.eventually (Iio_mem_nhds ht)
    apply hbase.continuousAt.congr
    filter_upwards [hneg] with p hp
    exact (if_neg (not_lt_of_ge hp.le)).symm

private theorem heatRamp_space {t : ℝ} (ht : 0 < t) (z : ℝ) :
    HasDerivAt (heatRamp t) (gaussPrim (z / (2 * Real.sqrt t))) z := by
  let d := 2 * Real.sqrt t
  have hdn : d ≠ 0 := by dsimp [d]; positivity
  have hd := (hasDerivAt_id z).div_const d
  have h := ((gaussSecond_deriv (z / d)).comp z hd).const_mul d
  have he : heatRamp t = fun s => d * gaussSecond (s / d) := by
    funext s
    exact if_pos ht
  rw [he]
  convert h using 1 <;> first | rfl | (simp [d] <;> field_simp [hdn] <;> ring)

private theorem heatRamp_space₂ {t : ℝ} (ht : 0 < t) (z : ℝ) :
    HasDerivAt (deriv (heatRamp t)) (gauss (z / (2 * Real.sqrt t)) / (2 * Real.sqrt t)) z := by
  have h1 : deriv (heatRamp t) = fun q => gaussPrim (q / (2 * Real.sqrt t)) := by
    funext q
    exact (heatRamp_space ht q).deriv
  rw [h1]
  convert (gaussPrim_deriv (z / (2 * Real.sqrt t))).comp z
      ((hasDerivAt_id z).div_const (2 * Real.sqrt t)) using 1 <;>
    first | rfl | ring

private theorem heatRamp_time {t : ℝ} (ht : 0 < t) (z : ℝ) :
    HasDerivAt (fun s => heatRamp s z) (gauss (z / (2 * Real.sqrt t)) / (2 * Real.sqrt t)) t := by
  let d (s : ℝ) := 2 * Real.sqrt s
  have hdpos : 0 < d t := by dsimp [d]; positivity
  have hd : HasDerivAt d (2 * (1 / (2 * Real.sqrt t))) t :=
    (Real.hasDerivAt_sqrt ht.ne').const_mul 2
  have hz := (hasDerivAt_const t z).div hd hdpos.ne'
  have h := hd.mul ((gaussSecond_deriv (z / d t)).comp t hz)
  have h' : HasDerivAt (fun s => d s * gaussSecond (z / d s))
      (gauss (z / d t) / d t) t := by
    convert h using 1 <;> first | rfl | (simp [gaussSecond, d]; field_simp; ring)
  apply h'.congr_of_eventuallyEq
  filter_upwards [Ioi_mem_nhds ht] with s hs
  exact if_pos hs

private theorem heatRamp_lipschitz (t x y : ℝ) :
    |heatRamp t y - heatRamp t x| ≤ gaussHalf * |y - x| := by
  by_cases ht : 0 < t
  · have hc := Convex.norm_image_sub_le_of_norm_deriv_le (f := heatRamp t)
      (fun q _ => (heatRamp_space ht q).differentiableAt)
      (fun q _ => by rw [(heatRamp_space ht q).deriv, Real.norm_eq_abs]; exact abs_gaussPrim_le _)
      convex_univ (mem_univ x) (mem_univ y)
    simpa only [Real.norm_eq_abs] using hc
  · simp only [heatRamp, if_neg ht, ← mul_sub, abs_mul, abs_of_nonneg gaussHalf_nonneg]
    exact mul_le_mul_of_nonneg_left (abs_abs_sub_abs_le_abs_sub _ _) gaussHalf_nonneg

private def heatTent (t z : ℝ) : ℝ :=
  (heatRamp t (z - 2) - heatRamp t (z - 3)) + (heatRamp t (z - 4) - heatRamp t (z - 3))

private theorem heatTent_bound (t z : ℝ) : |heatTent t z| ≤ 2 * gaussHalf := by
  have h1 := heatRamp_lipschitz t (z - 3) (z - 2)
  have h2 := heatRamp_lipschitz t (z - 3) (z - 4)
  rw [show z - 2 - (z - 3) = 1 by ring, abs_one, mul_one] at h1
  rw [show z - 4 - (z - 3) = -1 by ring, abs_neg, abs_one, mul_one] at h2
  unfold heatTent
  linarith [abs_add_le (heatRamp t (z - 2) - heatRamp t (z - 3))
    (heatRamp t (z - 4) - heatRamp t (z - 3))]

private theorem heatTent_initial {z : ℝ} (hz : z < 2) : heatTent 0 z = 0 := by
  unfold heatTent heatRamp
  simp only [lt_irrefl, if_false, abs_of_neg (show z - 2 < 0 by linarith),
    abs_of_neg (show z - 3 < 0 by linarith), abs_of_neg (show z - 4 < 0 by linarith)]
  ring

private theorem heatTent_pos {t : ℝ} (ht : 0 < t) (z : ℝ) : 0 < heatTent t z := by
  have hconv : StrictConvexOn ℝ univ (heatRamp t) :=
    strictConvexOn_of_deriv2_pos convex_univ
      (continuous_iff_continuousAt.mpr (fun q => (heatRamp_space ht q).continuousAt)).continuousOn
      (fun q _ => by
        change 0 < deriv (deriv (heatRamp t)) q
        rw [(heatRamp_space₂ ht q).deriv]
        exact div_pos (Real.exp_pos _) (by positivity))
  have hmid := hconv.2 (mem_univ (z - 2)) (mem_univ (z - 4)) (by linarith : z - 2 ≠ z - 4)
    (by norm_num : 0 < (1 / 2 : ℝ)) (by norm_num : 0 < (1 / 2 : ℝ)) (by norm_num)
  have he : (1 / 2 : ℝ) • (z - 2) + (1 / 2 : ℝ) • (z - 4) = z - 3 := by
    simp only [smul_eq_mul]
    ring
  rw [he] at hmid
  simp only [smul_eq_mul] at hmid
  unfold heatTent
  linarith

private theorem heatTent_continuous : Continuous (Function.uncurry heatTent) := by
  have h (a : ℝ) : Continuous (fun p : ℝ × ℝ => heatRamp p.1 (p.2 - a)) :=
    heatRamp_continuous.comp (by fun_prop : Continuous (fun p : ℝ × ℝ => (p.1, p.2 - a)))
  exact ((h 2).sub (h 3)).add ((h 4).sub (h 3))

private def heatTentSlope (t z : ℝ) : ℝ :=
  let d := 2 * Real.sqrt t
  (gaussPrim ((z - 2) / d) - gaussPrim ((z - 3) / d)) +
    (gaussPrim ((z - 4) / d) - gaussPrim ((z - 3) / d))

private def heatTentFlux (t z : ℝ) : ℝ :=
  let d := 2 * Real.sqrt t
  (gauss ((z - 2) / d) / d - gauss ((z - 3) / d) / d) +
    (gauss ((z - 4) / d) / d - gauss ((z - 3) / d) / d)

private theorem heatTent_space {t : ℝ} (ht : 0 < t) (z : ℝ) :
    HasDerivAt (heatTent t) (heatTentSlope t z) z := by
  have h (a : ℝ) : HasDerivAt (fun q => heatRamp t (q - a))
      (gaussPrim ((z - a) / (2 * Real.sqrt t))) z := by
    convert (heatRamp_space ht (z - a)).comp z ((hasDerivAt_id z).sub_const a) using 1 <;>
      first | rfl | simp
  exact ((h 2).sub (h 3)).add ((h 4).sub (h 3))

private theorem heatTentSlope_deriv {t : ℝ} (ht : 0 < t) (z : ℝ) :
    HasDerivAt (heatTentSlope t) (heatTentFlux t z) z := by
  have h1 : deriv (heatRamp t) = fun q => gaussPrim (q / (2 * Real.sqrt t)) := by
    funext q
    exact (heatRamp_space ht q).deriv
  have h (a : ℝ) : HasDerivAt (fun q => gaussPrim ((q - a) / (2 * Real.sqrt t)))
      (gauss ((z - a) / (2 * Real.sqrt t)) / (2 * Real.sqrt t)) z := by
    have h₂ := heatRamp_space₂ ht (z - a)
    rw [h1] at h₂
    convert h₂.comp z ((hasDerivAt_id z).sub_const a) using 1 <;> first | rfl | simp
  exact ((h 2).sub (h 3)).add ((h 4).sub (h 3))

private theorem heatTent_time {t : ℝ} (ht : 0 < t) (z : ℝ) :
    HasDerivAt (fun s => heatTent s z) (heatTentFlux t z) t := by
  have h := fun a : ℝ => heatRamp_time ht (z - a)
  exact ((h 2).sub (h 3)).add ((h 4).sub (h 3))

private theorem tan_line_regular (g : ℝ → ℝ) (hg : Differentiable ℝ g)
    (hgg : DifferentiableAt ℝ (deriv g) 0)
    (hr : ∀ s, g s ∈ Ioo (-(Real.pi / 2)) (Real.pi / 2)) :
    Differentiable ℝ (fun s => Real.tan (g s)) ∧
      DifferentiableAt ℝ (deriv (fun s => Real.tan (g s))) 0 := by
  have hd (s : ℝ) := (Real.hasDerivAt_tan_of_mem_Ioo (hr s)).comp s (hg s).hasDerivAt
  constructor
  · intro s
    exact (hd s).differentiableAt
  · have he : deriv (fun s => Real.tan (g s)) = fun s => (1 / Real.cos (g s) ^ 2) * deriv g s := by
      funext s
      exact (hd s).deriv
    rw [he]
    have hcos : Real.cos (g 0) ≠ 0 := (Real.cos_pos_of_mem_Ioo (hr 0)).ne'
    have hq : DifferentiableAt ℝ (fun s => Real.cos (g s)) 0 :=
      Real.differentiable_cos.differentiableAt.comp 0 (hg 0)
    exact ((differentiableAt_const (c := (1 : ℝ))).div (hq.pow 2)
      (pow_ne_zero 2 hcos)).mul hgg

theorem arctan_infinite_propagation (n : ℕ) (hn : 0 < n) :
    ∃ u : ℝ → Point n → ℝ,
      (∀ T : ℝ, 0 < T → Solves u T) ∧
      (∀ x ∈ Metric.ball (0 : Point n) 1, u 0 x = 0) ∧
      (∃ y, 0 < u 0 y) ∧
      (∀ t : ℝ, 0 < t → ∀ x, 0 < u t x) := by
  let j : Fin n := ⟨0, hn⟩
  let c := (1 + 8 * gaussHalf)⁻¹
  have hden : 0 < 1 + 8 * gaussHalf := by have hn := gaussHalf_nonneg; positivity
  have hc : 0 < c := inv_pos.mpr hden
  let v (t : ℝ) (x : Point n) := c * heatTent t (x j)
  let u (t : ℝ) (x : Point n) := Real.tan (v t x)
  have hvRange (t : ℝ) (x : Point n) : v t x ∈ Ioo (-(Real.pi / 2)) (Real.pi / 2) := by
    have hb : |v t x| ≤ 1 / 4 := by
      dsimp [v]
      rw [abs_mul, abs_of_pos hc]
      refine (mul_le_mul_of_nonneg_left (heatTent_bound _ _) hc.le).trans ?_
      dsimp [c]
      rw [inv_mul_eq_div]
      apply (div_le_iff₀ hden).2
      linarith
    exact abs_lt.mp (hb.trans_lt (by linarith [Real.pi_gt_three]))
  have huv : transformed u = v := by
    funext t x
    exact Real.arctan_tan (hvRange t x).1 (hvRange t x).2
  have hvcts : Continuous (Function.uncurry v) := by
    have hargs : Continuous (fun p : ℝ × Point n => (p.1, p.2 j)) :=
      continuous_fst.prodMk ((EuclideanSpace.proj j).continuous.comp continuous_snd)
    exact (heatTent_continuous.comp hargs).const_mul c
  have hvtime {t : ℝ} (ht : 0 < t) (x : Point n) :
      HasDerivAt (fun s => v s x) (c * heatTentFlux t (x j)) t :=
    (heatTent_time ht (x j)).const_mul c
  have hvslice {t : ℝ} (ht : 0 < t) (x : Point n) (i : Fin n) :
      Differentiable ℝ (slice v t x i) ∧
        HasDerivAt (deriv (slice v t x i)) (if i = j then c * heatTentFlux t (x j) else 0) 0 := by
    by_cases hij : i = j
    · subst i
      have hs : slice v t x j = fun z => c * heatTent t (x j + z) := by
        funext z
        simp [slice, v, coordinateLine_apply]
      have hd (z : ℝ) : HasDerivAt (slice v t x j) (c * heatTentSlope t (x j + z)) z := by
        rw [hs]
        convert ((heatTent_space ht (x j + z)).comp z ((hasDerivAt_id z).const_add (x j))).const_mul c
          using 1 <;> first | rfl | simp
      have hde : deriv (slice v t x j) = fun z => c * heatTentSlope t (x j + z) :=
        funext fun z => (hd z).deriv
      refine ⟨fun z => (hd z).differentiableAt, ?_⟩
      rw [hde, if_pos rfl]
      convert ((heatTentSlope_deriv ht (x j + 0)).comp (0 : ℝ)
        ((hasDerivAt_id (0 : ℝ)).const_add (x j))).const_mul c using 1 <;>
        first | rfl | simp
    · have hs : slice v t x i = fun _ => c * heatTent t (x j) := by
        funext z
        simp [slice, v, coordinateLine_apply, Ne.symm hij]
      rw [hs, if_neg hij]
      have hde : deriv (fun _ : ℝ => c * heatTent t (x j)) = fun _ => 0 := by
        funext z
        exact deriv_const z _
      rw [hde]
      exact ⟨differentiable_const _, hasDerivAt_const _ _⟩
  have hvheat {t : ℝ} (ht : 0 < t) (x : Point n) :
      deriv (fun s => v s x) t = laplacian v t x := by
    rw [(hvtime ht x).deriv]
    unfold laplacian
    simp only [(hvslice ht x _).2.deriv]
    simp
  have hutanPos {q : ℝ} (hr : q ∈ Ioo (-(Real.pi / 2)) (Real.pi / 2)) (hq : 0 < q) :
      0 < Real.tan q := by
    rw [← Real.arctan_lt_arctan_iff, Real.arctan_zero, Real.arctan_tan hr.1 hr.2]
    exact hq
  refine ⟨u, ?_, ?_, ?_, ?_⟩
  · intro T hT
    constructor
    · intro p _
      have ht : ContinuousAt Real.tan (Function.uncurry v p) :=
        (Real.hasDerivAt_tan_of_mem_Ioo (hvRange p.1 p.2)).continuousAt
      exact (ht.comp (f := Function.uncurry v) hvcts.continuousAt).continuousWithinAt
    · intro t ht x
      have hr : RegularAt u t x := by
        constructor
        · change DifferentiableAt ℝ (Real.tan ∘ fun s => v s x) t
          exact ((Real.hasDerivAt_tan_of_mem_Ioo (hvRange t x)).comp t
            (hvtime ht.1 x)).differentiableAt
        · intro i
          exact tan_line_regular (slice v t x i) (hvslice ht.1 x i).1
            (hvslice ht.1 x i).2.differentiableAt (fun s => hvRange t _)
      refine ⟨hr, (transformed_heat_iff hr).1 ?_⟩
      rw [huv]
      exact hvheat ht.1 x
  · intro x hx
    have hn : |x j| < 1 := by
      have hx' : ‖x‖ < 1 := by simpa [dist_zero_right] using Metric.mem_ball.mp hx
      have hsq : (x j) ^ 2 ≤ ‖x‖ ^ 2 := by
        rw [EuclideanSpace.real_norm_sq_eq]
        exact Finset.single_le_sum (f := fun i => (x i) ^ 2) (fun i _ => sq_nonneg (x i)) (Finset.mem_univ j)
      by_contra! hh
      have hmul := mul_self_le_mul_self (zero_le_one' ℝ) hh
      simp only [← pow_two, sq_abs] at hmul
      nlinarith [norm_nonneg x]
    have hz : x j < 2 := by linarith [le_abs_self (x j)]
    simp [u, v, heatTent_initial hz]
  · let y : Point n := EuclideanSpace.single j 3
    have hy : y j = 3 := by simp [y]
    have hC : 0 < gaussHalf := by
      have hstrict := strictMono_of_deriv_pos (f := gaussPrim) (fun z => by
        rw [(gaussPrim_deriv z).deriv]
        exact Real.exp_pos _)
      have h1 : 0 < gaussPrim 1 := by
        simpa [gaussPrim] using hstrict (show (0 : ℝ) < 1 by norm_num)
      exact h1.trans_le (gaussPrim_le 1)
    refine ⟨y, hutanPos (hvRange 0 y) ?_⟩
    change 0 < c * heatTent 0 (y j)
    rw [hy]
    simp [heatTent, heatRamp]
    positivity
  · intro t ht x
    exact hutanPos (hvRange t x) (mul_pos hc (heatTent_pos ht _))

end

end OMA.S_mo_263938

open OMA.S_mo_263938 in
theorem OMA.solution : type_of% @OMA.S_mo_263938.main := by
  exact ⟨fun _ _ _ hu _ _ _ _ _ hR hK ht hx htime hi =>
    arctan_pseudolocality hu hR hK ht hx htime hi, arctan_infinite_propagation⟩
