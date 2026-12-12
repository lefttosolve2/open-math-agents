import OMAStatements.S_mo_387402
import Mathlib.Analysis.LocallyConvex.Separation
import Mathlib.Analysis.Calculus.DerivativeTest
import Mathlib.MeasureTheory.Function.LocallyIntegrable
import Mathlib.Topology.ContinuousMap.Compact
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Ring
import Mathlib.Tactic.NormNum

open OMA.S_mo_387402 MeasureTheory Set
open scoped ContDiff

namespace DriftTransform

noncomputable section

variable {n : ℕ} {M : Type} [TopologicalSpace M] {N : ExpMap n M}
  {u z : M → ℝ} {θ : M → Fin n → ℝ} {a : ℝ}

lemma line_smooth (hu : Smooth N u) (x : M) (i : Fin n) :
    ContDiff ℝ ∞ (along N u x i) :=
  (hu.2 x).comp (show ContDiff ℝ ∞ (fun t : ℝ => t • (Pi.single i (1 : ℝ) : Fin n → ℝ)) from contDiff_id.smul contDiff_const)

omit [TopologicalSpace M] in
lemma line_zero (hN : ∀ x, N x 0 = x) (x : M) (i : Fin n) :
    along N u x i 0 = u x := by
  simp [along, hN]

lemma linear_deriv (p q : ℝ) {r s : ℝ → ℝ} (hr : ContDiff ℝ ∞ r)
    (hs : ContDiff ℝ ∞ s) :
    deriv (fun t => p * r t + q * s t) = fun t => p * deriv r t + q * deriv s t := by
  apply deriv_eq
  intro t
  exact (((contDiff_infty_iff_deriv.mp hr).1 t).hasDerivAt.const_mul p).add
    (((contDiff_infty_iff_deriv.mp hs).1 t).hasDerivAt.const_mul q)

lemma lap_combo (p q : ℝ) (hu : Smooth N u) (hz : Smooth N z) (x : M) :
    lap N (fun y => p * u y + q * z y) x = p * lap N u x + q * lap N z x := by
  unfold lap
  rw [Finset.mul_sum, Finset.mul_sum, ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun i _ => ?_
  change deriv (deriv (fun t => p * along N u x i t + q * along N z x i t)) 0 = _
  have r := line_smooth hu x i
  have s := line_smooth hz x i
  rw [linear_deriv p q r s, linear_deriv p q (contDiff_infty_iff_deriv.mp r).2
    (contDiff_infty_iff_deriv.mp s).2]

lemma image_combo {f g : C(M, ℝ)} (hf : ImageOf N θ a f) (hg : ImageOf N θ a g)
    (p q : ℝ) : ImageOf N θ a (p • f + q • g) := by
  obtain ⟨u, hu, hfu⟩ := hf
  obtain ⟨z, hz, hgz⟩ := hg
  refine ⟨fun y => p * u y + q * z y,
    ⟨(continuous_const.mul hu.1).add (continuous_const.mul hz.1),
     fun x => (contDiff_const.mul (hu.2 x)).add (contDiff_const.mul (hz.2 x))⟩, ?_⟩
  intro x
  change p * f x + q * g x = _
  have hc : drift N θ (fun y => p * u y + q * z y) x =
      p * drift N θ u x + q * drift N θ z x := by
    unfold drift d
    rw [Finset.mul_sum, Finset.mul_sum, ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun i _ => ?_
    change θ x i * deriv (fun t => p * along N u x i t + q * along N z x i t) 0 = _
    rw [linear_deriv p q (line_smooth hu x i) (line_smooth hz x i)]
    ring
  rw [lap_combo p q hu hz, hc, hfu, hgz]
  ring

lemma image_zero : ImageOf N θ a 0 := by
  refine ⟨fun _ => 0, ⟨continuous_const, fun _ => contDiff_const⟩, fun x => ?_⟩
  have h (i : Fin n) : along N (fun _ => 0) x i = fun _ => 0 := rfl
  simp [drift, lap, d, h]

lemma line_min {r : ℝ → ℝ} (hr : ContDiff ℝ ∞ r) (hm : ∀ t, r 0 ≤ r t) :
    deriv r 0 = 0 ∧ 0 ≤ deriv (deriv r) 0 := by
  have h : IsLocalMin r 0 := Filter.Eventually.of_forall hm
  refine ⟨h.deriv_eq_zero, ?_⟩
  by_contra! he
  have h' := isLocalMax_of_deriv_deriv_neg he h.deriv_eq_zero hr.continuous.continuousAt
  have hh : r =ᶠ[nhds (0 : ℝ)] fun _ => r 0 :=
    (Filter.Eventually.and h h').mono fun _ hy => le_antisymm hy.2 hy.1
  have heq := hh.deriv.deriv_eq
  simp at heq
  exact he.ne heq

lemma in_component (hN : ∀ x, N x 0 = x) (hC : ∀ x, Continuous (N x))
    (x : M) (y : Fin n → ℝ) : N x y ∈ connectedComponent x := by
  have h := (hC x).mapsTo_connectedComponent 0
  rw [hN, PreconnectedSpace.connectedComponent_eq_univ] at h
  exact h (mem_univ _)

lemma minimum [CompactSpace M] (z : M) (hN : ∀ x, N x 0 = x) (hC : ∀ x, Continuous (N x))
    (f : C(M, ℝ)) (hf : ImageOf N θ a f) : ∃ x ∈ connectedComponent z, 0 ≤ f x := by
  obtain ⟨u, hu, hfu⟩ := hf
  obtain ⟨x, hxz, hx⟩ := isClosed_connectedComponent.isCompact.exists_isMinOn
    ⟨z, mem_connectedComponent⟩ hu.1.continuousOn
  have hm (i : Fin n) : d N u x i = 0 ∧ 0 ≤ deriv (deriv (along N u x i)) 0 :=
    line_min (line_smooth hu x i) fun t => by
      rw [line_zero hN]
      apply hx
      rw [connectedComponent_eq hxz]
      exact in_component hN hC x _
  have hd : drift N θ u x = 0 := by simp [drift, fun i => (hm i).1]
  refine ⟨x, hxz, ?_⟩
  rw [hfu, hd, mul_zero, sub_zero]
  exact Finset.sum_nonneg fun i _ => (hm i).2

variable [CompactSpace M]

/-- Separate the range of L from the open cone of strictly negative
functions on the chosen component. Linearity forces the separator to vanish on the range. -/
lemma separate (z : M) (hN : ∀ x, N x 0 = x) (hC : ∀ x, Continuous (N x))
    (θ : M → Fin n → ℝ) (a : ℝ) :
    ∃ T : C(M, ℝ) →L[ℝ] ℝ, (∀ q, ImageOf N θ a q → T q = 0) ∧
      0 < T 1 ∧ ∀ q, (∀ x ∈ connectedComponent z, q x ≤ 0) → T q ≤ 0 := by
  let A : Set C(M, ℝ) := {q | ∀ x ∈ connectedComponent z, q x < 0}
  let B : Set C(M, ℝ) := {q | ImageOf N θ a q}
  have ha : Convex ℝ A := by
    intro f hf g hg p q hp hq h x hx
    exact (convex_Iio (𝕜 := ℝ) (0 : ℝ)) (hf x hx) (hg x hx) hp hq h
  have ho : IsOpen A := by
    have : A = {f : C(M, ℝ) | MapsTo f (connectedComponent z) (Iio 0)} := by
      ext f
      simp [A, MapsTo]
    rw [this]
    exact ContinuousMap.isOpen_setOfPred_mapsTo isClosed_connectedComponent.isCompact isOpen_Iio
  have hb : Convex ℝ B := fun _ hf _ hg _ _ _ _ _ => image_combo hf hg _ _
  have hd : Disjoint A B := by
    refine disjoint_left.mpr fun {f} hf h => ?_
    obtain ⟨x, hxz, hx⟩ := minimum z hN hC f h
    exact hx.not_gt (hf x hxz)
  obtain ⟨T, c, ha', hb'⟩ := geometric_hahn_banach_open ha ho hb hd
  have hc : c ≤ 0 := by simpa only [map_zero] using hb' 0 image_zero
  have hp : 0 < T 1 := by
    have h' := (ha' (-1) (fun x _ => show (-1 : ℝ) < 0 by norm_num)).trans_le hc
    simpa using h'
  refine ⟨T, ?_, hp, ?_⟩
  · intro f hf
    by_contra hn
    have h := hb' (((c-1)/T f) • f + (0:ℝ) • f)
      (image_combo hf hf _ _)
    rw [zero_smul, add_zero, map_smul, smul_eq_mul, div_mul_cancel₀ _ hn] at h
    linarith
  · intro f hf
    by_contra! hn
    have hm : (T 1 / T f) • f - 1 ∈ A := by
      intro x hx
      change T 1 / T f * f x - 1 < 0
      exact sub_neg.mpr ((mul_nonpos_of_nonneg_of_nonpos (div_pos hp hn).le (hf x hx)).trans_lt
        zero_lt_one)
    have h := (ha' _ hm).trans_le hc
    rw [map_sub, map_smul, smul_eq_mul, div_mul_cancel₀ _ hn.ne', sub_self] at h
    exact irrefl _ h

variable [MeasurableSpace M] [BorelSpace M] {μ : Measure M} [IsFiniteMeasure μ]
  [Measure.IsOpenPosMeasure μ] {v : M → ℝ}

lemma on_component (E : Elliptic N θ v μ) (a : ℝ) (z : M) :
    ∃ w, Smooth N w ∧ Adjoint N θ v a w ∧ ∀ x ∈ connectedComponent z, 0 < w x := by
  obtain ⟨T, hT, h1, hneg⟩ := separate z E.center E.continuous θ a

  obtain ⟨w, hw, hr⟩ := E.regularity a T hT
  -- Test the weak equation against L* w. Its squared L² norm vanishes.
  have he : Adjoint N θ v a w := by
    let u := adjValue N θ v a w
    have hu := E.backward a w hw
    let q : C(M, ℝ) := ⟨fun x => lap N u x - a * drift N θ u x, E.forward a u hu⟩
    have hz := hT q ⟨u, hu, fun _ => rfl⟩
    rw [hr] at hz
    change (∫ x, w x * (lap N u x - a * drift N θ u x) ∂μ) = 0 at hz
    rw [E.green a u w hu hw] at hz
    intro x
    by_contra hn
    have hs : Continuous (fun y => u y * u y) := hu.1.mul hu.1
    have hh : 0 < ∫ y, u y * u y ∂μ :=
      integral_pos_of_integrable_nonneg_nonzero hs
        (hs.integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _))
        (fun y => mul_self_nonneg (u y)) (x := x) (mul_ne_zero hn hn)
    exact hh.ne' hz
  have h0 : ∀ x, 0 ≤ w x := by
    intro x
    by_contra! hx
    let q : C(M, ℝ) := ⟨fun y => min (w y) 0, hw.1.min continuous_const⟩
    have hq := hneg q fun y _ => min_le_right _ _
    rw [hr] at hq
    have hc := hw.1.mul q.continuous
    have hn : 0 ≤ fun y => w y * q y := by
      intro y
      change 0 ≤ w y * min (w y) 0
      rcases le_total (w y) 0 with hy | hy
      · rw [min_eq_left hy]
        exact mul_self_nonneg _
      · simp [min_eq_right hy]
    have hx' : w x * q x ≠ 0 := by
      change w x * min (w x) 0 ≠ 0
      rw [min_eq_left hx.le]
      exact mul_ne_zero hx.ne hx.ne
    exact hq.not_gt (integral_pos_of_integrable_nonneg_nonzero hc
      (hc.integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)) hn hx')
  refine ⟨w, hw, he, fun x hxz => lt_of_le_of_ne (h0 x) fun hx => ?_⟩
  -- Local Harnack makes the zero set open as well as closed.
  have hz : IsClopen {y | w y = 0} := by
    refine ⟨isClosed_eq hw.1 continuous_const, isOpen_iff_mem_nhds.mpr ?_⟩
    intro y hy
    obtain ⟨C, _, hc⟩ := E.harnack a w hw he h0 y
    change w y = 0 at hy
    rw [hy, mul_zero] at hc
    exact Filter.mem_of_superset hc (fun t ht => le_antisymm ht (h0 t))
  have hzK : connectedComponent z ⊆ {y | w y = 0} := by
    rw [connectedComponent_eq hxz]
    exact hz.connectedComponent_subset hx.symm
  -- The separator is supported on this component. If the density
  -- vanished there, pairing against itself would give zero globally.
  have hw0 := hneg ⟨w, hw.1⟩ fun y hy => le_of_eq (hzK hy)
  rw [hr] at hw0
  have hr0 : ∀ y, w y = 0 := by
    intro y
    by_contra hn
    have hs := hw.1.mul hw.1
    exact hw0.not_gt (integral_pos_of_integrable_nonneg_nonzero hs
      (hs.integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _))
      (fun t => mul_self_nonneg (w t)) (x := y) (mul_ne_zero hn hn))
  rw [hr] at h1
  simp [hr0] at h1

lemma density [LocallyConnectedSpace M] (E : Elliptic N θ v μ) (a : ℝ) :
    ∃ w, Smooth N w ∧ Adjoint N θ v a w ∧ ∀ x, 0 < w x := by
  choose w hw he hp using on_component E a
  let k (x : M) : {s : Set M // s.Nonempty} := ⟨connectedComponent x, x, mem_connectedComponent⟩
  let pick (s : {s : Set M // s.Nonempty}) := s.property.choose
  let r (x : M) := pick (k x)
  have hr (x : M) : r x ∈ connectedComponent x := (k x).property.choose_spec
  have hconst (x y : M) (h : y ∈ connectedComponent x) : r y = r x :=
    congrArg pick (show k y = k x from Subtype.ext (connectedComponent_eq h).symm)
  let W (x : M) := w (r x) x
  have hW (x : M) (p : Fin n → ℝ) : W (N x p) = w (r x) (N x p) := by
    unfold W
    rw [hconst x _ (in_component E.center E.continuous x p)]
  refine ⟨W, ⟨continuous_iff_continuousAt.mpr ?_, ?_⟩, ?_, ?_⟩
  · intro x
    apply (hw (r x)).1.continuousAt.congr_of_eventuallyEq
    filter_upwards [isOpen_connectedComponent.mem_nhds (mem_connectedComponent (x := x))] with y hy
    unfold W
    rw [hconst x y hy]
  · intro x
    simp only [hW]
    exact (hw (r x)).2 x
  · intro x
    have hline (i : Fin n) : along N W x i = along N (w (r x)) x i :=
      funext fun t => hW x _
    simp only [adjValue, lap, drift, d, hline]
    exact he (r x) x
  · intro x
    exact hp (r x) x (connectedComponent_eq_iff_mem.mp (connectedComponent_eq (hr x)))

lemma log_line (a b : ℝ) (ha : a ≠ 0) {r : ℝ → ℝ} (hr : ContDiff ℝ ∞ r)
    (hp : ∀ t, 0 < r t) :
    let f := fun t => (-a⁻¹) * Real.log (r t)
    deriv (deriv f) 0 =
      a * (deriv f 0 * (deriv f 0 - b)) +
      (-a⁻¹ / r 0) * (deriv (deriv r) 0 + a * (b * deriv r 0)) := by
  intro f
  obtain ⟨hr', hs⟩ := contDiff_infty_iff_deriv.mp hr
  have hd : deriv f = fun t => (-a⁻¹) * (deriv r t / r t) := by
    apply deriv_eq
    intro t
    exact (((hr' t).hasDerivAt.log (hp t).ne').const_mul _)
  have hh := (((contDiff_infty_iff_deriv.mp hs).1 0).hasDerivAt.fun_div
    (hr' 0).hasDerivAt (hp 0).ne').const_mul (-a⁻¹)
  rw [hd, hh.deriv]
  have h := (hp 0).ne'
  field_simp
  ring

omit [CompactSpace M] [MeasurableSpace M] [BorelSpace M] in
lemma lap_sub (hu : Smooth N u) (hz : Smooth N z) (x : M) :
    lap N (u-z) x = lap N u x - lap N z x := by
  have h : u - z = fun y => 1 * u y + (-1) * z y := by
    ext y
    simp [sub_eq_add_neg]
  rw [h, lap_combo _ _ hu hz]
  ring

omit [CompactSpace M] [MeasurableSpace M] [BorelSpace M] in
lemma transform {w g : M → ℝ} (hN : ∀ x, N x 0 = x) (hg : Smooth N g)
    (hv : ∀ x, v x = lap N g x) (ha : a ≠ 0) (hw : Smooth N w)
    (he : Adjoint N θ v a w) (hp : ∀ x, 0 < w x) :
    ∃ f, Smooth N f ∧ ∀ x, lap N (f - g) x =
      a * ∑ i, d N f x i * (d N f x i - θ x i) := by
  let f := fun x => (-a⁻¹) * Real.log (w x)
  have hf : Smooth N f :=
    ⟨continuous_const.mul (hw.1.log (fun x => (hp x).ne')),
      fun x => contDiff_const.mul ((hw.2 x).log fun y => (hp _).ne')⟩
  refine ⟨f, hf, fun x => ?_⟩
  have heq : lap N f x =
      a * (∑ i, d N f x i * (d N f x i - θ x i)) +
      (-a⁻¹ / w x) * (lap N w x + a * drift N θ w x) := by
    unfold lap drift
    rw [Finset.mul_sum, Finset.mul_sum _ (fun i => θ x i * d N w x i) a,
      ← Finset.sum_add_distrib, Finset.mul_sum, ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun i _ => ?_
    have h := log_line a (θ x i) ha (line_smooth hw x i) (fun t => hp _)
    dsimp only at h
    rw [line_zero hN] at h
    exact h
  have he' := he x
  unfold adjValue at he'
  rw [hv] at he'
  have hcor : lap N w x + a * drift N θ w x = -a * lap N g x * w x := by
    linarith only [he']
  rw [lap_sub hf hg, heq, hcor]
  have hx := (hp x).ne'
  field_simp
  ring

/-- For every real coefficient. At zero take f = g. Otherwise solve
the stationary equation for the adjoint of Δ − a θ·d and use
f = −log(w)/a. -/
lemma solve [LocallyConnectedSpace M] {g : M → ℝ} (E : Elliptic N θ v μ)
    (hg : Smooth N g) (hv : ∀ x, v x = lap N g x) (a : ℝ) :
    ∃ f, Smooth N f ∧ ∀ x, lap N (f - g) x =
      a * ∑ i, d N f x i * (d N f x i - θ x i) := by
  by_cases ha : a = 0
  · refine ⟨g, hg, fun x => ?_⟩
    rw [lap_sub hg hg, sub_self, ha, zero_mul]
  obtain ⟨w, hw, he, hp⟩ := density E a
  exact transform E.center hg hv ha hw he hp

end

end DriftTransform

theorem OMA.solution : type_of% @OMA.S_mo_387402.main := by
  intro n M _ _ _ _ _ μ _ _ N θ v g E hg hv
  exact DriftTransform.solve E hg hv (((n : ℝ) - 2) / (2 * ((n : ℝ) - 1)))
