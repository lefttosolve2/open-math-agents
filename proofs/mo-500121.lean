import OMAStatements.S_mo_500121

namespace OMA.S_mo_500121.Proof

open Set Metric Filter Topology
open scoped BigOperators
open OMA.S_mo_500121

private abbrev E3 := EuclideanSpace ℝ (Fin 3)

private noncomputable def mkE3 (x y z : ℝ) : E3 :=
  WithLp.toLp 2 ![x, y, z]

@[simp] private lemma mkE3_zero (x y z : ℝ) : (mkE3 x y z) 0 = x := by simp [mkE3]
@[simp] private lemma mkE3_one (x y z : ℝ) : (mkE3 x y z) 1 = y := by simp [mkE3]
@[simp] private lemma mkE3_two (x y z : ℝ) : (mkE3 x y z) 2 = z := by simp [mkE3]

private noncomputable def dot3 (u v : E3) : ℝ :=
  ∑ i : Fin 3, u i * v i

private lemma dot3_eq (u v : E3) : dot3 u v = u 0 * v 0 + u 1 * v 1 + u 2 * v 2 := by
  simp [dot3, Fin.sum_univ_three]

private lemma norm_sq_eq_dot3 (u : E3) : ‖u‖ ^ 2 = dot3 u u := by
  rw [EuclideanSpace.norm_sq_eq, dot3]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [Real.norm_eq_abs, sq_abs, sq]

private lemma norm_eq_one_iff (u : E3) : ‖u‖ = 1 ↔ dot3 u u = 1 := by
  constructor
  · intro h
    rw [← norm_sq_eq_dot3, h, one_pow]
  · intro h
    have hsq : ‖u‖ ^ 2 = 1 := by rw [norm_sq_eq_dot3, h]
    nlinarith [norm_nonneg u]

private noncomputable def Φ (p : E3) : ℝ :=
  Real.sqrt ((p 0) ^ 2 + (p 1) ^ 4) + (p 0) ^ 2 + (p 1) ^ 2 + (p 2) ^ 2

private lemma continuous_Φ : Continuous Φ := by
  unfold Φ
  have h0 : Continuous (fun p : E3 => p 0) := EuclideanSpace.proj 0 |>.continuous
  have h1 : Continuous (fun p : E3 => p 1) := EuclideanSpace.proj 1 |>.continuous
  have h2 : Continuous (fun p : E3 => p 2) := EuclideanSpace.proj 2 |>.continuous
  fun_prop

private lemma Φ_strictConvex {p q : E3} (hpq : p ≠ q) {a b : ℝ}
    (ha : 0 < a) (hb : 0 < b) (hab : a + b = 1) :
    Φ (a • p + b • q) < a * Φ p + b * Φ q := by
  have hsqrt_le : Real.sqrt ((a * p 0 + b * q 0) ^ 2 + (a * p 1 + b * q 1) ^ 4) ≤
      a * Real.sqrt ((p 0) ^ 2 + (p 1) ^ 4) + b * Real.sqrt ((q 0) ^ 2 + (q 1) ^ 4) := by
    have hsq1 : (a * p 1 + b * q 1) ^ 2 ≤ a * (p 1) ^ 2 + b * (q 1) ^ 2 := by
      have hdiff : a * (p 1) ^ 2 + b * (q 1) ^ 2 - (a * p 1 + b * q 1) ^ 2 =
          a * b * (p 1 - q 1) ^ 2 := by
        have h1 : a = 1 - b := by linarith
        rw [h1]
        ring
      nlinarith [sq_nonneg (p 1 - q 1), mul_pos ha hb]
    have hpow4 : (a * p 1 + b * q 1) ^ 4 ≤ (a * (p 1) ^ 2 + b * (q 1) ^ 2) ^ 2 := by
      have h1 : (a * p 1 + b * q 1) ^ 4 = ((a * p 1 + b * q 1) ^ 2) ^ 2 := by ring
      rw [h1]
      exact sq_le_sq' (by nlinarith [sq_nonneg (a * p 1 + b * q 1)]) hsq1
    have hcs : p 0 * q 0 + (p 1) ^ 2 * (q 1) ^ 2 ≤
        Real.sqrt ((p 0) ^ 2 + (p 1) ^ 4) * Real.sqrt ((q 0) ^ 2 + (q 1) ^ 4) := by
      have hrhs_nonneg : 0 ≤ Real.sqrt ((p 0) ^ 2 + (p 1) ^ 4) * Real.sqrt ((q 0) ^ 2 + (q 1) ^ 4) := by
        positivity
      rw [← Real.sqrt_mul (by positivity)]
      refine le_trans (le_abs_self _) ?_
      rw [← Real.sqrt_sq_eq_abs]
      apply Real.sqrt_le_sqrt
      nlinarith [sq_nonneg (p 0 * (q 1) ^ 2 - (p 1) ^ 2 * q 0)]
    have hsq_lhs : (a * p 0 + b * q 0) ^ 2 + (a * p 1 + b * q 1) ^ 4 ≤
        (a * Real.sqrt ((p 0) ^ 2 + (p 1) ^ 4) + b * Real.sqrt ((q 0) ^ 2 + (q 1) ^ 4)) ^ 2 := by
      have hp_sq : (Real.sqrt ((p 0) ^ 2 + (p 1) ^ 4)) ^ 2 = (p 0) ^ 2 + (p 1) ^ 4 :=
        Real.sq_sqrt (by positivity)
      have hq_sq : (Real.sqrt ((q 0) ^ 2 + (q 1) ^ 4)) ^ 2 = (q 0) ^ 2 + (q 1) ^ 4 :=
        Real.sq_sqrt (by positivity)
      have h1 : (a * p 0 + b * q 0) ^ 2 + (a * (p 1) ^ 2 + b * (q 1) ^ 2) ^ 2 =
          a ^ 2 * ((p 0) ^ 2 + (p 1) ^ 4) + b ^ 2 * ((q 0) ^ 2 + (q 1) ^ 4) +
            2 * a * b * (p 0 * q 0 + (p 1) ^ 2 * (q 1) ^ 2) := by ring
      have h2 : (a * Real.sqrt ((p 0) ^ 2 + (p 1) ^ 4) + b * Real.sqrt ((q 0) ^ 2 + (q 1) ^ 4)) ^ 2 =
          a ^ 2 * ((p 0) ^ 2 + (p 1) ^ 4) + b ^ 2 * ((q 0) ^ 2 + (q 1) ^ 4) +
            2 * a * b * (Real.sqrt ((p 0) ^ 2 + (p 1) ^ 4) * Real.sqrt ((q 0) ^ 2 + (q 1) ^ 4)) := by
        nlinarith [hp_sq, hq_sq]
      have h2ab : 0 < 2 * a * b := by positivity
      nlinarith [hpow4, hcs, h1, h2, h2ab]
    rw [← Real.sqrt_sq (by positivity : 0 ≤ a * Real.sqrt ((p 0) ^ 2 + (p 1) ^ 4) +
        b * Real.sqrt ((q 0) ^ 2 + (q 1) ^ 4))]
    exact Real.sqrt_le_sqrt hsq_lhs
  have hne : p 0 ≠ q 0 ∨ p 1 ≠ q 1 ∨ p 2 ≠ q 2 := by
    by_contra h
    push Not at h
    apply hpq
    ext i
    fin_cases i
    · exact h.1
    · exact h.2.1
    · exact h.2.2
  have hstrict_quad : (a * p 0 + b * q 0) ^ 2 + (a * p 1 + b * q 1) ^ 2 + (a * p 2 + b * q 2) ^ 2 <
      a * ((p 0) ^ 2 + (p 1) ^ 2 + (p 2) ^ 2) + b * ((q 0) ^ 2 + (q 1) ^ 2 + (q 2) ^ 2) := by
    have hdiff : (a * ((p 0) ^ 2 + (p 1) ^ 2 + (p 2) ^ 2) + b * ((q 0) ^ 2 + (q 1) ^ 2 + (q 2) ^ 2)) -
        ((a * p 0 + b * q 0) ^ 2 + (a * p 1 + b * q 1) ^ 2 + (a * p 2 + b * q 2) ^ 2) =
        a * b * ((p 0 - q 0) ^ 2 + (p 1 - q 1) ^ 2 + (p 2 - q 2) ^ 2) := by
      have h1 : a = 1 - b := by linarith
      rw [h1]
      ring
    have hpos_sum : 0 < (p 0 - q 0) ^ 2 + (p 1 - q 1) ^ 2 + (p 2 - q 2) ^ 2 := by
      rcases hne with h0 | h1 | h2
      · nlinarith [sq_pos_of_ne_zero (sub_ne_zero.mpr h0), sq_nonneg (p 1 - q 1), sq_nonneg (p 2 - q 2)]
      · nlinarith [sq_pos_of_ne_zero (sub_ne_zero.mpr h1), sq_nonneg (p 0 - q 0), sq_nonneg (p 2 - q 2)]
      · nlinarith [sq_pos_of_ne_zero (sub_ne_zero.mpr h2), sq_nonneg (p 0 - q 0), sq_nonneg (p 1 - q 1)]
    nlinarith [mul_pos (mul_pos ha hb) hpos_sum]
  simp only [Φ, PiLp.add_apply, PiLp.smul_apply, smul_eq_mul]
  linarith

private def K0 : Set E3 := {p | Φ p ≤ 1}

private lemma K0_compact : IsCompact K0 := by
  refine Metric.isCompact_of_isClosed_isBounded ?_ ?_
  · exact isClosed_le continuous_Φ continuous_const
  · rw [Metric.isBounded_iff_subset_closedBall (0 : E3)]
    refine ⟨1, fun p hp => ?_⟩
    rw [Metric.mem_closedBall, dist_zero_right]
    have hsq : ‖p‖ ^ 2 ≤ 1 := by
      rw [norm_sq_eq_dot3, dot3_eq]
      have hΦ : Φ p ≤ 1 := hp
      unfold Φ at hΦ
      nlinarith [Real.sqrt_nonneg ((p 0) ^ 2 + (p 1) ^ 4)]
    nlinarith [norm_nonneg p]

private lemma K0_convex : Convex ℝ K0 := by
  intro p hp q hq a b ha hb hab
  rcases eq_or_ne p q with rfl | hpq
  · have h1 : a • p + b • p = p := by rw [← add_smul, hab, one_smul]
    rw [h1]
    exact hp
  rcases eq_or_lt_of_le ha with rfl | ha'
  · have hb1 : b = 1 := by linarith
    simpa [hb1] using hq
  rcases eq_or_lt_of_le hb with rfl | hb'
  · have ha1 : a = 1 := by linarith
    simpa [ha1] using hp
  have hlt := Φ_strictConvex hpq ha' hb' hab
  show Φ (a • p + b • q) ≤ 1
  have hp' : Φ p ≤ 1 := hp
  have hq' : Φ q ≤ 1 := hq
  nlinarith

private lemma zero_mem_K0 : (0 : E3) ∈ K0 := by
  show Φ 0 ≤ 1
  simp [Φ]

private lemma Φ_eq_one_of_mem_face {x u : E3} (hu : ‖u‖ = 1) (hx : x ∈ directionalFace K0 u) :
    Φ x = 1 := by
  have hle : Φ x ≤ 1 := hx.1
  by_contra hne
  have hlt : Φ x < 1 := lt_of_le_of_ne hle hne
  have hcont : Continuous (fun t : ℝ => Φ (x + t • u)) :=
    continuous_Φ.comp (continuous_const.add (continuous_id.smul continuous_const))
  have hlt_nhds : ∀ᶠ t in 𝓝 (0 : ℝ), Φ (x + t • u) < 1 :=
    hcont.continuousAt.eventually (Iio_mem_nhds (by simpa using hlt))
  rw [Metric.eventually_nhds_iff] at hlt_nhds
  obtain ⟨δ, hδ, hball⟩ := hlt_nhds
  have ht_pos : 0 < δ / 2 := half_pos hδ
  have hmem : x + (δ / 2) • u ∈ K0 := (hball (by rw [Real.dist_eq, sub_zero, abs_of_pos ht_pos]; linarith)).le
  have hmax := hx.2 (x + (δ / 2) • u) hmem
  have hdot : (∑ i : Fin 3, u i * (x + (δ / 2) • u) i) =
      (∑ i : Fin 3, u i * x i) + (δ / 2) * dot3 u u := by
    simp only [PiLp.add_apply, PiLp.smul_apply, smul_eq_mul, dot3, Fin.sum_univ_three]
    ring
  rw [hdot, (norm_eq_one_iff u).mp hu, mul_one] at hmax
  linarith

private lemma K0_face_singleton {u : E3} (hu : ‖u‖ = 1) :
    ∃ x : E3, directionalFace K0 u = {x} := by
  have hcont : Continuous (fun p : E3 => ∑ i : Fin 3, u i * p i) :=
    continuous_finsetSum _ fun i _ => continuous_const.mul (EuclideanSpace.proj i).continuous
  obtain ⟨x, hxK, hxmax⟩ := K0_compact.exists_isMaxOn ⟨0, zero_mem_K0⟩ hcont.continuousOn
  refine ⟨x, Set.Subset.antisymm ?_ ?_⟩
  · intro y hy
    rw [Set.mem_singleton_iff]
    by_contra hyx
    have hm_lt : Φ ((1 / 2 : ℝ) • x + (1 / 2 : ℝ) • y) < 1 := by
      have h1 := Φ_strictConvex (Ne.symm hyx) (by norm_num : (0 : ℝ) < 1 / 2)
        (by norm_num : (0 : ℝ) < 1 / 2) (by norm_num)
      have hx' : Φ x ≤ 1 := hxK
      have hy' : Φ y ≤ 1 := hy.1
      linarith
    have hxy_eq : (∑ i : Fin 3, u i * y i) = ∑ i : Fin 3, u i * x i :=
      le_antisymm (hxmax hy.1) (hy.2 x hxK)
    have hm_face : ((1 / 2 : ℝ) • x + (1 / 2 : ℝ) • y) ∈ directionalFace K0 u := by
      refine ⟨hm_lt.le, fun z hz => ?_⟩
      have h1 : (∑ i : Fin 3, u i * ((1 / 2 : ℝ) • x + (1 / 2 : ℝ) • y) i) =
          (1 / 2 : ℝ) * (∑ i : Fin 3, u i * x i) + (1 / 2 : ℝ) * (∑ i : Fin 3, u i * y i) := by
        simp only [PiLp.add_apply, PiLp.smul_apply, smul_eq_mul, Fin.sum_univ_three]
        ring
      rw [h1, hxy_eq]
      have hz' : (∑ i : Fin 3, u i * z i) ≤ ∑ i : Fin 3, u i * x i := hxmax hz
      linarith
    have hm_eq := Φ_eq_one_of_mem_face hu hm_face
    linarith
  · intro y hy
    rw [Set.mem_singleton_iff] at hy
    subst hy
    exact ⟨hxK, fun z hz => hxmax hz⟩

private lemma K0_unique_plane_of_ne_zero {x u : E3} (hu : ‖u‖ = 1)
    (hx : x ∈ directionalFace K0 u) (hne : x 0 ≠ 0 ∨ x 1 ≠ 0) :
    uniqueSupportingPlane K0 x u := by
  have hpos_rad : 0 < (x 0) ^ 2 + (x 1) ^ 4 := by
    rcases hne with h0 | h1
    · exact add_pos_of_pos_of_nonneg (sq_pos_of_ne_zero h0) (by positivity)
    · exact add_pos_of_nonneg_of_pos (sq_nonneg _) (pow_pos (sq_pos_of_ne_zero h1) 2 |> fun h => by linarith [show ((x 1) ^ 2) ^ 2 = (x 1) ^ 4 by ring])
  set r : ℝ := Real.sqrt ((x 0) ^ 2 + (x 1) ^ 4)
  have hr_pos : 0 < r := Real.sqrt_pos.mpr hpos_rad
  let g : E3 := mkE3 (x 0 / r + 2 * x 0) (2 * (x 1) ^ 3 / r + 2 * x 1) (2 * x 2)
  have hg_pos : 0 < dot3 g g := by
    rw [dot3_eq]
    simp only [g, mkE3_zero, mkE3_one, mkE3_two]
    rcases hne with h0 | h1
    · have h0' : x 0 / r + 2 * x 0 ≠ 0 := by
        intro hz
        have hmul : x 0 * (x 0 / r + 2 * x 0) = 0 := by rw [hz, mul_zero]
        have hpos : 0 < (x 0) ^ 2 / r + 2 * (x 0) ^ 2 := by
          have h1' : 0 < (x 0) ^ 2 := sq_pos_of_ne_zero h0
          positivity
        have heq : x 0 * (x 0 / r + 2 * x 0) = (x 0) ^ 2 / r + 2 * (x 0) ^ 2 := by ring
        linarith
      nlinarith [sq_pos_of_ne_zero h0', sq_nonneg (2 * (x 1) ^ 3 / r + 2 * x 1), sq_nonneg (2 * x 2)]
    · have h1' : 2 * (x 1) ^ 3 / r + 2 * x 1 ≠ 0 := by
        intro hz
        have hmul : x 1 * (2 * (x 1) ^ 3 / r + 2 * x 1) = 0 := by rw [hz, mul_zero]
        have hpos : 0 < 2 * (x 1) ^ 4 / r + 2 * (x 1) ^ 2 := by
          have h1'' : 0 < (x 1) ^ 2 := sq_pos_of_ne_zero h1
          have h14 : 0 ≤ 2 * (x 1) ^ 4 / r := by positivity
          linarith
        have heq : x 1 * (2 * (x 1) ^ 3 / r + 2 * x 1) = 2 * (x 1) ^ 4 / r + 2 * (x 1) ^ 2 := by ring
        linarith
      nlinarith [sq_pos_of_ne_zero h1', sq_nonneg (x 0 / r + 2 * x 0), sq_nonneg (2 * x 2)]
  have hderiv_Φ : ∀ w : E3, HasDerivAt (fun t : ℝ => Φ (x + t • w)) (dot3 g w) 0 := by
    intro w
    have h0 : HasDerivAt (fun t : ℝ => x 0 + t * w 0) (w 0) 0 := by
      simpa using ((hasDerivAt_id (0 : ℝ)).mul_const (w 0)).const_add (x 0)
    have h1 : HasDerivAt (fun t : ℝ => x 1 + t * w 1) (w 1) 0 := by
      simpa using ((hasDerivAt_id (0 : ℝ)).mul_const (w 1)).const_add (x 1)
    have h2 : HasDerivAt (fun t : ℝ => x 2 + t * w 2) (w 2) 0 := by
      simpa using ((hasDerivAt_id (0 : ℝ)).mul_const (w 2)).const_add (x 2)
    have h0_sq : HasDerivAt (fun t : ℝ => (x 0 + t * w 0) ^ 2) (2 * x 0 * w 0) 0 := by
      have hd := h0.pow 2
      have hval : (2 : ℕ) * (x 0 + 0 * w 0) ^ (2 - 1) * w 0 = 2 * x 0 * w 0 := by norm_num
      rw [← hval]
      exact hd
    have h1_sq : HasDerivAt (fun t : ℝ => (x 1 + t * w 1) ^ 2) (2 * x 1 * w 1) 0 := by
      have hd := h1.pow 2
      have hval : (2 : ℕ) * (x 1 + 0 * w 1) ^ (2 - 1) * w 1 = 2 * x 1 * w 1 := by norm_num
      rw [← hval]
      exact hd
    have h2_sq : HasDerivAt (fun t : ℝ => (x 2 + t * w 2) ^ 2) (2 * x 2 * w 2) 0 := by
      have hd := h2.pow 2
      have hval : (2 : ℕ) * (x 2 + 0 * w 2) ^ (2 - 1) * w 2 = 2 * x 2 * w 2 := by norm_num
      rw [← hval]
      exact hd
    have h1_4 : HasDerivAt (fun t : ℝ => (x 1 + t * w 1) ^ 4) (4 * (x 1) ^ 3 * w 1) 0 := by
      have hd := h1.pow 4
      have hval : (4 : ℕ) * (x 1 + 0 * w 1) ^ (4 - 1) * w 1 = 4 * (x 1) ^ 3 * w 1 := by norm_num
      rw [← hval]
      exact hd
    have hrad : HasDerivAt (fun t : ℝ => Real.sqrt ((x 0 + t * w 0) ^ 2 + (x 1 + t * w 1) ^ 4))
        ((2 * x 0 * w 0 + 4 * (x 1) ^ 3 * w 1) / (2 * r)) 0 := by
      have hne0 : (x 0 + 0 * w 0) ^ 2 + (x 1 + 0 * w 1) ^ 4 ≠ 0 := by simpa using hpos_rad.ne'
      have hd := (h0_sq.add h1_4).sqrt hne0
      have hval : (2 * x 0 * w 0 + 4 * (x 1) ^ 3 * w 1) / (2 * Real.sqrt ((x 0 + 0 * w 0) ^ 2 + (x 1 + 0 * w 1) ^ 4)) =
          (2 * x 0 * w 0 + 4 * (x 1) ^ 3 * w 1) / (2 * r) := by simp [r]
      rw [← hval]
      exact hd
    have hsum := ((hrad.add h0_sq).add h1_sq).add h2_sq
    have hval : (2 * x 0 * w 0 + 4 * (x 1) ^ 3 * w 1) / (2 * r) + 2 * x 0 * w 0 + 2 * x 1 * w 1 + 2 * x 2 * w 2 =
        dot3 g w := by
      rw [dot3_eq]
      simp only [g, mkE3_zero, mkE3_one, mkE3_two]
      field_simp [hr_pos.ne']
      ring
    rw [← hval]
    exact hsum
  have hcollinear : ∀ v : E3, ‖v‖ = 1 → x ∈ directionalFace K0 v → ∃ c : ℝ, v = c • g := by
    intro v hv hxv
    have hΦx : Φ x = 1 := Φ_eq_one_of_mem_face hv hxv
    have hneg_imp : ∀ w : E3, dot3 g w < 0 → dot3 v w ≤ 0 := by
      intro w hgw
      have hd := hderiv_Φ w
      have hslope := hasDerivAt_iff_tendsto_slope.mp hd
      have hev : ∀ᶠ t in 𝓝[≠] (0 : ℝ), slope (fun s => Φ (x + s • w)) 0 t < 0 :=
        hslope.eventually (Iio_mem_nhds hgw)
      have hev_pos : ∀ᶠ t in 𝓝[>] (0 : ℝ), slope (fun s => Φ (x + s • w)) 0 t < 0 :=
        hev.filter_mono (nhdsWithin_mono 0 fun t ht => ne_of_gt ht)
      obtain ⟨t, ht_lt, ht_pos⟩ := (hev_pos.and self_mem_nhdsWithin).exists
      rw [slope_def_field, sub_zero] at ht_lt
      have hΦ_lt : Φ (x + t • w) < 1 := by
        have h1 : Φ (x + t • w) - Φ x < 0 := by
          have := (div_lt_iff₀ ht_pos).mp ht_lt
          simpa using this
        linarith
      have hmem : x + t • w ∈ K0 := hΦ_lt.le
      have hmax := hxv.2 (x + t • w) hmem
      have hdot : (∑ i : Fin 3, v i * (x + t • w) i) = (∑ i : Fin 3, v i * x i) + t * dot3 v w := by
        simp only [PiLp.add_apply, PiLp.smul_apply, smul_eq_mul, dot3, Fin.sum_univ_three]
        ring
      rw [hdot] at hmax
      nlinarith
    have horth : ∀ w : E3, dot3 g w = 0 → dot3 v w = 0 := by
      intro w hgw
      have hle0 : ∀ w' : E3, dot3 g w' = 0 → dot3 v w' ≤ 0 := by
        intro w' hgw'
        by_contra hpos
        push Not at hpos
        set ε : ℝ := dot3 v w' / (2 * (|dot3 v g| + 1))
        have hε : 0 < ε := by positivity
        have hneg : dot3 g (w' - ε • g) < 0 := by
          have h1 : dot3 g (w' - ε • g) = dot3 g w' - ε * dot3 g g := by
            simp only [dot3_eq, PiLp.sub_apply, PiLp.smul_apply, smul_eq_mul]
            ring
          rw [h1, hgw', zero_sub]
          nlinarith
        have hle := hneg_imp (w' - ε • g) hneg
        have h2 : dot3 v (w' - ε • g) = dot3 v w' - ε * dot3 v g := by
          simp only [dot3_eq, PiLp.sub_apply, PiLp.smul_apply, smul_eq_mul]
          ring
        rw [h2] at hle
        have h3 : ε * dot3 v g ≤ dot3 v w' / 2 := by
          have ha : dot3 v g ≤ |dot3 v g| + 1 := by linarith [le_abs_self (dot3 v g)]
          have h4 : ε * dot3 v g ≤ ε * (|dot3 v g| + 1) := mul_le_mul_of_nonneg_left ha hε.le
          have h5 : ε * (|dot3 v g| + 1) = dot3 v w' / 2 := by
            dsimp only [ε]
            field_simp [show |dot3 v g| + 1 ≠ 0 by positivity]
          linarith
        linarith
      have h1 := hle0 w hgw
      have h2 := hle0 (-w) (by simp only [dot3_eq, PiLp.neg_apply] at hgw ⊢; linarith)
      simp only [dot3_eq, PiLp.neg_apply] at h2
      have h3 : dot3 v w = v 0 * w 0 + v 1 * w 1 + v 2 * w 2 := dot3_eq v w
      linarith
    set c : ℝ := dot3 v g / dot3 g g
    refine ⟨c, ?_⟩
    let w : E3 := v - c • g
    have hgw : dot3 g w = 0 := by
      have h1 : dot3 g w = dot3 v g - c * dot3 g g := by
        simp only [w, dot3_eq, PiLp.sub_apply, PiLp.smul_apply, smul_eq_mul]
        ring
      rw [h1]
      dsimp only [c]
      field_simp [hg_pos.ne']
      ring
    have hvw : dot3 v w = 0 := horth w hgw
    have hww : dot3 w w = 0 := by
      have h1 : dot3 w w = dot3 v w - c * dot3 g w := by
        simp only [w, dot3_eq, PiLp.sub_apply, PiLp.smul_apply, smul_eq_mul]
        ring
      rw [h1, hvw, hgw, mul_zero, sub_zero]
    have hw0 : w = 0 := by
      rw [dot3_eq] at hww
      have hw0' : w 0 = 0 := by nlinarith [sq_nonneg (w 0), sq_nonneg (w 1), sq_nonneg (w 2)]
      have hw1' : w 1 = 0 := by nlinarith [sq_nonneg (w 0), sq_nonneg (w 1), sq_nonneg (w 2)]
      have hw2' : w 2 = 0 := by nlinarith [sq_nonneg (w 0), sq_nonneg (w 1), sq_nonneg (w 2)]
      ext i
      fin_cases i <;> simpa using ‹_›
    exact sub_eq_zero.mp hw0
  intro v hv hxv
  obtain ⟨cu, hcu⟩ := hcollinear u hu hx
  obtain ⟨cv, hcv⟩ := hcollinear v hv hxv
  have hgnorm : ‖g‖ ≠ 0 := by
    intro h0
    have h1 : dot3 g g = 0 := by rw [← norm_sq_eq_dot3, h0, zero_pow (by norm_num)]
    linarith
  have habs_eq : |cv| = |cu| := by
    have hu1 : |cu| * ‖g‖ = 1 := by
      have := congrArg norm hcu
      rw [hu, norm_smul, Real.norm_eq_abs] at this
      exact this.symm
    have hv1 : |cv| * ‖g‖ = 1 := by
      have := congrArg norm hcv
      rw [hv, norm_smul, Real.norm_eq_abs] at this
      exact this.symm
    exact mul_right_cancel₀ hgnorm (hv1.trans hu1.symm)
  rcases abs_eq_abs.mp habs_eq with h | h
  · left; rw [hcv, hcu, h]
  · right; rw [hcv, hcu, h, neg_smul]

private lemma K0_axis_normal_y_zero {x v : E3} (hv : ‖v‖ = 1)
    (hx : x ∈ directionalFace K0 v) (hx0 : x 0 = 0) (hx1 : x 1 = 0) :
    v 1 = 0 := by
  have hΦx : Φ x = 1 := Φ_eq_one_of_mem_face hv hx
  have hs : x 2 = 1 ∨ x 2 = -1 := by
    unfold Φ at hΦx
    rw [hx0, hx1] at hΦx
    norm_num at hΦx
    exact hΦx
  have hstep : ∀ s : ℝ, x 2 = s → (s = 1 ∨ s = -1) → v 1 = 0 := by
    intro s hxs hs
    have hineq : ∀ t : ℝ, |t| ≤ 1 / 2 → v 1 * t ≤ 2 * |v 2| * t ^ 2 := by
      intro t ht
      let y : E3 := mkE3 0 t (s * (1 - 2 * t ^ 2))
      have hyK : y ∈ K0 := by
        show Φ y ≤ 1
        unfold Φ
        simp only [y, mkE3_zero, mkE3_one, mkE3_two]
        have hs2 : s ^ 2 = 1 := by rcases hs with rfl | rfl <;> norm_num
        have hrt : Real.sqrt (0 ^ 2 + t ^ 4) = t ^ 2 := by
          rw [zero_pow (by norm_num), zero_add, show t ^ 4 = (t ^ 2) ^ 2 by ring,
            Real.sqrt_sq (sq_nonneg t)]
        rw [hrt]
        have ht2 : t ^ 2 ≤ 1 / 4 := by
          have h1 : t ^ 2 = |t| ^ 2 := (sq_abs t).symm
          rw [h1]
          nlinarith [abs_nonneg t]
        have hmul : (s * (1 - 2 * t ^ 2)) ^ 2 = (1 - 2 * t ^ 2) ^ 2 := by
          rw [mul_pow, hs2, one_mul]
        rw [hmul]
        nlinarith [sq_nonneg t]
      have hmax := hx.2 y hyK
      simp only [Fin.sum_univ_three, y, mkE3_zero, mkE3_one, mkE3_two,
        hx0, hx1, hxs, mul_zero, zero_add] at hmax
      have habs : 2 * v 2 * s * t ^ 2 ≤ 2 * |v 2| * t ^ 2 := by
        rcases hs with rfl | rfl
        · nlinarith [le_abs_self (v 2), sq_nonneg t]
        · nlinarith [neg_le_abs (v 2), sq_nonneg t]
      nlinarith
    by_contra hne
    rcases lt_or_gt_of_ne hne with hlt | hgt
    · set t : ℝ := -min (1 / 2) ((-v 1) / (4 * (|v 2| + 1)))
      have ht_neg : t < 0 := by
        dsimp only [t]
        have hpos : 0 < min (1 / 2) ((-v 1) / (4 * (|v 2| + 1))) :=
          lt_min (by norm_num) (div_pos (by linarith) (by positivity))
        linarith
      have habs_t : |t| ≤ 1 / 2 := by
        rw [abs_of_neg ht_neg]
        dsimp only [t]
        linarith [min_le_left (1 / 2 : ℝ) ((-v 1) / (4 * (|v 2| + 1)))]
      have h := hineq t habs_t
      have hbound : -t ≤ (-v 1) / (4 * (|v 2| + 1)) := by
        dsimp only [t]
        linarith [min_le_right (1 / 2 : ℝ) ((-v 1) / (4 * (|v 2| + 1)))]
      have hmul : 4 * (|v 2| + 1) * (-t) ≤ -v 1 := by
        have := (le_div_iff₀' (by positivity : (0 : ℝ) < 4 * (|v 2| + 1))).mp hbound
        linarith
      nlinarith
    · set t : ℝ := min (1 / 2) (v 1 / (4 * (|v 2| + 1)))
      have ht_pos : 0 < t := lt_min (by norm_num) (div_pos hgt (by positivity))
      have habs_t : |t| ≤ 1 / 2 := by
        rw [abs_of_pos ht_pos]
        exact min_le_left _ _
      have h := hineq t habs_t
      have hbound : t ≤ v 1 / (4 * (|v 2| + 1)) := min_le_right _ _
      have hmul : 4 * (|v 2| + 1) * t ≤ v 1 := by
        have := (le_div_iff₀' (by positivity : (0 : ℝ) < 4 * (|v 2| + 1))).mp hbound
        linarith
      nlinarith
  exact hstep (x 2) rfl hs

private lemma K0_not_unique_at_north_pole :
    let e2 : E3 := mkE3 0 0 1
    ‖e2‖ = 1 ∧ directionalFace K0 e2 = {e2} ∧ ¬ uniqueSupportingPlane K0 e2 e2 := by
  intro e2
  have he2_norm : ‖e2‖ = 1 := by
    rw [norm_eq_one_iff, dot3_eq]
    simp [e2, mkE3]
  have he2_face : e2 ∈ directionalFace K0 e2 := by
    refine ⟨?_, fun y hy => ?_⟩
    · show Φ e2 ≤ 1
      simp [Φ, e2, mkE3]
    · simp only [Fin.sum_univ_three, e2, mkE3_zero, mkE3_one, mkE3_two, zero_mul, zero_add, one_mul]
      have hy' : Φ y ≤ 1 := hy
      unfold Φ at hy'
      have hsq : (y 2) ^ 2 ≤ 1 := by
        nlinarith [Real.sqrt_nonneg ((y 0) ^ 2 + (y 1) ^ 4), sq_nonneg (y 0), sq_nonneg (y 1)]
      nlinarith
  have he2_singleton : directionalFace K0 e2 = {e2} := by
    obtain ⟨x, hx⟩ := K0_face_singleton he2_norm
    have heq : e2 = x := by
      have hmem : e2 ∈ ({x} : Set E3) := hx ▸ he2_face
      exact Set.mem_singleton_iff.mp hmem
    rw [hx, heq]
  refine ⟨he2_norm, he2_singleton, fun huniq => ?_⟩
  let v1 : E3 := mkE3 (1 / Real.sqrt 5) 0 (2 / Real.sqrt 5)
  have hv1_norm : ‖v1‖ = 1 := by
    rw [norm_eq_one_iff, dot3_eq]
    simp only [v1, mkE3_zero, mkE3_one, mkE3_two]
    have h5 : (Real.sqrt 5) ^ 2 = 5 := Real.sq_sqrt (by norm_num)
    field_simp [Real.sqrt_ne_zero'.mpr (by norm_num : (0 : ℝ) < 5)]
    nlinarith [h5]
  have hv1_face : e2 ∈ directionalFace K0 v1 := by
    refine ⟨he2_face.1, fun y hy => ?_⟩
    simp only [Fin.sum_univ_three, v1, e2, mkE3_zero, mkE3_one, mkE3_two,
      zero_mul, add_zero, mul_zero, mul_one]
    have hy' : Φ y ≤ 1 := hy
    unfold Φ at hy'
    have habs_y0 : |y 0| ≤ Real.sqrt ((y 0) ^ 2 + (y 1) ^ 4) := by
      rw [← Real.sqrt_sq_eq_abs]
      exact Real.sqrt_le_sqrt (by nlinarith [sq_nonneg ((y 1) ^ 2)])
    have hy0_z2 : y 0 + (y 2) ^ 2 ≤ 1 := by
      nlinarith [le_abs_self (y 0), sq_nonneg (y 0), sq_nonneg (y 1)]
    have h2z : 2 * y 2 ≤ (y 2) ^ 2 + 1 := by nlinarith [sq_nonneg (y 2 - 1)]
    have hnum : y 0 + 2 * y 2 ≤ 2 := by linarith
    have hsqrt5 : 0 < Real.sqrt 5 := Real.sqrt_pos.mpr (by norm_num)
    have h1 : 1 / Real.sqrt 5 * y 0 + 2 / Real.sqrt 5 * y 2 = (y 0 + 2 * y 2) / Real.sqrt 5 := by ring
    rw [h1, zero_add]
    exact div_le_div_of_nonneg_right hnum hsqrt5.le
  rcases huniq v1 hv1_norm hv1_face with h | h
  · have h0 := congrArg (fun p : E3 => p 0) h
    simp only [v1, e2, mkE3_zero] at h0
    have hpos : 0 < 1 / Real.sqrt 5 := by positivity
    linarith
  · have h0 := congrArg (fun p : E3 => p 0) h
    simp only [v1, e2, PiLp.neg_apply, mkE3_zero, neg_zero] at h0
    have hpos : 0 < 1 / Real.sqrt 5 := by positivity
    linarith

private lemma exists_avoiding_unit_vec {D : Set E3} (hD : D.Countable)
    (hDnorm : ∀ u ∈ D, ‖u‖ = 1) :
    ∃ w : E3, ‖w‖ = 1 ∧ 0 < w 0 ∧ ∀ u ∈ D, dot3 u w ≠ 0 := by
  let bad : E3 → Set ℝ := fun u => {t : ℝ | u 0 + u 1 * t + u 2 * t ^ 2 = 0}
  have hbad_cnt : ∀ u ∈ D, (bad u).Countable := by
    intro u hu
    let p : Polynomial ℝ := Polynomial.C (u 0) + Polynomial.C (u 1) * Polynomial.X +
      Polynomial.C (u 2) * Polynomial.X ^ 2
    have hp_ne : p ≠ 0 := by
      intro hp0
      have h0 : p.coeff 0 = 0 := by rw [hp0]; simp
      have h1 : p.coeff 1 = 0 := by rw [hp0]; simp
      have h2 : p.coeff 2 = 0 := by rw [hp0]; simp
      simp only [p, Polynomial.coeff_add, Polynomial.coeff_C, Polynomial.coeff_C_mul_X,
        Polynomial.coeff_C_mul_X_pow] at h0 h1 h2
      norm_num at h0 h1 h2
      have hnorm := (norm_eq_one_iff u).mp (hDnorm u hu)
      rw [dot3_eq, h0, h1, h2] at hnorm
      norm_num at hnorm
    have hsub : bad u ⊆ (p.roots.toFinset : Set ℝ) := by
      intro t ht
      rw [Finset.mem_coe, Multiset.mem_toFinset, Polynomial.mem_roots hp_ne]
      show Polynomial.eval t p = 0
      simpa [p, bad] using ht
    exact (p.roots.toFinset.finite_toSet.subset hsub).countable
  have hunion_cnt : (⋃ u ∈ D, bad u).Countable := hD.biUnion hbad_cnt
  have hne_univ : (⋃ u ∈ D, bad u) ≠ Set.univ := by
    intro huniv
    have hcnt_univ : (Set.univ : Set ℝ).Countable := huniv ▸ hunion_cnt
    have hcnt_R : Countable ℝ := (Set.countable_univ_iff).mp hcnt_univ
    exact (not_countable_iff.mpr (inferInstance : Uncountable ℝ)) hcnt_R
  obtain ⟨t, ht_not⟩ := Set.nonempty_compl.mpr hne_univ
  set s : ℝ := Real.sqrt (1 + t ^ 2 + t ^ 4)
  have hs_pos : 0 < s := Real.sqrt_pos.mpr (by positivity)
  refine ⟨mkE3 (1 / s) (t / s) (t ^ 2 / s), ?_, ?_, ?_⟩
  · rw [norm_eq_one_iff, dot3_eq]
    simp only [mkE3_zero, mkE3_one, mkE3_two]
    have hs2 : s ^ 2 = 1 + t ^ 2 + t ^ 4 := Real.sq_sqrt (by positivity)
    field_simp [hs_pos.ne']
    nlinarith [hs2]
  · simp only [mkE3_zero]
    positivity
  · intro u hu hdot
    apply ht_not
    refine Set.mem_biUnion hu ?_
    rw [dot3_eq] at hdot
    simp only [mkE3_zero, mkE3_one, mkE3_two] at hdot
    have h1 : (u 0 + u 1 * t + u 2 * t ^ 2) / s = 0 := by
      have : u 0 * (1 / s) + u 1 * (t / s) + u 2 * (t ^ 2 / s) = (u 0 + u 1 * t + u 2 * t ^ 2) / s := by ring
      linarith
    exact (div_eq_zero_iff.mp h1).resolve_right hs_pos.ne'

private noncomputable def buildOrthoIso (w : E3) (hw : ‖w‖ = 1) (hw0 : 0 < w 0) :
    {Q : E3 ≃ₗᵢ[ℝ] E3 // Q (mkE3 0 1 0) = w ∧ ∀ u v : E3, dot3 (Q u) (Q v) = dot3 u v} := by
  have hw_dot : dot3 w w = 1 := (norm_eq_one_iff w).mp hw
  set ρ : ℝ := Real.sqrt ((w 0) ^ 2 + (w 1) ^ 2)
  have hρ_pos : 0 < ρ := Real.sqrt_pos.mpr (add_pos_of_pos_of_nonneg (sq_pos_of_pos hw0) (sq_nonneg _))
  have hρ2 : ρ ^ 2 = (w 0) ^ 2 + (w 1) ^ 2 := Real.sq_sqrt (by positivity)
  let a : E3 := mkE3 (w 1 / ρ) (-w 0 / ρ) 0
  let b : E3 := mkE3 (a 1 * w 2 - a 2 * w 1) (a 2 * w 0 - a 0 * w 2) (a 0 * w 1 - a 1 * w 0)
  have ha_dot : dot3 a a = 1 := by
    rw [dot3_eq]
    simp only [a, mkE3_zero, mkE3_one, mkE3_two]
    field_simp [hρ_pos.ne']
    nlinarith [hρ2]
  have haw : dot3 a w = 0 := by
    rw [dot3_eq]
    simp only [a, mkE3_zero, mkE3_one, mkE3_two]
    field_simp [hρ_pos.ne']
    ring
  have hba : dot3 b a = 0 := by
    rw [dot3_eq]
    simp only [b, mkE3_zero, mkE3_one, mkE3_two]
    ring
  have hbw : dot3 b w = 0 := by
    rw [dot3_eq]
    simp only [b, mkE3_zero, mkE3_one, mkE3_two]
    ring
  have hb_dot : dot3 b b = 1 := by
    rw [dot3_eq]
    simp only [b, mkE3_zero, mkE3_one, mkE3_two]
    rw [dot3_eq] at ha_dot hw_dot haw
    nlinarith [show (a 1 * w 2 - a 2 * w 1) * (a 1 * w 2 - a 2 * w 1) +
        (a 2 * w 0 - a 0 * w 2) * (a 2 * w 0 - a 0 * w 2) +
        (a 0 * w 1 - a 1 * w 0) * (a 0 * w 1 - a 1 * w 0) =
        (a 0 * a 0 + a 1 * a 1 + a 2 * a 2) * (w 0 * w 0 + w 1 * w 1 + w 2 * w 2) -
        (a 0 * w 0 + a 1 * w 1 + a 2 * w 2) ^ 2 by ring]
  let fwd : E3 →ₗ[ℝ] E3 :=
    { toFun := fun p => p 0 • a + p 1 • w + p 2 • b
      map_add' := fun p q => by
        simp only [PiLp.add_apply, add_smul]
        abel
      map_smul' := fun c p => by
        simp only [PiLp.smul_apply, smul_eq_mul, RingHom.id_apply, smul_add, mul_smul] }
  let inv : E3 →ₗ[ℝ] E3 :=
    { toFun := fun q => mkE3 (dot3 a q) (dot3 w q) (dot3 b q)
      map_add' := fun p q => by
        ext i
        fin_cases i <;> simp only [Fin.zero_eta, Fin.mk_one, Fin.reduceFinMk,
          PiLp.add_apply, mkE3_zero, mkE3_one, mkE3_two, dot3_eq] <;> ring
      map_smul' := fun c p => by
        ext i
        fin_cases i <;> simp only [Fin.zero_eta, Fin.mk_one, Fin.reduceFinMk,
          PiLp.smul_apply, smul_eq_mul, RingHom.id_apply, mkE3_zero, mkE3_one, mkE3_two, dot3_eq] <;> ring }
  have hdot_fwd : ∀ p q : E3, dot3 (fwd p) (fwd q) = dot3 p q := by
    intro p q
    simp only [fwd, LinearMap.coe_mk, AddHom.coe_mk, dot3_eq, PiLp.add_apply, PiLp.smul_apply, smul_eq_mul]
    rw [dot3_eq] at ha_dot hw_dot hb_dot haw hba hbw
    linear_combination p 0 * q 0 * ha_dot + p 1 * q 1 * hw_dot + p 2 * q 2 * hb_dot +
      (p 0 * q 1 + p 1 * q 0) * haw + (p 0 * q 2 + p 2 * q 0) * hba + (p 1 * q 2 + p 2 * q 1) * hbw
  have hleft : ∀ p : E3, inv (fwd p) = p := by
    intro p
    ext i
    simp only [inv, fwd, LinearMap.coe_mk, AddHom.coe_mk]
    rw [dot3_eq] at ha_dot hw_dot hb_dot haw hba hbw
    fin_cases i
    · simp only [Fin.zero_eta, mkE3_zero, dot3_eq, PiLp.add_apply, PiLp.smul_apply, smul_eq_mul]
      linear_combination p 0 * ha_dot + p 1 * haw + p 2 * hba
    · simp only [Fin.mk_one, mkE3_one, dot3_eq, PiLp.add_apply, PiLp.smul_apply, smul_eq_mul]
      linear_combination p 0 * haw + p 1 * hw_dot + p 2 * hbw
    · simp only [Fin.reduceFinMk, mkE3_two, dot3_eq, PiLp.add_apply, PiLp.smul_apply, smul_eq_mul]
      linear_combination p 0 * hba + p 1 * hbw + p 2 * hb_dot
  have hright : ∀ q : E3, fwd (inv q) = q := by
    intro q
    have hsurj : Function.Bijective fwd :=
      (LinearMap.injective_iff_surjective.mp (Function.LeftInverse.injective hleft)) |> fun hs =>
        ⟨Function.LeftInverse.injective hleft, hs⟩
    obtain ⟨p, rfl⟩ := hsurj.2 q
    rw [hleft]
  let e : E3 ≃ₗ[ℝ] E3 := LinearEquiv.ofLinearMap fwd inv (LinearMap.ext hright) (LinearMap.ext hleft)
  let Q : E3 ≃ₗᵢ[ℝ] E3 :=
    { e with
      norm_map' := fun p => by
        have hsq : ‖e p‖ ^ 2 = ‖p‖ ^ 2 := by
          rw [norm_sq_eq_dot3, norm_sq_eq_dot3]
          exact hdot_fwd p p
        nlinarith [norm_nonneg (e p), norm_nonneg p] }
  refine ⟨Q, ?_, hdot_fwd⟩
  show fwd (mkE3 0 1 0) = w
  simp [fwd, mkE3]

end OMA.S_mo_500121.Proof

theorem OMA.solution : type_of% @OMA.S_mo_500121.main := by
  intro hall
  obtain ⟨D, hDcnt, hDnorm, hDimp⟩ := hall 3
  obtain ⟨w, hw_norm, hw0, hwavoid⟩ :=
    OMA.S_mo_500121.Proof.exists_avoiding_unit_vec hDcnt hDnorm
  obtain ⟨Q, hQe1, hQdot⟩ := OMA.S_mo_500121.Proof.buildOrthoIso w hw_norm hw0
  let K : Set (EuclideanSpace ℝ (Fin 3)) := Q '' OMA.S_mo_500121.Proof.K0
  have hK_compact : IsCompact K := OMA.S_mo_500121.Proof.K0_compact.image Q.continuous
  have hK_convex : Convex ℝ K := OMA.S_mo_500121.Proof.K0_convex.linear_image Q.toLinearMap
  have hdot_adj : ∀ u p : EuclideanSpace ℝ (Fin 3),
      (∑ i : Fin 3, u i * (Q p) i) = ∑ i : Fin 3, (Q.symm u) i * p i := by
    intro u p
    have h1 := hQdot (Q.symm u) p
    rw [Q.apply_symm_apply] at h1
    exact h1
  have hface_image : ∀ u : EuclideanSpace ℝ (Fin 3),
      OMA.S_mo_500121.directionalFace K u =
        Q '' OMA.S_mo_500121.directionalFace OMA.S_mo_500121.Proof.K0 (Q.symm u) := by
    intro u
    ext y
    constructor
    · rintro ⟨⟨x, hxK, rfl⟩, hmax⟩
      refine ⟨x, ⟨hxK, fun z hz => ?_⟩, rfl⟩
      have h1 := hmax (Q z) ⟨z, hz, rfl⟩
      rwa [hdot_adj, hdot_adj] at h1
    · rintro ⟨x, ⟨hxK, hmax⟩, rfl⟩
      refine ⟨⟨x, hxK, rfl⟩, ?_⟩
      rintro _ ⟨z, hz, rfl⟩
      rw [hdot_adj, hdot_adj]
      exact hmax z hz
  have hD_cond : ∀ u ∈ D, ∃ y, OMA.S_mo_500121.directionalFace K u = {y} ∧
      OMA.S_mo_500121.uniqueSupportingPlane K y u := by
    intro u hu
    have hu_symm : ‖Q.symm u‖ = 1 := by rw [Q.symm.norm_map, hDnorm u hu]
    obtain ⟨x, hxface⟩ := OMA.S_mo_500121.Proof.K0_face_singleton hu_symm
    refine ⟨Q x, ?_, ?_⟩
    · rw [hface_image, hxface, Set.image_singleton]
    · have hx_mem : x ∈ OMA.S_mo_500121.directionalFace OMA.S_mo_500121.Proof.K0 (Q.symm u) := by
        rw [hxface]; rfl
      have hne : x 0 ≠ 0 ∨ x 1 ≠ 0 := by
        by_contra hboth
        push Not at hboth
        have hy0 := OMA.S_mo_500121.Proof.K0_axis_normal_y_zero hu_symm hx_mem hboth.1 hboth.2
        have hdot0 : OMA.S_mo_500121.Proof.dot3 u w = 0 := by
          have h1 := hQdot (Q.symm u) (OMA.S_mo_500121.Proof.mkE3 0 1 0)
          rw [Q.apply_symm_apply, hQe1] at h1
          rw [h1, OMA.S_mo_500121.Proof.dot3_eq]
          simp [OMA.S_mo_500121.Proof.mkE3, hy0]
        exact hwavoid u hu hdot0
      have huniq0 := OMA.S_mo_500121.Proof.K0_unique_plane_of_ne_zero hu_symm hx_mem hne
      intro v hv hQx_mem
      have hv_symm : ‖Q.symm v‖ = 1 := by rw [Q.symm.norm_map, hv]
      have hx_mem_v : x ∈ OMA.S_mo_500121.directionalFace OMA.S_mo_500121.Proof.K0 (Q.symm v) := by
        rw [hface_image] at hQx_mem
        rcases hQx_mem with ⟨x', hx', hxx'⟩
        have : x' = x := Q.injective hxx'
        rwa [← this]
      rcases huniq0 (Q.symm v) hv_symm hx_mem_v with h | h
      · left; exact Q.symm.injective h
      · right
        have h1 : Q.symm v = Q.symm (-u) := by rw [map_neg]; exact h
        exact Q.symm.injective h1
  have hnorth := OMA.S_mo_500121.Proof.K0_not_unique_at_north_pole
  set e2 := OMA.S_mo_500121.Proof.mkE3 0 0 1
  have hQe2_norm : ‖Q e2‖ = 1 := by rw [Q.norm_map]; exact hnorth.1
  have hQe2_face : OMA.S_mo_500121.directionalFace K (Q e2) = {Q e2} := by
    rw [hface_image, Q.symm_apply_apply, hnorth.2.1, Set.image_singleton]
  have huniq_Qe2 := hDimp K hK_compact hK_convex hD_cond (Q e2) hQe2_norm (Q e2) hQe2_face
  apply hnorth.2.2
  intro v hv he2_v
  have hQv_norm : ‖Q v‖ = 1 := by rw [Q.norm_map]; exact hv
  have hQe2_Qv : Q e2 ∈ OMA.S_mo_500121.directionalFace K (Q v) := by
    rw [hface_image, Q.symm_apply_apply]
    exact ⟨e2, he2_v, rfl⟩
  rcases huniq_Qe2 (Q v) hQv_norm hQe2_Qv with h | h
  · left; exact Q.injective h
  · right
    have h1 : Q v = Q (-e2) := by rw [map_neg]; exact h
    exact Q.injective h1
