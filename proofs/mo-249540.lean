import OMAStatements.S_mo_249540
import Mathlib

namespace OMA.MO249540

open Filter Topology Metric

variable {n m : ℕ}

lemma locmin_conv {M W : Set (EuclideanSpace ℝ (Fin n))}
    {F : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin m)} {x y : EuclideanSpace ℝ (Fin n)}
    (hW : W ∈ 𝓝 y) (hMW : M ∩ W = {z | F z = 0} ∩ W) (hy : F y = 0)
    (h : IsLocalMinOn (fun z => dist x z) M y) :
    IsLocalMinOn (fun z => ‖z - x‖ ^ 2) {z | F z = F y} y := by
  have hW' : ∀ s : Set (EuclideanSpace ℝ (Fin n)), W ∈ 𝓝[s] y :=
    fun s => mem_nhdsWithin_of_mem_nhds hW
  have e : 𝓝[M] y = 𝓝[{z | F z = F y}] y := by
    rw [hy, ← nhdsWithin_inter_of_mem (hW' M), Set.inter_comm W M, hMW,
      Set.inter_comm {z | F z = 0} W, nhdsWithin_inter_of_mem (hW' _)]
  unfold IsLocalMinOn IsMinFilter at *
  rw [← e]
  filter_upwards [h] with z hz
  have h1 : ‖y - x‖ = dist x y := by rw [dist_comm, dist_eq_norm]
  have h2 : ‖z - x‖ = dist x z := by rw [dist_comm, dist_eq_norm]
  rw [h1, h2]
  exact pow_le_pow_left₀ dist_nonneg hz 2

lemma crit (F : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin m))
    (x y : EuclideanSpace ℝ (Fin n))
    (hstrict : HasStrictFDerivAt F (fderiv ℝ F y) y) (hsurj : Function.Surjective (fderiv ℝ F y))
    (hmin : IsLocalMinOn (fun z => ‖z - x‖ ^ 2) {z | F z = F y} y) :
    ∃ Λ : Module.Dual ℝ (EuclideanSpace ℝ (Fin m)),
      ∀ u, inner ℝ (y - x) u = Λ (fderiv ℝ F y u) := by
  have hφ : HasStrictFDerivAt (fun z => ‖z - x‖ ^ 2)
      ((2 • innerSL ℝ (y - x)).comp (ContinuousLinearMap.id ℝ _)) y :=
    (hasStrictFDerivAt_norm_sq (y - x)).comp y ((hasStrictFDerivAt_id y).sub_const x)
  obtain ⟨Λ, Λ₀, hne, h⟩ := (show IsLocalExtrOn _ _ _ from Or.inl hmin).exists_linear_map_of_hasStrictFDerivAt hstrict hφ
  have hΛ₀ : Λ₀ ≠ 0 := by
    rintro rfl
    apply hne
    refine Prod.ext ?_ rfl
    refine LinearMap.ext fun w => ?_
    obtain ⟨u, rfl⟩ := hsurj w
    simpa using h u
  refine ⟨(-(1 / (2 * Λ₀))) • Λ, fun u => ?_⟩
  have hu := h u
  simp only [ContinuousLinearMap.comp_apply, ContinuousLinearMap.id_apply,
    ContinuousLinearMap.smul_apply, innerSL_apply_apply, smul_eq_mul, nsmul_eq_mul] at hu
  have hv : Λ (fderiv ℝ F y u) = -(2 * Λ₀ * inner ℝ (y - x) u) := by push_cast at hu; linarith
  simp only [LinearMap.smul_apply, smul_eq_mul, hv]
  field_simp

lemma mult_bound (L D : EuclideanSpace ℝ (Fin n) →L[ℝ] EuclideanSpace ℝ (Fin m))
    (R0 : EuclideanSpace ℝ (Fin m) →L[ℝ] EuclideanSpace ℝ (Fin n))
    (hR : L.comp R0 = ContinuousLinearMap.id ℝ _) (hD : ‖D - L‖ * ‖R0‖ ≤ 1 / 2)
    (a : EuclideanSpace ℝ (Fin n)) (Λ : Module.Dual ℝ (EuclideanSpace ℝ (Fin m)))
    (hΛ : ∀ u, inner ℝ a u = Λ (D u)) : ∀ w, |Λ w| ≤ 2 * ‖R0‖ * ‖a‖ * ‖w‖ := by
  let Λc : EuclideanSpace ℝ (Fin m) →L[ℝ] ℝ := LinearMap.toContinuousLinearMap Λ
  have hΛc : ∀ w, Λc w = Λ w := fun w => rfl
  have key : ∀ w, |Λ w| ≤ (‖a‖ * ‖R0‖ + ‖Λc‖ / 2) * ‖w‖ := by
    intro w
    have hL : L (R0 w) = w := by
      have := congrArg (fun T => T w) hR
      simpa using this
    have e1 : D (R0 w) = w + (D - L) (R0 w) := by
      rw [ContinuousLinearMap.sub_apply, hL]; abel
    have e2 : Λ w = inner ℝ a (R0 w) - Λ ((D - L) (R0 w)) := by
      rw [hΛ, e1, map_add]; ring
    have b1 : |inner ℝ a (R0 w)| ≤ ‖a‖ * (‖R0‖ * ‖w‖) :=
      (abs_real_inner_le_norm _ _).trans
        (mul_le_mul_of_nonneg_left (R0.le_opNorm w) (norm_nonneg _))
    have b3 : ‖(D - L) (R0 w)‖ ≤ ‖w‖ / 2 := by
      calc ‖(D - L) (R0 w)‖ ≤ ‖D - L‖ * ‖R0 w‖ := (D - L).le_opNorm _
        _ ≤ ‖D - L‖ * (‖R0‖ * ‖w‖) :=
          mul_le_mul_of_nonneg_left (R0.le_opNorm w) (norm_nonneg _)
        _ = (‖D - L‖ * ‖R0‖) * ‖w‖ := by ring
        _ ≤ (1 / 2) * ‖w‖ := mul_le_mul_of_nonneg_right hD (norm_nonneg _)
        _ = ‖w‖ / 2 := by ring
    have b2 : |Λ ((D - L) (R0 w))| ≤ ‖Λc‖ * (‖w‖ / 2) := by
      calc |Λ ((D - L) (R0 w))| = ‖Λc ((D - L) (R0 w))‖ := by
            rw [hΛc, Real.norm_eq_abs]
        _ ≤ ‖Λc‖ * ‖(D - L) (R0 w)‖ := Λc.le_opNorm _
        _ ≤ ‖Λc‖ * (‖w‖ / 2) := mul_le_mul_of_nonneg_left b3 (norm_nonneg _)
    rw [e2]
    calc |inner ℝ a (R0 w) - Λ ((D - L) (R0 w))|
        ≤ |inner ℝ a (R0 w)| + |Λ ((D - L) (R0 w))| := abs_sub _ _
      _ ≤ ‖a‖ * (‖R0‖ * ‖w‖) + ‖Λc‖ * (‖w‖ / 2) := add_le_add b1 b2
      _ = (‖a‖ * ‖R0‖ + ‖Λc‖ / 2) * ‖w‖ := by ring
  have hnorm : ‖Λc‖ ≤ ‖a‖ * ‖R0‖ + ‖Λc‖ / 2 := by
    apply ContinuousLinearMap.opNorm_le_bound _ (by positivity)
    intro w
    rw [hΛc, Real.norm_eq_abs]
    exact key w
  intro w
  have h2 : ‖Λc‖ ≤ 2 * ‖R0‖ * ‖a‖ := by linarith
  calc |Λ w| = ‖Λc w‖ := by rw [hΛc, Real.norm_eq_abs]
    _ ≤ ‖Λc‖ * ‖w‖ := Λc.le_opNorm w
    _ ≤ 2 * ‖R0‖ * ‖a‖ * ‖w‖ := mul_le_mul_of_nonneg_right h2 (norm_nonneg _)

lemma taylor (F : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin m))
    (hFd : ∀ z, DifferentiableAt ℝ F z) (K : NNReal) (t : Set (EuclideanSpace ℝ (Fin n)))
    (hLip : LipschitzOnWith K (fderiv ℝ F) t) (y1 y2 : EuclideanSpace ℝ (Fin n))
    (hseg : segment ℝ y1 y2 ⊆ t) (h1 : F y1 = 0) (h2 : F y2 = 0) :
    ‖fderiv ℝ F y1 (y2 - y1)‖ ≤ K * ‖y2 - y1‖ ^ 2 := by
  set D := fderiv ℝ F y1
  let g := fun z => F z - D z
  have hg : ∀ z, HasFDerivAt g (fderiv ℝ F z - D) z :=
    fun z => (hFd z).hasFDerivAt.sub D.hasFDerivAt
  have hz1 : y1 ∈ t := hseg (left_mem_segment _ _ _)
  have hb : ∀ z ∈ segment ℝ y1 y2, ‖fderiv ℝ g z‖ ≤ K * ‖y2 - y1‖ := by
    intro z hz
    rw [(hg z).fderiv]
    have hzl : ‖z - y1‖ ≤ ‖y2 - y1‖ := by
      rw [segment_eq_image'] at hz
      obtain ⟨θ, ⟨h0, h1⟩, rfl⟩ := hz
      rw [add_sub_cancel_left, norm_smul, Real.norm_eq_abs, abs_of_nonneg h0]
      exact mul_le_of_le_one_left (norm_nonneg _) h1
    calc ‖fderiv ℝ F z - D‖ ≤ K * ‖z - y1‖ := hLip.norm_sub_le (hseg hz) hz1
      _ ≤ K * ‖y2 - y1‖ := mul_le_mul_of_nonneg_left hzl K.2
  have hmv := Convex.norm_image_sub_le_of_norm_fderiv_le (fun z _ => (hg z).differentiableAt) hb
    (convex_segment y1 y2) (left_mem_segment ℝ y1 y2) (right_mem_segment ℝ y1 y2)
  have e : g y2 - g y1 = -(D (y2 - y1)) := by
    simp only [g, h1, h2, map_sub]; abel
  rw [e, norm_neg] at hmv
  calc _ ≤ K * ‖y2 - y1‖ * ‖y2 - y1‖ := hmv
    _ = K * ‖y2 - y1‖ ^ 2 := by ring

end OMA.MO249540

open OMA.MO249540 Filter Topology Metric in
theorem OMA.solution : type_of% @OMA.S_mo_249540.main := by
  intro n M hM x₀ hx₀
  obtain ⟨W, hW, m, F, hF, hsurj, hMW⟩ := hM x₀ hx₀
  have hF1 : ContDiff ℝ 1 F := hF.of_le (by exact_mod_cast le_top)
  have hstrict : ∀ y, HasStrictFDerivAt F (fderiv ℝ F y) y :=
    fun y => hF1.contDiffAt.hasStrictFDerivAt one_ne_zero
  have hFd : ∀ z, DifferentiableAt ℝ F z := fun z => hF1.differentiable one_ne_zero z
  set L := fderiv ℝ F x₀ with hLdef
  obtain ⟨R0, hR0⟩ := L.exists_rightInverse_of_surjective
    (LinearMap.range_eq_top.mpr (hsurj x₀ ⟨hx₀, mem_of_mem_nhds hW⟩))
  have hDF : ContDiff ℝ 1 (fderiv ℝ F) := hF.fderiv_right (WithTop.coe_le_coe.mpr le_top)
  obtain ⟨K, t, ht, hLip⟩ := hDF.contDiffAt.exists_lipschitzOnWith (x := x₀)
  have hcont : ∀ᶠ y in 𝓝 x₀, ‖fderiv ℝ F y - L‖ * ‖R0‖ ≤ 1 / 2 := by
    have : Tendsto (fun y => ‖fderiv ℝ F y - L‖ * ‖R0‖) (𝓝 x₀) (𝓝 (‖L - L‖ * ‖R0‖)) :=
      (((hDF.continuous.tendsto x₀).sub tendsto_const_nhds).norm).mul_const _
    rw [sub_self, norm_zero, zero_mul] at this
    exact this.eventually (ge_mem_nhds (by norm_num))
  obtain ⟨r1, hr1, hball⟩ := Metric.mem_nhds_iff.mp (inter_mem (inter_mem hW ht) hcont)
  set c := 2 * ‖R0‖ with hc
  have hc0 : 0 ≤ c := by positivity
  have hK0 : (0 : ℝ) ≤ K := K.2
  set r := min (r1 / 3) (1 / (8 * c * K + 1)) with hr
  have hden : 0 < 8 * c * K + 1 := by positivity
  have hr0 : 0 < r := lt_min (by positivity) (by positivity)
  have hrr1 : r < r1 := lt_of_le_of_lt (min_le_left _ _) (by linarith)
  have hrK : c * K * (4 * r) ≤ 1 / 2 := by
    have h1 : r ≤ 1 / (8 * c * K + 1) := min_le_right _ _
    have h2 : r * (8 * c * K + 1) ≤ 1 := (le_div_iff₀ hden).mp h1
    nlinarith
  -- points of the small ball
  have inB : ∀ y, y ∈ ball x₀ r → y ∈ W ∧ y ∈ t ∧ ‖fderiv ℝ F y - L‖ * ‖R0‖ ≤ 1 / 2 := by
    intro y hy
    have := hball (ball_subset_ball hrr1.le hy)
    exact ⟨this.1.1, this.1.2, this.2⟩
  have nhdsW : ∀ y, y ∈ ball x₀ r → W ∈ 𝓝 y := by
    intro y hy
    refine mem_of_superset (isOpen_ball.mem_nhds (ball_subset_ball hrr1.le hy)) ?_
    intro z hz; exact (hball hz).1.1
  have zeroF : ∀ y ∈ M, y ∈ ball x₀ r → F y = 0 := by
    intro y hyM hy
    have : y ∈ M ∩ W := ⟨hyM, (inB y hy).1⟩
    rw [hMW] at this
    exact this.1
  -- critical points with multiplier bounds
  have critPt : ∀ x y, y ∈ M → y ∈ ball x₀ r → IsLocalMinOn (fun z => dist x z) M y →
      ∃ Λ : Module.Dual ℝ (EuclideanSpace ℝ (Fin m)),
        (∀ u, inner ℝ (y - x) u = Λ (fderiv ℝ F y u)) ∧ ∀ w, |Λ w| ≤ c * ‖y - x‖ * ‖w‖ := by
    intro x y hyM hy hmin
    have hFy := zeroF y hyM hy
    obtain ⟨Λ, hΛ⟩ := crit F x y (hstrict y) (hsurj y ⟨hyM, (inB y hy).1⟩)
      (locmin_conv (nhdsW y hy) hMW hFy hmin)
    exact ⟨Λ, hΛ, mult_bound L (fderiv ℝ F y) R0 hR0 (inB y hy).2.2 (y - x) Λ hΛ⟩
  -- uniqueness of local minima in the small ball
  have uniq : ∀ x y1 y2, x ∈ ball x₀ r → y1 ∈ M → y1 ∈ ball x₀ r → y2 ∈ M → y2 ∈ ball x₀ r →
      IsLocalMinOn (fun z => dist x z) M y1 → IsLocalMinOn (fun z => dist x z) M y2 →
      y1 = y2 := by
    intro x y1 y2 hx hy1M hy1 hy2M hy2 hm1 hm2
    obtain ⟨Λ1, hΛ1, hb1⟩ := critPt x y1 hy1M hy1 hm1
    obtain ⟨Λ2, hΛ2, hb2⟩ := critPt x y2 hy2M hy2 hm2
    have hseg12 : segment ℝ y1 y2 ⊆ t := fun z hz =>
      (inB z ((convex_ball x₀ r).segment_subset hy1 hy2 hz)).2.1
    have hseg21 : segment ℝ y2 y1 ⊆ t := by rw [segment_symm]; exact hseg12
    have hT1 := taylor F hFd K t hLip y1 y2 hseg12 (zeroF y1 hy1M hy1) (zeroF y2 hy2M hy2)
    have hT2 := taylor F hFd K t hLip y2 y1 hseg21 (zeroF y2 hy2M hy2) (zeroF y1 hy1M hy1)
    have hd1 : ‖y1 - x‖ < 2 * r := by
      have := dist_triangle y1 x₀ x
      rw [mem_ball] at hy1 hx
      rw [← dist_eq_norm]; rw [dist_comm x₀ x] at this; linarith
    have hd2 : ‖y2 - x‖ < 2 * r := by
      have := dist_triangle y2 x₀ x
      rw [mem_ball] at hy2 hx
      rw [← dist_eq_norm]; rw [dist_comm x₀ x] at this; linarith
    set v := y2 - y1 with hv
    have hnv : ‖y1 - y2‖ = ‖v‖ := by rw [hv, norm_sub_rev]
    have hI : ‖v‖ ^ 2 = inner ℝ (y2 - x) v - inner ℝ (y1 - x) v := by
      rw [← inner_sub_left, sub_sub_sub_cancel_right, ← real_inner_self_eq_norm_sq]
    have hI2 : inner ℝ (y2 - x) v = -(inner ℝ (y2 - x) (y1 - y2)) := by
      rw [← inner_neg_right, neg_sub]
    have e1 : |inner ℝ (y1 - x) v| ≤ c * ‖y1 - x‖ * (K * ‖v‖ ^ 2) := by
      rw [hΛ1]
      exact (hb1 _).trans (mul_le_mul_of_nonneg_left hT1 (by positivity))
    have e2 : |inner ℝ (y2 - x) v| ≤ c * ‖y2 - x‖ * (K * ‖v‖ ^ 2) := by
      rw [hI2, abs_neg, hΛ2]
      refine (hb2 _).trans (mul_le_mul_of_nonneg_left ?_ (by positivity))
      rw [← hnv]; exact hT2
    have hsum : ‖v‖ ^ 2 ≤ c * K * (‖y1 - x‖ + ‖y2 - x‖) * ‖v‖ ^ 2 := by
      have := abs_le.mp e1
      have := abs_le.mp e2
      nlinarith
    have hfac : c * K * (‖y1 - x‖ + ‖y2 - x‖) ≤ 1 / 2 := by
      have : c * K * (‖y1 - x‖ + ‖y2 - x‖) ≤ c * K * (4 * r) :=
        mul_le_mul_of_nonneg_left (by linarith) (by positivity)
      linarith
    have hv0 : ‖v‖ ^ 2 ≤ 0 := by nlinarith [sq_nonneg ‖v‖]
    have : ‖v‖ = 0 := by nlinarith [norm_nonneg v]
    rw [norm_eq_zero, hv, sub_eq_zero] at this
    exact this.symm
  -- the neighbourhood
  refine ⟨ball x₀ (r / 2), ball_mem_nhds _ (by positivity), ?_⟩
  intro x hx
  have hxd : dist x x₀ < r / 2 := hx
  have hxr : x ∈ ball x₀ r := ball_subset_ball (by linarith) hx
  set S := M ∩ closedBall x₀ r with hS
  have hSeq : S = {z | F z = 0} ∩ closedBall x₀ r := by
    have hsub : closedBall x₀ r ⊆ W := fun z hz =>
      (hball (closedBall_subset_ball hrr1 hz)).1.1
    ext z
    constructor
    · rintro ⟨hzM, hzB⟩
      have : z ∈ M ∩ W := ⟨hzM, hsub hzB⟩
      rw [hMW] at this
      exact ⟨this.1, hzB⟩
    · rintro ⟨hzF, hzB⟩
      have : z ∈ {z | F z = 0} ∩ W := ⟨hzF, hsub hzB⟩
      rw [← hMW] at this
      exact ⟨this.1, hzB⟩
  have hScomp : IsCompact S := by
    rw [hSeq]
    exact (isCompact_closedBall x₀ r).inter_left (isClosed_eq hF1.continuous continuous_const)
  have hSne : S.Nonempty := ⟨x₀, hx₀, mem_closedBall_self hr0.le⟩
  obtain ⟨xbar, hxbS, hmin⟩ := hScomp.exists_isMinOn hSne
    ((continuous_const.dist continuous_id).continuousOn)
  have hmin' : ∀ w ∈ S, dist x xbar ≤ dist x w := fun w hw => (isMinOn_iff.mp hmin) w hw
  have hle0 : dist x xbar ≤ dist x x₀ := hmin' x₀ ⟨hx₀, mem_closedBall_self hr0.le⟩
  have locmin_of : ∀ z ∈ M, z ∈ ball x₀ r → (∀ w ∈ S, dist x z ≤ dist x w) →
      IsLocalMinOn (fun z => dist x z) M z := by
    intro z hzM hzB hzmin
    unfold IsLocalMinOn IsMinFilter
    filter_upwards [self_mem_nhdsWithin, mem_nhdsWithin_of_mem_nhds (isOpen_ball.mem_nhds hzB)]
      with w hwM hwB
    exact hzmin w ⟨hwM, ball_subset_closedBall hwB⟩
  have hxbB : xbar ∈ ball x₀ r := by
    rw [mem_ball]
    have := dist_triangle xbar x x₀
    rw [dist_comm xbar x] at this
    linarith
  have hxbloc := locmin_of xbar hxbS.1 hxbB hmin'
  refine ⟨xbar, hxbS.1, ?_, ?_⟩
  · intro z hzM hzne
    by_contra hcon
    push Not at hcon
    have hzB : z ∈ ball x₀ r := by
      rw [mem_ball]
      have := dist_triangle z x x₀
      rw [dist_comm z x] at this
      linarith
    have hzmin : ∀ w ∈ S, dist x z ≤ dist x w := fun w hw => hcon.trans (hmin' w hw)
    exact hzne (uniq x z xbar hxr hzM hzB hxbS.1 hxbB (locmin_of z hzM hzB hzmin) hxbloc)
  · rintro y ⟨hyM, hyU⟩ hy
    exact uniq x y xbar hxr hyM (ball_subset_ball (by linarith) hyU) hxbS.1 hxbB hy hxbloc
