import OMAStatements.S_mo_291143

open OMA.S_mo_291143
open Set
open scoped ENNReal InnerProductSpace

namespace OMA.P_mo_291143

lemma proj_inner (u z : ℂ) : projection u z = ⟪u, z⟫_ℝ := by
  simp [projection, Complex.inner, Complex.mul_re]
  ring

lemma proj_self (u : Circle) : projection u u = 1 := by
  rw [proj_inner, real_inner_self_eq_norm_sq, Circle.norm_coe]
  norm_num

lemma unit_bound (u : Circle) (z : ℂ) : projection u z ≤ ‖z‖ := by
  rw [proj_inner]
  simpa [Circle.norm_coe] using real_inner_le_norm (u : ℂ) z

lemma proj_add (u x y : ℂ) : projection u (x + y) = projection u x + projection u y := by
  simp [proj_inner, inner_add_right]

lemma proj_smul (u x : ℂ) (r : ℝ) : projection u (r • x) = r * projection u x := by
  simp [proj_inner, real_inner_smul_right] <;> ring

lemma proj_neg (u z : ℂ) : projection (-u) z = -projection u z := by
  simp [proj_inner, inner_neg_left]

lemma proj_contact (h k : Circle → ℝ) (u : Circle) :
    projection u (contact h k u) = h u := by
  have hu := Circle.normSq_coe u
  simp only [Complex.normSq_apply] at hu
  simp only [projection, contact, Complex.add_re, Complex.add_im, Complex.mul_re,
    Complex.mul_im, Complex.ofReal_re, Complex.ofReal_im, Complex.I_re, Complex.I_im]
  ring_nf at *
  linear_combination h u * hu

lemma reconstruct (p : Circle → ℂ) :
    contact (fun u => projection u (p u))
      (fun u => projection (Complex.I * u) (p u)) = p := by
  funext u
  have hu := Circle.normSq_coe u
  simp only [Complex.normSq_apply] at hu
  apply Complex.ext <;>
    simp only [projection, contact, Complex.add_re, Complex.add_im, Complex.mul_re,
      Complex.mul_im, Complex.ofReal_re, Complex.ofReal_im, Complex.I_re, Complex.I_im] <;>
    ring_nf at *
  · linear_combination (p u).re * hu
  · linear_combination (p u).im * hu

lemma radius {K : Set ℂ} (hi : (interior K).Nonempty) :
    ∃ c : ℂ, ∃ r : ℝ, 0 < r ∧ ∀ u : Circle, c + r • (u : ℂ) ∈ K := by
  obtain ⟨c, hc⟩ := hi
  obtain ⟨r, hr, hball⟩ := Metric.isOpen_iff.mp isOpen_interior c hc
  refine ⟨c, r/2, by positivity, fun u => interior_subset (hball ?_)⟩
  rw [Metric.mem_ball, dist_eq_norm]
  rw [add_sub_cancel_left, norm_smul, Real.norm_of_nonneg (half_pos hr).le, Circle.norm_coe, mul_one]
  linarith

lemma interior_lt {K : Set ℂ} {z : ℂ} (hz : z ∈ interior K) (u : Circle)
    {m : ℝ} (hm : ∀ w ∈ K, projection u w ≤ m) : projection u z < m := by
  obtain ⟨r, hr, hball⟩ := Metric.isOpen_iff.mp isOpen_interior z hz
  have hw : z + (r/2) • (u : ℂ) ∈ Metric.ball z r := by
    rw [Metric.mem_ball, dist_eq_norm]
    rw [add_sub_cancel_left, norm_smul, Real.norm_of_nonneg (half_pos hr).le, Circle.norm_coe, mul_one]
    linarith
  have hh := hm _ (interior_subset (hball hw))
  rw [proj_add, proj_smul, proj_self] at hh
  linarith

lemma unique_support {K : Set ℂ} (hs : StrictConvex ℝ K) (u : Circle)
    {x y : ℂ} (hx : x ∈ K) (hy : y ∈ K)
    (hm : ∀ w ∈ K, projection u w ≤ projection u x)
    (he : projection u y = projection u x) : y = x := by
  by_contra h
  have hh := hs hy hx h (a := (1/2 : ℝ)) (b := (1/2 : ℝ))
    (by norm_num) (by norm_num) (by norm_num)
  have hh' := interior_lt hh u hm
  rw [proj_add, proj_smul, proj_smul, he] at hh'
  linarith

lemma dual_dir (F : StrongDual ℝ ℂ) (hF : F ≠ 0) :
    ∃ u : Circle, ∃ d : ℝ, 0 < d ∧ ∀ z, F z = d * projection u z := by
  obtain ⟨w, rfl⟩ := (InnerProductSpace.toDual ℝ ℂ).surjective F
  have hw : w ≠ 0 := by
    intro h
    subst w
    exact hF (map_zero _)
  have hd : 0 < ‖w‖ := norm_pos_iff.mpr hw
  let u : Circle := ⟨‖w‖⁻¹ • w, mem_sphere_zero_iff_norm.mpr (by
    rw [norm_smul, Real.norm_of_nonneg (by positivity), inv_mul_cancel₀ hd.ne'])⟩
  refine ⟨u, ‖w‖, hd, fun z => ?_⟩
  rw [InnerProductSpace.toDual_apply_apply, proj_inner]
  change _ = ‖w‖ * ⟪‖w‖⁻¹ • w, z⟫_ℝ
  rw [real_inner_smul_left, ← mul_assoc, mul_inv_cancel₀ hd.ne', one_mul]

lemma isolate {K : Set ℂ} (hc : IsCompact K) (hs : StrictConvex ℝ K)
    {p : ℂ} (hp : p ∈ K) (u : Circle) (hm : ∀ z ∈ K, projection u z ≤ projection u p)
    (ε : ℝ) (he : 0 < ε) : ∃ C : ℝ, 0 ≤ C ∧ ∀ z ∈ K,
      ‖z - p‖ ≤ ε + C * (projection u p - projection u z) := by
  let A := K ∩ {z : ℂ | ε ≤ ‖z - p‖}
  by_cases hA : A.Nonempty
  · have hAc : IsCompact A := hc.inter_right (isClosed_le continuous_const (by fun_prop))
    obtain ⟨w, hw, hwmax⟩ := hAc.exists_isMaxOn hA (show ContinuousOn (projection u) A by
      rw [show projection u = innerSL ℝ (u : ℂ) by funext z; exact proj_inner u z]
      exact (innerSL ℝ (u : ℂ)).continuous.continuousOn)
    have hgap : 0 < projection u p - projection u w := by
      have hle := hm w hw.1
      by_contra hn
      have heq := unique_support hs u hp hw.1 hm (by linarith)
      have hh := hw.2
      simp [heq] at hh
      linarith
    obtain ⟨M, hM, hmax⟩ := hc.exists_isMaxOn ⟨p, hp⟩
      (show ContinuousOn (fun z : ℂ => ‖z - p‖) K by fun_prop)
    refine ⟨‖M - p‖ / (projection u p - projection u w), by positivity, fun z hz => ?_⟩
    have hnon := sub_nonneg.mpr (hm z hz)
    by_cases hz' : ε ≤ ‖z - p‖
    · have hδ : projection u p - projection u w ≤ projection u p - projection u z :=
        sub_le_sub_left (hwmax (show z ∈ A from ⟨hz, hz'⟩)) _
      have hx := mul_le_mul_of_nonneg_left hδ (show 0 ≤ ‖M-p‖ / (projection u p-projection u w) by positivity)
      rw [div_mul_cancel₀ _ hgap.ne'] at hx
      have := hmax hz
      dsimp at this
      linarith
    · have := mul_nonneg (show 0 ≤ ‖M-p‖ / (projection u p-projection u w) by positivity) hnon
      linarith
  · refine ⟨0, le_rfl, fun z hz => ?_⟩
    have : ¬ ε ≤ ‖z - p‖ := fun h => hA ⟨z, hz, h⟩
    simp only [zero_mul, add_zero]
    linarith

lemma scalar_realized (f : ℝ → ℝ) (hsc : ScalarCriterion f) : Realized f := by
  obtain ⟨h,k,⟨M,hM,hbound⟩,⟨c,r,hr,hradius⟩,hs,hi,ha,hj,hf⟩ := hsc
  let p := contact h k
  let K := closedConvexHull ℝ (range p)
  have hc : Convex ℝ K := convex_closedConvexHull
  have hcl : IsClosed K := isClosed_closedConvexHull
  have hp (u : Circle) : p u ∈ K := subset_closedConvexHull (mem_range_self u)
  have hproj (u : Circle) (z : ℂ) (hz : z ∈ K) : projection u z ≤ h u := by
    have hsub : range p ⊆ {w : ℂ | projection u w ≤ h u} := by
      rintro _ ⟨v, rfl⟩
      exact hs u v
    have heq : projection u = innerSL ℝ (u : ℂ) := funext (proj_inner u)
    exact closedConvexHull_min hsub
      (by rw [heq]; exact convex_halfSpace_le (innerSL ℝ (u : ℂ)).toLinearMap.isLinear _)
      (isClosed_le (by rw [heq]; exact (innerSL ℝ (u : ℂ)).continuous) continuous_const) hz
  have hcompact : IsCompact K := (isCompact_closedBall (0 : ℂ) M).of_isClosed_subset hcl
    (closedConvexHull_min (by rintro _ ⟨u,rfl⟩; simpa [Metric.mem_closedBall, dist_eq_norm] using hbound u)
      (convex_closedBall _ _) Metric.isClosed_closedBall)
  have hball : Metric.ball c r ⊆ K := by
    intro z hz
    by_contra hn
    obtain ⟨F,m,hF,hm⟩ := geometric_hahn_banach_closed_point hc hcl hn
    have hFne : F ≠ 0 := by
      intro he
      have hh := hF (p 1) (hp 1)
      simp [he] at hh hm
      linarith
    obtain ⟨u,d,hd,hu⟩ := dual_dir F hFne
    have hh := hF (p u) (hp u)
    rw [hu] at hh hm
    have hle : projection u (p u) < projection u z :=
      (mul_lt_mul_iff_of_pos_left hd).mp (hh.trans hm)
    have hzu := unit_bound u (z-c)
    rw [Metric.mem_ball, dist_eq_norm] at hz
    have hz' : projection u z ≤ projection u c + ‖z-c‖ := by
      have h := proj_add (u : ℂ) (z-c) c
      rw [sub_add_cancel] at h
      linarith
    change projection u (contact h k u) < _ at hle
    rw [proj_contact] at hle
    linarith [hradius u]
  have hci : c ∈ interior (Metric.ball c r) := by
    rw [Metric.isOpen_ball.interior_eq]
    exact Metric.mem_ball_self hr
  have hne : (interior K).Nonempty := ⟨c, interior_mono hball hci⟩
  have hIso (u : Circle) (z : ℂ) (hz : z ∈ K) (he : projection u z = h u) : z = p u := by
    by_contra hn
    let ε := ‖z - p u‖ / 2
    have hε : 0 < ε := by
      exact half_pos (norm_pos_iff.mpr (sub_ne_zero.mpr hn))
    obtain ⟨C,hC,hI⟩ := hi u ε hε
    let T := {w : ℂ | ‖w - p u‖ ≤ ε + C * (h u - projection u w)}
    have hTc : Convex ℝ T := by
      intro x hx y hy a b ha hb hab
      have hn := (convexOn_univ_dist (p u)).2 (mem_univ x) (mem_univ y) ha hb hab
      simp only [dist_eq_norm, smul_eq_mul] at hn
      change ‖x-p u‖ ≤ _ at hx
      change ‖y-p u‖ ≤ _ at hy
      change ‖a • x + b • y - p u‖ ≤ _
      rw [proj_add, proj_smul, proj_smul]
      nlinarith [mul_le_mul_of_nonneg_left hx ha, mul_le_mul_of_nonneg_left hy hb,
        congrArg (fun t : ℝ => t * (ε + C * h u)) hab]
    have hTcl : IsClosed T := isClosed_le (by fun_prop) (by unfold projection; fun_prop)
    have hsub : range p ⊆ T := by rintro _ ⟨v,rfl⟩; exact hI v
    have hZ := closedConvexHull_min hsub hTc hTcl hz
    change ‖z-p u‖ ≤ ε + C * (h u - projection u z) at hZ
    rw [he, sub_self, mul_zero, add_zero] at hZ
    dsimp [ε] at hZ hε
    linarith
  refine ⟨K,p,hcompact,?_,hne,fun u => ⟨hp u, fun z hz => ?_⟩,ha,hj,fun t ht => ?_⟩
  · intro x hx y hy hxy a b ha hb hab
    by_contra hn
    obtain ⟨F,hF,hm⟩ := geometric_hahn_banach_of_nonempty_interior_point hc hn hne
    obtain ⟨u,d,hd,hu⟩ := dual_dir F hF
    have hmax := hm (p u) (hp u)
    rw [hu, hu] at hmax
    have hmax' := (mul_le_mul_iff_of_pos_left hd).mp hmax
    change projection u (contact h k u) ≤ _ at hmax'
    rw [proj_contact, proj_add, proj_smul, proj_smul] at hmax'
    have hx' := hproj u x hx
    have hy' := hproj u y hy
    have H : a*(h u-projection u x) + b*(h u-projection u y) ≤ 0 := by
      nlinarith [congrArg (fun t : ℝ => t*h u) hab]
    have hax := mul_nonneg ha.le (sub_nonneg.mpr hx')
    have hby := mul_nonneg hb.le (sub_nonneg.mpr hy')
    have hxe : projection u x = h u := by
      have hh : a*(h u-projection u x) = 0 := by linarith
      rcases mul_eq_zero.mp hh with h | h
      · linarith
      · linarith
    have hye : projection u y = h u := by
      have hh : b*(h u-projection u y) = 0 := by linarith
      rcases mul_eq_zero.mp hh with h | h
      · linarith
      · linarith
    exact hxy ((hIso u x hx hxe).trans (hIso u y hy hye).symm)
  · simpa only [p, proj_contact] using hproj u z hz
  · simpa only [p, proj_contact] using hf t ht

lemma realized_scalar (f : ℝ → ℝ) (hR : Realized f) : ScalarCriterion f := by
  obtain ⟨K,p,hc,hs,hi,hm,ha,hj,hf⟩ := hR
  refine ⟨fun u => projection u (p u), fun u => projection (Complex.I * u) (p u), ?_⟩
  rw [reconstruct]
  obtain ⟨z,hz,hM⟩ := hc.exists_isMaxOn ⟨p 1,(hm 1).1⟩
    (show ContinuousOn (norm : ℂ → ℝ) K from continuous_norm.continuousOn)
  obtain ⟨c,r,hr,hball⟩ := radius hi
  refine ⟨⟨‖z‖,norm_nonneg _, fun u => hM ((hm u).1)⟩,
    ⟨c,r,hr,fun u => ?_⟩,fun u v => (hm u).2 _ (hm v).1,fun u ε hε => ?_,ha,hj,hf⟩
  · have hh := (hm u).2 _ (hball u)
    rwa [proj_add, proj_smul, proj_self, mul_one] at hh
  · obtain ⟨C,hC,hC'⟩ := isolate hc hs (hm u).1 u (hm u).2 ε hε
    exact ⟨C,hC,fun v => hC' _ (hm v).1⟩

lemma exp_opp (t : ℝ) : Circle.exp (t + Real.pi) = -Circle.exp t := by
  apply Circle.ext
  rw [Circle.exp_add, Circle.coe_mul, Circle.coe_neg, Circle.coe_exp Real.pi,
    Complex.exp_pi_mul_I, mul_neg_one]

lemma arc_ne {p : Circle → ℂ} (ha : arc p (2 * Real.pi) = 1)
    {a b : ℝ} (h0 : 0 ≤ a) (hab : a ≤ b) (hb : b ≤ 2 * Real.pi)
    (hn : p (Circle.exp a) ≠ p (Circle.exp b)) : (arc p a).toReal ≠ (arc p b).toReal := by
  have hfin (x : ℝ) (hx : x ≤ 2 * Real.pi) : arc p x ≠ ∞ := by
    have hle := eVariationOn.mono (fun t => p (Circle.exp t)) (Icc_subset_Icc (le_refl (0 : ℝ)) hx)
    change arc p x ≤ arc p (2 * Real.pi) at hle
    rw [ha] at hle
    exact ne_top_of_le_ne_top ENNReal.one_ne_top hle
  have he := eVariationOn.Icc_add_Icc (fun t => p (Circle.exp t)) (s := univ) h0 hab (mem_univ a)
  simp only [univ_inter] at he
  have hed := eVariationOn.edist_le (fun t => p (Circle.exp t))
    (left_mem_Icc.mpr hab) (right_mem_Icc.mpr hab)
  have hp : 0 < eVariationOn (fun t => p (Circle.exp t)) (Icc a b) :=
    (edist_pos.mpr hn).trans_le hed
  have hlt : arc p a < arc p b := by
    change eVariationOn _ _ < eVariationOn _ _
    rw [← he]
    simpa [arc] using ENNReal.add_lt_add_left (hfin a (hab.trans hb)) hp
  exact ne_of_lt ((ENNReal.toReal_lt_toReal (hfin a (hab.trans hb)) (hfin b hb)).mpr hlt)

lemma repeated (f : ℝ → ℝ) (hR : Realized f) :
    ∀ x ∈ Icc (0 : ℝ) 1, ∃ y ∈ Icc (0 : ℝ) 1, x ≠ y ∧ f x = f y := by
  obtain ⟨K,p,hc,hs,hi,hm,ha,hj,hf⟩ := hR
  obtain ⟨c,r,hr,hball⟩ := radius hi
  have hsep (u : Circle) : p u ≠ p (-u) := by
    intro he
    have h₁ := (hm u).2 _ (hball u)
    have h₂ := (hm (-u)).2 _ (hball (-u))
    rw [proj_add, proj_smul, proj_self, mul_one] at h₁ h₂
    rw [Circle.coe_neg, proj_neg, proj_neg, ← he] at h₂
    linarith
  have hmem (t : ℝ) (ht : t ≤ 2 * Real.pi) : (arc p t).toReal ∈ Icc (0 : ℝ) 1 := by
    have hle := eVariationOn.mono (fun a => p (Circle.exp a)) (Icc_subset_Icc (le_refl (0 : ℝ)) ht)
    change arc p t ≤ arc p (2 * Real.pi) at hle
    rw [ha] at hle
    exact ⟨ENNReal.toReal_nonneg, by simpa using ENNReal.toReal_le_toReal (ne_top_of_le_ne_top ENNReal.one_ne_top hle) ENNReal.one_ne_top |>.mpr hle⟩
  have hpair (t : ℝ) (ht : t ∈ Icc 0 (2 * Real.pi))
      (ht' : t + Real.pi ∈ Icc 0 (2 * Real.pi)) :
      (arc p t).toReal ≠ (arc p (t+Real.pi)).toReal ∧ f (arc p t).toReal = f (arc p (t+Real.pi)).toReal := by
    refine ⟨arc_ne ha ht.1 (by linarith [Real.pi_pos]) ht'.2 (by rw [exp_opp]; exact hsep _), ?_⟩
    rw [hf t ht, hf _ ht']
    rw [show t + Real.pi + Real.pi = t + 2 * Real.pi by ring, Circle.periodic_exp t, add_comm]
  intro x hx
  obtain ⟨t,ht,rfl⟩ := hj hx
  by_cases ht' : t ≤ Real.pi
  · have h : t+Real.pi ∈ Icc 0 (2*Real.pi) := ⟨by linarith [ht.1,Real.pi_pos], by linarith⟩
    exact ⟨_,hmem _ h.2,hpair t ht h⟩
  · have h : t-Real.pi ∈ Icc 0 (2*Real.pi) := ⟨by linarith,by linarith [ht.2,Real.pi_pos]⟩
    have heq : t-Real.pi+Real.pi = t := by ring
    have H := hpair _ h (by simpa only [heq] using ht)
    rw [heq] at H
    exact ⟨_,hmem _ h.2,H.1.symm,H.2.symm⟩

end OMA.P_mo_291143

open OMA.P_mo_291143

theorem OMA.solution : type_of% @OMA.S_mo_291143.main := by
  intro f
  exact ⟨⟨realized_scalar f, scalar_realized f⟩, repeated f⟩
