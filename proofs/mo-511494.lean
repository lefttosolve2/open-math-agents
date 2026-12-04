import OMAStatements.S_mo_511494

open Set Metric OMA.S_mo_511494
open scoped NNReal

namespace CliqueBound

abbrev Surf (C : ConvexBody E3) := ↥(frontier (C : Set E3))

lemma sd_lower (C : ConvexBody E3) (x y : Surf C) : edist x y ≤ surfaceDistance C x y := by
  apply le_iInf
  intro p
  simpa only [Path.source, Path.target] using
    (eVariationOn.edist_le (fun t => p t) (mem_univ (0 : unitInterval)) (mem_univ (1 : unitInterval)))

noncomputable def proj (C : ConvexBody E3) (x : E3) : E3 :=
  (exists_norm_eq_iInf_of_complete_convex C.nonempty C.isCompact.isComplete C.convex x).choose

lemma proj_mem (C : ConvexBody E3) (x : E3) : proj C x ∈ (C : Set E3) :=
  (exists_norm_eq_iInf_of_complete_convex C.nonempty C.isCompact.isComplete C.convex x).choose_spec.1

lemma proj_inner (C : ConvexBody E3) (x y : E3) (hy : y ∈ (C : Set E3)) :
    inner ℝ (x - proj C x) (y - proj C x) ≤ 0 :=
  ((norm_eq_iInf_iff_real_inner_le_zero C.convex (proj_mem C x)).mp
    (exists_norm_eq_iInf_of_complete_convex C.nonempty C.isCompact.isComplete C.convex x).choose_spec.2) y hy

lemma proj_compare (C : ConvexBody E3) (x y z : E3) (hz : z ∈ (C : Set E3))
    (hn : ∀ w ∈ (C : Set E3), inner ℝ (y - z) (w - z) ≤ 0) :
    dist (proj C x) z ≤ dist x y := by
  let p := proj C x
  have h1 : inner ℝ (x - p) (z - p) ≤ 0 := proj_inner C x z hz
  have h2 : inner ℝ (y - z) (p - z) ≤ 0 := hn p (proj_mem C x)
  have h3 : inner ℝ (x - p) (p - z) = -inner ℝ (x - p) (z - p) := by
    rw [← inner_neg_right, neg_sub]
  have he : x - y = (x - p) + (p - z) - (y - z) := by abel
  have hi : inner ℝ (p - z) (p - z) ≤ inner ℝ (x - y) (p - z) := by
    conv_rhs => rw [he, inner_sub_left, inner_add_left, h3]
    linarith
  have hc := real_inner_le_norm (x - y) (p - z)
  rw [real_inner_self_eq_norm_sq] at hi
  change dist p z ≤ dist x y
  simp only [dist_eq_norm]
  by_contra! h
  have hn' : 0 < ‖p - z‖ := lt_of_le_of_lt (norm_nonneg _) h
  nlinarith [mul_pos (sub_pos.mpr h) hn']

lemma proj_lip (C : ConvexBody E3) : LipschitzWith 1 (proj C) := by
  apply LipschitzWith.of_dist_le_mul
  intro x y
  simpa using proj_compare C x y (proj C y) (proj_mem C y) (fun w => proj_inner C y w)

lemma step_in (C : ConvexBody E3) (x v : E3) (hx : x ∈ interior (C : Set E3)) :
    ∃ t : ℝ, 0 < t ∧ x + t • v ∈ (C : Set E3) := by
  obtain ⟨r, hr, hsub⟩ := Metric.mem_nhds_iff.mp (mem_interior_iff_mem_nhds.mp hx)
  let t : ℝ := r / (‖v‖ + 1)
  have hd : 0 < ‖v‖ + 1 := by positivity
  have ht : 0 < t := div_pos hr hd
  refine ⟨t, ht, hsub ?_⟩
  rw [mem_ball, dist_eq_norm, add_sub_cancel_left, norm_smul, Real.norm_eq_abs, abs_of_pos ht]
  have HH : t * (‖v‖ + 1) = r := (div_mul_cancel₀ _ hd.ne')
  nlinarith

lemma proj_frontier (C : ConvexBody E3) (x : E3) (hx : x ∉ (C : Set E3)) :
    proj C x ∈ frontier (C : Set E3) := by
  let p := proj C x
  refine ⟨subset_closure (proj_mem C x), ?_⟩
  intro hp
  obtain ⟨t, ht, hw⟩ := step_in C p (x - p) hp
  have hn := proj_inner C x _ hw
  change inner ℝ (x - p) (p + t • (x - p) - p) ≤ 0 at hn
  rw [add_sub_cancel_left, real_inner_smul_right, real_inner_self_eq_norm_sq] at hn
  have hpne : x ≠ p := fun h => hx (h.symm ▸ proj_mem C x)
  have hh : 0 < ‖x - p‖ := norm_pos_iff.mpr (sub_ne_zero.mpr hpne)
  exact (not_lt_of_ge hn) (mul_pos ht (sq_pos_of_pos hh))

lemma lift_point (C : ConvexBody E3) (hC : (interior (C : Set E3)).Nonempty)
    (x : Surf C) (s : ℝ) (hs : 0 < s) : ∃ z : E3, dist z x.val = s ∧ proj C z = x.val := by
  obtain ⟨f, hf, hle⟩ := geometric_hahn_banach_of_nonempty_interior_point C.convex x.property.2 hC
  let v := (InnerProductSpace.toDual ℝ E3).symm f
  have fv : (InnerProductSpace.toDual ℝ E3) v = f := (InnerProductSpace.toDual ℝ E3).apply_symm_apply f
  have hv : v ≠ 0 := by
    intro e
    apply hf
    simpa [e] using fv.symm
  have hn : 0 < ‖v‖ := norm_pos_iff.mpr hv
  let t := s / ‖v‖
  have ht : 0 < t := div_pos hs hn
  let z := x.val + t • v
  have ez : z - x.val = t • v := by dsimp [z]; abel
  refine ⟨z, ?_, ?_⟩
  · rw [dist_eq_norm, ez, norm_smul, Real.norm_eq_abs, abs_of_pos ht]
    exact div_mul_cancel₀ s hn.ne'
  · apply dist_le_zero.mp
    have hc : (x : E3) ∈ (C : Set E3) := C.isClosed.frontier_subset x.property
    simpa only [dist_self] using proj_compare C z z x.val hc (by
      intro w hw
      rw [ez, real_inner_smul_left, ← InnerProductSpace.toDual_apply_apply, fv, map_sub]
      exact mul_nonpos_of_nonneg_of_nonpos ht.le (sub_nonpos.mpr (hle w hw)))

lemma lip_variation {X : Type*} [MetricSpace X] (f : unitInterval → X) (r : ℝ≥0)
    (h : LipschitzWith r f) : eVariationOn f univ ≤ (r : ENNReal) := by
  have hid : eVariationOn (id : unitInterval → unitInterval) univ = 1 := by
    change eVariationOn ((id : ℝ → ℝ) ∘ (Subtype.val : unitInterval → ℝ)) univ = 1
    have hm : MonotoneOn (Subtype.val : unitInterval → ℝ) univ := fun _ _ _ _ h => h
    rw [eVariationOn.comp_eq_of_monotoneOn (id : ℝ → ℝ) _ hm, image_univ, Subtype.range_coe]
    simp [unitInterval, eVariationOn_id_Icc]
  simpa [hid] using h.lipschitzOnWith.comp_eVariationOn_le (s := univ)
    (g := (id : unitInterval → unitInterval)) (mapsTo_univ _ _)

lemma projected_path (C : ConvexBody E3) (x y : Surf C) (u v : E3)
    (hx : proj C u = x.val) (hy : proj C v = y.val)
    (hout : ∀ t : unitInterval, AffineMap.lineMap u v (t : ℝ) ∉ (C : Set E3)) :
    surfaceDistance C x y ≤ edist u v := by
  let f : unitInterval → Surf C := fun t =>
    ⟨proj C (AffineMap.lineMap u v (t : ℝ)), proj_frontier C _ (hout t)⟩
  have hf : LipschitzWith (nndist u v) f := by
    have hm : LipschitzWith (nndist u v) (AffineMap.lineMap u v : ℝ → E3) := lipschitzWith_lineMap u v
    have hh := (proj_lip C).comp (hm.comp (isometry_subtype_coe (s := unitInterval)).lipschitz)
    intro a b
    simpa only [one_mul, mul_one, Function.comp_apply, Subtype.edist_eq, f] using hh a b
  let p : Path x y :=
    { toFun := f
      continuous_toFun := hf.continuous
      source' := Subtype.ext (by simpa [f] using hx)
      target' := Subtype.ext (by simpa [f] using hy) }
  refine (iInf_le _ p).trans ?_
  change eVariationOn f univ ≤ edist u v
  simpa only [edist_nndist] using lip_variation f _ hf

lemma radius (C : ConvexBody E3) (a a' : Surf C) (hne : a' ≠ a) :
    ∃ b : Surf C, 0 < dist b.val a.val ∧ ∀ w ∈ (C : Set E3), dist w a.val ≤ dist b.val a.val := by
  obtain ⟨b, hb, hmax⟩ := C.isCompact.exists_isMaxOn C.nonempty
    (continuous_id.dist (continuous_const : Continuous (fun _ : E3 => a.val))).continuousOn
  have ha' : a'.val ∈ (C : Set E3) := C.isClosed.frontier_subset a'.property
  have hp : 0 < dist b a.val :=
    (dist_pos.mpr (fun h => hne (Subtype.ext h))).trans_le (hmax ha')
  have hb' : b ∈ frontier (C : Set E3) := by
    refine ⟨subset_closure hb, ?_⟩
    intro hi
    obtain ⟨t, ht, hw⟩ := step_in C b (b - a.val) hi
    have hm : dist (b + t • (b - a.val)) a.val ≤ dist b a.val := hmax hw
    have he : b + t • (b - a.val) - a.val = (1 + t) • (b - a.val) := by
      rw [add_smul, one_smul]
      abel
    rw [dist_eq_norm, he, norm_smul, Real.norm_eq_abs, abs_of_pos (by positivity), ← dist_eq_norm] at hm
    nlinarith [mul_pos ht hp]
  exact ⟨⟨b, hb'⟩, hp, fun _ hw => hmax hw⟩

lemma finite_net : ∃ T : Finset E3, ∀ w ∈ closedBall (0 : E3) 4,
    ∃ c ∈ T, dist w c < (1 : ℝ) / 4 := by
  have hu : closedBall (0 : E3) 4 ⊆ ⋃ c : E3, ball c (1 / 4) := by
    intro w _
    exact mem_iUnion.mpr ⟨w, mem_ball_self (by norm_num)⟩
  obtain ⟨T, hT⟩ := (isCompact_closedBall (0 : E3) 4).elim_finite_subcover
    (fun c : E3 => ball c (1 / 4)) (fun _ => isOpen_ball) hu
  refine ⟨T, fun w hw => ?_⟩
  obtain ⟨c, h⟩ := mem_iUnion.mp (hT hw)
  obtain ⟨hc, hd⟩ := mem_iUnion.mp h
  exact ⟨c, hc, mem_ball.mp hd⟩

lemma clique_le (T : Finset E3) (hT : ∀ w ∈ closedBall (0 : E3) 4,
    ∃ c ∈ T, dist w c < (1 : ℝ) / 4)
    (C : ConvexBody E3) (hC : (interior (C : Set E3)).Nonempty)
    (k : ℕ) (hk : 2 ≤ k) (p : Fin k → Surf C) (hi : Function.Injective p)
    (hp : ∀ i j : Fin k, i ≠ j → ∀ q : Surf C,
      surfaceDistance C (p i) q ≤ surfaceDistance C (p i) (p j)) : k ≤ T.card := by
  classical
  let i0 : Fin k := ⟨0, by omega⟩
  let i1 : Fin k := ⟨1, by omega⟩
  let a := p i0
  obtain ⟨b, hr, hb⟩ := radius C a (p i1) (fun h => by
    have he : i1 = i0 := hi h
    have hv := congrArg Fin.val he
    contradiction)
  let R := dist b.val a.val
  change 0 < R at hr
  change ∀ w ∈ (C : Set E3), dist w a.val ≤ R at hb
  have hpm (i : Fin k) : (p i).val ∈ (C : Set E3) := C.isClosed.frontier_subset (p i).property
  have lower (i j : Fin k) (hij : i ≠ j) :
      ENNReal.ofReal (R / 2) ≤ surfaceDistance C (p i) (p j) := by
    have ht : R ≤ dist (p i) b + dist (p i) a := by
      change dist b.val a.val ≤ dist (p i).val b.val + dist (p i).val a.val
      simpa only [dist_comm b.val (p i).val] using dist_triangle b.val (p i).val a.val
    have hal : R / 2 ≤ dist (p i) b ∨ R / 2 ≤ dist (p i) a := by
      by_contra! h
      linarith [h.1, h.2]
    rcases hal with h | h
    · exact (le_trans (ENNReal.ofReal_le_ofReal h) (by rw [← edist_dist]; exact sd_lower C _ _)).trans (hp i j hij b)
    · exact (le_trans (ENNReal.ofReal_le_ofReal h) (by rw [← edist_dist]; exact sd_lower C _ _)).trans (hp i j hij a)
  choose z hz hproj using fun i => lift_point C hC (p i) (3 * R) (by positivity)
  have hzlo (i : Fin k) : 2 * R ≤ dist (z i) a.val := by
    have h := dist_triangle (z i) a.val (p i).val
    rw [hz i, dist_comm a.val (p i).val] at h
    linarith [hb _ (hpm i)]
  have hzhi (i : Fin k) : dist (z i) a.val ≤ 4 * R := by
    have h := dist_triangle (z i) (p i).val a.val
    rw [hz i] at h
    linarith [hb _ (hpm i)]
  let w (i : Fin k) := R⁻¹ • (z i - a.val)
  have hw (i : Fin k) : w i ∈ closedBall (0 : E3) 4 := by
    rw [mem_closedBall, dist_zero_right]
    change ‖R⁻¹ • (z i - a.val)‖ ≤ 4
    rw [norm_smul, Real.norm_eq_abs, abs_of_pos (inv_pos.mpr hr), ← dist_eq_norm, ← div_eq_inv_mul]
    exact (div_le_iff₀ hr).2 (hzhi i)
  choose c hc hdist using fun i => hT (w i) (hw i)
  let F (i : Fin k) : ↥T := ⟨c i, hc i⟩
  have hF : Function.Injective F := by
    intro i j he
    by_contra hij
    have hcij : c i = c j := congrArg Subtype.val he
    have ht := dist_triangle (w i) (c i) (w j)
    rw [hcij, dist_comm (c j) (w j)] at ht
    have hdi := hdist i
    rw [hcij] at hdi
    have hsmall : dist (w i) (w j) < (1 : ℝ) / 2 := by
      linarith [hdi, hdist j]
    have heq : dist (w i) (w j) = dist (z i) (z j) / R := by
      simp only [w, dist_eq_norm, ← smul_sub]
      have hh : z i - a.val - (z j - a.val) = z i - z j := by abel
      rw [hh, norm_smul, Real.norm_eq_abs, abs_of_pos (inv_pos.mpr hr), div_eq_inv_mul]
    have hs : dist (z i) (z j) < R / 2 := by
      rw [heq, div_lt_iff₀ hr] at hsmall
      linarith
    have ho (t : unitInterval) : AffineMap.lineMap (z i) (z j) (t : ℝ) ∉ (C : Set E3) := by
      intro htC
      have htR := hb _ htC
      have hs' : dist (AffineMap.lineMap (z i) (z j) (t : ℝ)) (z i) ≤ dist (z i) (z j) := by
        rw [dist_lineMap_left, Real.norm_eq_abs, abs_of_nonneg t.property.1]
        exact mul_le_of_le_one_left dist_nonneg t.property.2
      have htri := dist_triangle (z i) (AffineMap.lineMap (z i) (z j) (t : ℝ)) a.val
      rw [dist_comm (z i) (AffineMap.lineMap (z i) (z j) (t : ℝ))] at htri
      linarith [hzlo i]
    have hd := (lower i j hij).trans (projected_path C (p i) (p j) (z i) (z j) (hproj i) (hproj j) ho)
    rw [edist_dist] at hd
    exact (not_lt_of_ge hd) ((ENNReal.ofReal_lt_ofReal_iff (by positivity)).2 hs)
  simpa using Fintype.card_le_of_injective F hF

end CliqueBound

theorem OMA.solution : type_of% @OMA.S_mo_511494.main := by
  intro h
  obtain ⟨T, hT⟩ := CliqueBound.finite_net
  obtain ⟨C, hC, p, hi, hp⟩ := h (T.card + 4) (by omega)
  have := CliqueBound.clique_le T hT C hC (T.card + 4) (by omega) p hi hp
  omega