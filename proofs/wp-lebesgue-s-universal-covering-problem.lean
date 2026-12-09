import OMAStatements.S_wp_lebesgue_s_universal_covering_problem
open OMA.S_wp_lebesgue_s_universal_covering_problem
open Set Metric MeasureTheory Filter
open scoped ENNReal Topology

namespace LebesgueMinimum

lemma disk_diameter : ediam (closedBall (0 : Plane) (1 / 2)) = 1 := by
  let v : Plane := EuclideanSpace.single (0 : Fin 2) 1
  have hv : ‖v‖ = 1 := by simp [v]
  let w : Plane := (1 / 2 : ℝ) • v
  have hw : ‖w‖ = 1 / 2 := by norm_num [w, norm_smul, hv, Real.norm_eq_abs]
  have hpos : w ∈ closedBall (0 : Plane) (1 / 2) := by simp [mem_closedBall, dist_zero_right, hw]
  have hneg : -w ∈ closedBall (0 : Plane) (1 / 2) := by simp [mem_closedBall, dist_zero_right, hw]
  apply le_antisymm
  · rw [ediam_le_iff]
    intro x hx y hy
    rw [edist_dist, ← ENNReal.ofReal_one]
    apply ENNReal.ofReal_le_ofReal
    have := dist_triangle x (0 : Plane) y
    rw [dist_comm (0 : Plane) y] at this
    exact this.trans (by have hx' := mem_closedBall.mp hx; have hy' := mem_closedBall.mp hy; linarith)
  · have hd : dist w (-w) = 1 := by
      rw [dist_eq_norm, sub_neg_eq_add, ← two_smul ℝ w, norm_smul, hw]
      norm_num [Real.norm_eq_abs]
    simpa [edist_dist, hd] using edist_le_ediam_of_mem hpos hneg

lemma initial : IsUniversalCover (closedBall (0 : Plane) 1) := by
  refine ⟨convex_closedBall _ _, ?_⟩
  intro A hA
  have hn : A.Nonempty := by
    by_contra h
    rw [Set.not_nonempty_iff_eq_empty.mp h, ediam_empty] at hA
    exact zero_ne_one hA
  obtain ⟨a, ha⟩ := hn
  refine ⟨IsometryEquiv.addLeft (-a), ?_⟩
  rintro _ ⟨x, hx, rfl⟩
  have hd := edist_le_ediam_of_mem hx ha
  rw [hA, edist_dist, ← ENNReal.ofReal_one, ENNReal.ofReal_le_ofReal_iff (by norm_num)] at hd
  change dist (-a + x) 0 ≤ 1
  simpa [dist_eq_norm, sub_eq_add_neg, add_comm] using hd

lemma translate_cover {U : Set Plane} (h : IsUniversalCover U) :
    ∃ V : Set Plane, IsUniversalCover V ∧ closedBall (0 : Plane) (1 / 2) ⊆ V ∧
      volume V = volume U := by
  obtain ⟨e, he⟩ := h.2 _ disk_diameter
  let t := IsometryEquiv.addLeft (-e 0)
  have ht : t (e 0) = 0 := neg_add_cancel _
  refine ⟨t '' U, ⟨h.1.translate _, ?_⟩, ?_, ?_⟩
  · intro A hA
    obtain ⟨f, hf⟩ := h.2 A hA
    refine ⟨f.trans t, ?_⟩
    rintro _ ⟨x, hx, rfl⟩
    exact ⟨f x, hf ⟨x, hx, rfl⟩, rfl⟩
  · rw [← ht, ← t.image_closedBall, ← e.image_closedBall]
    exact Set.image_mono he
  · have hi : t '' U = (fun x : Plane => x + e 0) ⁻¹' U := by
      ext x
      constructor
      · rintro ⟨y, hy, rfl⟩
        change (-e 0 + y) + e 0 ∈ U
        simpa [add_assoc, add_left_comm, add_comm] using hy
      · intro hx
        refine ⟨x + e 0, hx, ?_⟩
        change -e 0 + (x + e 0) = x
        abel
    rw [hi]
    exact measure_preimage_add_right volume (e 0) U

lemma uniform_bound {B : ℝ≥0∞} (hB : B ≠ ∞) :
    ∃ R : ℝ, ∀ U : Set Plane, Convex ℝ U →
      closedBall (0 : Plane) (1 / 2) ⊆ U → volume U ≤ B → U ⊆ closedBall 0 R := by
  let m := volume (ball (0 : Plane) (1 / 4))
  have hm : m ≠ 0 := (measure_ball_pos volume (0 : Plane) (by norm_num : (0 : ℝ) < 1 / 4)).ne'
  obtain ⟨N, hN⟩ := ENNReal.exists_nat_mul_gt hm hB
  refine ⟨2 * N, ?_⟩
  intro U hU hball hvol x hx
  by_contra h
  have hxlarge : 2 * (N : ℝ) < ‖x‖ := by simpa [mem_closedBall, dist_zero_right, not_le] using h
  have hxpos : 0 < ‖x‖ := lt_of_le_of_lt (by positivity) hxlarge
  let t (i : ℕ) : ℝ := (i : ℝ) / ‖x‖
  let c (i : ℕ) : Plane := t i • x
  have hsub (i : ℕ) (hi : i ∈ Finset.range N) : ball (c i) (1 / 4) ⊆ U := by
    have ht0 : 0 ≤ t i := by dsimp [t]; positivity
    have hiN : (i : ℝ) < (N : ℝ) := by exact_mod_cast Finset.mem_range.mp hi
    have ht1 : t i < 1 / 2 := (div_lt_iff₀ hxpos).2 (by linarith)
    intro y hy
    have hz : (1 - t i)⁻¹ • (y - c i) ∈ closedBall (0 : Plane) (1 / 2) := by
      rw [mem_closedBall, dist_zero_right, norm_smul, Real.norm_eq_abs,
        abs_of_pos (inv_pos.mpr (by linarith : 0 < 1 - t i))]
      have hy' : ‖y - c i‖ < 1 / 4 := by simpa [mem_ball, dist_eq_norm] using hy
      rw [← div_eq_inv_mul]
      exact (div_le_iff₀ (by linarith : 0 < 1 - t i)).2 (by nlinarith)
    have hh := hU (hball hz) hx (show 0 ≤ 1 - t i by linarith) ht0 (by ring : 1 - t i + t i = 1)
    rw [smul_smul, mul_inv_cancel₀ (by linarith : 1 - t i ≠ 0), one_smul] at hh
    simpa [← show c i = t i • x from rfl] using hh
  have hd : (↑(Finset.range N) : Set ℕ).PairwiseDisjoint (fun i => ball (c i) (1 / 4)) := by
    intro i hi j hj hij
    apply Set.disjoint_left.mpr
    intro y hyi hyj
    have hdist : dist (c i) (c j) = |(i : ℝ) - (j : ℝ)| := by
      rw [dist_eq_norm]
      change ‖t i • x - t j • x‖ = _
      rw [← sub_smul, norm_smul, Real.norm_eq_abs]
      dsimp [t]
      rw [← sub_div, abs_div, abs_of_pos hxpos, div_mul_cancel₀ _ hxpos.ne']
    have hone : 1 ≤ |(i : ℝ) - (j : ℝ)| := by
      rcases lt_or_gt_of_ne hij with hlt | hgt
      · have hk : (i : ℝ) + 1 ≤ j := by exact_mod_cast hlt
        rw [abs_of_nonpos (by linarith)]
        linarith
      · have hk : (j : ℝ) + 1 ≤ i := by exact_mod_cast hgt
        rw [abs_of_nonneg (by linarith)]
        linarith
    have htri := dist_triangle (c i) y (c j)
    rw [dist_comm (c i) y, hdist] at htri
    exact (by have h₁ := mem_ball.mp hyi; have h₂ := mem_ball.mp hyj; linarith)
  have heq (i : ℕ) : volume (ball (c i) (1 / 4)) = m := by
    change volume _ = volume (ball 0 _)
    rw [← measure_preimage_add_right volume (-c i) (ball 0 (1 / 4))]
    congr 1
    ext y
    simp [mem_ball, dist_eq_norm, sub_eq_add_neg, add_comm]
  have hun : (⋃ i ∈ Finset.range N, ball (c i) (1 / 4)) ⊆ U :=
    iUnion₂_subset hsub
  have hμ := measure_mono (μ := volume) hun
  rw [measure_biUnion_finset hd (fun _ _ => isOpen_ball.measurableSet)] at hμ
  simp only [heq, Finset.sum_const, Finset.card_range, nsmul_eq_mul] at hμ
  exact (not_lt_of_ge (hμ.trans hvol)) hN

end LebesgueMinimum

namespace LebesgueMinimum

open scoped Pointwise

lemma smul_subset_of_approx {U V : Set Plane} (hc : Convex ℝ U)
    (hb : closedBall (0 : Plane) (1 / 2) ⊆ U) {r : ℝ} (hr : 0 < r) (hr' : r < 1)
    (ha : ∀ x ∈ V, ∃ y ∈ U, dist x y < (1 - r) / 2) : r • V ⊆ U := by
  rintro _ ⟨x, hx, rfl⟩
  obtain ⟨y, hy, hxy⟩ := ha x hx
  let z : Plane := (1 - r)⁻¹ • (r • (x - y))
  have hs : 0 < 1 - r := by linarith
  have hz : z ∈ closedBall (0 : Plane) (1 / 2) := by
    rw [mem_closedBall, dist_zero_right]
    dsimp [z]
    rw [norm_smul, norm_smul, Real.norm_eq_abs, Real.norm_eq_abs, abs_of_pos (inv_pos.mpr hs),
      abs_of_pos hr, ← dist_eq_norm, ← div_eq_inv_mul]
    apply (div_le_iff₀ hs).2
    have hh := mul_le_mul_of_nonneg_right (show r ≤ 1 by linarith) (dist_nonneg (x := x) (y := y))
    linarith
  have hh := hc (hb hz) hy hs.le hr.le (by ring : 1 - r + r = 1)
  dsimp [z] at hh
  rw [smul_smul, mul_inv_cancel₀ hs.ne', one_smul, smul_sub, sub_add_cancel] at hh
  exact hh

lemma volume_le_of_scaled {V : Set Plane} {b : ℝ≥0∞}
    (h : ∀ r : ℝ, 0 < r → r < 1 → volume (r • V) ≤ b) : volume V ≤ b := by
  have hf : Tendsto (fun r : ℝ => ENNReal.ofReal |r ^ Module.finrank ℝ Plane|)
      (𝓝[<] (1 : ℝ)) (𝓝 1) := by
    have hh := ((continuous_id.pow (Module.finrank ℝ Plane)).abs.continuousAt :
      ContinuousAt (fun r : ℝ => |r ^ Module.finrank ℝ Plane|) 1)
    simpa [Function.comp_def] using (ENNReal.continuous_ofReal.continuousAt.tendsto.comp
      hh.tendsto).mono_left nhdsWithin_le_nhds
  have hg : Tendsto (fun r : ℝ => volume (r • V)) (𝓝[<] (1 : ℝ)) (𝓝 (volume V)) := by
    simp only [Measure.addHaar_smul]
    simpa using ENNReal.Tendsto.mul_const (b := volume V) hf (Or.inl one_ne_zero)
  exact le_of_tendsto hg (Filter.mem_of_superset (Ioo_mem_nhdsLT (show (0 : ℝ) < 1 by norm_num))
    (fun r hr => h r hr.1 hr.2))

lemma volume_closure_of_disk {U : Set Plane} (hc : Convex ℝ U)
    (hb : closedBall (0 : Plane) (1 / 2) ⊆ U) : volume (closure U) ≤ volume U := by
  apply volume_le_of_scaled
  intro r hr hr'
  apply measure_mono (smul_subset_of_approx hc hb hr hr' ?_)
  intro x hx
  obtain ⟨y, hy, hd⟩ := Metric.mem_closure_iff.mp hx ((1 - r) / 2) (by linarith)
  exact ⟨y, hy, hd⟩

end LebesgueMinimum

namespace LebesgueMinimum

open TopologicalSpace

lemma compact_selection {R : ℝ} (K : ℕ → NonemptyCompacts Plane)
    (hK : ∀ n, (K n : Set Plane) ⊆ closedBall 0 R) :
    ∃ L : NonemptyCompacts Plane, ∃ f : ℕ → ℕ, StrictMono f ∧
      Tendsto (K ∘ f) atTop (𝓝 L) := by
  let S := closedBall (0 : Plane) R
  let : CompactSpace S := isCompact_iff_compactSpace.mp (isCompact_closedBall _ _)
  let C (n : ℕ) : NonemptyCompacts S :=
    ⟨⟨Subtype.val ⁻¹' (K n : Set Plane),
      (K n).isCompact.isClosed.preimage continuous_subtype_val |>.isCompact⟩, by
      obtain ⟨x, hx⟩ := (K n).nonempty
      exact ⟨⟨x, hK n hx⟩, hx⟩⟩
  obtain ⟨L, _, f, hf, hlim⟩ := isCompact_univ.tendsto_subseq
    (s := (univ : Set (NonemptyCompacts S))) (x := C) (fun _ => mem_univ _)
  let F := NonemptyCompacts.map (Subtype.val : S → Plane) continuous_subtype_val
  have heq (n : ℕ) : F (C n) = K n := by
    ext x
    change x ∈ Subtype.val '' (Subtype.val ⁻¹' (K n : Set Plane) : Set S) ↔ _
    rw [Set.image_preimage_eq_of_subset]
    exact fun y hy => ⟨⟨y, hK n hy⟩, rfl⟩
  refine ⟨F L, f, hf, ?_⟩
  have hF : Continuous F := continuous_subtype_val.nonemptyCompacts_map
  simpa only [Function.comp_def, heq] using hF.continuousAt.tendsto.comp hlim

lemma compact_approx {X : Type*} {l : Filter X} {K : X → NonemptyCompacts Plane}
    {L : NonemptyCompacts Plane} (h : Tendsto K l (𝓝 L)) {ε : ℝ} (hε : 0 < ε) :
    ∀ᶠ n in l, (∀ x ∈ (K n : Set Plane), ∃ y ∈ (L : Set Plane), dist x y < ε) ∧
      (∀ x ∈ (L : Set Plane), ∃ y ∈ (K n : Set Plane), dist x y < ε) := by
  have hh : ∀ᶠ n in l, dist (K n) L < ε :=
    h.eventually (Metric.ball_mem_nhds _ hε)
  filter_upwards [hh] with n hn
  have aux (A B : NonemptyCompacts Plane) (hab : dist A B < ε) :
      ∀ x ∈ (A : Set Plane), ∃ y ∈ (B : Set Plane), dist x y < ε := by
    intro x hx
    apply (Metric.infDist_lt_iff B.nonempty).mp
    rw [Metric.NonemptyCompacts.dist_eq] at hab
    exact (infDist_le_hausdorffDist_of_mem hx
      (hausdorffEDist_ne_top_of_nonempty_of_bounded A.nonempty B.nonempty
        A.isCompact.isBounded B.isCompact.isBounded)).trans_lt hab
  exact ⟨aux _ _ hn, aux _ _ (by rwa [dist_comm])⟩

lemma compact_limit_mem {X : Type*} {l : Filter X} [l.NeBot]
    {K : X → NonemptyCompacts Plane} {L : NonemptyCompacts Plane} {p : X → Plane}
    {x : Plane} (h : Tendsto K l (𝓝 L)) (hp : Tendsto p l (𝓝 x))
    (hm : ∀ᶠ n in l, p n ∈ (K n : Set Plane)) : x ∈ (L : Set Plane) := by
  rw [← L.isCompact.isClosed.closure_eq, Metric.mem_closure_iff]
  intro ε hε
  have hp' : ∀ᶠ n in l, dist (p n) x < ε / 2 :=
    hp.eventually (Metric.ball_mem_nhds _ (by linarith))
  obtain ⟨n, hn, hpn, hmn⟩ := ((compact_approx h (show 0 < ε / 2 by linarith)).and
    (hp'.and hm)).exists
  obtain ⟨y, hy, hd⟩ := hn.1 (p n) hmn
  refine ⟨y, hy, ?_⟩
  have ht := dist_triangle x (p n) y
  rw [dist_comm x (p n)] at ht
  linarith

lemma compact_limit_convex {K : ℕ → NonemptyCompacts Plane} {L : NonemptyCompacts Plane}
    (h : Tendsto K atTop (𝓝 L)) (hc : ∀ n, Convex ℝ (K n : Set Plane)) :
    Convex ℝ (L : Set Plane) := by
  intro x hx y hy a b ha hb hab
  rw [← L.isCompact.isClosed.closure_eq, Metric.mem_closure_iff]
  intro ε hε
  obtain ⟨n, hn⟩ := (compact_approx h (show 0 < ε / 2 by linarith)).exists
  obtain ⟨u, hu, hxu⟩ := hn.2 x hx
  obtain ⟨v, hv, hyv⟩ := hn.2 y hy
  obtain ⟨w, hw, hd⟩ := hn.1 _ (hc n hu hv ha hb hab)
  refine ⟨w, hw, ?_⟩
  have ht := dist_triangle (a • x + b • y) (a • u + b • v) w
  have hd' : dist (a • x + b • y) (a • u + b • v) ≤ a * dist x u + b * dist y v := by
    rw [dist_eq_norm, show (a • x + b • y) - (a • u + b • v) =
      a • (x - u) + b • (y - v) by rw [smul_sub, smul_sub]; abel]
    exact (norm_add_le _ _).trans (by rw [norm_smul, norm_smul, Real.norm_eq_abs,
      Real.norm_eq_abs, abs_of_nonneg ha, abs_of_nonneg hb, dist_eq_norm, dist_eq_norm])
  have ha' := mul_le_mul_of_nonneg_left hxu.le ha
  have hb' := mul_le_mul_of_nonneg_left hyv.le hb
  have hh := congrArg (fun r : ℝ => r * (ε / 2)) hab
  nlinarith

end LebesgueMinimum

namespace LebesgueMinimum

open TopologicalSpace

lemma compact_limit_covers {K : ℕ → NonemptyCompacts Plane} {L : NonemptyCompacts Plane}
    (h : Tendsto K atTop (𝓝 L)) {R : ℝ}
    (hK : ∀ n, (K n : Set Plane) ⊆ closedBall 0 R)
    (hc : ∀ n, IsUniversalCover (K n : Set Plane)) : IsUniversalCover (L : Set Plane) := by
  classical
  refine ⟨compact_limit_convex h (fun n => (hc n).1), ?_⟩
  intro A hA
  have hn : A.Nonempty := by
    by_contra hn
    rw [Set.not_nonempty_iff_eq_empty.mp hn, ediam_empty] at hA
    exact zero_ne_one hA
  obtain ⟨a, ha⟩ := hn
  choose e he using fun n => (hc n).2 A hA
  have hea (n : ℕ) : dist (e n a) 0 ≤ R := hK n (he n ⟨a, ha, rfl⟩)
  let F (n : ℕ) : (Plane → Plane) × (Plane → Plane) :=
    (fun x => e n x, fun y => (e n).symm y)
  let S : Set (Plane → Plane) := {u | ∀ x, u x ∈ closedBall 0 (dist x a + R)}
  let T : Set (Plane → Plane) := {v | ∀ y, v y ∈ closedBall a (dist y 0 + R)}
  have hS : IsCompact S := isCompact_pi_infinite (fun _ => isCompact_closedBall _ _)
  have hT : IsCompact T := isCompact_pi_infinite (fun _ => isCompact_closedBall _ _)
  have hF (n : ℕ) : F n ∈ S ×ˢ T := by
    constructor
    · intro x
      change dist (e n x) 0 ≤ dist x a + R
      calc
        _ ≤ dist (e n x) (e n a) + dist (e n a) 0 := dist_triangle _ _ _
        _ ≤ _ := by rw [(e n).dist_eq]; linarith [hea n]
    · intro y
      change dist ((e n).symm y) a ≤ dist y 0 + R
      rw [← (e n).dist_eq ((e n).symm y) a, (e n).apply_symm_apply]
      have ht := dist_triangle y 0 (e n a)
      rw [dist_comm 0 (e n a)] at ht
      linarith [hea n]
  obtain ⟨p, _, hp⟩ := (hS.prod hT).exists_clusterPt
    (f := Filter.map F atTop) (le_principal_iff.mpr (Filter.mem_map.mpr (Eventually.of_forall hF)))
  let l := atTop ⊓ comap F (𝓝 p)
  have : l.NeBot := by
    apply Filter.NeBot.of_map (m := F)
    change (map F (atTop ⊓ comap F (𝓝 p))).NeBot
    rw [Filter.push_pull, inf_comm]
    exact hp.neBot
  have hl : l ≤ atTop := inf_le_left
  have hlim : Tendsto F l (𝓝 p) := map_le_iff_le_comap.mpr inf_le_right
  have h₁ (x : Plane) : Tendsto (fun n => e n x) l (𝓝 (p.1 x)) :=
    ((continuous_apply x).comp continuous_fst).continuousAt.tendsto.comp hlim
  have h₂ (y : Plane) : Tendsto (fun n => (e n).symm y) l (𝓝 (p.2 y)) :=
    ((continuous_apply y).comp continuous_snd).continuousAt.tendsto.comp hlim
  have hi : Isometry p.1 := by
    apply isometry_iff_dist_eq.mpr
    intro x y
    apply tendsto_nhds_unique ((h₁ x).dist (h₁ y))
    apply tendsto_nhds_of_eventually_eq
    exact Eventually.of_forall (fun n => (e n).dist_eq x y)
  have hs : Function.Surjective p.1 := by
    intro y
    refine ⟨p.2 y, dist_eq_zero.mp ?_⟩
    have hh := (h₁ (p.2 y)).dist (tendsto_const_nhds (x := y))
    have hg := (tendsto_const_nhds (x := p.2 y)).dist (h₂ y)
    rw [dist_self] at hg
    apply tendsto_nhds_unique hh
    convert hg using 1
    ext n
    rw [← (e n).dist_eq (p.2 y) ((e n).symm y), (e n).apply_symm_apply]
  refine ⟨⟨Equiv.ofBijective p.1 ⟨hi.injective, hs⟩, hi⟩, ?_⟩
  rintro _ ⟨x, hx, rfl⟩
  change p.1 x ∈ (L : Set Plane)
  exact compact_limit_mem (h.mono_left hl) (h₁ x)
    (Eventually.of_forall (fun n => he n ⟨x, hx, rfl⟩))

end LebesgueMinimum

open TopologicalSpace LebesgueMinimum
open scoped Pointwise

theorem OMA.solution : type_of% @OMA.S_wp_lebesgue_s_universal_covering_problem.main := by
  classical
  let B : ℝ≥0∞ := volume (closedBall (0 : Plane) 1)
  have hB : B ≠ ∞ := ((isCompact_closedBall (0 : Plane) 1).measure_lt_top (μ := volume)).ne
  let D : Set ℝ≥0∞ := volume '' {U : Set Plane | IsUniversalCover U}
  let S := D ∩ Iic B
  have hBS : B ∈ S := ⟨⟨_, initial, rfl⟩, show B ≤ B from le_rfl⟩
  obtain ⟨c, _, hlim, hc⟩ := exists_seq_tendsto_sInf (show S.Nonempty from ⟨B, hBS⟩)
    (OrderBot.bddBelow S)
  have hU (n : ℕ) : ∃ U : Set Plane, IsUniversalCover U ∧ volume U = c n := by
    obtain ⟨U, hU, hEq⟩ := (hc n).1
    exact ⟨U, hU, hEq⟩
  choose U hU hUc using hU
  choose V hV hVball hVU using fun n => translate_cover (hU n)
  obtain ⟨R, hR⟩ := uniform_bound hB
  have hVbound (n : ℕ) : V n ⊆ closedBall 0 R :=
    hR _ (hV n).1 (hVball n) (by rw [hVU n, hUc n]; exact (hc n).2)
  have hcb (n : ℕ) : closure (V n) ⊆ closedBall 0 R :=
    isClosed_closedBall.closure_subset_iff.mpr (hVbound n)
  let K (n : ℕ) : NonemptyCompacts Plane :=
    ⟨⟨closure (V n), (isCompact_closedBall _ _).of_isClosed_subset isClosed_closure (hcb n)⟩,
      ⟨0, subset_closure (hVball n (mem_closedBall_self (by norm_num)))⟩⟩
  have hKU (n : ℕ) : IsUniversalCover (K n : Set Plane) := by
    refine ⟨(hV n).1.closure, ?_⟩
    intro A hA
    obtain ⟨e, he⟩ := (hV n).2 A hA
    exact ⟨e, he.trans subset_closure⟩
  have hKvol (n : ℕ) : volume (K n : Set Plane) ≤ c n := by
    calc
      _ ≤ volume (V n) := volume_closure_of_disk (hV n).1 (hVball n)
      _ = c n := (hVU n).trans (hUc n)
  obtain ⟨L, f, hf, hL⟩ := compact_selection K hcb
  have hLcover := compact_limit_covers hL (fun n => hcb (f n)) (fun n => hKU (f n))
  have hLvol : volume (L : Set Plane) ≤ sInf S := by
    apply volume_le_of_scaled
    intro r hr hr'
    apply le_of_tendsto_of_tendsto tendsto_const_nhds (hlim.comp hf.tendsto_atTop)
    filter_upwards [compact_approx hL (show 0 < (1 - r) / 2 by linarith)] with n hn
    exact (measure_mono (smul_subset_of_approx (hKU (f n)).1
      ((hVball (f n)).trans subset_closure) hr hr' hn.2)).trans (hKvol (f n))
  refine ⟨volume (L : Set Plane), ⟨L, hLcover, rfl⟩, ?_⟩
  intro b hb
  by_cases hbB : b ≤ B
  · exact hLvol.trans (sInf_le (show b ∈ S from ⟨hb, hbB⟩))
  · exact hLvol.trans ((sInf_le hBS).trans (le_of_not_ge hbB))
