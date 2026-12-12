import OMAReductions.R_PoincareConjecture_poincare_conjecture_variants_smooth_dimension_four_R1_H1_R1_H1_R1
import Mathlib

-- Credit: @chaselario
/-!
Use compactness twice to alternate neighborhoods of the cone point: a coordinate ball,
a product tail, a smaller ball, then a longer tail. Polar coordinates parametrize the
outer punctured ball with time zero on the inner sphere.
-/

open Set Metric Topology

private lemma radiusIso {r s : ℝ} (hs : 0 < s) (hsr : s < r) :
    ∃ e : ℝ ≃o Ioo (0 : ℝ) r, (e 0).val = s := by
  have hr : 0 < r := hs.trans hsr
  let a : Ioo (-1 : ℝ) 1 → Ioo (0 : ℝ) r :=
    fun x => ⟨(x.val + 1) * r / 2, by
      constructor
      · have h := x.property.1
        exact div_pos (mul_pos (by linarith) hr) (by norm_num)
      · have h := mul_lt_mul_of_pos_right x.property.2 hr
        linarith⟩
  have ha : StrictMono a := by
    intro x y h
    change (x.val + 1) * r / 2 < (y.val + 1) * r / 2
    exact div_lt_div_of_pos_right (mul_lt_mul_of_pos_right
      (by linarith [show x.val < y.val from h]) hr) (by norm_num)
  let b : Ioo (0 : ℝ) r → Ioo (-1 : ℝ) 1 := fun x =>
    ⟨2 * x.val / r - 1, by
      have h := x.property
      constructor
      · have h' : 0 < 2 * x.val / r := div_pos (by linarith [h.1]) hr
        linarith
      · have h' : 2 * x.val / r < 2 := (div_lt_iff₀ hr).2 (by linarith [h.2])
        linarith⟩
  have hab : Function.RightInverse b a := by
    intro x
    apply Subtype.ext
    change (2 * x.val / r - 1 + 1) * r / 2 = x.val
    field_simp
    ring
  let u := (orderIsoIooNegOneOne ℝ).trans (StrictMono.orderIsoOfRightInverse a ha b hab)
  let w : Ioo (0 : ℝ) r := ⟨s, hs, hsr⟩
  refine ⟨(OrderIso.addRight (u.symm w)).trans u, ?_⟩
  change (u (0 + u.symm w)).val = s
  simp only [zero_add, OrderIso.apply_symm_apply, w]

private abbrev Plane5 := EuclideanSpace ℝ (Fin 5)
private abbrev Link4 := sphere (0 : Plane5) 1

private lemma radialChart {r s : ℝ} (hs : 0 < s) (hsr : s < r) :
    ∃ g : Link4 × ℝ → Plane5, IsOpenEmbedding g ∧
      (∀ q, g q ≠ 0) ∧ (∀ q, g q ∈ ball 0 r) ∧
      (∀ x ∈ ball (0 : Plane5) r, x ≠ 0 → x ∈ range g) ∧
      (∀ q, q.2 < 0 ↔ g q ∈ ball 0 s) ∧
      (∀ q, q.2 ≤ 0 ↔ g q ∈ closedBall 0 s) := by
  obtain ⟨e, he⟩ := radiusIso hs hsr
  let ρ : ℝ → Ioi (0 : ℝ) := fun t => ⟨(e t).val, (e t).property.1⟩
  have hρ : IsOpenEmbedding ρ :=
    IsOpenEmbedding.of_comp ρ isOpen_Ioi.isOpenEmbedding_subtypeVal
      (isOpen_Ioo.isOpenEmbedding_subtypeVal.comp e.toHomeomorph.isOpenEmbedding)
  let h := (homeomorphUnitSphereProd Plane5).symm
  let g : Link4 × ℝ → Plane5 := Subtype.val ∘ h ∘ Prod.map id ρ
  have hg : IsOpenEmbedding g :=
    isClosed_singleton.isOpen_compl.isOpenEmbedding_subtypeVal.comp
      (h.isOpenEmbedding.comp (IsOpenEmbedding.id.prodMap hρ))
  have normg (q : Link4 × ℝ) : ‖g q‖ = (e q.2).val := by
    change ‖(e q.2).val • q.1.val‖ = _
    rw [norm_smul, Real.norm_eq_abs, abs_of_pos (e q.2).property.1,
      mem_sphere_zero_iff_norm.mp q.1.property, mul_one]
  refine ⟨g, hg, fun q => (h (Prod.map id ρ q)).property, ?_, ?_, ?_, ?_⟩
  · intro q
    rw [mem_ball_zero_iff, normg]
    exact (e q.2).property.2
  · intro x hx hx0
    let z : ({0}ᶜ : Set Plane5) := ⟨x, hx0⟩
    let w := h.symm z
    have hw : w.2.val < r := by
      change ‖x‖ / 1 < r
      simpa using hx
    let t := e.symm ⟨w.2.val, w.2.property, hw⟩
    have ht : ρ t = w.2 := by
      apply Subtype.ext
      change (e (e.symm _)).val = _
      simp only [OrderIso.apply_symm_apply]
    refine ⟨(w.1, t), ?_⟩
    change (h (w.1, ρ t)).val = x
    rw [ht]
    exact congrArg Subtype.val (h.apply_symm_apply z)
  · intro q
    rw [mem_ball_zero_iff, normg, ← he]
    exact (e.lt_iff_lt).symm
  · intro q
    rw [mem_closedBall_zero_iff, normg, ← he]
    exact (e.le_iff_le).symm

section
variable {M : Type} [TopologicalSpace M] [T2Space M] [CompactSpace M]
  {c : Plane5 → OnePoint (M × NNReal)}

private lemma smallChart (hc : IsOpenEmbedding c) (hz : c 0 = OnePoint.infty) (b : ℝ) :
    ∃ r : ℝ, 0 < r ∧ ∀ p : M × NNReal,
      OnePoint.some p ∈ c '' ball 0 r → b < p.2.val := by
  let K : Set (M × NNReal) := univ ×ˢ Icc 0 b.toNNReal
  have hK : IsCompact K := isCompact_univ.prod isCompact_Icc
  have ho := (hK.image OnePoint.continuous_coe).isClosed.isOpen_compl.preimage hc.continuous
  have hmem : (0 : Plane5) ∈ c ⁻¹' (OnePoint.some '' K)ᶜ := by
    rw [mem_preimage, hz]
    exact OnePoint.infty_notMem_image_coe
  obtain ⟨r, hr, h⟩ := Metric.isOpen_iff.mp ho 0 hmem
  refine ⟨r, hr, ?_⟩
  rintro p ⟨x, hx, he⟩
  by_contra! hpb
  exact h hx ⟨p, ⟨mem_univ _, bot_le,
    (show p.2.val ≤ b.toNNReal.val from hpb.trans (Real.le_coe_toNNReal b))⟩, he.symm⟩

end

section
variable {M : Type} [TopologicalSpace M] {c : Plane5 → OnePoint (M × NNReal)}

private lemma longTail (hc : IsOpenEmbedding c) (hz : c 0 = OnePoint.infty)
    {r : ℝ} (hr : 0 < r) :
    ∃ b : ℝ, 0 ≤ b ∧ ∀ p : M × NNReal,
      b < p.2.val → OnePoint.some p ∈ c '' ball 0 r := by
  have hmem : OnePoint.infty ∈ c '' ball 0 r := ⟨0, mem_ball_self hr, hz⟩
  have hk := ((OnePoint.isOpen_iff_of_mem' hmem).mp
    (hc.isOpenMap _ isOpen_ball)).1
  obtain ⟨b, hb⟩ := (hk.image (NNReal.continuous_coe.comp continuous_snd)).bddAbove
  refine ⟨max 0 b, le_max_left _ _, fun p hp => ?_⟩
  by_contra hn
  exact (not_lt_of_ge (hb ⟨p, hn, rfl⟩)) ((le_max_right _ _).trans_lt hp)

end

set_option maxHeartbeats 1000000 in
theorem OMA.solution : OMA.R_PoincareConjecture_poincare_conjecture_variants_smooth_dimension_four_R1_H1_R1_H1_R1.H2 := by
  intro M _ _ _ h
  obtain ⟨c, hc, hz⟩ := h
  obtain ⟨r, hr, houter⟩ := smallChart hc hz 0
  obtain ⟨b, hb, hbt⟩ := longTail hc hz hr
  obtain ⟨u, hu, hinner⟩ := smallChart hc hz b
  obtain ⟨s, hs, hsu⟩ := exists_between (lt_min hr hu)
  obtain ⟨a, _, hat⟩ := longTail hc hz hs
  obtain ⟨g, hg, hn, hgr, hrg, hlt, hle⟩ := radialChart hs (lt_min_iff.mp hsu).1
  have lift (q : Link4 × ℝ) : ∃ p : M × NNReal, OnePoint.some p = c (g q) := by
    apply OnePoint.ne_infty_iff_exists.mp
    rw [← hz]
    exact hc.injective.ne (hn q)
  choose l hl using lift
  have hlopen : IsOpenEmbedding l := by
    apply IsOpenEmbedding.of_comp l OnePoint.isOpenEmbedding_coe
    have hh : OnePoint.some ∘ l = c ∘ g := funext hl
    rw [hh]
    exact hc.comp hg
  have hpos (q : Link4 × ℝ) : 0 < (l q).2.val := houter _ ⟨g q, hgr q, (hl q).symm⟩
  have hrange (p : M × NNReal) (hp : OnePoint.some p ∈ c '' ball 0 r) :
      p ∈ range l := by
    obtain ⟨x, hx, he⟩ := hp
    have hx0 : x ≠ 0 := fun heq =>
      OnePoint.coe_ne_infty p (he.symm.trans ((congrArg c heq).trans hz))
    obtain ⟨q, rfl⟩ := hrg x hx hx0
    exact ⟨q, OnePoint.coe_injective ((hl q).trans he)⟩
  have hclosed : IsClosed (l '' {q : Link4 × ℝ | q.2 ≤ 0}) := by
    have heq : l '' {q : Link4 × ℝ | q.2 ≤ 0} =
        OnePoint.some ⁻¹' (c '' closedBall 0 s) := by
      ext p
      constructor
      · rintro ⟨q, hq, rfl⟩
        exact ⟨g q, (hle q).1 hq, (hl q).symm⟩
      · rintro ⟨x, hx, he⟩
        obtain ⟨q, rfl⟩ := hrange p
          ⟨x, closedBall_subset_ball (lt_min_iff.mp hsu).1 hx, he⟩
        have heq := hc.injective (he.trans (hl q))
        exact ⟨q, (hle q).2 (heq ▸ hx), rfl⟩
    rw [heq]
    exact ((isCompact_closedBall _ _).image hc.continuous).isClosed.preimage
      OnePoint.continuous_coe
  let k : M × NNReal → M × ℝ := fun p => (p.1, -p.2.val)
  have hk : IsClosedEmbedding k :=
    IsClosedEmbedding.id.prodMap
      ((Homeomorph.neg ℝ).isClosedEmbedding.comp NNReal.isClosedEmbedding_coe)
  have ksurj (p : M × ℝ) (hp : p.2 < 0) : p ∈ range k := by
    refine ⟨(p.1, (-p.2).toNNReal), ?_⟩
    change (p.1, -↑((-p.2).toNNReal)) = p
    rw [Real.coe_toNNReal _ (neg_nonneg.mpr hp.le), neg_neg]
  have hneg (q : Link4 × ℝ) : (k (l q)).2 < 0 := neg_neg_of_pos (hpos q)
  have hopen : IsOpenEmbedding (k ∘ l) := by
    refine ⟨hk.isEmbedding.comp hlopen.isEmbedding, ?_⟩
    obtain ⟨t, ht, ht'⟩ := hk.isEmbedding.isInducing.image_eq_isOpen_inter_range
      hlopen.isOpen_range
    rw [Set.range_comp, ht']
    have he : t ∩ range k = t ∩ {p : M × ℝ | p.2 < 0} := by
      apply Subset.antisymm
      · intro p hp
        have hp' : p ∈ k '' range l := ht'.symm ▸ hp
        obtain ⟨_, ⟨q, rfl⟩, rfl⟩ := hp'
        exact ⟨hp.1, hneg q⟩
      · exact fun p hp => ⟨hp.1, ksurj p hp.2⟩
    rw [he]
    exact ht.inter (isOpen_lt continuous_snd continuous_const)
  refine ⟨k ∘ l, hopen, hneg, ?_, -max a b, -b, neg_le_neg (le_max_right _ _), ?_, ?_, ?_⟩
  · rw [Set.image_comp]
    exact hk.isClosedMap _ hclosed
  · intro p hp
    change p.2 < -max a b at hp
    obtain ⟨v, rfl⟩ := ksurj p (hp.trans_le (neg_nonpos.mpr (hb.trans (le_max_right _ _))))
    have hva : a < v.2.val := (le_max_left _ _).trans_lt (neg_lt_neg_iff.mp hp)
    obtain ⟨x, hx, he⟩ := hat v hva
    obtain ⟨q, rfl⟩ := hrange v ⟨x, ball_subset_ball (lt_min_iff.mp hsu).1.le hx, he⟩
    have heq := hc.injective (he.trans (hl q))
    exact ⟨q, (hlt q).2 (heq ▸ hx), rfl⟩
  · rintro _ ⟨q, hq, rfl⟩
    exact neg_lt_neg (hinner _ ⟨g q, ball_subset_ball (lt_min_iff.mp hsu).2.le
      ((hlt q).1 hq), (hl q).symm⟩)
  · intro p hp
    change p.2 < -b at hp
    obtain ⟨v, rfl⟩ := ksurj p (hp.trans_le (neg_nonpos.mpr hb))
    obtain ⟨q, rfl⟩ := hrange v (hbt v (neg_lt_neg_iff.mp hp))
    exact ⟨q, rfl⟩
