import OMAStatements.S_mo_168954
import Mathlib

namespace OMA168954

open Set Metric Topology

/-- The set of abscissas carrying a tooth. -/
def T : Set ℝ := {x | 0 < Real.sin x⁻¹}

/-- The open box of radius `r`, cut down to the lower half and the teeth. -/
def Oset (r : ℝ) : Set (ℝ × ℝ) :=
  {z | -r < z.1 ∧ z.1 < r ∧ -r < z.2 ∧ z.2 < r ∧ (z.2 < 0 ∨ z.1 ∈ T)}

/-- The same set together with the origin. The space is `Sset 1`. -/
def Sset (r : ℝ) : Set (ℝ × ℝ) := {z | z = 0 ∨ z ∈ Oset r}

lemma mem_Oset {r : ℝ} {z : ℝ × ℝ} :
    z ∈ Oset r ↔ -r < z.1 ∧ z.1 < r ∧ -r < z.2 ∧ z.2 < r ∧ (z.2 < 0 ∨ z.1 ∈ T) := Iff.rfl

lemma isOpen_T : IsOpen T := by
  rw [isOpen_iff_mem_nhds]
  intro x hx
  have hx0 : x ≠ 0 := by
    rintro rfl
    simp [T] at hx
  have hc : ContinuousAt (fun x : ℝ => Real.sin x⁻¹) x :=
    Real.continuous_sin.continuousAt.comp (continuousAt_inv₀ hx0)
  exact hc.preimage_mem_nhds (Ioi_mem_nhds hx)

lemma isOpen_Oset (r : ℝ) : IsOpen (Oset r) := by
  have h5 : IsOpen {z : ℝ × ℝ | z.2 < 0 ∨ z.1 ∈ T} :=
    (isOpen_lt continuous_snd continuous_const).union (isOpen_T.preimage continuous_fst)
  exact (isOpen_lt continuous_const continuous_fst).and
    ((isOpen_lt continuous_fst continuous_const).and
      ((isOpen_lt continuous_const continuous_snd).and
        ((isOpen_lt continuous_snd continuous_const).and h5)))

lemma mem_ball0 {z : ℝ × ℝ} {r : ℝ} :
    z ∈ Metric.ball (0 : ℝ × ℝ) r ↔ -r < z.1 ∧ z.1 < r ∧ -r < z.2 ∧ z.2 < r := by
  rw [mem_ball_zero_iff, Prod.norm_def, max_lt_iff, Real.norm_eq_abs, Real.norm_eq_abs,
    abs_lt, abs_lt]
  tauto

lemma teeth {δ : ℝ} (hδ : 0 < δ) : ∃ c d t : ℝ, 0 < c ∧ c < t ∧ t < d ∧ d < δ ∧ d < 1 ∧
    c ∉ T ∧ d ∉ T ∧ t ∈ T := by
  obtain ⟨m, hm⟩ := exists_nat_gt (max 1 δ⁻¹)
  have hm1 : (1 : ℝ) < m := lt_of_le_of_lt (le_max_left _ _) hm
  have hmδ : δ⁻¹ < m := lt_of_le_of_lt (le_max_right _ _) hm
  have hpi : (3 : ℝ) < Real.pi := Real.pi_gt_three
  have hbig : (m : ℝ) < 2 * m * Real.pi := by nlinarith
  refine ⟨((2 * m + 1) * Real.pi)⁻¹, (2 * m * Real.pi)⁻¹, ((2 * m + 1 / 2) * Real.pi)⁻¹,
    by positivity, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · apply inv_strictAnti₀ (by positivity)
    nlinarith
  · apply inv_strictAnti₀ (by positivity)
    nlinarith
  · exact inv_lt_of_inv_lt₀ hδ (by linarith)
  · exact inv_lt_one_of_one_lt₀ (by linarith)
  · show ¬ (0 < Real.sin (((2 * m + 1) * Real.pi)⁻¹)⁻¹)
    rw [inv_inv]
    have h0 : Real.sin ((2 * m + 1) * Real.pi) = 0 := by
      have := Real.sin_nat_mul_pi (2 * m + 1)
      push_cast at this
      exact this
    rw [h0]
    exact lt_irrefl 0
  · show ¬ (0 < Real.sin ((2 * m * Real.pi)⁻¹)⁻¹)
    rw [inv_inv]
    have h0 : Real.sin (2 * m * Real.pi) = 0 := by
      have := Real.sin_nat_mul_pi (2 * m)
      push_cast at this
      exact this
    rw [h0]
    exact lt_irrefl 0
  · show 0 < Real.sin (((2 * m + 1 / 2) * Real.pi)⁻¹)⁻¹
    rw [inv_inv]
    have h0 : (2 * (m : ℝ) + 1 / 2) * Real.pi = Real.pi / 2 + m * (2 * Real.pi) := by ring
    rw [h0, Real.sin_add_nat_mul_two_pi, Real.sin_pi_div_two]
    exact one_pos

/-- Core geometric lemma: the cut-down box stays preconnected after removing any point. -/
lemma Oset_diff_preconn {r : ℝ} (hr : 0 < r) (q : ℝ × ℝ) : IsPreconnected (Oset r \ {q}) := by
  obtain ⟨h0, hh0, hh0', hh0q⟩ : ∃ h0 : ℝ, -r < h0 ∧ h0 < 0 ∧ h0 ≠ q.2 := by
    by_cases hq : q.2 = -r / 2
    · exact ⟨-r / 3, by linarith, by linarith, by rw [hq]; intro h; linarith⟩
    · exact ⟨-r / 2, by linarith, by linarith, fun h => hq h.symm⟩
  obtain ⟨x0, hx0, hx0', hx0q⟩ : ∃ x0 : ℝ, -r < x0 ∧ x0 < r ∧ x0 ≠ q.1 := by
    by_cases hq : q.1 = 0
    · exact ⟨r / 2, by linarith, by linarith, by rw [hq]; exact (half_pos hr).ne'⟩
    · exact ⟨0, by linarith, hr, fun h => hq h.symm⟩
  apply isPreconnected_of_forall ((x0, h0) : ℝ × ℝ)
  rintro ⟨x, y⟩ ⟨⟨hx1, hx2, hy1, hy2, hyT⟩, hzq⟩
  simp only at hx1 hx2 hy1 hy2 hyT
  obtain ⟨x', hx'q, hx'1, hx'2, hmid, hor⟩ : ∃ x' : ℝ, x' ≠ q.1 ∧ -r < x' ∧ x' < r ∧
      (∀ x'' ∈ Set.uIcc x x', y < 0 ∨ x'' ∈ T) ∧ (x' = x ∨ y ≠ q.2) := by
    by_cases hxq : x = q.1
    · have hyq : y ≠ q.2 := fun h => hzq (by
        rw [Set.mem_singleton_iff]; exact Prod.ext hxq h)
      rcases hyT with hy | hxT
      · exact ⟨x0, hx0q, hx0, hx0', fun _ _ => Or.inl hy, Or.inr hyq⟩
      · obtain ⟨ε, hε, hεT⟩ := Metric.isOpen_iff.mp isOpen_T x hxT
        have h1 : 0 < min ε (r - x) := lt_min hε (by linarith)
        have h2 := min_le_left ε (r - x)
        have h3 := min_le_right ε (r - x)
        refine ⟨x + min ε (r - x) / 2, ?_, by linarith, by linarith, ?_, Or.inr hyq⟩
        · rw [← hxq]; linarith
        · intro x'' hx''
          right
          apply hεT
          rw [Metric.mem_ball, Real.dist_eq, abs_lt]
          rw [Set.mem_uIcc] at hx''
          constructor <;> rcases hx'' with ⟨ha, hb⟩ | ⟨ha, hb⟩ <;> linarith
    · refine ⟨x, hxq, hx1, hx2, fun x'' hx'' => ?_, Or.inl rfl⟩
      rw [Set.uIcc_self, Set.mem_singleton_iff] at hx''
      rw [hx'']
      exact hyT
  refine ⟨(Set.uIcc x x' ×ˢ {y}) ∪ ({x'} ×ˢ Set.uIcc y h0) ∪ (Set.Ioo (-r) r ×ˢ {h0}),
    ?_, ?_, ?_, ?_⟩
  · rintro ⟨a, b⟩ ((⟨ha, hb⟩ | ⟨ha, hb⟩) | ⟨ha, hb⟩)
    · simp only [Set.mem_singleton_iff] at hb
      subst hb
      have ha' := Set.mem_uIcc.mp ha
      refine ⟨mem_Oset.mpr ⟨?_, ?_, hy1, hy2, hmid a ha⟩, ?_⟩
      · show -r < a
        rcases ha' with ⟨h1, h2⟩ | ⟨h1, h2⟩ <;> linarith
      · show a < r
        rcases ha' with ⟨h1, h2⟩ | ⟨h1, h2⟩ <;> linarith
      · intro hq
        rw [Set.mem_singleton_iff] at hq
        rcases hor with hxx | hyq
        · subst hxx
          rw [Set.uIcc_self, Set.mem_singleton_iff] at ha
          subst ha
          exact hzq hq
        · exact hyq (congrArg Prod.snd hq)
    · simp only [Set.mem_singleton_iff] at ha
      subst ha
      have hb' := Set.mem_uIcc.mp hb
      refine ⟨mem_Oset.mpr ⟨hx'1, hx'2, ?_, ?_, ?_⟩, ?_⟩
      · show -r < b
        rcases hb' with ⟨h1, h2⟩ | ⟨h1, h2⟩ <;> linarith
      · show b < r
        rcases hb' with ⟨h1, h2⟩ | ⟨h1, h2⟩ <;> linarith
      · rcases hmid a Set.right_mem_uIcc with hy | hT
        · left
          show b < 0
          rcases hb' with ⟨h1, h2⟩ | ⟨h1, h2⟩ <;> linarith
        · exact Or.inr hT
      · intro hq
        rw [Set.mem_singleton_iff] at hq
        exact hx'q (congrArg Prod.fst hq)
    · simp only [Set.mem_singleton_iff] at hb
      subst hb
      refine ⟨mem_Oset.mpr ⟨ha.1, ha.2, hh0, by show b < r; linarith, Or.inl hh0'⟩, ?_⟩
      intro hq
      rw [Set.mem_singleton_iff] at hq
      exact hh0q (congrArg Prod.snd hq)
  · exact Or.inr ⟨⟨hx0, hx0'⟩, rfl⟩
  · exact Or.inl (Or.inl ⟨Set.left_mem_uIcc, rfl⟩)
  · have h1 : IsPreconnected (Set.uIcc x x' ×ˢ ({y} : Set ℝ)) :=
      isPreconnected_uIcc.prod isPreconnected_singleton
    have h2 : IsPreconnected (({x'} : Set ℝ) ×ˢ Set.uIcc y h0) :=
      isPreconnected_singleton.prod isPreconnected_uIcc
    have h3 : IsPreconnected (Set.Ioo (-r) r ×ˢ ({h0} : Set ℝ)) :=
      isPreconnected_Ioo.prod isPreconnected_singleton
    exact IsPreconnected.union (x', h0) (Or.inr ⟨rfl, Set.right_mem_uIcc⟩) ⟨⟨hx'1, hx'2⟩, rfl⟩
      (IsPreconnected.union (x', y) ⟨Set.right_mem_uIcc, rfl⟩ ⟨rfl, Set.left_mem_uIcc⟩ h1 h2) h3

lemma zero_mem_closure_Oset {r : ℝ} (hr : 0 < r) : (0 : ℝ × ℝ) ∈ closure (Oset r) := by
  rw [Metric.mem_closure_iff]
  intro ε hε
  have h1 : 0 < min ε r := lt_min hε hr
  have h2 := min_le_left ε r
  have h3 := min_le_right ε r
  refine ⟨((0 : ℝ), -(min ε r) / 2), mem_Oset.mpr ⟨?_, ?_, ?_, ?_, Or.inl ?_⟩, ?_⟩
  · show -r < (0 : ℝ); linarith
  · show (0 : ℝ) < r; linarith
  · show -r < -(min ε r) / 2; linarith
  · show -(min ε r) / 2 < r; linarith
  · show -(min ε r) / 2 < 0; linarith
  · rw [dist_comm]
    have : ((0 : ℝ), -(min ε r) / 2) ∈ Metric.ball (0 : ℝ × ℝ) ε := by
      rw [mem_ball0]
      refine ⟨?_, ?_, ?_, ?_⟩
      · show -ε < (0 : ℝ); linarith
      · show (0 : ℝ) < ε; linarith
      · show -ε < -(min ε r) / 2; linarith
      · show -(min ε r) / 2 < ε; linarith
    exact this

lemma Sset_diff_preconn {r : ℝ} (hr : 0 < r) (q : ℝ × ℝ) : IsPreconnected (Sset r \ {q}) := by
  refine (Oset_diff_preconn hr q).subset_closure ?_ ?_
  · rintro z ⟨hz, hzq⟩
    exact ⟨Or.inr hz, hzq⟩
  · rintro z ⟨hz | hz, hzq⟩
    · subst hz
      exact (isOpen_compl_singleton (x := q)).closure_inter (s := Oset r)
        ⟨zero_mem_closure_Oset hr, hzq⟩
    · exact subset_closure ⟨hz, hzq⟩

lemma Sset_inter_ball {r : ℝ} (hr : 0 < r) (hr1 : r ≤ 1) :
    Sset 1 ∩ Metric.ball 0 r = Sset r := by
  ext z
  constructor
  · rintro ⟨hz | hz, hb⟩
    · exact Or.inl hz
    · rw [mem_ball0] at hb
      exact Or.inr (mem_Oset.mpr ⟨hb.1, hb.2.1, hb.2.2.1, hb.2.2.2, (mem_Oset.mp hz).2.2.2.2⟩)
  · rintro (hz | hz)
    · subst hz
      exact ⟨Or.inl rfl, Metric.mem_ball_self hr⟩
    · obtain ⟨h1, h2, h3, h4, h5⟩ := mem_Oset.mp hz
      exact ⟨Or.inr (mem_Oset.mpr ⟨by linarith, by linarith, by linarith, by linarith, h5⟩),
        mem_ball0.mpr ⟨h1, h2, h3, h4⟩⟩

lemma far_notMem {r : ℝ} (hr : r ≤ 1) : ((0 : ℝ), (2 : ℝ)) ∉ Sset r := by
  rintro (h | h)
  · have := congrArg Prod.snd h
    norm_num at this
  · have h4 : (2 : ℝ) < r := (mem_Oset.mp h).2.2.2.1
    linarith

lemma Sset_preconn {r : ℝ} (hr : 0 < r) (hr1 : r ≤ 1) : IsPreconnected (Sset r) := by
  have := Sset_diff_preconn hr ((0 : ℝ), (2 : ℝ))
  rwa [Set.sdiff_singleton_eq_self (far_notMem hr1)] at this

instance instNontriv : Nontrivial (Sset 1) :=
  ⟨⟨⟨0, Or.inl rfl⟩, ⟨((0 : ℝ), (-1 / 2 : ℝ)), Or.inr (mem_Oset.mpr
    ⟨by norm_num, by norm_num, by norm_num, by norm_num, Or.inl (by norm_num)⟩)⟩, by
    intro h
    have := congrArg (fun z : Sset 1 => z.1.2) h
    norm_num at this⟩⟩

instance instConn : ConnectedSpace (Sset 1) :=
  Subtype.connectedSpace ⟨⟨0, Or.inl rfl⟩, Sset_preconn one_pos le_rfl⟩

instance instInf : Infinite (Sset 1) := PreconnectedSpace.infinite

lemma nocut (x : Sset 1) : IsConnected ({x}ᶜ : Set (Sset 1)) := by
  refine ⟨Set.nonempty_compl_of_nontrivial x, ?_⟩
  rw [← Topology.IsInducing.subtypeVal.isPreconnected_image]
  have : (Subtype.val '' ({x}ᶜ : Set (Sset 1))) = Sset 1 \ {x.1} := by
    ext z
    constructor
    · rintro ⟨y, hy, rfl⟩
      exact ⟨y.2, fun h => hy (Subtype.ext h)⟩
    · rintro ⟨hz, hne⟩
      exact ⟨⟨z, hz⟩, fun h => hne (congrArg Subtype.val h), rfl⟩
  rw [this]
  exact Sset_diff_preconn one_pos _

instance instLC : LocallyConnectedSpace (Sset 1) := by
  rw [locallyConnectedSpace_iff_connected_subsets]
  intro x U hU
  obtain ⟨ε, hε, hεU⟩ := Metric.mem_nhds_iff.mp hU
  have key : ∃ ε' : ℝ, 0 < ε' ∧ ε' ≤ ε ∧ IsPreconnected (Sset 1 ∩ Metric.ball x.1 ε') := by
    rcases x.2 with hx | hx
    · refine ⟨min ε 1, lt_min hε one_pos, min_le_left _ _, ?_⟩
      rw [hx, Sset_inter_ball (lt_min hε one_pos) (min_le_right _ _)]
      exact Sset_preconn (lt_min hε one_pos) (min_le_right _ _)
    · obtain ⟨ρ, hρ, hρO⟩ := Metric.isOpen_iff.mp (isOpen_Oset 1) x.1 hx
      refine ⟨min ε ρ, lt_min hε hρ, min_le_left _ _, ?_⟩
      have : Sset 1 ∩ Metric.ball x.1 (min ε ρ) = Metric.ball x.1 (min ε ρ) :=
        Set.inter_eq_right.mpr
          (fun z hz => Or.inr (hρO (Metric.ball_subset_ball (min_le_right _ _) hz)))
      rw [this]
      exact (convex_ball _ _).isPreconnected
  obtain ⟨ε', hε', hle, hpre⟩ := key
  refine ⟨Metric.ball x ε', Metric.ball_mem_nhds x hε', ?_,
    (Metric.ball_subset_ball hle).trans hεU⟩
  rw [← Topology.IsInducing.subtypeVal.isPreconnected_image]
  have : Subtype.val '' (Metric.ball x ε') = Sset 1 ∩ Metric.ball x.1 ε' := by
    have h : Metric.ball x ε' = Subtype.val ⁻¹' (Metric.ball x.1 ε') := rfl
    rw [h, Subtype.image_preimage_coe]
  rw [this]
  exact hpre

lemma nobasis (B : Set (Set (Sset 1))) (hB : TopologicalSpace.IsTopologicalBasis B)
    (hB2 : ∀ U ∈ B, IsPreconnected U ∧ IsPreconnected Uᶜ) : False := by
  obtain ⟨U, hUB, hpU, hUN⟩ := hB.exists_subset_of_mem_open
    (Metric.mem_ball_self (by norm_num : (0 : ℝ) < 1 / 2))
    (Metric.isOpen_ball (x := (⟨0, Or.inl rfl⟩ : Sset 1)))
  obtain ⟨δ, hδ, hδU⟩ := Metric.isOpen_iff.mp (hB.isOpen hUB) _ hpU
  obtain ⟨c, d, t, hc, hct, htd, hdδ, hd1, hcT, hdT, htT⟩ := teeth hδ
  have hballp : ∀ (x : Sset 1) (ρ : ℝ), x ∈ Metric.ball (⟨0, Or.inl rfl⟩ : Sset 1) ρ ↔
      -ρ < x.1.1 ∧ x.1.1 < ρ ∧ -ρ < x.1.2 ∧ x.1.2 < ρ := by
    intro x ρ
    exact mem_ball0 (z := x.1) (r := ρ)
  have hpre := (hB2 U hUB).2
  have hf : Continuous fun x : Sset 1 => x.1.1 := by fun_prop
  have hs : Continuous fun x : Sset 1 => x.1.2 := by fun_prop
  have hV1 : IsOpen {x : Sset 1 | c < x.1.1 ∧ x.1.1 < d ∧ 0 < x.1.2} :=
    (isOpen_lt continuous_const hf).and
      ((isOpen_lt hf continuous_const).and (isOpen_lt continuous_const hs))
  have hV2 : IsOpen {x : Sset 1 | x.1.1 < c ∨ d < x.1.1 ∨ x.1.2 < 0} :=
    (isOpen_lt hf continuous_const).union
      ((isOpen_lt continuous_const hf).union (isOpen_lt hs continuous_const))
  have hcov : Uᶜ ⊆ {x : Sset 1 | c < x.1.1 ∧ x.1.1 < d ∧ 0 < x.1.2} ∪
      {x : Sset 1 | x.1.1 < c ∨ d < x.1.1 ∨ x.1.2 < 0} := by
    intro x hx
    by_contra hnot
    apply hx
    apply hδU
    rw [hballp]
    simp only [Set.mem_union, Set.mem_setOf_eq, not_or, not_and, not_lt] at hnot
    obtain ⟨h1, h2, h3, h4⟩ := hnot
    rcases x.2 with hx0 | hxO
    · rw [hx0] at h2
      simp at h2
      linarith
    · obtain ⟨-, -, -, -, hlast⟩ := mem_Oset.mp hxO
      rcases hlast with hneg | hT
      · linarith
      · have hc' : c ≠ x.1.1 := fun h => hcT (h ▸ hT)
        have hd' : x.1.1 ≠ d := fun h => hdT (h ▸ hT)
        have hc'' : c < x.1.1 := lt_of_le_of_ne h2 hc'
        have hd'' : x.1.1 < d := lt_of_le_of_ne h3 hd'
        have := h1 hc'' hd''
        exact ⟨by linarith, by linarith, by linarith, by linarith⟩
  have hta : ((t, (3 / 4 : ℝ)) : ℝ × ℝ) ∈ Sset 1 := Or.inr (mem_Oset.mpr
    ⟨by show -1 < t; linarith, by show t < 1; linarith, by norm_num, by norm_num, Or.inr htT⟩)
  have hbb : (((0 : ℝ), (-3 / 4 : ℝ)) : ℝ × ℝ) ∈ Sset 1 := Or.inr (mem_Oset.mpr
    ⟨by norm_num, by norm_num, by norm_num, by norm_num, Or.inl (by norm_num)⟩)
  have haU : (⟨_, hta⟩ : Sset 1) ∈ Uᶜ := by
    intro h
    have := ((hballp _ _).mp (hUN h)).2.2.2
    norm_num at this
  have hbU : (⟨_, hbb⟩ : Sset 1) ∈ Uᶜ := by
    intro h
    have := ((hballp _ _).mp (hUN h)).2.2.1
    norm_num at this
  obtain ⟨x, -, hx1, hx2⟩ := hpre _ _ hV1 hV2 hcov
    ⟨_, haU, ⟨hct, htd, by norm_num⟩⟩ ⟨_, hbU, Or.inr (Or.inr (by norm_num))⟩
  obtain ⟨h1, h2, h3⟩ := hx1
  rcases hx2 with h | h | h <;> linarith

end OMA168954

theorem OMA.solution : type_of% @OMA.S_mo_168954.main := by
  intro h
  obtain ⟨B, hB, hB2⟩ := h (OMA168954.Sset 1) OMA168954.nocut
  exact OMA168954.nobasis B hB hB2
