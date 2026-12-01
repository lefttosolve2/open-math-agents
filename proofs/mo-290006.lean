import OMAStatements.S_mo_290006

namespace C3MonotoneExtension

open Set Metric
open scoped unitInterval
open OMA.S_mo_290006

variable {E : Type*} [NormedAddCommGroup E]
variable {U : Set E} {g : E → ℝ} {x y : E} {a : ℝ}

def Feasible (U : Set E) (g : E → ℝ) (x : E) (a : ℝ) : Prop :=
  ∃ y ∈ frontier U, ∃ p : Path x y, ∀ t, p t ∈ closure U ∧ g (p t) ≤ a

noncomputable def raised (U : Set E) (g : E → ℝ) (x : E) : ℝ :=
  sInf {a | Feasible U g x a}

theorem feasible_ge (h : Feasible U g x a) : g x ≤ a := by
  obtain ⟨y, _, p, hp⟩ := h
  simpa only [p.source] using (hp 0).2

theorem raised_le (h : Feasible U g x a) : raised U g x ≤ a :=
  csInf_le ⟨g x, fun _ hb => feasible_ge hb⟩ h

theorem path_hits_frontier {V : Set E} (ho : IsOpen V) (p : Path x y) (hx : x ∈ V)
    (hy : y ∉ V) : ∃ t, p t ∈ frontier V := by
  by_contra! h
  have hpre : IsPreconnected (range p) := isPreconnected_range p.continuous
  have hs : range p ⊆ V := hpre.subset_of_closure_inter_subset ho ⟨x, ⟨0, p.source⟩, hx⟩ <| by
    rintro z ⟨hz, t, rfl⟩
    by_contra hz'
    apply h t
    rw [frontier, ho.interior_eq]
    exact ⟨hz, hz'⟩
  exact hy (hs ⟨1, p.target⟩)

theorem le_raised (hne : {a | Feasible U g x a}.Nonempty) : g x ≤ raised U g x :=
  le_csInf hne fun _ hb => feasible_ge hb

theorem raised_prepend {p : Path x y} (hp : ∀ t, p t ∈ closure U ∧ g (p t) ≤ a)
    (hne : {b | Feasible U g y b}.Nonempty) :
    raised U g x ≤ max (raised U g y) a := by
  by_contra! h
  obtain ⟨b, hb, hb'⟩ := exists_lt_of_csInf_lt hne ((le_max_left _ _).trans_lt h)
  obtain ⟨z, hz, q, hq⟩ := hb
  have hnew : Feasible U g x (max b a) := by
    refine ⟨z, hz, p.trans q, fun t => ?_⟩
    have ht : (p.trans q) t ∈ range (p.trans q) := ⟨t, rfl⟩
    rw [Path.trans_range] at ht
    rcases ht with ⟨v, hv⟩ | ⟨v, hv⟩
    · rw [← hv]
      exact ⟨(hp v).1, (hp v).2.trans (le_max_right _ _)⟩
    · rw [← hv]
      exact ⟨(hq v).1, (hq v).2.trans (le_max_left _ _)⟩
  exact (not_le_of_gt (max_lt hb' ((le_max_right _ _).trans_lt h))) (raised_le hnew)

theorem raised_escape (hne : {b | Feasible U g x b}.Nonempty) (ha : raised U g x < a) :
    ∃ y ∈ frontier U, ∃ p : Path x y, ∀ t, raised U g (p t) < a := by
  obtain ⟨b, hb, hba⟩ := exists_lt_of_csInf_lt hne ha
  obtain ⟨y, hy, p, hp⟩ := hb
  refine ⟨y, hy, p, fun t => ?_⟩
  let q := (p.subpath t 1).cast rfl p.target.symm
  have hsub : range q ⊆ range p := by
    change range (⇑((p.subpath t 1).cast rfl p.target.symm)) ⊆ range p
    rw [Path.cast_coe, Path.range_subpath]
    exact image_subset_range _ _
  have hq : Feasible U g (p t) b := by
    refine ⟨y, hy, q, fun u => ?_⟩
    obtain ⟨v, hv⟩ := hsub ⟨u, rfl⟩
    rw [← hv]
    exact hp v
  exact (raised_le hq).trans_lt hba

theorem pathComponent_closure [LocallyPathConnectedSpace E] {S : Set E} (hs : IsOpen S)
    (hcl : y ∈ closure (pathComponentIn S x)) (hy : y ∈ S) :
    y ∈ pathComponentIn S x := by
  obtain ⟨z, hz, hz'⟩ := _root_.mem_closure_iff.mp hcl (pathComponentIn S y)
    (hs.pathComponentIn y) (mem_pathComponentIn_self hy)
  exact (show JoinedIn S x z from hz').trans (show JoinedIn S y z from hz).symm

variable [NormedSpace ℝ E] [ProperSpace E]

theorem boundary_path (ho : IsOpen U) (hne : Uᶜ.Nonempty) (hx : x ∈ closure U) :
    ∃ y ∈ frontier U, ∃ p : Path x y, ∀ t, p t ∈ closure U ∧
      ∀ z ∈ frontier U, dist (p t) x ≤ dist x z := by
  by_cases hxo : x ∈ U
  · obtain ⟨y, hy, hyd⟩ := ho.isClosed_compl.exists_infDist_eq_dist hne x
    have hr : 0 < dist x y := dist_pos.mpr (fun h => hy (h ▸ hxo))
    have hd {z : E} (hz : z ∈ Uᶜ) : dist x y ≤ dist x z := by
      rw [← hyd]
      exact infDist_le_dist_of_mem hz
    have hball : ball x (dist x y) ⊆ U := by
      intro z hz
      by_contra hz'
      exact (not_le_of_gt (by simpa [dist_comm] using hz)) (hd hz')
    have hclosed : closedBall x (dist x y) ⊆ closure U := by
      rw [← closure_ball x hr.ne']
      exact closure_mono hball
    have hyc : y ∈ closedBall x (dist x y) := by simp [mem_closedBall, dist_comm]
    have hyf : y ∈ frontier U := by
      rw [frontier, ho.interior_eq]
      exact ⟨hclosed hyc, hy⟩
    refine ⟨y, hyf, Path.segment x y, fun t => ?_⟩
    have hpt : Path.segment x y t ∈ closedBall x (dist x y) := by
      have hseg := (convex_closedBall x (dist x y)).segment_subset
        (mem_closedBall_self hr.le) hyc
      apply hseg
      rw [← Path.range_segment]
      exact ⟨t, rfl⟩
    refine ⟨hclosed hpt, fun z hz => (mem_closedBall.mp hpt).trans (hd ?_)⟩
    rw [frontier, ho.interior_eq] at hz
    exact hz.2
  · have hxf : x ∈ frontier U := by
      rw [frontier, ho.interior_eq]
      exact ⟨hx, hxo⟩
    exact ⟨x, hxf, Path.refl x, by simp [hx, dist_nonneg]⟩

theorem feasible_nonempty (ho : IsOpen U) (hne : Uᶜ.Nonempty) (hc : IsCompact (closure U))
    (hg : ContinuousOn g (closure U)) (hx : x ∈ closure U) :
    {a | Feasible U g x a}.Nonempty := by
  obtain ⟨C, hC⟩ := hc.exists_bound_of_continuousOn hg
  obtain ⟨y, hy, p, hp⟩ := boundary_path ho hne hx
  refine ⟨C, y, hy, p, fun t => ⟨(hp t).1, ?_⟩⟩
  exact le_of_abs_le (hC (p t) (hp t).1)

theorem raised_boundary (ho : IsOpen U) (hne : Uᶜ.Nonempty) (hc : IsCompact (closure U))
    (hg : ContinuousOn g (closure U)) (hx : x ∈ frontier U) :
    raised U g x = g x := by
  apply le_antisymm
  · exact raised_le ⟨x, hx, Path.refl x, by simp [frontier_subset_closure hx]⟩
  · exact le_raised (feasible_nonempty ho hne hc hg (frontier_subset_closure hx))

theorem raised_continuous (ho : IsOpen U) (hne : Uᶜ.Nonempty) (hc : IsCompact (closure U))
    (hg : ContinuousOn g (closure U)) : ContinuousOn (raised U g) (closure U) := by
  rw [Metric.continuousOn_iff]
  intro z hz ε hε
  obtain ⟨δ, hδ, hclose⟩ := Metric.continuousOn_iff.mp hg z hz (ε / 2) (by positivity)
  have hclose' (v : E) (hv : v ∈ closure U) (hd : dist v z < δ) :
      |g v - g z| < ε / 2 := by
    simpa only [Real.dist_eq] using hclose v hv hd
  have hglo (v : E) (hv : v ∈ closure U) : g v ≤ raised U g v :=
    le_raised (feasible_nonempty ho hne hc hg hv)
  by_cases hzo : z ∈ U
  · obtain ⟨η, hη, hball⟩ := Metric.isOpen_iff.mp ho z hzo
    let ρ := min η δ
    have hρ : 0 < ρ := lt_min hη hδ
    refine ⟨ρ, hρ, fun w hw hdist => ?_⟩
    have hseg {v v' : E} (hv : v ∈ ball z ρ) (hv' : v' ∈ ball z ρ) :
        ∀ t, Path.segment v v' t ∈ closure U ∧ g (Path.segment v v' t) ≤ g z + ε / 2 := by
      intro t
      have hpt : Path.segment v v' t ∈ ball z ρ := by
        apply (convex_ball z ρ).segment_subset hv hv'
        rw [← Path.range_segment]
        exact ⟨t, rfl⟩
      have hpc : Path.segment v v' t ∈ closure U :=
        subset_closure (hball (ball_subset_ball (min_le_left _ _) hpt))
      have hpd := hclose' _ hpc ((mem_ball.mp hpt).trans_le (min_le_right _ _))
      exact ⟨hpc, by linarith [(abs_lt.mp hpd).2]⟩
    have hzball : z ∈ ball z ρ := mem_ball_self hρ
    have hwball : w ∈ ball z ρ := mem_ball.mpr hdist
    have hzw := raised_prepend (hseg hzball hwball) (feasible_nonempty ho hne hc hg hw)
    have hwz := raised_prepend (hseg hwball hzball) (feasible_nonempty ho hne hc hg hz)
    have hgzw := (abs_lt.mp (hclose' w hw (hdist.trans_le (min_le_right _ _)))).1
    rw [Real.dist_eq, abs_lt]
    constructor
    · have hh : raised U g z < raised U g w + ε :=
        hzw.trans_lt (max_lt (by linarith) (by linarith [hglo w hw]))
      linarith
    · have hh : raised U g w < raised U g z + ε :=
        hwz.trans_lt (max_lt (by linarith) (by linarith [hglo z hz]))
      linarith
  · have hzfront : z ∈ frontier U := by
      rw [frontier, ho.interior_eq]
      exact ⟨hz, hzo⟩
    have hzval := raised_boundary ho hne hc hg hzfront
    refine ⟨δ / 2, by positivity, fun w hw hdist => ?_⟩
    obtain ⟨v, hv, p, hp⟩ := boundary_path ho hne hw
    have hwb : Feasible U g w (g z + ε / 2) := by
      refine ⟨v, hv, p, fun t => ⟨(hp t).1, ?_⟩⟩
      have hpd : dist (p t) z < δ := by
        have htri := dist_triangle (p t) w z
        linarith [(hp t).2 z hzfront]
      linarith [(abs_lt.mp (hclose' _ (hp t).1 hpd)).2]
    have hlo := (abs_lt.mp (hclose' w hw (by linarith))).1
    rw [Real.dist_eq, hzval, abs_lt]
    constructor <;> linarith [raised_le hwb, hglo w hw]

theorem raised_minimum (ho : IsOpen U) (hne : Uᶜ.Nonempty) (hc : IsCompact (closure U))
    (hg : ContinuousOn g (closure U)) {V : Set E} (hv : IsOpen V) (hvu : V ⊆ U)
    (hx : x ∈ V) (hfront : ∀ z ∈ frontier V, a ≤ raised U g z) :
    a ≤ raised U g x := by
  by_contra! ha
  obtain ⟨y, hy, p, hp⟩ := raised_escape (feasible_nonempty ho hne hc hg
    (subset_closure (hvu hx))) ha
  have hy' : y ∉ V := by
    rw [frontier, ho.interior_eq] at hy
    exact fun h => hy.2 (hvu h)
  obtain ⟨t, ht⟩ := path_hits_frontier hv p hx hy'
  exact (not_le_of_gt (hp t)) (hfront _ ht)

noncomputable def lowered (U : Set E) (g : E → ℝ) : E → ℝ :=
  fun x => -raised U (-g) x

theorem lowered_minimum (ho : IsOpen U) (hne : Uᶜ.Nonempty) (hc : IsCompact (closure U))
    (hg : ContinuousOn g (closure U)) {D : Set E}
    (hD : IsOpen D) (hDU : closure D ⊆ U) (hx : x ∈ D)
    (hfront : ∀ y ∈ frontier D, a ≤ lowered U (raised U g) y) :
    a ≤ lowered U (raised U g) x := by
  let h := raised U g
  let u := lowered U h
  change a ≤ u x
  by_contra! hxa
  have hcont : ContinuousOn h (closure U) := raised_continuous ho hne hc hg
  have hucont : ContinuousOn u (closure U) :=
    (raised_continuous ho hne hc hcont.neg).neg
  have hupper (y : E) (hy : y ∈ closure U) : u y ≤ h y := by
    have hh := le_raised (feasible_nonempty ho hne hc hcont.neg hy)
    change -raised U (-h) y ≤ h y
    simpa only [Pi.neg_apply, neg_neg] using neg_le_neg hh
  have hsub : D ⊆ U := subset_closure.trans hDU
  let S := D ∩ u ⁻¹' Iio a
  have hS : IsOpen S := (hucont.mono (hsub.trans subset_closure)).isOpen_inter_preimage
    hD isOpen_Iio
  have hxS : x ∈ S := ⟨hx, hxa⟩
  let V := pathComponentIn S x
  have hV : IsOpen V := hS.pathComponentIn x
  have hxV : x ∈ V := mem_pathComponentIn_self hxS
  have hvD : V ⊆ D := pathComponentIn_subset.trans inter_subset_left
  have hvU : V ⊆ U := hvD.trans hsub
  have hvc : closure V ⊆ closure D := closure_mono hvD
  have hvcU : closure V ⊆ closure U := hvc.trans (hDU.trans subset_closure)
  have hfrontV (y : E) (hy : y ∈ frontier V) : a ≤ u y := by
    have hyc := frontier_subset_closure hy
    by_cases hyb : y ∈ D
    · by_contra! hya
      have hym := pathComponent_closure hS hyc (show y ∈ S from ⟨hyb, hya⟩)
      rw [frontier, hV.interior_eq] at hy
      exact hy.2 hym
    · apply hfront y
      rw [frontier, hD.interior_eq]
      exact ⟨hvc hyc, hyb⟩
  have hhigh (y : E) (hy : y ∈ V) : a ≤ h y :=
    raised_minimum ho hne hc hg hV hvU hy
      (fun z hz => (hfrontV z hz).trans (hupper z (hvcU (frontier_subset_closure hz))))
  have huv (y : E) (hy : y ∈ V) : u y ≤ u x := by
    obtain ⟨p, hp⟩ := (isPathConnected_pathComponentIn hxS).joinedIn x hxV y hy
    have hpre := raised_prepend (U := U) (g := -h) (a := -a) (p := p)
      (fun t => ⟨subset_closure (hvU (hp t)), neg_le_neg (hhigh _ (hp t))⟩)
      (feasible_nonempty ho hne hc hcont.neg (subset_closure (hvU hy)))
    have hya := (pathComponentIn_subset hy : y ∈ S).2
    have hh : -a ≤ raised U (-h) y := by
      change u y < a at hya
      simpa only [u, lowered, neg_neg] using neg_le_neg hya.le
    rw [max_eq_left hh] at hpre
    exact neg_le_neg hpre
  have huvc : closure V ⊆ closure U ∩ u ⁻¹' Iic (u x) := by
    apply closure_minimal
    · intro y hy
      exact ⟨subset_closure (hvU hy), huv y hy⟩
    · exact hucont.preimage_isClosed_of_isClosed isClosed_closure isClosed_Iic
  have hproper : V ≠ univ := by
    obtain ⟨y, hy⟩ := hne
    intro hVall
    exact hy (hvU (hVall ▸ mem_univ y))
  obtain ⟨y, hy⟩ := nonempty_frontier_iff.mpr ⟨⟨x, hxV⟩, hproper⟩
  exact (not_le_of_gt hxa) ((hfrontV y hy).trans (huvc (frontier_subset_closure hy)).2)

theorem lowered_monotone (ho : IsOpen U) (hne : Uᶜ.Nonempty)
    (hc : IsCompact (closure U)) (hg : ContinuousOn g (closure U)) :
    LebesgueMonotoneOn U (lowered U (raised U g)) := by
  let h := raised U g
  let u := lowered U h
  have hcont : ContinuousOn h (closure U) := raised_continuous ho hne hc hg
  have hucont : ContinuousOn u (closure U) :=
    (raised_continuous ho hne hc hcont.neg).neg
  intro D hD hDc hDU
  have hsub : D ⊆ U := subset_closure.trans hDU
  have hfrontU : frontier D ⊆ closure U :=
    frontier_subset_closure.trans (hDU.trans subset_closure)
  have hproper : D ≠ univ := by
    obtain ⟨y, hy⟩ := hne
    intro hDall
    exact hy (hsub (hDall ▸ mem_univ y))
  have hnonempty : (frontier D).Nonempty := nonempty_frontier_iff.mpr ⟨hDc.nonempty, hproper⟩
  have hcompact := hc.of_isClosed_subset isClosed_frontier hfrontU
  obtain ⟨l, hl, hmin⟩ := hcompact.exists_isMinOn hnonempty (hucont.mono hfrontU)
  obtain ⟨m, hm, hmax⟩ := hcompact.exists_isMaxOn hnonempty (hucont.mono hfrontU)
  refine ⟨l, hl, m, hm, fun y hy => ?_⟩
  change u l ≤ u y ∧ u y ≤ u m
  by_cases hyD : y ∈ D
  · refine ⟨lowered_minimum ho hne hc hg hD hDU hyD (fun z hz => hmin hz), ?_⟩
    have hbound (z : E) (hz : z ∈ frontier D) :
        raised U (-h) m ≤ raised U (-h) z := by
      have hmax' : u z ≤ u m := hmax hz
      have hneg : -u m ≤ -u z := neg_le_neg hmax'
      simpa only [u, lowered, neg_neg] using hneg
    exact neg_le_neg (raised_minimum ho hne hc hcont.neg hD hsub hyD hbound)
  · have hyf : y ∈ frontier D := by
      rw [frontier, hD.interior_eq]
      exact ⟨hy, hyD⟩
    exact ⟨hmin hyf, hmax hyf⟩

end C3MonotoneExtension

open Set Metric C3MonotoneExtension OMA.S_mo_290006

theorem OMA.solution : type_of% @OMA.S_mo_290006.main := by
  intro n hn O ho hbounded _ f
  let : Nonempty (Fin n) := ⟨⟨0, hn⟩⟩
  have hne : Oᶜ.Nonempty := Set.nonempty_compl.mpr
    (fun h => NormedSpace.unbounded_univ ℝ _ (h ▸ hbounded))
  have hc : IsCompact (closure O) := hbounded.isCompact_closure
  obtain ⟨g, hg⟩ := f.exists_restrict_eq isClosed_frontier
  let h := raised O g
  have hcont : ContinuousOn h (closure O) := raised_continuous ho hne hc g.continuous.continuousOn
  refine ⟨lowered O h, (raised_continuous ho hne hc hcont.neg).neg, ?_,
    lowered_monotone ho hne hc g.continuous.continuousOn⟩
  intro x
  have h₁ := raised_boundary ho hne hc g.continuous.continuousOn x.property
  have h₂ := raised_boundary ho hne hc hcont.neg x.property
  have h₃ := DFunLike.congr_fun hg x
  change g x = f x at h₃
  change -raised O (-h) x = f x
  rw [h₂]
  change -(-h x) = f x
  rw [neg_neg]
  exact h₁.trans h₃
