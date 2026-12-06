import OMAStatements.S_mo_359583

namespace OMA.S_mo_359583

open Filter Set
open scoped Topology

private theorem height_pos (n : ℕ) : 0 < height n := by unfold height; positivity

private theorem height_limit : Tendsto height atTop (𝓝 0) := by
  exact tendsto_one_div_add_atTop_nhds_zero_nat

private theorem closed_x : IsClosed (range lineX) := by
  have he : range lineX = {p : Space | p.2.1 = 0} ∩ {p : Space | p.2.2 = 0} := by
    ext p
    rcases p with ⟨a,b,c⟩
    constructor
    · rintro ⟨t, ht⟩
      rw [← ht]
      exact ⟨rfl, rfl⟩
    · rintro ⟨hb,hc⟩
      exact ⟨a, by change b = 0 at hb; change c = 0 at hc; simp [lineX,hb,hc]⟩
  rw [he]
  exact (isClosed_eq (continuous_fst.comp continuous_snd) continuous_const).inter
    (isClosed_eq (continuous_snd.comp continuous_snd) continuous_const)

private theorem closed_y (z : ℝ) : IsClosed (range (lineY z)) := by
  have he : range (lineY z) = {p : Space | p.1 = 0} ∩ {p : Space | p.2.2 = z} := by
    ext p
    rcases p with ⟨a,b,c⟩
    constructor
    · rintro ⟨t, ht⟩
      rw [← ht]
      exact ⟨rfl, rfl⟩
    · rintro ⟨ha,hc⟩
      exact ⟨b, by change a = 0 at ha; change c = z at hc; simp [lineY,ha,hc]⟩
  rw [he]
  exact (isClosed_eq continuous_fst continuous_const).inter
    (isClosed_eq (continuous_snd.comp continuous_snd) continuous_const)

private theorem current_cont (R : ℝ) (a b : Space → ℝ) (hb : Continuous b) :
    Continuous fun z => current z R a b := by
  have hf : Continuous (Function.uncurry (fun z t : ℝ => b (lineY z t))) := by
    exact hb.comp (continuous_const.prodMk (continuous_snd.prodMk continuous_fst))
  exact continuous_const.add
    (intervalIntegral.continuous_parametric_intervalIntegral_of_continuous' hf (-R) R)

private noncomputable def bump (p : Space) (ε : ℝ) (q : Space) : ℝ :=
  max 0 (ε - dist q p)

private theorem bump_cont (p : Space) (ε : ℝ) : Continuous (bump p ε) :=
  continuous_const.max (continuous_const.sub (continuous_id.dist continuous_const))

private theorem bump_integral (line : ℝ → Space) (hl : Continuous line)
    (t ε : ℝ) (he : 0 < ε) :
    0 < ∫ s in (-(|t|+1))..(|t|+1), bump (line t) ε (line s) := by
  have ht : t ∈ Icc (-(|t|+1)) (|t|+1) :=
    ⟨by linarith [neg_abs_le t], by linarith [le_abs_self t]⟩
  apply intervalIntegral.integral_pos (by linarith [abs_nonneg t])
    ((bump_cont (line t) ε).comp hl).continuousOn
  · intro s _
    exact le_max_left _ _
  · refine ⟨t, ht, ?_⟩
    simpa [bump, max_eq_right he.le] using he

private theorem support_exact (z : ℝ) (p : Space) : visible z p ↔ p ∈ trace z := by
  constructor
  · intro h
    by_contra hn
    have ho : IsOpen (trace z)ᶜ := ((closed_x).union (closed_y z)).isOpen_compl
    obtain ⟨ε, he, hs⟩ := Metric.isOpen_iff.mp ho p hn
    obtain ⟨R, a, b, _, _, hab, hnon⟩ := h ε he
    have hx (t : ℝ) : ε ≤ dist (lineX t) p := by
      by_contra hh
      exact (hs (show lineX t ∈ Metric.ball p ε from lt_of_not_ge hh))
        (Or.inl ⟨t, rfl⟩)
    have hy (t : ℝ) : ε ≤ dist (lineY z t) p := by
      by_contra hh
      exact (hs (show lineY z t ∈ Metric.ball p ε from lt_of_not_ge hh))
        (Or.inr ⟨t, rfl⟩)
    apply hnon
    have ha : (fun t => a (lineX t)) = fun _ => 0 := funext fun t => (hab _ (hx t)).1
    have hb : (fun t => b (lineY z t)) = fun _ => 0 := funext fun t => (hab _ (hy t)).2
    simp [current, ha, hb]
  · intro h ε he
    rcases h with ⟨t,rfl⟩ | ⟨t,rfl⟩
    · refine ⟨|t|+1, bump (lineX t) ε, fun _ => 0, bump_cont _ _, continuous_const, ?_, ?_⟩
      · intro q hq
        exact ⟨max_eq_left (sub_nonpos.mpr hq), rfl⟩
      · have hline : Continuous lineX :=
          continuous_id.prodMk (continuous_const.prodMk continuous_const)
        exact (by simpa [current] using bump_integral _ hline t ε he : 0 <
          current z (|t|+1) (bump (lineX t) ε) (fun _ => 0)).ne'
    · refine ⟨|t|+1, fun _ => 0, bump (lineY z t) ε, continuous_const, bump_cont _ _, ?_, ?_⟩
      · intro q hq
        exact ⟨rfl, max_eq_left (sub_nonpos.mpr hq)⟩
      · have hline : Continuous (lineY z) :=
          continuous_const.prodMk (continuous_id.prodMk continuous_const)
        exact (by simpa [current] using bump_integral _ hline t ε he : 0 <
          current z (|t|+1) (fun _ => 0) (bump (lineY z t) ε)).ne'

theorem complete : type_of% @OMA.S_mo_359583.main := by
  refine ⟨?_, support_exact, ?_, ?_⟩
  · intro n
    refine ⟨closed_x.union (closed_y (height n)), ?_⟩
    rw [Set.disjoint_left]
    rintro p ⟨s,rfl⟩ ⟨t,ht⟩
    have hz : height n = 0 := congrArg (fun p : Space => p.2.2) ht
    exact (height_pos n).ne' hz
  · intro R a b _ hb
    exact (current_cont R a b hb).continuousAt.tendsto.comp height_limit
  · rintro ⟨F,hF,hx,hy⟩
    have cx : Continuous onX := by
      exact (continuous_id.prodMk (continuous_const.prodMk continuous_const)).subtype_mk _
    have cy : Continuous onY := by
      exact (continuous_const.prodMk (continuous_id.prodMk continuous_const)).subtype_mk _
    have lx : Tendsto (fun n => F (onX (height n))) atTop (𝓝 (F (onX 0))) :=
      (hF.comp cx).continuousAt.tendsto.comp height_limit
    have ly : Tendsto (fun n => F (onY (height n))) atTop (𝓝 (F (onY 0))) :=
      (hF.comp cy).continuousAt.tendsto.comp height_limit
    have ex : (fun n => F (onX (height n))) = fun _ => (1 : ℝ) :=
      funext fun n => hx _ (height_pos n).ne'
    have ey : (fun n => F (onY (height n))) = fun _ => (0 : ℝ) :=
      funext fun n => hy _ (height_pos n).ne'
    rw [ex] at lx
    rw [ey] at ly
    have tx : F (onX 0) = 1 := tendsto_nhds_unique lx tendsto_const_nhds
    have ty : F (onY 0) = 0 := tendsto_nhds_unique ly tendsto_const_nhds
    have he : onX 0 = onY 0 := rfl
    rw [he, ty] at tx
    exact zero_ne_one tx

end OMA.S_mo_359583

theorem OMA.solution : type_of% @OMA.S_mo_359583.main :=
  OMA.S_mo_359583.complete
