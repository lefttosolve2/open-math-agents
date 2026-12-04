import OMAReductions.R_Mathoverflow34145_rectangles_pack_unit_square_R1

open Mathoverflow34145

namespace OMA_MO34145_H2

private abbrev Param := (Set.Icc (0 : ℝ) 1 × Set.Icc (0 : ℝ) 1) × Real.Angle

private def openUnitSquare : Set (ℝ × ℝ) :=
  { p | 0 < p.1 ∧ p.1 < 1 ∧ 0 < p.2 ∧ p.2 < 1 }

private lemma isOpen_openUnitSquare : IsOpen openUnitSquare := by
  have h1 : IsOpen { p : ℝ × ℝ | 0 < p.1 } := isOpen_lt continuous_const continuous_fst
  have h2 : IsOpen { p : ℝ × ℝ | p.1 < 1 } := isOpen_lt continuous_fst continuous_const
  have h3 : IsOpen { p : ℝ × ℝ | 0 < p.2 } := isOpen_lt continuous_const continuous_snd
  have h4 : IsOpen { p : ℝ × ℝ | p.2 < 1 } := isOpen_lt continuous_snd continuous_const
  exact h1.inter (h2.inter (h3.inter h4))

private lemma isClosed_unitSquare : IsClosed unitSquare := by
  have h1 : IsClosed { p : ℝ × ℝ | 0 ≤ p.1 } := isClosed_le continuous_const continuous_fst
  have h2 : IsClosed { p : ℝ × ℝ | p.1 ≤ 1 } := isClosed_le continuous_fst continuous_const
  have h3 : IsClosed { p : ℝ × ℝ | 0 ≤ p.2 } := isClosed_le continuous_const continuous_snd
  have h4 : IsClosed { p : ℝ × ℝ | p.2 ≤ 1 } := isClosed_le continuous_snd continuous_const
  exact h1.inter (h2.inter (h3.inter h4))

private noncomputable def fwdMap (start : ℝ × ℝ) (θ : Real.Angle) (w h : ℝ) (u : ℝ × ℝ) :
    ℝ × ℝ :=
  rigidMotion start θ (scale w h u)

private noncomputable def invMap (start : ℝ × ℝ) (θ : Real.Angle) (w h : ℝ) (x : ℝ × ℝ) :
    ℝ × ℝ :=
  (((x.1 - start.1) * θ.cos + (x.2 - start.2) * θ.sin) / w,
   (-(x.1 - start.1) * θ.sin + (x.2 - start.2) * θ.cos) / h)

private lemma invMap_fwdMap (start : ℝ × ℝ) (θ : Real.Angle) {w h : ℝ} (hw : w ≠ 0) (hh : h ≠ 0)
    (u : ℝ × ℝ) : invMap start θ w h (fwdMap start θ w h u) = u := by
  have hcs : θ.cos ^ 2 + θ.sin ^ 2 = 1 := Real.Angle.cos_sq_add_sin_sq θ
  ext <;> simp only [invMap, fwdMap, rigidMotion, scale]
  · have hnum :
        (start.1 + w * u.1 * θ.cos - h * u.2 * θ.sin - start.1) * θ.cos +
        (start.2 + w * u.1 * θ.sin + h * u.2 * θ.cos - start.2) * θ.sin =
        w * u.1 * (θ.cos ^ 2 + θ.sin ^ 2) := by ring
    rw [hnum, hcs, mul_one, mul_div_cancel_left₀ _ hw]
  · have hnum :
        -(start.1 + w * u.1 * θ.cos - h * u.2 * θ.sin - start.1) * θ.sin +
        (start.2 + w * u.1 * θ.sin + h * u.2 * θ.cos - start.2) * θ.cos =
        h * u.2 * (θ.cos ^ 2 + θ.sin ^ 2) := by ring
    rw [hnum, hcs, mul_one, mul_div_cancel_left₀ _ hh]

private lemma fwdMap_invMap (start : ℝ × ℝ) (θ : Real.Angle) {w h : ℝ} (hw : w ≠ 0) (hh : h ≠ 0)
    (x : ℝ × ℝ) : fwdMap start θ w h (invMap start θ w h x) = x := by
  have hcs : θ.cos ^ 2 + θ.sin ^ 2 = 1 := Real.Angle.cos_sq_add_sin_sq θ
  ext <;> simp only [invMap, fwdMap, rigidMotion, scale]
  · rw [mul_div_cancel₀ _ hw, mul_div_cancel₀ _ hh]
    linear_combination (x.1 - start.1) * hcs
  · rw [mul_div_cancel₀ _ hw, mul_div_cancel₀ _ hh]
    linear_combination (x.2 - start.2) * hcs

private lemma continuous_fwdMap_u (start : ℝ × ℝ) (θ : Real.Angle) (w h : ℝ) :
    Continuous (fwdMap start θ w h) := by
  unfold fwdMap rigidMotion scale
  fun_prop

private lemma continuous_invMap_x (start : ℝ × ℝ) (θ : Real.Angle) (w h : ℝ) :
    Continuous (invMap start θ w h) := by
  unfold invMap
  fun_prop

private lemma mem_openUnitSquare_of_mem_interior (r : Rectangle) (hw : r.width ≠ 0)
    (hh : r.height ≠ 0) {x : ℝ × ℝ} (hx : x ∈ interior r.toSet) :
    invMap r.start r.rotation r.width r.height x ∈ openUnitSquare := by
  set u := invMap r.start r.rotation r.width r.height x
  have hfx : fwdMap r.start r.rotation r.width r.height u = x :=
    fwdMap_invMap r.start r.rotation hw hh x
  have hr_nhds : r.toSet ∈ nhds x := mem_interior_iff_mem_nhds.mp hx
  have hpre : (fwdMap r.start r.rotation r.width r.height) ⁻¹' r.toSet = unitSquare := by
    ext v
    constructor
    · intro hv
      rcases hv with ⟨q, ⟨v', hv', rfl⟩, hq⟩
      have heq : v' = v := by
        have hq' : fwdMap r.start r.rotation r.width r.height v' =
            fwdMap r.start r.rotation r.width r.height v := hq
        have := congrArg (invMap r.start r.rotation r.width r.height) hq'
        simpa only [invMap_fwdMap _ _ hw hh] using this
      exact heq ▸ hv'
    · intro hv
      exact ⟨scale r.width r.height v, ⟨v, hv, rfl⟩, rfl⟩
  have hu_nhds : unitSquare ∈ nhds u := by
    rw [← hpre]
    exact (continuous_fwdMap_u r.start r.rotation r.width r.height).continuousAt.preimage_mem_nhds
      (hfx.symm ▸ hr_nhds)
  rcases Metric.mem_nhds_iff.mp hu_nhds with ⟨ε, hε, hball⟩
  have h1 : 0 < u.1 := by
    have hmem : (u.1 - ε / 2, u.2) ∈ Metric.ball u ε := by
      rw [Metric.mem_ball, Prod.dist_eq]
      simp only [Real.dist_eq, sub_sub_cancel_left, abs_neg, abs_of_pos (half_pos hε),
        sub_self, abs_zero, max_eq_left (le_of_lt (half_pos hε))]
      linarith
    have := (hball hmem).1
    linarith
  have h2 : u.1 < 1 := by
    have hmem : (u.1 + ε / 2, u.2) ∈ Metric.ball u ε := by
      rw [Metric.mem_ball, Prod.dist_eq]
      simp only [Real.dist_eq, add_sub_cancel_left, abs_of_pos (half_pos hε),
        sub_self, abs_zero, max_eq_left (le_of_lt (half_pos hε))]
      linarith
    have := (hball hmem).2.1
    linarith
  have h3 : 0 < u.2 := by
    have hmem : (u.1, u.2 - ε / 2) ∈ Metric.ball u ε := by
      rw [Metric.mem_ball, Prod.dist_eq]
      simp only [Real.dist_eq, sub_self, abs_zero, sub_sub_cancel_left, abs_neg,
        abs_of_pos (half_pos hε), max_eq_right (le_of_lt (half_pos hε))]
      linarith
    have := (hball hmem).2.2.1
    linarith
  have h4 : u.2 < 1 := by
    have hmem : (u.1, u.2 + ε / 2) ∈ Metric.ball u ε := by
      rw [Metric.mem_ball, Prod.dist_eq]
      simp only [Real.dist_eq, sub_self, abs_zero, add_sub_cancel_left,
        abs_of_pos (half_pos hε), max_eq_right (le_of_lt (half_pos hε))]
      linarith
    have := (hball hmem).2.2.2
    linarith
  exact ⟨h1, h2, h3, h4⟩

private lemma mem_interior_of_mem_openUnitSquare (r : Rectangle) (hw : r.width ≠ 0)
    (hh : r.height ≠ 0) {x : ℝ × ℝ}
    (hx : invMap r.start r.rotation r.width r.height x ∈ openUnitSquare) :
    x ∈ interior r.toSet := by
  refine mem_interior.mpr ⟨invMap r.start r.rotation r.width r.height ⁻¹' openUnitSquare, ?_, ?_, hx⟩
  · intro q hq
    have hqu : invMap r.start r.rotation r.width r.height q ∈ unitSquare :=
      ⟨le_of_lt hq.1, le_of_lt hq.2.1, le_of_lt hq.2.2.1, le_of_lt hq.2.2.2⟩
    refine ⟨scale r.width r.height (invMap r.start r.rotation r.width r.height q),
      ⟨_, hqu, rfl⟩, ?_⟩
    exact fwdMap_invMap r.start r.rotation hw hh q
  · exact isOpen_openUnitSquare.preimage (continuous_invMap_x r.start r.rotation r.width r.height)

private lemma start_mem_unitSquare_of_sub {r : Rectangle} (hsub : r.toSet ⊆ unitSquare) :
    r.start ∈ unitSquare := by
  apply hsub
  refine ⟨(0, 0), ⟨(0, 0), ⟨le_refl 0, by norm_num, le_refl 0, by norm_num⟩, ?_⟩, ?_⟩
  · simp [scale]
  · simp [rigidMotion]

end OMA_MO34145_H2

theorem OMA.solution : OMA.R_Mathoverflow34145_rectangles_pack_unit_square_R1.H2 := by
  classical
  open OMA_MO34145_H2 in
  intro hfinite
  choose cN hcN_sub hcN_disj using hfinite
  let zeroIcc : Set.Icc (0 : ℝ) 1 := ⟨0, le_refl 0, by norm_num⟩
  let seq : ℕ → (ℕ → Param) := fun N n =>
    if h : n < N then
      let hs := start_mem_unitSquare_of_sub (hcN_sub N n h)
      ((⟨((cN N).rect n).start.1, hs.1, hs.2.1⟩,
        ⟨((cN N).rect n).start.2, hs.2.2.1, hs.2.2.2⟩),
       ((cN N).rect n).rotation)
    else
      ((zeroIcc, zeroIcc), 0)
  haveI : CompactSpace (Set.Icc (0 : ℝ) 1) := isCompact_iff_compactSpace.mp isCompact_Icc
  haveI : CompactSpace Real.Angle := by
    rw [← isCompact_univ_iff]
    have himg : ((↑) : ℝ → Real.Angle) '' Set.Icc (-Real.pi) Real.pi = Set.univ := by
      ext θ
      simp only [Set.mem_image, Set.mem_Icc, Set.mem_univ, iff_true]
      refine ⟨θ.toReal, ⟨le_of_lt (Real.Angle.neg_pi_lt_toReal θ), Real.Angle.toReal_le_pi θ⟩,
        Real.Angle.coe_toReal θ⟩
    rw [← himg]
    exact isCompact_Icc.image Real.Angle.continuous_coe
  have hne : (Filter.map seq Filter.atTop).NeBot := Filter.map_neBot
  have hmem : Filter.map seq Filter.atTop ≤ Filter.principal (Set.univ : Set (ℕ → Param)) :=
    Filter.le_principal_iff.mpr Filter.univ_mem
  obtain ⟨y, _, hy⟩ := isCompact_univ.exists_clusterPt hmem
  have hfreq : ∀ (U : Set (ℕ → Param)), U ∈ nhds y → ∀ M : ℕ, ∃ N ≥ M, seq N ∈ U := by
    intro U hU M
    have hV : seq '' Set.Ici M ∈ Filter.map seq Filter.atTop := by
      rw [Filter.mem_map]
      exact Filter.mem_of_superset (Filter.Ici_mem_atTop M) (Set.subset_preimage_image seq _)
    have hne' : (U ∩ seq '' Set.Ici M).Nonempty :=
      hy.nonempty_of_mem (Filter.inter_mem (Filter.mem_inf_of_left hU) (Filter.mem_inf_of_right hV))
    rcases hne' with ⟨_, hzU, N, hNM, rfl⟩
    exact ⟨N, hNM, hzU⟩
  let c : Configuration :=
    { rect := fun n =>
        ⟨1 / (n + 1 : ℝ), 1 / (n + 2 : ℝ), ((y n).1.1.1, (y n).1.2.1), (y n).2⟩
      rect_width := fun _ => rfl
      rect_height := fun _ => rfl }
  have hcont_start1 : ∀ n : ℕ, Continuous (fun z : ℕ → Param => (z n).1.1.1) := fun n =>
    continuous_subtype_val.comp (continuous_fst.comp (continuous_fst.comp (continuous_apply n)))
  have hcont_start2 : ∀ n : ℕ, Continuous (fun z : ℕ → Param => (z n).1.2.1) := fun n =>
    continuous_subtype_val.comp (continuous_snd.comp (continuous_fst.comp (continuous_apply n)))
  have hcont_rot : ∀ n : ℕ, Continuous (fun z : ℕ → Param => (z n).2) := fun n =>
    continuous_snd.comp (continuous_apply n)
  refine ⟨c, ?_, ?_⟩
  · intro n p hp
    rcases hp with ⟨q, ⟨u, hu, rfl⟩, rfl⟩
    let evalP : (ℕ → Param) → ℝ × ℝ := fun z =>
      fwdMap ((z n).1.1.1, (z n).1.2.1) (z n).2 (1 / (n + 1 : ℝ)) (1 / (n + 2 : ℝ)) u
    have hcont_eval : Continuous evalP := by
      unfold evalP fwdMap rigidMotion scale
      exact Continuous.prodMk
        (((hcont_start1 n).add (continuous_const.mul (Real.Angle.continuous_cos.comp (hcont_rot n)))).sub
          (continuous_const.mul (Real.Angle.continuous_sin.comp (hcont_rot n))))
        (((hcont_start2 n).add (continuous_const.mul (Real.Angle.continuous_sin.comp (hcont_rot n)))).add
          (continuous_const.mul (Real.Angle.continuous_cos.comp (hcont_rot n))))
    by_contra hnot
    have hopen : IsOpen (evalP ⁻¹' unitSquareᶜ) :=
      isClosed_unitSquare.isOpen_compl.preimage hcont_eval
    obtain ⟨N, hN, hseqN⟩ := hfreq _ (hopen.mem_nhds hnot) (n + 1)
    have hnN : n < N := Nat.lt_of_succ_le hN
    have hmemN : evalP (seq N) ∈ ((cN N).rect n).toSet := by
      refine ⟨scale ((cN N).rect n).width ((cN N).rect n).height u, ⟨u, hu, rfl⟩, ?_⟩
      simp only [evalP, fwdMap, seq, dif_pos hnN, (cN N).rect_width n, (cN N).rect_height n]
    exact hseqN (hcN_sub N n hnN hmemN)
  · intro m n hmn
    rw [Set.eq_empty_iff_forall_notMem]
    intro x ⟨hxm, hxn⟩
    have hwm : (1 / (m + 1 : ℝ)) ≠ 0 := by positivity
    have hhm : (1 / (m + 2 : ℝ)) ≠ 0 := by positivity
    have hwn : (1 / (n + 1 : ℝ)) ≠ 0 := by positivity
    have hhn : (1 / (n + 2 : ℝ)) ≠ 0 := by positivity
    have hinv_m : invMap ((y m).1.1.1, (y m).1.2.1) (y m).2 (1 / (m + 1 : ℝ)) (1 / (m + 2 : ℝ)) x ∈
        openUnitSquare :=
      mem_openUnitSquare_of_mem_interior (c.rect m) hwm hhm hxm
    have hinv_n : invMap ((y n).1.1.1, (y n).1.2.1) (y n).2 (1 / (n + 1 : ℝ)) (1 / (n + 2 : ℝ)) x ∈
        openUnitSquare :=
      mem_openUnitSquare_of_mem_interior (c.rect n) hwn hhn hxn
    let invM : (ℕ → Param) → ℝ × ℝ := fun z =>
      invMap ((z m).1.1.1, (z m).1.2.1) (z m).2 (1 / (m + 1 : ℝ)) (1 / (m + 2 : ℝ)) x
    let invN : (ℕ → Param) → ℝ × ℝ := fun z =>
      invMap ((z n).1.1.1, (z n).1.2.1) (z n).2 (1 / (n + 1 : ℝ)) (1 / (n + 2 : ℝ)) x
    have hcont_inv : ∀ k : ℕ, Continuous (fun z : ℕ → Param =>
        invMap ((z k).1.1.1, (z k).1.2.1) (z k).2 (1 / (k + 1 : ℝ)) (1 / (k + 2 : ℝ)) x) := by
      intro k
      unfold invMap
      exact Continuous.prodMk
        ((((continuous_const.sub (hcont_start1 k)).mul (Real.Angle.continuous_cos.comp (hcont_rot k))).add
          ((continuous_const.sub (hcont_start2 k)).mul (Real.Angle.continuous_sin.comp (hcont_rot k)))).div_const _)
        (((((continuous_const.sub (hcont_start1 k)).neg).mul (Real.Angle.continuous_sin.comp (hcont_rot k))).add
          ((continuous_const.sub (hcont_start2 k)).mul (Real.Angle.continuous_cos.comp (hcont_rot k)))).div_const _)
    have hUm : IsOpen (invM ⁻¹' openUnitSquare) := isOpen_openUnitSquare.preimage (hcont_inv m)
    have hUn : IsOpen (invN ⁻¹' openUnitSquare) := isOpen_openUnitSquare.preimage (hcont_inv n)
    obtain ⟨N, hN, hseqM, hseqN⟩ :=
      hfreq _ ((hUm.inter hUn).mem_nhds ⟨hinv_m, hinv_n⟩) (max m n + 1)
    have hmN : m < N := lt_of_le_of_lt (le_max_left m n) (Nat.lt_of_succ_le hN)
    have hnN : n < N := lt_of_le_of_lt (le_max_right m n) (Nat.lt_of_succ_le hN)
    have hxmN : x ∈ interior ((cN N).rect m).toSet := by
      apply mem_interior_of_mem_openUnitSquare ((cN N).rect m)
      · rw [(cN N).rect_width m]; exact hwm
      · rw [(cN N).rect_height m]; exact hhm
      · rw [Set.mem_preimage] at hseqM
        simpa only [invM, seq, dif_pos hmN, Prod.mk.eta, (cN N).rect_width m, (cN N).rect_height m] using hseqM
    have hxnN : x ∈ interior ((cN N).rect n).toSet := by
      apply mem_interior_of_mem_openUnitSquare ((cN N).rect n)
      · rw [(cN N).rect_width n]; exact hwn
      · rw [(cN N).rect_height n]; exact hhn
      · rw [Set.mem_preimage] at hseqN
        simpa only [invN, seq, dif_pos hnN, Prod.mk.eta, (cN N).rect_width n, (cN N).rect_height n] using hseqN
    have hempty := hcN_disj N m n hmN hnN hmn
    have hxinter : x ∈ interior ((cN N).rect m).toSet ∩ interior ((cN N).rect n).toSet := ⟨hxmN, hxnN⟩
    rw [hempty] at hxinter
    exact hxinter
