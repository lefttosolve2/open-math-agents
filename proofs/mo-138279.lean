import OMAStatements.S_mo_138279

open OMA.S_mo_138279 Filter Set
open scoped Topology

private theorem starWellPointed {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {s : Set E} (b : s) (hs : StarConvex ℝ b.val s) : WellPointed b := by
  classical
  intro Z _ f p hf hp hstart
  let T := unitInterval × s
  let time : T → ℝ := fun x => x.1.val
  let distBase : T → ℝ := fun x => ‖x.2.val - b.val‖
  let w : T → ℝ := fun x => max 0 (1 - time x / distBase x)
  have ht : Continuous time := continuous_subtype_val.comp continuous_fst
  have hd : Continuous distBase := ((continuous_subtype_val.comp continuous_snd).sub continuous_const).norm
  have hw₀ (x : T) : 0 ≤ w x := le_max_left _ _
  have hw₁ (x : T) : w x ≤ 1 :=
    max_le zero_le_one (sub_le_self _ (div_nonneg x.1.property.1 (norm_nonneg _)))
  let g : T → s := fun x => ⟨b.val + w x • (x.2.val - b.val), by
    have h := hs x.2.property (sub_nonneg.mpr (hw₁ x)) (hw₀ x)
      (sub_add_cancel (1 : ℝ) (w x))
    convert h using 1 <;> module⟩
  have hg : Continuous g := by
    apply continuous_induced_rng.mpr
    apply continuous_iff_continuousAt.mpr
    intro x
    by_cases h : distBase x = 0
    · have hx : x.2.val = b.val := sub_eq_zero.mp (norm_eq_zero.mp h)
      have hgx : (g x).val = b.val := by simp [g, hx]
      rw [Metric.continuousAt_iff']
      intro ε hε
      have hsmall : ∀ᶠ y in 𝓝 x, distBase y < ε :=
        hd.continuousAt.eventually_lt continuousAt_const (h ▸ hε)
      filter_upwards [hsmall] with y hy
      simp only [Function.comp_apply, hgx, dist_eq_norm]
      change ‖b.val + w y • (y.2.val - b.val) - b.val‖ < ε
      rw [add_sub_cancel_left, norm_smul, Real.norm_eq_abs, abs_of_nonneg (hw₀ y)]
      exact (mul_le_of_le_one_left (norm_nonneg _) (hw₁ y)).trans_lt hy
    · exact continuousAt_const.add ((continuousAt_const.max
        (continuousAt_const.sub (ht.continuousAt.div hd.continuousAt h))).smul
          ((continuous_subtype_val.comp continuous_snd).continuousAt.sub continuousAt_const))
  let r : T → unitInterval := fun x => ⟨max 0 (time x - distBase x), by
    refine ⟨le_max_left _ _, max_le zero_le_one ?_⟩
    exact (sub_le_self _ (norm_nonneg _)).trans x.1.property.2⟩
  have hr : Continuous r := (continuous_const.max (ht.sub hd)).subtype_mk _
  refine ⟨fun x => if time x ≤ distBase x then f (g x) else p (r x), ?_, ?_, ?_⟩
  · apply Continuous.if_le (hf.comp hg) (hp.comp hr) ht hd
    intro x he
    have hrx : r x = 0 := Subtype.ext (by simp [r, he])
    have hgx : g x = b := by
      apply Subtype.ext
      change b.val + w x • (x.2.val - b.val) = b.val
      by_cases h : distBase x = 0
      · have hx : x.2.val = b.val := sub_eq_zero.mp (norm_eq_zero.mp h)
        simp [hx]
      · simp [w, he, div_self h]
    change f (g x) = p (r x)
    rw [hrx, hgx, hstart]
  · intro y
    have hty : time (0, y) = 0 := rfl
    have hy : distBase (0, y) ≥ 0 := norm_nonneg _
    have hgy : g (0, y) = y := Subtype.ext (by simp [g, w, hty])
    change (if time (0, y) ≤ distBase (0, y) then f (g (0, y)) else p (r (0, y))) = f y
    rw [if_pos (hty ▸ hy), hgy]
  · intro t
    have hdb : distBase (t, b) = 0 := by simp [distBase]
    have hrb : r (t, b) = t := Subtype.ext (by simp [r, hdb, time, max_eq_right t.property.1])
    change (if time (t, b) ≤ distBase (t, b) then f (g (t, b)) else p (r (t, b))) = p t
    by_cases ht0 : (t : ℝ) = 0
    · have ht' : t = 0 := Subtype.ext ht0
      have hgb : g (t, b) = b := Subtype.ext (by simp [g])
      rw [if_pos (by change t.val ≤ distBase (t, b); rw [ht0, hdb]), hgb, ht', hstart]
    · rw [if_neg (by
        change ¬ t.val ≤ distBase (t, b)
        rw [hdb]
        exact not_le.mpr (lt_of_le_of_ne t.property.1 (Ne.symm ht0))), hrb]

theorem OMA.solution : type_of% @OMA.S_mo_138279.main := by
  intro X E _ _ _ _ _ s e hs Z _ f p hf hp hstart
  obtain ⟨F, hF, hbase, hpath⟩ := starWellPointed (e OnePoint.infty) hs
    Z (f ∘ e.symm) p (hf.comp e.symm.continuous) hp (by simpa using hstart)
  refine ⟨fun x => F (x.1, e x.2), hF.comp
    (continuous_fst.prodMk (e.continuous.comp continuous_snd)), ?_, hpath⟩
  intro x
  simpa using hbase (e x)
