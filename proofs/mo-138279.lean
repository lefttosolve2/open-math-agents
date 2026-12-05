import OMAStatements.S_mo_138279
import Mathlib

namespace OMA.P_mo_138279

open OMA.S_mo_138279 Set

/-- A star-convex subset `s` of a real normed space `E` is well-pointed at its star center `b₀`:
given continuous `f : s → Z` and `p : [0, 1] → Z` with `p 0 = f b₀`, the explicit radial
homotopy `F(t, y) = f(b₀ + ((r - t)/r) • (y - b₀))` for `t ≤ r = ‖y - b₀‖` and
`F(t, y) = p(t - r)` for `t ≥ r` is continuous and extends both `f` and `p`. -/
theorem solution : ∀ (X E : Type) [TopologicalSpace X] [T2Space X] [LocallyCompactSpace X]
    [NormedAddCommGroup E] [NormedSpace ℝ E]
    (s : Set E) (e : OnePoint X ≃ₜ s),
    StarConvex ℝ (e OnePoint.infty).val s → WellPointed (OnePoint.infty : OnePoint X) := by
  intro X E _ _ _ _ _ s e hstar Z _ f p hf hp hp0
  let b₀ : s := e OnePoint.infty
  let f' : s → Z := f ∘ e.symm
  have hf'_cont : Continuous f' := hf.comp e.symm.continuous
  have hp0' : p 0 = f' b₀ := by
    dsimp only [f', b₀, Function.comp_apply]
    rw [e.symm_apply_apply]
    exact hp0
  -- Define the radial contraction map `ray : unitInterval × s → s` for `t ≤ ‖y - b₀‖`.
  let r : s → ℝ := fun y => ‖y.val - b₀.val‖
  have hr_cont : Continuous r := by
    dsimp only [r]
    exact (continuous_subtype_val.sub continuous_const).norm
  have hray_mem : ∀ q : unitInterval × s,
      (if (q.1 : ℝ) < r q.2 then
        b₀.val + ((r q.2 - (q.1 : ℝ)) / r q.2) • (q.2.val - b₀.val)
      else b₀.val) ∈ s := by
    intro q
    split_ifs with hlt
    · have hr_pos : 0 < r q.2 := lt_of_le_of_lt q.1.property.1 hlt
      let α : ℝ := (r q.2 - (q.1 : ℝ)) / r q.2
      have hα0 : 0 ≤ α := div_nonneg (by linarith) (le_of_lt hr_pos)
      have hα1 : α ≤ 1 := (div_le_one hr_pos).mpr (by linarith [q.1.property.1])
      have hconv : (1 - α) • b₀.val + α • q.2.val = b₀.val + α • (q.2.val - b₀.val) := by
        rw [sub_smul, one_smul, smul_sub]; abel
      rw [← hconv]
      exact hstar q.2.property (by linarith) hα0 (by ring)
    · exact b₀.property
  let ray : unitInterval × s → s := fun q =>
    ⟨if (q.1 : ℝ) < r q.2 then
      b₀.val + ((r q.2 - (q.1 : ℝ)) / r q.2) • (q.2.val - b₀.val)
    else b₀.val, hray_mem q⟩
  -- Prove `ray` is continuous everywhere on `unitInterval × s`!
  have hray_cont : Continuous ray := by
    refine Continuous.subtype_mk ?_ hray_mem
    rw [continuous_iff_continuousAt]
    intro ⟨t, y⟩
    by_cases hy0 : r y = 0
    · -- At `y = b₀`, `‖ray(t', y') - b₀‖ ≤ ‖y' - b₀‖ → 0`!
      have hy_eq : y.val = b₀.val := sub_eq_zero.mp (norm_eq_zero.mp hy0)
      have hval : (if (t : ℝ) < r y then
          b₀.val + ((r y - (t : ℝ)) / r y) • (y.val - b₀.val)
        else b₀.val) = b₀.val := by
        rw [if_neg (by linarith [t.property.1])]
      rw [Metric.continuousAt_iff]
      intro ε hε
      -- Since `y' ↦ r y'` is continuous and `r y = 0`, near `(t, y)` we have `r y' < ε`.
      have hnhds : {q : unitInterval × s | r q.2 < ε} ∈ nhds (t, y) := by
        have hopen : IsOpen {q : unitInterval × s | r q.2 < ε} :=
          isOpen_lt (hr_cont.comp continuous_snd) continuous_const
        exact hopen.mem_nhds (by simpa [hy0] using hε)
      rw [Metric.mem_nhds_iff] at hnhds
      obtain ⟨δ, hδ, hsub⟩ := hnhds
      refine ⟨δ, hδ, fun q hq => ?_⟩
      have hrq : r q.2 < ε := hsub hq
      rw [hval, dist_eq_norm]
      split_ifs with hlt
      · rw [add_sub_cancel_left, norm_smul, Real.norm_eq_abs]
        have hr_pos : 0 < r q.2 := lt_of_le_of_lt q.1.property.1 hlt
        have hα0 : 0 ≤ (r q.2 - (q.1 : ℝ)) / r q.2 := div_nonneg (by linarith) (le_of_lt hr_pos)
        rw [abs_of_nonneg hα0]
        have hmul : (r q.2 - (q.1 : ℝ)) / r q.2 * r q.2 = r q.2 - (q.1 : ℝ) :=
          div_mul_cancel₀ _ (ne_of_gt hr_pos)
        change (r q.2 - (q.1 : ℝ)) / r q.2 * r q.2 < ε
        rw [hmul]
        linarith [q.1.property.1]
      · rw [sub_self, norm_zero]
        exact hε
    · -- Away from `y = b₀`, `r y > 0`, so `ray(t', y') = b₀ + max(0, (r y' - t') / r y') • (y' - b₀)` locally!
      have hr_pos : 0 < r y := lt_of_le_of_ne (norm_nonneg _) (Ne.symm hy0)
      let g : unitInterval × s → E := fun q =>
        b₀.val + max 0 ((r q.2 - (q.1 : ℝ)) / r q.2) • (q.2.val - b₀.val)
      have hg_cont : ContinuousAt g (t, y) := by
        dsimp only [g]
        have h1 : ContinuousAt (fun q : unitInterval × s => (r q.2 - (q.1 : ℝ)) / r q.2) (t, y) :=
          ((hr_cont.comp continuous_snd).sub (continuous_subtype_val.comp continuous_fst)).continuousAt.div
            (hr_cont.comp continuous_snd).continuousAt (ne_of_gt hr_pos)
        have h2 : ContinuousAt (fun q : unitInterval × s => max 0 ((r q.2 - (q.1 : ℝ)) / r q.2)) (t, y) :=
          continuousAt_const.max h1
        have h3 : ContinuousAt (fun q : unitInterval × s => q.2.val - b₀.val) (t, y) :=
          ((continuous_subtype_val.comp continuous_snd).sub continuous_const).continuousAt
        exact continuousAt_const.add (h2.smul h3)
      have hagree : (fun q : unitInterval × s =>
          if (q.1 : ℝ) < r q.2 then
            b₀.val + ((r q.2 - (q.1 : ℝ)) / r q.2) • (q.2.val - b₀.val)
          else b₀.val) =ᶠ[nhds (t, y)] g := by
        have hopen : IsOpen {q : unitInterval × s | 0 < r q.2} :=
          isOpen_lt continuous_const (hr_cont.comp continuous_snd)
        filter_upwards [hopen.mem_nhds hr_pos] with q hq
        dsimp only [g]
        split_ifs with hlt
        · rw [max_eq_right (div_nonneg (by linarith) (le_of_lt hq))]
        · have hle : (r q.2 - (q.1 : ℝ)) / r q.2 ≤ 0 :=
            div_nonpos_of_nonpos_of_nonneg (by linarith) (le_of_lt hq)
          rw [max_eq_left hle, zero_smul, add_zero]
      exact hg_cont.congr hagree.symm
  -- Define the clamped time `clampTime (t, y) = max 0 (t - r y) ∈ [0, 1]`.
  let clampTime : unitInterval × s → unitInterval := fun q =>
    ⟨max 0 ((q.1 : ℝ) - r q.2), le_max_left _ _,
      max_le zero_le_one (by linarith [q.1.property.2, norm_nonneg (q.2.val - b₀.val)])⟩
  have hclamp_cont : Continuous clampTime := by
    refine Continuous.subtype_mk ?_ _
    exact continuous_const.max ((continuous_subtype_val.comp continuous_fst).sub (hr_cont.comp continuous_snd))
  -- Assemble `F' : unitInterval × s → Z` by gluing on the two closed sets `{t ≤ r y}` and `{r y ≤ t}`.
  let A : Set (unitInterval × s) := {q | (q.1 : ℝ) ≤ r q.2}
  let B : Set (unitInterval × s) := {q | r q.2 ≤ (q.1 : ℝ)}
  have hA_closed : IsClosed A :=
    isClosed_le (continuous_subtype_val.comp continuous_fst) (hr_cont.comp continuous_snd)
  have hB_closed : IsClosed B :=
    isClosed_le (hr_cont.comp continuous_snd) (continuous_subtype_val.comp continuous_fst)
  have hAB_cover : A ∪ B = univ := by
    ext q; simp only [A, B, mem_union, mem_setOf_eq, mem_univ, iff_true]
    exact le_total _ _
  let F' : unitInterval × s → Z := fun q =>
    if (q.1 : ℝ) ≤ r q.2 then f' (ray q) else p (clampTime q)
  have hF'_cont : Continuous F' := by
    have hF'_A : ContinuousOn F' A := by
      refine (hf'_cont.comp hray_cont).continuousOn.congr fun q hq => ?_
      dsimp only [F', Function.comp_apply]
      rw [if_pos (show (q.1 : ℝ) ≤ r q.2 from hq)]
    have hF'_B : ContinuousOn F' B := by
      refine (hp.comp hclamp_cont).continuousOn.congr fun q hq => ?_
      dsimp only [F', Function.comp_apply]
      by_cases hle : (q.1 : ℝ) ≤ r q.2
      · rw [if_pos hle]
        have heq : (q.1 : ℝ) = r q.2 := le_antisymm hle hq
        have hray_b : ray q = b₀ := Subtype.ext (by
          dsimp only [ray]; rw [if_neg (by linarith)])
        have hcl_0 : clampTime q = 0 := Subtype.ext (by
          dsimp only [clampTime]; rw [heq, sub_self, max_self]; rfl)
        rw [hray_b, hcl_0, hp0']
      · rw [if_neg hle]
    rw [← continuousOn_univ, ← hAB_cover]
    exact hF'_A.union_of_isClosed hF'_B hA_closed hB_closed
  -- Pull back `F'` along `(id, e) : unitInterval × OnePoint X → unitInterval × s`.
  refine ⟨fun q => F' (q.1, e q.2),
    hF'_cont.comp (continuous_fst.prodMk (e.continuous.comp continuous_snd)), ?_, ?_⟩
  · intro y
    dsimp only [F']
    have h0le : ((0 : unitInterval) : ℝ) ≤ r (e y) := norm_nonneg _
    rw [if_pos h0le]
    have hray0 : ray (0, e y) = e y := by
      apply Subtype.ext
      dsimp only [ray]
      change (if (0 : ℝ) < r (e y) then
        b₀.val + ((r (e y) - 0) / r (e y)) • ((e y).val - b₀.val) else b₀.val) = (e y).val
      by_cases hpos : (0 : ℝ) < r (e y)
      · rw [if_pos hpos]
        simp [div_self (ne_of_gt hpos)]
      · rw [if_neg hpos]
        have hr0 : r (e y) = 0 := le_antisymm (not_lt.mp hpos) (norm_nonneg _)
        exact (sub_eq_zero.mp (norm_eq_zero.mp hr0)).symm
    rw [hray0]
    dsimp only [f', Function.comp_apply]
    rw [e.symm_apply_apply]
  · intro t
    dsimp only [F']
    have hrb : r (e OnePoint.infty) = 0 := by
      change ‖b₀.val - b₀.val‖ = 0; simp
    by_cases ht0 : (t : ℝ) ≤ 0
    · have ht_eq : t = 0 := Subtype.ext (le_antisymm ht0 t.property.1)
      rw [if_pos (by linarith [hrb])]
      have hray_b : ray (t, e OnePoint.infty) = b₀ := Subtype.ext (by
        dsimp only [ray]; rw [if_neg (by linarith [hrb, t.property.1])])
      rw [hray_b, ht_eq, hp0']
    · rw [if_neg (by linarith [hrb])]
      have hcl : clampTime (t, e OnePoint.infty) = t := Subtype.ext (by
        dsimp only [clampTime]
        rw [hrb, sub_zero, max_eq_right t.property.1])
      rw [hcl]

end OMA.P_mo_138279

theorem OMA.solution : type_of% @OMA.S_mo_138279.main :=
  OMA.P_mo_138279.solution
