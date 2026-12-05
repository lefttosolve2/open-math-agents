import OMAStatements.S_mo_138279

/-!
# Proof that star-convex one-point compactifications are well-pointed (`mo-138279`)

Given a homeomorphism `e : OnePoint X ≃ₜ s` onto a subset `s` of a normed space
`E` that is star-convex around `b₀ = (e OnePoint.infty).val`, we construct an
explicit continuous retraction of `[0, 1] × OnePoint X` onto
`([0, 1] × {OnePoint.infty}) ∪ ({0} × OnePoint X)` by comparing `t` with
`‖(e y).val - b₀‖`, and glue `f ∘ r₂` with `p ∘ r₁` via `Continuous.if_le`.
-/

namespace OMA.P_mo_138279

open TopologicalSpace unitInterval
open scoped Classical

private lemma star_mem {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {b₀ : E} {s : Set E} (hs : StarConvex ℝ b₀ s) {y : E} (hy : y ∈ s)
    {α : ℝ} (h0 : 0 ≤ α) (h1 : α ≤ 1) :
    b₀ + α • (y - b₀) ∈ s := by
  have h := hs hy (sub_nonneg.mpr h1) h0 (sub_add_cancel 1 α)
  convert h using 1
  module

private lemma solve_main :
    ∀ (X E : Type) [TopologicalSpace X] [T2Space X] [LocallyCompactSpace X]
      [NormedAddCommGroup E] [NormedSpace ℝ E]
      (s : Set E) (e : OnePoint X ≃ₜ s),
      StarConvex ℝ (e OnePoint.infty).val s →
      OMA.S_mo_138279.WellPointed (OnePoint.infty : OnePoint X) := by
  intro X E _ _ _ _ _ s e hs Z _ f p hf hp hp0
  let b : OnePoint X := OnePoint.infty
  let b₀ : E := (e b).val
  let u : OnePoint X → E := fun y => (e y).val - b₀
  have hu_cont : Continuous u := (continuous_subtype_val.comp e.continuous).sub continuous_const
  have hu_b : u b = 0 := sub_self _
  let α : unitInterval × OnePoint X → ℝ :=
    fun q => if u q.2 = 0 then 0 else max 0 (1 - (q.1 : ℝ) / ‖u q.2‖)
  have hα_nonneg : ∀ q, 0 ≤ α q := by
    intro q
    dsimp only [α]
    split_ifs
    · exact le_rfl
    · exact le_max_left _ _
  have hα_le_one : ∀ q, α q ≤ 1 := by
    intro q
    dsimp only [α]
    split_ifs
    · exact zero_le_one
    · refine max_le zero_le_one ?_
      have hdiv : 0 ≤ (q.1 : ℝ) / ‖u q.2‖ :=
        div_nonneg q.1.2.1 (norm_nonneg _)
      linarith
  let w : unitInterval × OnePoint X → E := fun q => b₀ + α q • u q.2
  have hw_mem : ∀ q, w q ∈ s := fun q =>
    star_mem hs (e q.2).2 (hα_nonneg q) (hα_le_one q)
  have hw_cont : Continuous w := by
    rw [continuous_iff_continuousAt]
    intro q₀
    by_cases h0 : u q₀.2 = 0
    · rw [ContinuousAt, Metric.tendsto_nhds]
      intro δ hδ
      have hu_at : ContinuousAt (fun q : unitInterval × OnePoint X => ‖u q.2‖) q₀ :=
        (hu_cont.comp continuous_snd).norm.continuousAt
      have hmem : ∀ᶠ q in nhds q₀, ‖u q.2‖ < δ := by
        have hlt : ‖u q₀.2‖ < δ := by simpa [h0] using hδ
        exact hu_at.eventually (isOpen_Iio.mem_nhds hlt)
      filter_upwards [hmem] with q hq
      have hw0 : w q₀ = b₀ := by simp [w, h0]
      rw [hw0, dist_eq_norm]
      have hsub : w q - b₀ = α q • u q.2 := by simp [w]
      rw [hsub, norm_smul, Real.norm_of_nonneg (hα_nonneg q)]
      calc
        α q * ‖u q.2‖ ≤ 1 * ‖u q.2‖ :=
          mul_le_mul_of_nonneg_right (hα_le_one q) (norm_nonneg _)
        _ = ‖u q.2‖ := one_mul _
        _ < δ := hq
    · let U : Set (unitInterval × OnePoint X) := {q | u q.2 ≠ 0}
      have hU_open : IsOpen U := isOpen_ne.preimage (hu_cont.comp continuous_snd)
      have hU_mem : q₀ ∈ U := h0
      let w' : unitInterval × OnePoint X → E :=
        fun q => b₀ + max 0 (1 - (q.1 : ℝ) / ‖u q.2‖) • u q.2
      have hw'_on : ContinuousOn w' U := by
        refine continuousOn_const.add (ContinuousOn.smul ?_ (hu_cont.comp continuous_snd).continuousOn)
        have hdiv : ContinuousOn (fun q : unitInterval × OnePoint X => 1 - (q.1 : ℝ) / ‖u q.2‖) U := by
          refine continuousOn_const.sub ?_
          refine ContinuousOn.div (continuous_subtype_val.comp continuous_fst).continuousOn
            (hu_cont.comp continuous_snd).norm.continuousOn ?_
          intro q hq
          exact norm_ne_zero_iff.mpr hq
        exact (continuous_fst.max continuous_snd).comp_continuousOn (continuousOn_const.prodMk hdiv)
      have hw_eq : Set.EqOn w w' U := by
        intro q hq
        simp only [w, w', α]
        rw [if_neg hq]
      exact (hw'_on.congr hw_eq).continuousAt (hU_open.mem_nhds hU_mem)
  let r₁ : unitInterval × OnePoint X → unitInterval := fun q =>
    ⟨max 0 ((q.1 : ℝ) - ‖u q.2‖), by
      refine ⟨le_max_left _ _, max_le zero_le_one ?_⟩
      linarith [q.1.2.2, norm_nonneg (u q.2)]⟩
  have hr₁_cont : Continuous r₁ :=
    Continuous.subtype_mk
      (continuous_const.max ((continuous_subtype_val.comp continuous_fst).sub
        (hu_cont.comp continuous_snd).norm)) _
  let r₂ : unitInterval × OnePoint X → OnePoint X := fun q => e.symm ⟨w q, hw_mem q⟩
  have hr₂_cont : Continuous r₂ :=
    e.symm.continuous.comp (Continuous.subtype_mk hw_cont _)
  let F : unitInterval × OnePoint X → Z :=
    fun q => if (q.1 : ℝ) ≤ ‖u q.2‖ then f (r₂ q) else p (r₁ q)
  refine ⟨F, ?_, ?_, ?_⟩
  · refine Continuous.if_le (hf.comp hr₂_cont) (hp.comp hr₁_cont)
      (continuous_subtype_val.comp continuous_fst) (hu_cont.comp continuous_snd).norm ?_
    intro q hq
    have hr₁0 : r₁ q = 0 := by
      ext
      simp [r₁, hq]
    have hr₂b : r₂ q = b := by
      apply e.injective
      ext
      by_cases hu0 : u q.2 = 0
      · simp [r₂, w, α, hu0, b₀]
      · have hnorm : ‖u q.2‖ ≠ 0 := norm_ne_zero_iff.mpr hu0
        have hdiv : (q.1 : ℝ) / ‖u q.2‖ = 1 := by
          rw [hq, div_self hnorm]
        simp [r₂, w, α, hu0, hdiv, b₀]
    rw [hr₁0, hr₂b, hp0]
  · intro y
    have hle : ((0 : unitInterval) : ℝ) ≤ ‖u y‖ := by
      simp [norm_nonneg]
    simp only [F, hle, ↓reduceIte]
    congr 1
    apply e.injective
    ext
    by_cases hy : u y = 0
    · have hey : (e y).val = b₀ := sub_eq_zero.mp hy
      simp [r₂, w, α, hy, hey, b₀]
    · simp [r₂, w, α, hy, u, b₀]
  · intro t
    have hu0 : ‖u OnePoint.infty‖ = 0 := by
      change ‖u b‖ = 0
      simp [hu_b]
    dsimp only [F]
    split_ifs with hle
    · have hle0 : (t : ℝ) ≤ 0 := by simpa [hu0] using hle
      have ht0 : t = 0 := Subtype.ext (le_antisymm hle0 t.2.1)
      subst ht0
      have hr₂b : r₂ (0, OnePoint.infty) = OnePoint.infty := by
        apply e.injective
        ext
        simp [r₂, w, α, b, hu_b, b₀]
      rw [hr₂b, hp0]
    · have hr₁t : r₁ (t, OnePoint.infty) = t := by
        ext
        simp [r₁, hu0, t.2.1]
      rw [hr₁t]

end OMA.P_mo_138279

theorem OMA.solution : type_of% @OMA.S_mo_138279.main :=
  OMA.P_mo_138279.solve_main
