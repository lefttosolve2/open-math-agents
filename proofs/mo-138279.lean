import OMAStatements.S_mo_138279
import Mathlib

namespace OMA.X_mo_138279

open OMA.S_mo_138279 Set Filter Topology

variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
variable {s : Set E}

noncomputable def radius (b : s) (q : unitInterval × s) : ℝ := ‖(q.2 : E) - (b : E)‖

lemma radius_continuous (b : s) : Continuous (radius b : unitInterval × s → ℝ) :=
  (continuous_subtype_val.comp continuous_snd |>.sub continuous_const).norm

noncomputable def inward (b : s) (q : unitInterval × s) : E :=
  (b : E) + max 0 (1 - (q.1 : ℝ) / radius b q) • ((q.2 : E) - (b : E))

lemma coefficient_le (b : s) (q : unitInterval × s) :
    max 0 (1 - (q.1 : ℝ) / radius b q) ≤ 1 :=
  max_le zero_le_one (sub_le_self _ (div_nonneg q.1.property.1 (norm_nonneg _)))

lemma inward_dist (b : s) (q : unitInterval × s) :
    ‖inward b q - (b : E)‖ ≤ radius b q := by
  have h : inward b q - (b : E) =
      max 0 (1 - (q.1 : ℝ) / radius b q) • ((q.2 : E) - (b : E)) := by simp [inward]
  rw [h, norm_smul, Real.norm_eq_abs, abs_of_nonneg (le_max_left _ _)]
  exact mul_le_of_le_one_left (norm_nonneg _) (coefficient_le b q)

lemma inward_continuous (b : s) : Continuous (inward b) := by
  apply continuous_iff_continuousAt.mpr
  intro q
  by_cases h : radius b q = 0
  · have hb : inward b q = (b : E) :=
      sub_eq_zero.mp (norm_eq_zero.mp (le_antisymm ((inward_dist b q).trans_eq h) (norm_nonneg _)))
    apply tendsto_iff_norm_sub_tendsto_zero.mpr
    rw [hb]
    have hr := (radius_continuous b).continuousAt (x := q)
    rw [ContinuousAt, h] at hr
    exact squeeze_zero (fun _ => norm_nonneg _) (inward_dist b) hr
  · have ht : Continuous (fun u : unitInterval × s => (u.1 : ℝ)) :=
      continuous_subtype_val.comp continuous_fst
    have hd := ht.continuousAt.div (radius_continuous b).continuousAt h
    exact continuousAt_const.add ((continuousAt_const.max (continuousAt_const.sub hd)).smul
      ((continuous_subtype_val.comp continuous_snd).continuousAt.sub continuousAt_const))

noncomputable def bottom (b : s) (hs : StarConvex ℝ (b : E) s) (q : unitInterval × s) : s :=
  ⟨inward b q, hs.add_smul_sub_mem q.2.property (le_max_left _ _) (coefficient_le b q)⟩

noncomputable def upward (b : s) (q : unitInterval × s) : unitInterval :=
  ⟨max 0 ((q.1 : ℝ) - radius b q), le_max_left _ _,
    max_le zero_le_one ((sub_le_self _ (norm_nonneg _)).trans q.1.property.2)⟩

lemma upward_continuous (b : s) : Continuous (upward b) :=
  (continuous_const.max ((continuous_subtype_val.comp continuous_fst).sub
    (radius_continuous b))).subtype_mk _

lemma bottom_zero (b : s) (hs : StarConvex ℝ (b : E) s) (x : s) : bottom b hs (0, x) = x := by
  apply Subtype.ext
  simp [bottom, inward]

lemma corner (b : s) (hs : StarConvex ℝ (b : E) s) {q : unitInterval × s}
    (hq : (q.1 : ℝ) = radius b q) :
    bottom b hs q = b ∧ upward b q = 0 := by
  constructor
  · apply Subtype.ext
    change inward b q = (b : E)
    by_cases hr : radius b q = 0
    · exact sub_eq_zero.mp (norm_eq_zero.mp (le_antisymm ((inward_dist b q).trans_eq hr) (norm_nonneg _)))
    · simp [inward, hq, hr]
  · apply Subtype.ext
    simp [upward, hq]

lemma extend_at_star {Z : Type} [TopologicalSpace Z] (b : s)
    (hs : StarConvex ℝ (b : E) s) (f : s → Z) (p : unitInterval → Z)
    (hf : Continuous f) (hp : Continuous p) (h₀ : p 0 = f b) :
    ∃ F : unitInterval × s → Z, Continuous F ∧
      (∀ x, F (0, x) = f x) ∧ ∀ t, F (t, b) = p t := by
  classical
  let A : Set (unitInterval × s) := {q | (q.1 : ℝ) ≤ radius b q}
  have ht : Continuous (fun u : unitInterval × s => (u.1 : ℝ)) :=
    continuous_subtype_val.comp continuous_fst
  have hClosed : IsClosed A := isClosed_le ht (radius_continuous b)
  have hcon (q : unitInterval × s) (hq : q ∈ frontier A) : (q.1 : ℝ) = radius b q := by
    have hmem : q ∈ closure A := frontier_subset_closure hq
    rw [hClosed.closure_eq] at hmem
    have hle : (q.1 : ℝ) ≤ radius b q := hmem
    refine hle.eq_of_not_lt fun hlt => hq.2 ?_
    have hOpen : IsOpen {q : unitInterval × s | (q.1 : ℝ) < radius b q} := isOpen_lt ht (radius_continuous b)
    have hsub : {q : unitInterval × s | (q.1 : ℝ) < radius b q} ⊆ A := by
      intro u hu
      change (u.1 : ℝ) ≤ radius b u
      exact le_of_lt (show (u.1 : ℝ) < radius b u from hu)
    exact interior_maximal hsub hOpen hlt
  let F := A.piecewise (f ∘ bottom b hs) (p ∘ upward b)
  refine ⟨F, ?_, ?_, ?_⟩
  · apply Continuous.piecewise _
      (hf.comp ((inward_continuous b).subtype_mk _)) (hp.comp (upward_continuous b))
    intro q hq
    obtain ⟨h₁, h₂⟩ := corner b hs (hcon q hq)
    change f (bottom b hs q) = p (upward b q)
    rw [h₁, h₂, h₀]
  · intro x
    have hz : (0, x) ∈ A := norm_nonneg _
    simp [F, piecewise_eq_of_mem A _ _ hz, bottom_zero]
  · intro t
    have hr : radius b (t, b) = 0 := by simp [radius]
    by_cases ha : (t, b) ∈ A
    · have hle : (t : ℝ) ≤ radius b (t, b) := ha
      have ht₀ : (t : ℝ) = 0 := le_antisymm (hle.trans_eq hr) t.property.1
      have he : t = 0 := Subtype.ext ht₀
      subst t
      simp [F, piecewise_eq_of_mem A _ _ ha, bottom_zero, h₀]
    · have he : upward b (t, b) = t := by
        apply Subtype.ext
        change max 0 ((t : ℝ) - radius b (t, b)) = (t : ℝ)
        rw [hr, sub_zero, max_eq_right t.property.1]
      simp [F, piecewise_eq_of_notMem A _ _ ha, he]

end OMA.X_mo_138279

open OMA.S_mo_138279 OMA.X_mo_138279

theorem OMA.solution : type_of% @OMA.S_mo_138279.main := by
  intro X E _ _ _ _ _ s e hs Z _ f p hf hp h₀
  let b := e OnePoint.infty
  obtain ⟨F, hF, hzero, hpath⟩ := extend_at_star b hs (f ∘ e.symm) p
    (hf.comp e.symm.continuous) hp (by simpa [b] using h₀)
  refine ⟨fun q => F (q.1, e q.2), hF.comp (continuous_fst.prodMk (e.continuous.comp continuous_snd)), ?_, ?_⟩
  · intro x
    simpa using hzero (e x)
  · intro t
    exact hpath t
