import OMAStatements.S_mo_457054
import Mathlib.Analysis.Calculus.Deriv.MeanValue
import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.Analysis.Calculus.Deriv.Inv
import Mathlib.Topology.Instances.Real.Lemmas
import Mathlib.Tactic

open Set Filter
open scoped Topology

namespace D7Feller457054

lemma square_bound {x : ℝ → ℝ}
    (h : ∀ s, 0 ≤ s → HasDerivWithinAt x (-(x s)^3) (Ici 0) s)
    {t : ℝ} (ht : 0 < t) : (x t)^2 ≤ 1 / (2 * t) := by
  have hd : ∀ s ∈ Ici (0 : ℝ),
      HasDerivWithinAt (fun s => (x s)^2) (-2 * (x s)^4) (Ici 0) s := by
    intro s hs
    exact ((h s hs).pow 2).congr_deriv (by ring)
  have hc : ContinuousOn (fun s => (x s)^2) (Ici (0 : ℝ)) :=
    fun s hs => (hd s hs).continuousWithinAt
  have ha : AntitoneOn (fun s => (x s)^2) (Ici (0 : ℝ)) :=
    antitoneOn_of_hasDerivWithinAt_nonpos (f' := fun s => -2 * (x s)^4) (convex_Ici 0) hc
      (fun s hs => (hd s (interior_subset hs)).mono interior_subset)
      (fun s hs => mul_nonpos_of_nonpos_of_nonneg (by norm_num) (by positivity))
  by_cases hwt : (x t)^2 = 0
  · rw [hwt]
    positivity
  have hwt0 : 0 < (x t)^2 := lt_of_le_of_ne (sq_nonneg _) (Ne.symm hwt)
  have hn : ∀ s ∈ Icc (0 : ℝ) t, (x s)^2 ≠ 0 := by
    intro s hs
    have hw := ha hs.1 ht.le hs.2
    nlinarith
  let F : ℝ → ℝ := fun s => ((x s)^2)⁻¹ - 2 * s
  have hF : ∀ s ∈ Icc (0 : ℝ) t, HasDerivWithinAt F 0 (Icc 0 t) s := by
    intro s hs
    have hw := (hd s hs.1).mono (Icc_subset_Ici_self : Icc (0 : ℝ) t ⊆ Ici 0)
    have hf := (hw.inv (hn s hs)).sub ((hasDerivWithinAt_id s (Icc 0 t)).const_mul 2)
    have hxs : x s ≠ 0 := by
      intro hz
      exact hn s hs (by simp [hz])
    exact hf.congr_deriv (by field_simp [hxs]; ring)
  have hFc : ContinuousOn F (Icc (0 : ℝ) t) := fun s hs => (hF s hs).continuousWithinAt
  have hFm : MonotoneOn F (Icc (0 : ℝ) t) :=
    monotoneOn_of_hasDerivWithinAt_nonneg (convex_Icc 0 t) hFc
      (fun s hs => (hF s (interior_subset hs)).mono interior_subset) (fun _ _ => le_rfl)
  have hFa : AntitoneOn F (Icc (0 : ℝ) t) :=
    antitoneOn_of_hasDerivWithinAt_nonpos (convex_Icc 0 t) hFc
      (fun s hs => (hF s (interior_subset hs)).mono interior_subset) (fun _ _ => le_rfl)
  have heq : F t = F 0 :=
    le_antisymm (hFa ⟨le_rfl, ht.le⟩ ⟨ht.le, le_rfl⟩ ht.le)
      (hFm ⟨le_rfl, ht.le⟩ ⟨ht.le, le_rfl⟩ ht.le)
  have hinv0 : (0 : ℝ) ≤ ((x 0)^2)⁻¹ := by positivity
  have hrec : 2 * t ≤ 1 / (x t)^2 := by
    dsimp [F] at heq
    rw [one_div]
    linarith
  have hmul : (2 * t) * (x t)^2 ≤ 1 := (le_div_iff₀ hwt0).mp hrec
  apply (le_div_iff₀ (show (0 : ℝ) < 2 * t by positivity)).2
  nlinarith

lemma bounded_not_vanishing {g : ℝ → ℝ} {R : ℝ} (hR : 0 ≤ R)
    (hg : ∀ x, |g x| ≤ R) :
    ∃ f : ℝ → ℝ, Continuous f ∧ Tendsto f (cocompact ℝ) (nhds 0) ∧
      ¬ Tendsto (fun x => f (g x)) (cocompact ℝ) (nhds 0) := by
  let f : ℝ → ℝ := fun y => max 0 (R + 1 - |y|)
  have hfc : Continuous f := continuous_const.max (continuous_const.sub continuous_abs)
  have hcompact : IsCompact (Icc (-(R+1)) (R+1)) := isCompact_Icc
  have hzero : f =ᶠ[cocompact ℝ] fun _ => 0 := by
    filter_upwards [hcompact.compl_mem_cocompact] with y hy
    have hy' : ¬ (-(R+1) ≤ y ∧ y ≤ R+1) := hy
    have hyor : y < -(R+1) ∨ R+1 < y := by
      simpa only [not_and_or, not_le] using hy'
    have habs : R + 1 ≤ |y| := by
      rcases hyor with hy | hy
      · have := neg_le_abs y
        linarith
      · exact hy.le.trans (le_abs_self y)
    exact max_eq_left (by linarith)
  refine ⟨f, hfc, (tendsto_const_nhds : Tendsto (fun _ : ℝ => (0 : ℝ)) _ _).congr' hzero.symm, ?_⟩
  intro hh
  have hlower : ∀ x, (1 : ℝ) ≤ f (g x) := by
    intro x
    exact le_trans (by have := hg x; linarith) (le_max_right _ _)
  have hfsmall : ∀ᶠ x : ℝ in cocompact ℝ, f (g x) < 1 := (tendsto_order.1 hh).2 1 (by norm_num)
  obtain ⟨x, hx⟩ := hfsmall.exists
  exact (not_lt_of_ge (hlower x)) hx

theorem whole :
    ∀ X : ℝ → ℝ → ℝ, (∀ x, X x 0 = x) →
      (∀ x t, 0 ≤ t → HasDerivWithinAt (X x) (-(X x t) ^ 3) (Ici 0) t) →
        ∀ t : ℝ, 0 < t → ∃ f : ℝ → ℝ, Continuous f ∧
          Tendsto f (cocompact ℝ) (nhds 0) ∧
            ¬ Tendsto (fun x => f (X x t)) (cocompact ℝ) (nhds 0) := by
  intro X _ h t ht
  have hu : 0 ≤ 1 / (2 * t) := by positivity
  apply bounded_not_vanishing (R := 1 + 1 / (2 * t)) (by positivity)
  intro x
  have hw := square_bound (h x) ht
  have hab : |X x t| ≤ 1 + (X x t)^2 := by
    nlinarith [sq_nonneg (|X x t| - 1), sq_abs (X x t)]
  linarith

end D7Feller457054


theorem OMA.solution : type_of% @OMA.S_mo_457054.main := D7Feller457054.whole
