import OMAStatements.S_mo_81933
import Mathlib
import Mathlib.Analysis.Real.Cardinality

namespace Mo81933

open Set TopologicalSpace
noncomputable section

abbrev IX := OMA.S_mo_81933.Interval
abbrev XX := OMA.S_mo_81933.BoundedFuncs

theorem noCountIX : ¬ Countable IX := by
  intro hc
  have hs : (Set.Icc (-1 : ℝ) 1).Countable := Set.countable_coe_iff.mp hc
  have h : (1:ℝ) ≤ -1 := Cardinal.Real.Icc_countable_iff.mp hs
  linarith

theorem finiteDimSep (U : Submodule ℝ XX) (hU : FiniteDimensional ℝ U) :
    IsSeparable (U : Set XX) := by
  have hfg : U.FG := (Submodule.fg_iff_finiteDimensional U).2 hU
  obtain ⟨s, hs_card, hs_span⟩ := hfg.exists_span_finset_card_eq_spanFinrank
  rw [← hs_span]
  apply TopologicalSpace.IsSeparable.span
  exact s.finite_toSet.countable.isSeparable

theorem sepDense (U : ℕ → Submodule ℝ XX)
   (hU : ∀ n, FiniteDimensional ℝ (U n))
   (hD : Dense (⋃ n, (U n : Set XX))) : SeparableSpace XX := by
  apply (hD.isSeparable_iff).mp
  exact TopologicalSpace.IsSeparable.iUnion (fun n => finiteDimSep (U n) (hU n))

theorem noSeparableXX : ¬ SeparableSpace XX := by
  intro hsep
  letI : SeparableSpace XX := hsep
  let a : IX → XX := fun i => lp.single ⊤ i (1 : ℝ)
  have hdist (i j : IX) (hij : i ≠ j) :
      (1:ℝ) ≤ dist (a i) (a j) := by
    have h := lp.norm_apply_le_norm ENNReal.top_ne_zero (a i - a j) i
    have hh : (a i - a j) i = (1:ℝ) := by
      simp [a, lp.single_apply_self, lp.single_apply_ne, hij]
    have h2 : (1:ℝ) ≤ ‖a i - a j‖ := by simpa [hh] using h
    simpa [dist_eq_norm] using h2
  let s : IX → Set XX := fun i => Metric.ball (a i) (1/3 : ℝ)
  have hdisj : Pairwise (Function.onFun Disjoint s) := by
    intro i j hij
    apply Metric.ball_disjoint_ball
    have hd := hdist i j hij
    linarith
  have hc : Countable IX := Pairwise.countable_of_isOpen_disjoint hdisj
    (fun _ => Metric.isOpen_ball)
    (fun i => ⟨a i, Metric.mem_ball_self (by norm_num)⟩)
  exact noCountIX hc

end

end Mo81933

theorem OMA.disproof : ¬ (type_of% @OMA.S_mo_81933.main) := by
  intro claim
  obtain ⟨U, hfin, _hrank, _hnested, hdense, _hmarkov⟩ := claim 1 (by norm_num)
  exact Mo81933.noSeparableXX (Mo81933.sepDense U hfin hdense)
