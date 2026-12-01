import OMAStatements.S_mo_255707
import Mathlib

open OMA.S_mo_255707 MeasureTheory Filter Set
open scoped ContDiff Topology

private abbrev X := Fin 1 → ℝ

private lemma mpZero (f : X → ℝ) : multiPartial 0 f = f := by rfl

private lemma orderZero : multiOrder (0 : Fin 1 → ℕ) = 0 := by simp [multiOrder]

theorem OMA.disproof : ¬ (type_of% @OMA.S_mo_255707.main) := by
  classical
  intro h
  let B := Metric.closedBall (0 : X) 1
  have hB : IsCompact B := isCompact_closedBall _ _
  have hBpos : 0 < volume B := Metric.measure_closedBall_pos volume _ (by norm_num)
  obtain ⟨s, hs, hd⟩ := TopologicalSpace.exists_countable_dense X
  obtain ⟨V, hsub, hV, hlt⟩ := s.exists_isOpen_lt_of_lt (volume B) (by rwa [hs.measure_zero volume])
  let K := B \ V
  have hK : IsCompact K := hB.diff hV
  have hKpos : volume K ≠ 0 := by
    intro hz
    have hh : B ⊆ K ∪ V := by dsimp [K]; grind
    have := (measure_mono (μ := volume) hh).trans (measure_union_le K V)
    rw [hz, zero_add] at this
    exact hlt.not_ge this
  obtain ⟨a, ha, hsm, _⟩ := hV.exists_contDiff_support_eq (n := ⊤)
  let u : X → ℝ := K.indicator (fun _ => 1)
  have hw : IsWkpLoc univ 0 1 u (fun _ => u) := by
    refine ⟨rfl, fun β hb => ?_⟩
    have he : β = 0 := by
      funext i
      fin_cases i
      simpa [multiOrder, Fin.sum_univ_one] using hb
    subst β
    constructor
    · intro T hT _
      have hi : Integrable u := (integrableOn_const hK.measure_lt_top.ne).integrable_indicator hK.measurableSet
      simpa using hi.abs.integrableOn (s := T)
    · intro φ _
      simp [mpZero, orderZero]
  have hdist : ∀ φ : X → ℝ, IsTestFun univ φ → ∫ x, u x * applyPDOTranspose {0} (fun _ => a) φ x = 0 := by
    intro φ _
    apply integral_eq_zero_of_ae
    apply Eventually.of_forall
    intro x
    by_cases hx : x ∈ K
    · have hn : x ∉ Function.support a := by rw [ha]; exact hx.2
      have hz : a x = 0 := not_not.mp hn
      simp [applyPDOTranspose, orderZero, mpZero, hz]
    · simp [u, hx, applyPDOTranspose]
  obtain ⟨q, hq, hL, hc⟩ := h 1 le_rfl univ isOpen_univ {0} (fun _ => a) (fun _ _ => hsm.contDiffOn) 0 1 le_rfl u (fun _ => u) hw hdist
  have hzero (j : ℕ) (x : X) : q j x = 0 := by
    have he : EqOn (q j) (fun _ => 0) V := by
      intro y hy
      have hn : a y ≠ 0 := show y ∈ Function.support a from ha.symm ▸ hy
      have hh := hL j y (mem_univ y)
      simpa [applyPDO, mpZero, hn] using hh
    exact he.closure (contDiffOn_univ.mp (hq j)).continuous continuous_const ((hd.mono hsub) x)
  have hh := hc K hK (subset_univ _) 0 (by simp [orderZero])
  have he (j : ℕ) : (∫ x in K, |multiPartial 0 (q j) x - u x| ^ (1 : ℝ)) = volume.real K := by
    calc
      _ = ∫ _ : X in K, (1 : ℝ) := setIntegral_congr_fun hK.measurableSet (fun x hx => by simp [mpZero, hzero, u, hx])
      _ = _ := by simp
  simp only [he] at hh
  have hz : volume.real K = 0 := tendsto_nhds_unique tendsto_const_nhds hh
  exact hKpos ((measureReal_eq_zero_iff hK.measure_lt_top.ne).mp hz)
