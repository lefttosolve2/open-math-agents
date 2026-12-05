import OMAStatements.S_mo_401805
import Mathlib

/-!
The statement is false. A proper map is closed, so the range of `suppMap s` is closed in `U`.
Since `s` is locally constant with `s 0 = 1`, `s = 1` on all rationals of `U` near `0`, so every
real point of `U` near `0` (in particular an irrational one) lies in the closure of that range.
Closedness then puts an irrational number in the range, which consists of rationals.
-/

theorem OMA.disproof : ¬ (type_of% @OMA.S_mo_401805.main) := by
  rintro ⟨U, hU, h0, s, hprop, hs1⟩
  have hclosed : IsClosed (Set.range (OMA.S_mo_401805.suppMap s)) :=
    hprop.isClosedMap.isClosed_range
  have hfib : IsOpen {q : OMA.S_mo_401805.Dom U | s q = 1} := s.isLocallyConstant.isOpen_fiber 1
  let z : OMA.S_mo_401805.Dom U := ⟨0, by rw [Rat.cast_zero]; exact h0⟩
  have hz : z ∈ {q : OMA.S_mo_401805.Dom U | s q = 1} := hs1
  obtain ⟨ε, hε, hball⟩ := Metric.isOpen_iff.mp hfib z hz
  obtain ⟨δ, hδ, hδU⟩ := Metric.isOpen_iff.mp hU 0 h0
  have hη : 0 < min ε δ := lt_min hε hδ
  obtain ⟨x, hirr, hx⟩ :=
    dense_irrational.exists_mem_open Metric.isOpen_ball ⟨0, Metric.mem_ball_self hη⟩
  rw [Metric.mem_ball, Real.dist_eq, sub_zero] at hx
  have hxa := abs_lt.mp hx
  have hxU : x ∈ U := by
    apply hδU
    rw [Metric.mem_ball, Real.dist_eq, sub_zero, abs_lt]
    constructor <;> linarith [min_le_right ε δ]
  have hcl : (⟨x, hxU⟩ : U) ∈ closure (Set.range (OMA.S_mo_401805.suppMap s)) := by
    rw [Metric.mem_closure_iff]
    intro r hr
    have ht : 0 < min r (min ε δ - |x|) := lt_min hr (by linarith)
    obtain ⟨q, hq1, hq2⟩ := exists_rat_btwn (lt_add_of_pos_right x ht)
    have h1 := min_le_left r (min ε δ - |x|)
    have h2 := min_le_right r (min ε δ - |x|)
    have h3 := le_abs_self x
    have h4 := neg_abs_le x
    have h5 := min_le_left ε δ
    have h6 := min_le_right ε δ
    have hqU : ((q : ℚ) : ℝ) ∈ U := by
      apply hδU
      rw [Metric.mem_ball, Real.dist_eq, sub_zero, abs_lt]
      constructor <;> linarith
    have hsq : s ⟨q, hqU⟩ ≠ 0 := by
      have hmem : (⟨q, hqU⟩ : OMA.S_mo_401805.Dom U) ∈ Metric.ball z ε := by
        rw [Metric.mem_ball, Subtype.dist_eq, Rat.dist_eq]
        show |((q : ℚ) : ℝ) - ((0 : ℚ) : ℝ)| < ε
        rw [Rat.cast_zero, sub_zero, abs_lt]
        constructor <;> linarith
      have hs : s ⟨q, hqU⟩ = 1 := hball hmem
      rw [hs]
      exact one_ne_zero
    refine ⟨OMA.S_mo_401805.suppMap s ⟨⟨q, hqU⟩, hsq⟩, ⟨_, rfl⟩, ?_⟩
    show dist (⟨x, hxU⟩ : U) (⟨(q : ℝ), hqU⟩ : U) < r
    rw [Subtype.dist_eq, Real.dist_eq, abs_lt]
    constructor <;> linarith
  obtain ⟨y, hy⟩ := hclosed.closure_subset hcl
  exact (hirr : x ∉ Set.range ((↑) : ℚ → ℝ)) ⟨y.val.val, congrArg Subtype.val hy⟩
