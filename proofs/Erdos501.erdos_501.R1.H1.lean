import OMAReductions.R_Erdos501_erdos_501_R1
import Mathlib

-- Step Erdos501.erdos_501.R1.H1: hypothesis H1 of reduction Erdos501.erdos_501.R1

/-!
Bridge from open sets to arbitrary bounded sets. Lebesgue measure on `ℝ` is outer regular, so a
bounded `A x` of outer measure `< 1` lies in an open set of measure `< 1`; intersecting with an
interval `(-R, R)` containing `A x` keeps it open, bounded and of measure `< 1`. The hypothesis
then gives an injective `f` with `f i ∉ U (f j)` for `i ≠ j`, and its range is the required
infinite set, since `A y ⊆ U y`.
-/

theorem OMA.solution : OMA.R_Erdos501_erdos_501_R1.H1 := by
  unfold OMA.R_Erdos501_erdos_501_R1.H1
  intro h A hAb hAm
  have hc : ∀ x, ∃ U : Set ℝ, A x ⊆ U ∧ IsOpen U ∧ ∃ R : ℝ, U ⊆ Set.Ioo (-R) R ∧
      MeasureTheory.volume U < 1 := by
    intro x
    obtain ⟨V, hAV, hVo, hVm⟩ :=
      Set.exists_isOpen_lt_of_lt (μ := MeasureTheory.volume) (A x) 1 (hAm x)
    obtain ⟨r, hr⟩ := (Metric.isBounded_iff_subset_closedBall (0 : ℝ)).mp (hAb x)
    refine ⟨V ∩ Set.Ioo (-(r + 1)) (r + 1), ?_, hVo.inter isOpen_Ioo, r + 1,
      Set.inter_subset_right, lt_of_le_of_lt (MeasureTheory.measure_mono Set.inter_subset_left) hVm⟩
    intro y hy
    refine ⟨hAV hy, ?_⟩
    have hb := hr hy
    rw [Metric.mem_closedBall, Real.dist_eq, sub_zero, abs_le] at hb
    constructor <;> linarith [hb.1, hb.2]
  choose U hAU hUo R hUR hUm using hc
  obtain ⟨f, hf, hfU⟩ := h U R hUo hUR hUm
  refine ⟨Set.range f, Set.infinite_range_of_injective hf, ?_⟩
  rintro _ ⟨i, rfl⟩ _ ⟨j, rfl⟩ hne
  have hij : i ≠ j := fun e => hne (by rw [e])
  exact fun hmem => hfU i j hij (hAU _ hmem)
