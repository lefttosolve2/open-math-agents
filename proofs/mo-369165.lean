import OMAStatements.S_mo_369165
import Mathlib
open MeasureTheory Set

theorem OMA.solution : type_of% @OMA.S_mo_369165.main := by
  rintro ⟨g, hg⟩
  haveI : IsFiniteMeasure (volume.restrict (Ioc (0:ℝ) 1)) :=
    isFiniteMeasure_restrict.2 (by simp)
  have hc : Function.Periodic (fun _ : ℝ => (1:ℝ)) 1 := fun _ => rfl
  have hcL : MemLp (fun _ : ℝ => (1:ℝ)) 2 (volume.restrict (Ioc (0:ℝ) 1)) := memLp_const 1
  have hone : ∫ x in Ioc (0:ℝ) 1, (fun _ : ℝ => (1:ℝ)) x = 1 := by simp
  obtain ⟨hint0, heq0⟩ := hg (fun _ => (0:ℝ)) (fun _ => 1) MemLp.zero' hc hcL
  have hgi : Integrable g := by simpa using hint0
  have hI : ∫ x, g x = 1 := by
    rw [hone] at heq0
    simpa using heq0
  have hS : ∀ n : ℤ, ∫ x in Ioc ((0:ℝ) + n) ((0:ℝ) + n + 1), g x = 0 := by
    intro n
    set S := Ioc ((0:ℝ) + n) ((0:ℝ) + n + 1) with hSdef
    have hm : MemLp (S.indicator (fun _ => (-1:ℝ))) 2 volume :=
      memLp_indicator_const 2 measurableSet_Ioc (-1) (Or.inr (by simp [hSdef]))
    obtain ⟨-, h1⟩ := hg _ (fun _ => 1) hm hc hcL
    have e : (fun x => g x * (S.indicator (fun _ => (-1:ℝ)) x + 1)) =
        fun x => g x - S.indicator g x := by
      funext x
      by_cases hx : x ∈ S
      · simp [Set.indicator_of_mem hx]
      · simp [Set.indicator_of_notMem hx]
    rw [e, integral_sub hgi (hgi.indicator measurableSet_Ioc),
      integral_indicator measurableSet_Ioc, hI, hone] at h1
    linarith
  have hsum := hasSum_integral_iUnion (fun n : ℤ => measurableSet_Ioc)
    (pairwise_disjoint_Ioc_add_intCast (a := (0:ℝ))) hgi.integrableOn
  rw [iUnion_Ioc_add_intCast, Measure.restrict_univ] at hsum
  have h0 : HasSum (fun n : ℤ => ∫ x in Ioc ((0:ℝ) + n) ((0:ℝ) + n + 1), g x) 0 := by
    simp only [hS]
    exact hasSum_zero
  have := hsum.unique h0
  rw [hI] at this
  norm_num at this
