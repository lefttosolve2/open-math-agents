import OMAStatements.S_mo_476803
import Mathlib
open MeasureTheory Metric Set
open OMA.S_mo_476803
theorem OMA.solution : type_of% @OMA.S_mo_476803.main := by
  classical
  intro n hn E _ _ _ hE C hC hk
  letI : MeasurableSpace E := borel E
  letI : BorelSpace E := ⟨rfl⟩
  let μ : Measure E := Measure.addHaar
  obtain ⟨S, hS, hcov⟩ := hk 0 1 one_pos
  have hfinite : μ (⋃ s ∈ S, closedBall s 1) ≠ ⊤ := by
    apply ne_top_of_le_ne_top _ (measure_biUnion_finset_le S _)
    exact ENNReal.sum_ne_top.mpr (fun i _ => (isCompact_closedBall i 1).measure_ne_top)
  have h := (measureReal_mono (μ := μ) hcov hfinite).trans (measureReal_biUnion_finset_le S _)
  simp only [mul_one, Measure.addHaar_real_closedBall μ _ (by norm_num : (0:ℝ) ≤ 2), Measure.addHaar_real_closedBall μ _ zero_le_one, one_pow, one_mul, Finset.sum_const, nsmul_eq_mul, hE] at h
  have hp : 0 < μ.real (ball (0:E) 1) := by
    apply ENNReal.toReal_pos
    · exact (measure_ball_pos μ _ one_pos).ne'
    · exact measure_ball_ne_top
  have hcard : 2 ^ n ≤ S.card := by exact_mod_cast (le_of_mul_le_mul_right h hp)
  intro x r hr
  let f (b : Fin n → Bool) (i : Fin n) := if b i then x i + r else x i - r
  refine ⟨Finset.univ.image f, Finset.card_image_le.trans ?_, ?_⟩
  · simpa using hcard.trans hS
  · intro y hy
    have hy' := (dist_pi_le_iff (by positivity : 0 ≤ 2*r)).mp hy
    let b (i : Fin n) : Bool := decide (x i ≤ y i)
    refine mem_iUnion₂.mpr ⟨f b, Finset.mem_image.mpr ⟨b, Finset.mem_univ _, rfl⟩, ?_⟩
    apply (dist_pi_le_iff hr.le).mpr
    intro i
    have hi := hy' i
    rw [Real.dist_eq, abs_le] at hi
    rw [Real.dist_eq, abs_le]
    by_cases hh : x i ≤ y i <;> simp [f, b, hh] <;> (try constructor) <;> linarith [hi.1, hi.2]