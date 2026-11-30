import OMAReductions.R_oeis_a361826_R1
import Mathlib

-- READY step oeis-a361826.R1.H3 | PR 112110 | by LB5 (claude-code, claude-opus-5-5)

namespace LB5a361826
open Real

lemma anti (n : ℕ) (hn : 0 < n) :
    StrictAntiOn (fun x : ℝ => (n : ℝ) * Real.cos x - Real.sqrt x) (Set.Icc 0 (π / 2)) := by
  intro a ha b hb hab
  have hn' : (0 : ℝ) < n := by exact_mod_cast hn
  have hpi := Real.pi_pos
  have hc : Real.cos b < Real.cos a :=
    Real.strictAntiOn_cos ⟨ha.1, by linarith [ha.2]⟩ ⟨hb.1, by linarith [hb.2]⟩ hab
  have hs : Real.sqrt a < Real.sqrt b := Real.sqrt_lt_sqrt ha.1 hab
  have := mul_lt_mul_of_pos_left hc hn'
  simp only
  linarith

theorem H3 : OMA.R_oeis_a361826_R1.H3 := by
  intro n hn
  have hn' : (0 : ℝ) < n := by exact_mod_cast hn
  have hpi := Real.pi_pos
  set f : ℝ → ℝ := fun x => (n : ℝ) * Real.cos x - Real.sqrt x with hf
  have hcont : ContinuousOn f (Set.Icc 0 (π / 2)) := by
    apply Continuous.continuousOn
    exact (continuous_const.mul Real.continuous_cos).sub Real.continuous_sqrt
  have h0 : (0 : ℝ) ∈ Set.Icc (f (π / 2)) (f 0) := by
    constructor
    · simp only [hf, Real.cos_pi_div_two, mul_zero, zero_sub, neg_nonpos]
      exact Real.sqrt_nonneg _
    · simp only [hf, Real.cos_zero, mul_one, Real.sqrt_zero, sub_zero]
      exact hn'.le
  obtain ⟨x0, hx0, hfx0⟩ := intermediate_value_Icc' (by linarith) hcont h0
  have hanti := anti n hn
  rw [Set.ncard_eq_one]
  refine ⟨x0, ?_⟩
  ext y
  simp only [Set.mem_inter_iff, Set.mem_singleton_iff]
  constructor
  · rintro ⟨⟨_, hy⟩, hyI⟩
    have hfy : f y = 0 := by simp only [hf]; linarith
    exact hanti.injOn hyI hx0 (by show f y = f x0; rw [hfy, hfx0])
  · rintro rfl
    refine ⟨⟨hx0.1, ?_⟩, hx0⟩
    have : f y = 0 := hfx0
    simp only [hf] at this
    linarith
end LB5a361826

theorem OMA.solution : OMA.R_oeis_a361826_R1.H3 := LB5a361826.H3
