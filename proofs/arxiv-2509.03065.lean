import OMAStatements.S_arxiv_2509_03065
import Mathlib

namespace Ax250903065

open ProbabilityTheory OMA.S_arxiv_2509_03065
open scoped NNReal

noncomputable def w (n : ℕ) : ℝ :=
  Real.exp (-((1 : ℝ≥0) : ℝ)) * ((1 : ℝ≥0) : ℝ) ^ n / (n.factorial : ℝ)

def ff (i : ℕ) (x : ℝ) : ℝ := ∏ t ∈ Finset.range i, (x - t)

theorem ff_succ (i m : ℕ) : ff (i + 1) ((m + 1 : ℕ) : ℝ) = ((m : ℝ) + 1) * ff i (m : ℝ) := by
  unfold ff
  rw [Finset.prod_range_succ']
  have h : ∀ t ∈ Finset.range i, (((m + 1 : ℕ) : ℝ) - ((t + 1 : ℕ) : ℝ)) = ((m : ℝ) - t) := by
    intro t _
    push_cast
    ring
  rw [Finset.prod_congr rfl h]
  push_cast
  ring

theorem w_succ (m : ℕ) : w (m + 1) * ((m : ℝ) + 1) = w m := by
  unfold w
  rw [Nat.factorial_succ]
  have h1 : ((m : ℝ) + 1) ≠ 0 := by positivity
  have h2 : (m.factorial : ℝ) ≠ 0 := by positivity
  simp only [NNReal.coe_one, one_pow, mul_one]
  push_cast
  field_simp

theorem F : ∀ i : ℕ, HasSum (fun n : ℕ => w n * ff i (n : ℝ)) 1 := by
  intro i
  induction i with
  | zero =>
    have h := hasSum_one_poissonMeasure 1
    have e : (fun n : ℕ => w n * ff 0 (n : ℝ)) = fun n : ℕ =>
        Real.exp (-((1 : ℝ≥0) : ℝ)) * ((1 : ℝ≥0) : ℝ) ^ n / (n.factorial : ℝ) := by
      funext n
      simp [w, ff]
    rw [e]
    exact h
  | succ i ih =>
    rw [← hasSum_nat_add_iff' 1]
    have e : (fun n : ℕ => w (n + 1) * ff (i + 1) ((n + 1 : ℕ) : ℝ))
        = fun n : ℕ => w n * ff i (n : ℝ) := by
      funext n
      rw [ff_succ, ← mul_assoc, w_succ]
    rw [e]
    have h0 : ∑ j ∈ Finset.range 1, w j * ff (i + 1) ((j : ℕ) : ℝ) = 0 := by
      simp [ff, Finset.prod_range_succ']
    rw [h0, sub_zero]
    exact ih

theorem ff0 (x : ℝ) : ff 0 x = 1 := by
  simp [ff, Finset.prod_range_succ]

theorem ff1 (x : ℝ) : ff 1 x = x := by
  simp [ff, Finset.prod_range_succ]

theorem ff2 (x : ℝ) : ff 2 x = x * (x - 1) := by
  simp [ff, Finset.prod_range_succ]

theorem ff3 (x : ℝ) : ff 3 x = x * (x - 1) * (x - 2) := by
  simp [ff, Finset.prod_range_succ]

theorem ff4 (x : ℝ) : ff 4 x = x * (x - 1) * (x - 2) * (x - 3) := by
  simp [ff, Finset.prod_range_succ]

theorem ff5 (x : ℝ) : ff 5 x = x * (x - 1) * (x - 2) * (x - 3) * (x - 4) := by
  simp [ff, Finset.prod_range_succ]

theorem ff6 (x : ℝ) : ff 6 x = x * (x - 1) * (x - 2) * (x - 3) * (x - 4) * (x - 5) := by
  simp [ff, Finset.prod_range_succ]

theorem ff7 (x : ℝ) : ff 7 x = x * (x - 1) * (x - 2) * (x - 3) * (x - 4) * (x - 5) * (x - 6) := by
  simp [ff, Finset.prod_range_succ]

theorem ff8 (x : ℝ) : ff 8 x = x * (x - 1) * (x - 2) * (x - 3) * (x - 4) * (x - 5) * (x - 6) * (x - 7) := by
  simp [ff, Finset.prod_range_succ]

theorem comb9 (q0 q1 q2 q3 q4 q5 q6 q7 q8 : ℝ) :
    HasSum (fun n : ℕ => w n * (q0 * ff 0 (n : ℝ) + q1 * ff 1 (n : ℝ) + q2 * ff 2 (n : ℝ) + q3 * ff 3 (n : ℝ) + q4 * ff 4 (n : ℝ) + q5 * ff 5 (n : ℝ) + q6 * ff 6 (n : ℝ) + q7 * ff 7 (n : ℝ) + q8 * ff 8 (n : ℝ)))
      (q0 + q1 + q2 + q3 + q4 + q5 + q6 + q7 + q8) := by
  have h := ((((((((((F 0).mul_left q0).add ((F 1).mul_left q1)).add ((F 2).mul_left q2)).add ((F 3).mul_left q3)).add ((F 4).mul_left q4)).add ((F 5).mul_left q5)).add ((F 6).mul_left q6)).add ((F 7).mul_left q7)).add ((F 8).mul_left q8))
  have e : (fun n : ℕ => w n * (q0 * ff 0 (n : ℝ) + q1 * ff 1 (n : ℝ) + q2 * ff 2 (n : ℝ) + q3 * ff 3 (n : ℝ) + q4 * ff 4 (n : ℝ) + q5 * ff 5 (n : ℝ) + q6 * ff 6 (n : ℝ) + q7 * ff 7 (n : ℝ) + q8 * ff 8 (n : ℝ)))
      = fun n : ℕ => q0 * (w n * ff 0 (n : ℝ)) + q1 * (w n * ff 1 (n : ℝ)) + q2 * (w n * ff 2 (n : ℝ)) + q3 * (w n * ff 3 (n : ℝ)) + q4 * (w n * ff 4 (n : ℝ)) + q5 * (w n * ff 5 (n : ℝ)) + q6 * (w n * ff 6 (n : ℝ)) + q7 * (w n * ff 7 (n : ℝ)) + q8 * (w n * ff 8 (n : ℝ)) := by
    funext n
    ring
  rw [e]
  have e2 : (q0 + q1 + q2 + q3 + q4 + q5 + q6 + q7 + q8) = q0 * 1 + q1 * 1 + q2 * 1 + q3 * 1 + q4 * 1 + q5 * 1 + q6 * 1 + q7 * 1 + q8 * 1 := by ring
  rw [e2]
  exact h

theorem integral_eq (α c : ℝ) (m : ℕ) (q0 q1 q2 q3 q4 q5 q6 q7 q8 : ℝ)
    (hq : ∀ x : ℝ, ((x - 1) + α * ((x - 1) ^ 2 - x)) ^ m = q0 * ff 0 x + q1 * ff 1 x + q2 * ff 2 x + q3 * ff 3 x + q4 * ff 4 x + q5 * ff 5 x + q6 * ff 6 x + q7 * ff 7 x + q8 * ff 8 x)
    (hS : ∀ n : ℕ, S α n = c * (((n : ℝ) - 1) + α * (((n : ℝ) - 1) ^ 2 - n))) :
    ∫ n, S α n ^ m ∂(poissonMeasure 1) = c ^ m * (q0 + q1 + q2 + q3 + q4 + q5 + q6 + q7 + q8) := by
  rw [integral_poissonMeasure]
  have h := (comb9 q0 q1 q2 q3 q4 q5 q6 q7 q8).mul_left (c ^ m)
  have e : (fun n : ℕ => (Real.exp (-((1 : ℝ≥0) : ℝ)) * ((1 : ℝ≥0) : ℝ) ^ n / (n.factorial : ℝ)) • S α n ^ m)
      = fun n : ℕ => c ^ m * (w n * (q0 * ff 0 (n : ℝ) + q1 * ff 1 (n : ℝ) + q2 * ff 2 (n : ℝ) + q3 * ff 3 (n : ℝ) + q4 * ff 4 (n : ℝ) + q5 * ff 5 (n : ℝ) + q6 * ff 6 (n : ℝ) + q7 * ff 7 (n : ℝ) + q8 * ff 8 (n : ℝ))) := by
    funext n
    rw [hS n, mul_pow, hq (n : ℝ), smul_eq_mul]
    unfold w
    ring
  rw [e]
  exact h.tsum_eq

theorem hq2 (α x : ℝ) : ((x - 1) + α * ((x - 1) ^ 2 - x)) ^ 2 = (α^2 - 2*α + 1) * ff 0 x + (2*α - 1) * ff 1 x + (1 - 2*α) * ff 2 x + (2*α) * ff 3 x + (α^2) * ff 4 x + (0) * ff 5 x + (0) * ff 6 x + (0) * ff 7 x + (0) * ff 8 x := by
  rw [ff0, ff1, ff2, ff3, ff4, ff5, ff6, ff7, ff8]
  ring

theorem hq3 (α x : ℝ) : ((x - 1) + α * ((x - 1) ^ 2 - x)) ^ 3 = (α^3 - 3*α^2 + 3*α - 1) * ff 0 x + (-2*α^3 + 3*α^2 - 3*α + 1) * ff 1 x + (α^3) * ff 2 x + (3*α + 1) * ff 3 x + (5*α^3 + 9*α^2 + 3*α) * ff 4 x + (6*α^3 + 3*α^2) * ff 5 x + (α^3) * ff 6 x + (0) * ff 7 x + (0) * ff 8 x := by
  rw [ff0, ff1, ff2, ff3, ff4, ff5, ff6, ff7, ff8]
  ring

theorem hq4 (α x : ℝ) : ((x - 1) + α * ((x - 1) ^ 2 - x)) ^ 4 = (α^4 - 4*α^3 + 6*α^2 - 4*α + 1) * ff 0 x + (4*α^3 - 6*α^2 + 4*α - 1) * ff 1 x + (-4*α^3 + 6*α^2 - 4*α + 1) * ff 2 x + (4*α^3 + 8*α + 2) * ff 3 x + (26*α^4 + 60*α^3 + 54*α^2 + 16*α + 1) * ff 4 x + (96*α^4 + 116*α^3 + 42*α^2 + 4*α) * ff 5 x + (72*α^4 + 44*α^3 + 6*α^2) * ff 6 x + (16*α^4 + 4*α^3) * ff 7 x + (α^4) * ff 8 x := by
  rw [ff0, ff1, ff2, ff3, ff4, ff5, ff6, ff7, ff8]
  ring

theorem main' : ∃ α : ℝ,
    ∫ n, S α n ^ 2 ∂(poissonMeasure 1) = 1 ∧
    ∫ n, S α n ^ 4 ∂(poissonMeasure 1) = 3 ∧
    ∫ n, S α n ^ 3 ∂(poissonMeasure 1) ≠ 0 := by
  have hg : ∃ α ∈ Set.Icc (-(1 / 10) : ℝ) 0,
      200 * α ^ 4 + 224 * α ^ 3 + 96 * α ^ 2 + 24 * α + 1 = 0 := by
    have hcont : ContinuousOn
        (fun α : ℝ => 200 * α ^ 4 + 224 * α ^ 3 + 96 * α ^ 2 + 24 * α + 1)
        (Set.Icc (-(1 / 10)) 0) := by fun_prop
    have h := intermediate_value_Icc (by norm_num : (-(1 / 10) : ℝ) ≤ 0) hcont
    have h0 : (0 : ℝ) ∈ Set.Icc
        ((fun α : ℝ => 200 * α ^ 4 + 224 * α ^ 3 + 96 * α ^ 2 + 24 * α + 1) (-(1 / 10)))
        ((fun α : ℝ => 200 * α ^ 4 + 224 * α ^ 3 + 96 * α ^ 2 + 24 * α + 1) 0) := by
      constructor <;> norm_num
    obtain ⟨α, hα, hα0⟩ := h h0
    exact ⟨α, hα, hα0⟩
  obtain ⟨α, ⟨hα1, hα2⟩, hroot⟩ := hg
  have hpos : (0 : ℝ) < 1 + 2 * α ^ 2 := by positivity
  obtain ⟨c, hc⟩ : ∃ c : ℝ, c = (Real.sqrt (1 + 2 * α ^ 2))⁻¹ := ⟨_, rfl⟩
  have hcpos : 0 < c := by
    rw [hc]
    exact inv_pos.mpr (Real.sqrt_pos.mpr hpos)
  have hc2 : c ^ 2 = (1 + 2 * α ^ 2)⁻¹ := by
    rw [hc, inv_pow, Real.sq_sqrt hpos.le]
  have hS : ∀ n : ℕ, S α n = c * (((n : ℝ) - 1) + α * (((n : ℝ) - 1) ^ 2 - n)) := by
    intro n
    rw [hc]
    rfl
  refine ⟨α, ?_, ?_, ?_⟩
  · rw [integral_eq α c 2 _ _ _ _ _ _ _ _ _ (hq2 α) hS, hc2]
    field_simp
    ring
  · rw [integral_eq α c 4 _ _ _ _ _ _ _ _ _ (hq4 α) hS]
    have hc4 : c ^ 4 = ((1 + 2 * α ^ 2)⁻¹) ^ 2 := by
      rw [← hc2]
      ring
    rw [hc4]
    have hG : (α^4 - 4*α^3 + 6*α^2 - 4*α + 1) + (4*α^3 - 6*α^2 + 4*α - 1) + (-4*α^3 + 6*α^2 - 4*α + 1) + (4*α^3 + 8*α + 2) + (26*α^4 + 60*α^3 + 54*α^2 + 16*α + 1) + (96*α^4 + 116*α^3 + 42*α^2 + 4*α) + (72*α^4 + 44*α^3 + 6*α^2) + (16*α^4 + 4*α^3) + (α^4) = 3 * (1 + 2 * α ^ 2) ^ 2 := by
      linear_combination hroot
    rw [hG]
    field_simp
  · rw [integral_eq α c 3 _ _ _ _ _ _ _ _ _ (hq3 α) hS]
    have hcub : 0 < (α^3 - 3*α^2 + 3*α - 1) + (-2*α^3 + 3*α^2 - 3*α + 1) + (α^3) + (3*α + 1) + (5*α^3 + 9*α^2 + 3*α) + (6*α^3 + 3*α^2) + (α^3) + (0) + (0) := by
      nlinarith [mul_nonneg (sq_nonneg α) (by linarith : (0 : ℝ) ≤ α + 1 / 10), sq_nonneg α]
    exact (mul_pos (pow_pos hcpos 3) hcub).ne'

end Ax250903065

theorem OMA.solution : type_of% @OMA.S_arxiv_2509_03065.main := Ax250903065.main'
