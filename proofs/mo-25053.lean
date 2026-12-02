import OMAStatements.S_mo_25053
import Mathlib

open OMA.S_mo_25053

open MeasureTheory Filter Topology

/- DISPROOF. The claim that a rational difference a - b forces failure of a.e. convergence is
false when a and b are themselves rational and the walk they generate is aperiodic. Generic
counterexample with a, b both nonzero: a = 1/3, b = 2/3 (so a - b = -1/3). With
g x = (f x + f (x + 1/3) + f (x + 2/3)) / 3 one gets T f = g - (f - g) / 2 and T g = g, hence
T^n f x = g x + (-1/2)^n (f x - g x), which converges at EVERY point x, for EVERY f (in
particular for every f in L^p). So the asserted f does not exist for this pair (a, b). -/

lemma hv_aa : ((1/3 : ℝ) : AddCircle (1 : ℝ)) + ((1/3 : ℝ) : AddCircle (1 : ℝ)) =
    ((2/3 : ℝ) : AddCircle (1 : ℝ)) := by
  rw [← AddCircle.coe_add]; norm_num

lemma hv_ab : ((1/3 : ℝ) : AddCircle (1 : ℝ)) + ((2/3 : ℝ) : AddCircle (1 : ℝ)) = 0 := by
  rw [← AddCircle.coe_add]; norm_num

lemma hv_bb : ((2/3 : ℝ) : AddCircle (1 : ℝ)) + ((2/3 : ℝ) : AddCircle (1 : ℝ)) =
    ((1/3 : ℝ) : AddCircle (1 : ℝ)) := by
  rw [← AddCircle.coe_add, show (2/3 : ℝ) + 2/3 = 1/3 + 1 by norm_num, AddCircle.coe_add_period]

lemma hv_iter (f : AddCircle (1 : ℝ) → ℝ) (n : ℕ) (x : AddCircle (1 : ℝ)) :
    (T ((1/3 : ℝ) : AddCircle (1 : ℝ)) ((2/3 : ℝ) : AddCircle (1 : ℝ)))^[n] f x =
      (f x + f (x + ((1/3 : ℝ) : AddCircle (1 : ℝ))) + f (x + ((2/3 : ℝ) : AddCircle (1 : ℝ)))) / 3
      + (-1/2 : ℝ) ^ n * (f x - (f x + f (x + ((1/3 : ℝ) : AddCircle (1 : ℝ))) +
        f (x + ((2/3 : ℝ) : AddCircle (1 : ℝ)))) / 3) := by
  induction n generalizing x with
  | zero => simp
  | succ n ih =>
    rw [Function.iterate_succ_apply']
    simp only [T]
    have e1 : x + ((1/3 : ℝ) : AddCircle (1 : ℝ)) + ((1/3 : ℝ) : AddCircle (1 : ℝ)) =
        x + ((2/3 : ℝ) : AddCircle (1 : ℝ)) := by rw [add_assoc, hv_aa]
    have e2 : x + ((1/3 : ℝ) : AddCircle (1 : ℝ)) + ((2/3 : ℝ) : AddCircle (1 : ℝ)) = x := by
      rw [add_assoc, hv_ab, add_zero]
    have e3 : x + ((2/3 : ℝ) : AddCircle (1 : ℝ)) + ((1/3 : ℝ) : AddCircle (1 : ℝ)) = x := by
      rw [add_assoc, add_comm ((2/3 : ℝ) : AddCircle (1 : ℝ)), hv_ab, add_zero]
    have e4 : x + ((2/3 : ℝ) : AddCircle (1 : ℝ)) + ((2/3 : ℝ) : AddCircle (1 : ℝ)) =
        x + ((1/3 : ℝ) : AddCircle (1 : ℝ)) := by rw [add_assoc, hv_bb]
    rw [ih, ih, e1, e2, e3, e4, pow_succ]
    ring

theorem OMA.disproof : ¬ (type_of% @OMA.S_mo_25053.main) := by
  intro h
  obtain ⟨f, -, hf⟩ := h 1 le_rfl ((1/3 : ℝ) : AddCircle (1 : ℝ)) ((2/3 : ℝ) : AddCircle (1 : ℝ))
    ⟨-1/3, by rw [← AddCircle.coe_sub]; norm_num⟩
  apply hf
  refine ae_of_all _ fun x => ?_
  refine ⟨(f x + f (x + ((1/3 : ℝ) : AddCircle (1 : ℝ))) +
    f (x + ((2/3 : ℝ) : AddCircle (1 : ℝ)))) / 3, ?_⟩
  simp only [hv_iter]
  have h0 : Tendsto (fun n : ℕ => (-1/2 : ℝ) ^ n) atTop (𝓝 0) :=
    tendsto_pow_atTop_nhds_zero_of_abs_lt_one (by norm_num)
  have := (h0.mul_const (f x - (f x + f (x + ((1/3 : ℝ) : AddCircle (1 : ℝ))) +
    f (x + ((2/3 : ℝ) : AddCircle (1 : ℝ)))) / 3)).const_add
    ((f x + f (x + ((1/3 : ℝ) : AddCircle (1 : ℝ))) + f (x + ((2/3 : ℝ) : AddCircle (1 : ℝ)))) / 3)
  simpa using this
