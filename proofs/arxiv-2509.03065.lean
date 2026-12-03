import OMAStatements.S_arxiv_2509_03065

namespace OMA.X_arxiv_2509_03065

open ProbabilityTheory MeasureTheory Set

def falling : ℕ → ℝ → ℝ
  | 0, _ => 1
  | k+1, x => (x-(k:ℝ))*falling k x

lemma falling_nat (n k : ℕ) : falling k n = (n.descFactorial k : ℝ) := by
  induction k with
  | zero => simp [falling]
  | succ k ih =>
    rw [falling, ih, Nat.descFactorial_succ, Nat.cast_mul]
    by_cases hk : k ≤ n
    · rw [Nat.cast_sub hk]
    · rw [Nat.descFactorial_eq_zero_iff_lt.mpr (by omega)]
      simp

noncomputable def mass1 (n : ℕ) : ℝ := Real.exp (-1) / (n.factorial : ℝ)

lemma mass_sum : HasSum mass1 1 := by
  change HasSum (fun n : ℕ => Real.exp (-1) / (n.factorial : ℝ)) 1
  simpa using hasSum_one_poissonMeasure 1

lemma falling_weight (k : ℕ) : HasSum (fun n => mass1 n * falling k n) 1 := by
  have hshift (n : ℕ) : mass1 (n+k) * falling k (n+k : ℕ) = mass1 n := by
    rw [falling_nat]
    have hf := Nat.factorial_mul_descFactorial (n := n+k) (k := k) (by omega)
    rw [Nat.add_sub_cancel] at hf
    have hcast : ((n.factorial : ℕ) : ℝ) * ((n+k).descFactorial k : ℝ) =
        ((n+k).factorial : ℝ) := by exact_mod_cast hf
    unfold mass1
    rw [← hcast]
    have hn : (n.factorial : ℝ) ≠ 0 := by positivity
    have hd : ((n+k).descFactorial k : ℝ) ≠ 0 := by
      exact_mod_cast (Nat.descFactorial_pos.mpr (by omega : k ≤ n+k)).ne'
    field_simp
  have hfirst : ∑ n ∈ Finset.range k, mass1 n * falling k n = 0 := by
    apply Finset.sum_eq_zero
    intro n hn
    rw [falling_nat, Nat.descFactorial_eq_zero_iff_lt.mpr (Finset.mem_range.mp hn)]
    simp
  apply (hasSum_nat_add_iff' (f := fun n => mass1 n * falling k n) k).mp
  simpa only [hshift, hfirst, sub_zero] using mass_sum

lemma falling_integrable (k : ℕ) : Integrable (fun n : ℕ => falling k n) (poissonMeasure 1) := by
  rw [integrable_poissonMeasure_iff]
  have h (n : ℕ) : ‖falling k n‖ = falling k n := by
    rw [falling_nat, Real.norm_of_nonneg]
    positivity
  simpa only [h, NNReal.coe_one, one_pow, mul_one, mass1] using (falling_weight k).summable

lemma falling_integral (k : ℕ) : (∫ n : ℕ, falling k n ∂(poissonMeasure 1)) = 1 := by
  rw [integral_poissonMeasure]
  simpa only [NNReal.coe_one, one_pow, mul_one, smul_eq_mul, mass1] using (falling_weight k).tsum_eq

lemma linear_falling {m : ℕ} (c : Fin m → ℝ) :
    (∫ n : ℕ, (∑ i, c i * falling i.val n) ∂(poissonMeasure 1)) = ∑ i, c i := by
  rw [integral_finsetSum]
  · simp [integral_const_mul, falling_integral]
  · intro i hi
    exact (falling_integrable i.val).const_mul (c i)

def raw (a x : ℝ) : ℝ := (x-1) + a*((x-1)^2-x)

lemma compute_moment {k m : ℕ} (a : ℝ) (c : Fin m → ℝ)
    (h : ∀ x, raw a x ^ k = ∑ i, c i * falling i.val x) :
    (∫ n : ℕ, raw a n ^ k ∂(poissonMeasure 1)) = ∑ i, c i := by
  simp only [h, linear_falling]

end OMA.X_arxiv_2509_03065
namespace OMA.X_arxiv_2509_03065

open ProbabilityTheory MeasureTheory Set

lemma moment2 (a : ℝ) :
    (∫ n : ℕ, raw a n ^ 2 ∂(poissonMeasure 1)) = 1 + 2*a^2 := by
  let c : Fin 5 → ℝ := ![1 - 2*a + a^2,
    -1 + 2*a,
    1 - 2*a,
    2*a,
    a^2]
  calc
    _ = ∑ i, c i := compute_moment a c (fun x => by simp [c, raw, Fin.sum_univ_succ, falling]; ring)
    _ = _ := by simp [c, Fin.sum_univ_succ]; ring

lemma moment3 (a : ℝ) :
    (∫ n : ℕ, raw a n ^ 3 ∂(poissonMeasure 1)) = 1 + 6*a + 12*a^2 + 12*a^3 := by
  let c : Fin 7 → ℝ := ![-1 + 3*a - 3*a^2 + a^3,
    1 - 3*a + 3*a^2 - 2*a^3,
    a^3,
    1 + 3*a,
    3*a + 9*a^2 + 5*a^3,
    3*a^2 + 6*a^3,
    a^3]
  calc
    _ = ∑ i, c i := compute_moment a c (fun x => by simp [c, raw, Fin.sum_univ_succ, falling]; ring)
    _ = _ := by simp [c, Fin.sum_univ_succ]; ring

lemma moment4 (a : ℝ) :
    (∫ n : ℕ, raw a n ^ 4 ∂(poissonMeasure 1)) = 4 + 24*a + 108*a^2 + 224*a^3 + 212*a^4 := by
  let c : Fin 9 → ℝ := ![1 - 4*a + 6*a^2 - 4*a^3 + a^4,
    -1 + 4*a - 6*a^2 + 4*a^3,
    1 - 4*a + 6*a^2 - 4*a^3,
    2 + 8*a + 4*a^3,
    1 + 16*a + 54*a^2 + 60*a^3 + 26*a^4,
    4*a + 42*a^2 + 116*a^3 + 96*a^4,
    6*a^2 + 44*a^3 + 72*a^4,
    4*a^3 + 16*a^4,
    a^4]
  calc
    _ = ∑ i, c i := compute_moment a c (fun x => by simp [c, raw, Fin.sum_univ_succ, falling]; ring)
    _ = _ := by simp [c, Fin.sum_univ_succ]; ring

end OMA.X_arxiv_2509_03065

namespace OMA.X_arxiv_2509_03065

open ProbabilityTheory MeasureTheory Set OMA.S_arxiv_2509_03065

lemma normalized_moment (a : ℝ) (k : ℕ) :
    (∫ n : ℕ, S a n ^ k ∂(poissonMeasure 1)) =
      (Real.sqrt (1+2*a^2))⁻¹ ^ k * (∫ n : ℕ, raw a n ^ k ∂(poissonMeasure 1)) := by
  simp only [S, raw, mul_pow, integral_const_mul]

lemma root_and_third :
    ∃ a : ℝ, 200*a^4 + 224*a^3 + 96*a^2 + 24*a + 1 = 0 ∧
      0 < 1 + 6*a + 12*a^2 + 12*a^3 := by
  let F (a : ℝ) := 200*a^4 + 224*a^3 + 96*a^2 + 24*a + 1
  have hF : Continuous F := by dsimp only [F]; fun_prop
  have hleft : F (-(1:ℝ)/16) ≤ 0 := by norm_num [F]
  have hright : 0 ≤ F 0 := by norm_num [F]
  obtain ⟨a, ha, hzero⟩ := intermediate_value_Icc
    (show -(1:ℝ)/16 ≤ 0 by norm_num) hF.continuousOn (show 0 ∈ Icc (F (-(1:ℝ)/16)) (F 0) from ⟨hleft, hright⟩)
  refine ⟨a, hzero, ?_⟩
  have ha₁ : -(1:ℝ)/16 ≤ a := ha.1
  have ha₂ : a ≤ 0 := ha.2
  have hfactor : 0 ≤ a^2 - a/16 + 1/256 := by nlinarith [sq_nonneg a]
  have hCube : (-(1:ℝ)/16)^3 ≤ a^3 := by
    nlinarith [mul_nonneg (show 0 ≤ a+1/16 by linarith) hfactor]
  nlinarith [sq_nonneg a]

lemma poisson_example : ∃ a : ℝ,
    ∫ n, S a n ^ 2 ∂(poissonMeasure 1) = 1 ∧
    ∫ n, S a n ^ 4 ∂(poissonMeasure 1) = 3 ∧
    ∫ n, S a n ^ 3 ∂(poissonMeasure 1) ≠ 0 := by
  obtain ⟨a, hQ, hC⟩ := root_and_third
  have hz : 0 < 1 + 2*a^2 := by positivity
  have hs := Real.sq_sqrt hz.le
  have ht : Real.sqrt (1+2*a^2) ≠ 0 := (Real.sqrt_pos.mpr hz).ne'
  refine ⟨a, ?_, ?_, ?_⟩
  · rw [normalized_moment, moment2, inv_pow, hs]
    exact inv_mul_cancel₀ hz.ne'
  · rw [normalized_moment, moment4, inv_pow, show (4:ℕ) = 2*2 by decide, pow_mul, hs]
    have h : 4 + 24*a + 108*a^2 + 224*a^3 + 212*a^4 = 3*(1+2*a^2)^2 := by
      linarith only [show 4 + 24*a + 108*a^2 + 224*a^3 + 212*a^4 - 3*(1+2*a^2)^2 =
        200*a^4 + 224*a^3 + 96*a^2 + 24*a + 1 by ring, hQ]
    rw [h]
    field_simp
  · rw [normalized_moment, moment3]
    exact mul_ne_zero (pow_ne_zero 3 (inv_ne_zero ht)) hC.ne'

end OMA.X_arxiv_2509_03065

theorem OMA.solution : type_of% @OMA.S_arxiv_2509_03065.main := by
  exact OMA.X_arxiv_2509_03065.poisson_example
