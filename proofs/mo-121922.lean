import OMAStatements.S_mo_121922

-- Problem: positive dependence via mixtures of product laws (MathOverflow 121922)
-- Upstream: formal-conjectures statements/mo-121922.lean (declaration OMA.S_mo_121922.main)
-- Both functionals are linear and continuous in P, so their nonnegative sets are closed convex;
-- on a product law the expectation is a square, and the cycle gap is Motzkin–Straus for C5.
-- Counterexample: P = (7 I + 4 A(C5)) / 75, positive definite (explicit LDL), cycle gap -1/15.

namespace OMA.P121922

open OMA.S_mo_121922

theorem mixtures_sub {n : ℕ} (F : Joint n → ℝ) (hlin : IsLinearMap ℝ F) (hc : Continuous F)
    (hp : ∀ p ∈ stdSimplex ℝ (Fin n), 0 ≤ F (productLaw p)) :
    ∀ P ∈ mixtures n, 0 ≤ F P := by
  intro P hP
  have hconv : Convex ℝ {w | 0 ≤ F w} := convex_halfSpace_ge hlin 0
  have hcl : IsClosed {w | 0 ≤ F w} := isClosed_le continuous_const hc
  have hsub : productLaw '' stdSimplex ℝ (Fin n) ⊆ {w | 0 ≤ F w} := by
    rintro _ ⟨p, hp', rfl⟩
    exact hp p hp'
  exact closure_minimal (convexHull_min hsub hconv) hcl hP

theorem exp_linear {n : ℕ} (h : Fin n → ℝ) : IsLinearMap ℝ (fun P : Joint n => expectation P h) := by
  constructor
  · intro x y
    simp only [expectation, Pi.add_apply, mul_add, Finset.sum_add_distrib]
  · intro c x
    simp only [expectation, Pi.smul_apply, smul_eq_mul, Finset.mul_sum]
    refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => by ring

theorem exp_cont {n : ℕ} (h : Fin n → ℝ) : Continuous (fun P : Joint n => expectation P h) := by
  unfold expectation
  fun_prop

theorem gap_linear : IsLinearMap ℝ cycleGap := by
  constructor
  · intro x y
    simp only [cycleGap, Pi.add_apply, Finset.sum_add_distrib]
    ring
  · intro c x
    simp only [cycleGap, Pi.smul_apply, smul_eq_mul, ← Finset.mul_sum]
    ring

theorem gap_cont : Continuous cycleGap := by
  unfold cycleGap
  fun_prop

theorem part1 : ∀ (n : ℕ) (P : Joint n), P ∈ mixtures n →
    ∀ h : Fin n → ℝ, 0 ≤ expectation P h := by
  intro n P hP h
  refine mixtures_sub _ (exp_linear h) (exp_cont h) ?_ P hP
  intro p _
  have : expectation (productLaw p) h = (∑ i, h i * p i) * (∑ j, h j * p j) := by
    rw [Finset.sum_mul_sum]
    simp only [expectation, productLaw]
    refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => by ring
  rw [this]
  exact mul_self_nonneg _

theorem c5 (a b c d e : ℝ) (ha : 0 ≤ a) (hb : 0 ≤ b) (hc : 0 ≤ c) (hd : 0 ≤ d) (he : 0 ≤ e) :
    4 * (a*b + b*c + c*d + d*e + e*a) ≤ (a+b+c+d+e)^2 := by
  nlinarith [mul_nonneg ha hb, mul_nonneg ha hc, mul_nonneg ha hd, mul_nonneg ha he, mul_nonneg hb hc,
    mul_nonneg hb hd, mul_nonneg hb he, mul_nonneg hc hd, mul_nonneg hc he, mul_nonneg hd he,
    sq_nonneg (a+c-b-d-e), sq_nonneg (b+d-a-c-e), sq_nonneg (a+c+e-b-d), sq_nonneg (b+d+a-c-e),
    sq_nonneg (c+e+b-a-d)]

theorem part2 : ∀ P ∈ mixtures 5, 0 ≤ cycleGap P := by
  refine mixtures_sub _ gap_linear gap_cont ?_
  intro p hp
  have key := c5 (p 0) (p 1) (p 2) (p 3) (p 4) (hp.1 0) (hp.1 1) (hp.1 2) (hp.1 3) (hp.1 4)
  have hs : (∑ i : Fin 5, ∑ j : Fin 5, productLaw p (i, j)) = (p 0 + p 1 + p 2 + p 3 + p 4) ^ 2 := by
    simp only [productLaw, Fin.sum_univ_five]
    ring
  rw [cycleGap, hs]
  simp only [productLaw]
  linarith

/-- The counterexample law. -/
noncomputable def Q : Joint 5 := fun ij =>
  (!![7, 4, 0, 0, 4; 4, 7, 4, 0, 0; 0, 4, 7, 4, 0; 0, 0, 4, 7, 4; 4, 0, 0, 4, 7] : Matrix (Fin 5) (Fin 5) ℝ)
    ij.1 ij.2 / 75

end OMA.P121922

open OMA.P121922 OMA.S_mo_121922 in
theorem OMA.solution : type_of% @OMA.S_mo_121922.main := by
  refine ⟨part1, part2, Q, ⟨?_, ?_, ?_⟩, ?_, ?_, fun hm => ?_⟩
  · intro i j
    fin_cases i <;> fin_cases j <;> simp [Q] <;> norm_num
  · intro i j
    fin_cases i <;> fin_cases j <;> simp [Q]
  · simp [Q, Fin.sum_univ_five]
    norm_num
  · intro h
    simp only [expectation, Q, Fin.sum_univ_five]
    simp
    nlinarith [sq_nonneg (h 0 + 4/7 * h 1 + 4/7 * h 4), sq_nonneg (h 1 + 28/33 * h 2 - 16/33 * h 4),
      sq_nonneg (h 2 + 132/119 * h 3 + 64/119 * h 4), sq_nonneg (h 3 + 44/61 * h 4), sq_nonneg (h 4)]
  · simp [cycleGap, Q, Fin.sum_univ_five]
    norm_num
  · have := part2 Q hm
    simp [cycleGap, Q, Fin.sum_univ_five] at this
    norm_num at this
