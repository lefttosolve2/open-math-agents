import OMAStatements.S_mo_121922
import Mathlib.Tactic

open OMA.S_mo_121922
namespace D7Dependence121922

lemma linear_mixture_nonneg {n : ℕ} (F : Joint n → ℝ) (hc : Continuous F)
    (hl : IsLinearMap ℝ F)
    (hp : ∀ p ∈ stdSimplex ℝ (Fin n), 0 ≤ F (productLaw p))
    {P : Joint n} (hP : P ∈ mixtures n) : 0 ≤ F P := by
  have hs : productLaw '' stdSimplex ℝ (Fin n) ⊆ {P | 0 ≤ F P} := by
    rintro _ ⟨p, hp', rfl⟩
    exact hp p hp'
  have ht := convexHull_min hs (convex_halfSpace_ge hl 0)
  exact closure_minimal ht (isClosed_le continuous_const hc) hP

lemma expectation_cont {n : ℕ} (h : Fin n → ℝ) :
    Continuous (fun P : Joint n => expectation P h) := by
  unfold expectation
  fun_prop

lemma expectation_linear {n : ℕ} (h : Fin n → ℝ) :
    IsLinearMap ℝ (fun P : Joint n => expectation P h) := by
  constructor
  · intro P Q
    simp only [expectation, Pi.add_apply, mul_add, Finset.sum_add_distrib]
  · intro a P
    simp only [expectation, Pi.smul_apply, smul_eq_mul]
    simp_rw [mul_left_comm (h _ * h _) a, ← Finset.mul_sum]

lemma mixture_expectation {n : ℕ} {P : Joint n} (hP : P ∈ mixtures n)
    (h : Fin n → ℝ) : 0 ≤ expectation P h := by
  apply linear_mixture_nonneg _ (expectation_cont h) (expectation_linear h) _ hP
  intro p hp
  have he : expectation (productLaw p) h = (∑ i, h i * p i) ^ 2 := by
    simp only [expectation, productLaw, pow_two, Finset.sum_mul, Finset.mul_sum]
    apply Finset.sum_congr rfl
    intro i hi
    apply Finset.sum_congr rfl
    intro j hj
    ring
  rw [he]
  exact sq_nonneg _

lemma sum_five (f : Fin 5 → ℝ) :
    (∑ i, f i) = f 0 + f 1 + f 2 + f 3 + f 4 := by
  simp only [Fin.sum_univ_succ, Fin.sum_univ_zero]
  change f 0 + (f 1 + (f 2 + (f 3 + (f 4 + 0)))) = _
  ring

lemma horn_at_min (a b c d e : ℝ) (ha : 0 ≤ a)
    (hab : a ≤ b) (hac : a ≤ c) (had : a ≤ d) (hae : a ≤ e) :
    0 ≤ (a + b + c + d + e) ^ 2 - 4 * (a*b + b*c + c*d + d*e + e*a) := by
  have h₁ : 0 ≤ (b-a)*(e-a) := mul_nonneg (sub_nonneg.mpr hab) (sub_nonneg.mpr hae)
  have h₂ : 0 ≤ a * ((b-a)+(c-a)+(d-a)+(e-a)) :=
    mul_nonneg ha (by linarith)
  nlinarith [sq_nonneg (b+d-c-e), sq_nonneg a]

lemma horn5 (p : Fin 5 → ℝ) (hp : ∀ i, 0 ≤ p i) :
    0 ≤ (∑ i, p i) ^ 2 -
      4 * (p 0*p 1 + p 1*p 2 + p 2*p 3 + p 3*p 4 + p 4*p 0) := by
  have hs : (∑ i : Fin 5, p i) = p 0 + p 1 + p 2 + p 3 + p 4 := by
    simp only [Fin.sum_univ_succ, Fin.sum_univ_zero]
    change p 0 + (p 1 + (p 2 + (p 3 + (p 4 + 0)))) = _
    ring
  rw [hs]
  obtain ⟨i, _, hi⟩ := Finset.exists_min_image Finset.univ p
    (Finset.univ_nonempty : (Finset.univ : Finset (Fin 5)).Nonempty)
  have hm : ∀ j, p i ≤ p j := fun j => hi j (Finset.mem_univ j)
  fin_cases i
  · have hh := horn_at_min (p 0) (p 1) (p 2) (p 3) (p 4) (hp 0) (hm 1) (hm 2) (hm 3) (hm 4)
    nlinarith only [hh]
  · have hh := horn_at_min (p 1) (p 2) (p 3) (p 4) (p 0) (hp 1) (hm 2) (hm 3) (hm 4) (hm 0)
    nlinarith only [hh]
  · have hh := horn_at_min (p 2) (p 3) (p 4) (p 0) (p 1) (hp 2) (hm 3) (hm 4) (hm 0) (hm 1)
    nlinarith only [hh]
  · have hh := horn_at_min (p 3) (p 4) (p 0) (p 1) (p 2) (hp 3) (hm 4) (hm 0) (hm 1) (hm 2)
    nlinarith only [hh]
  · have hh := horn_at_min (p 4) (p 0) (p 1) (p 2) (p 3) (hp 4) (hm 0) (hm 1) (hm 2) (hm 3)
    nlinarith only [hh]

lemma cycle_cont : Continuous (cycleGap : Joint 5 → ℝ) := by
  unfold cycleGap
  fun_prop

lemma cycle_linear : IsLinearMap ℝ (cycleGap : Joint 5 → ℝ) := by
  constructor
  · intro P Q
    simp only [cycleGap, Pi.add_apply, Finset.sum_add_distrib]
    ring
  · intro a P
    simp only [cycleGap, Pi.smul_apply, smul_eq_mul, ← Finset.mul_sum]
    ring

lemma mixture_cycle {P : Joint 5} (hP : P ∈ mixtures 5) : 0 ≤ cycleGap P := by
  apply linear_mixture_nonneg _ cycle_cont cycle_linear _ hP
  intro p hp
  have he : cycleGap (productLaw p) = (∑ i, p i) ^ 2 -
      4 * (p 0*p 1 + p 1*p 2 + p 2*p 3 + p 3*p 4 + p 4*p 0) := by
    simp only [cycleGap, productLaw]
    congr 1
    rw [pow_two, Finset.sum_mul]
    apply Finset.sum_congr rfl
    intro i hi
    rw [Finset.mul_sum]
  rw [he]
  exact horn5 p (fun i => hp.1 i)

noncomputable def witness : Joint 5 := fun ij =>
  if ij.1.val = ij.2.val then 37/405 else
  if ij.1.val + 1 = ij.2.val ∨ ij.2.val + 1 = ij.1.val ∨
      (ij.1.val = 0 ∧ ij.2.val = 4) ∨ (ij.1.val = 4 ∧ ij.2.val = 0)
  then 22/405 else 0

lemma w00 : witness (0,0) = (37 : ℝ)/405 := by
  change (if (0 : ℕ) = 0 then (37 : ℝ)/405 else
    if 0+1 = 0 ∨ 0+1 = 0 ∨ (0=0 ∧ 0=4) ∨ (0=4 ∧ 0=0)
    then 22/405 else 0) = _
  norm_num

lemma w01 : witness (0,1) = (22 : ℝ)/405 := by
  change (if (0 : ℕ) = 1 then (37 : ℝ)/405 else
    if 0+1 = 1 ∨ 1+1 = 0 ∨ (0=0 ∧ 1=4) ∨ (0=4 ∧ 1=0)
    then 22/405 else 0) = _
  norm_num

lemma w02 : witness (0,2) = (0 : ℝ)/405 := by
  change (if (0 : ℕ) = 2 then (37 : ℝ)/405 else
    if 0+1 = 2 ∨ 2+1 = 0 ∨ (0=0 ∧ 2=4) ∨ (0=4 ∧ 2=0)
    then 22/405 else 0) = _
  norm_num

lemma w03 : witness (0,3) = (0 : ℝ)/405 := by
  change (if (0 : ℕ) = 3 then (37 : ℝ)/405 else
    if 0+1 = 3 ∨ 3+1 = 0 ∨ (0=0 ∧ 3=4) ∨ (0=4 ∧ 3=0)
    then 22/405 else 0) = _
  norm_num

lemma w04 : witness (0,4) = (22 : ℝ)/405 := by
  change (if (0 : ℕ) = 4 then (37 : ℝ)/405 else
    if 0+1 = 4 ∨ 4+1 = 0 ∨ (0=0 ∧ 4=4) ∨ (0=4 ∧ 4=0)
    then 22/405 else 0) = _
  norm_num

lemma w10 : witness (1,0) = (22 : ℝ)/405 := by
  change (if (1 : ℕ) = 0 then (37 : ℝ)/405 else
    if 1+1 = 0 ∨ 0+1 = 1 ∨ (1=0 ∧ 0=4) ∨ (1=4 ∧ 0=0)
    then 22/405 else 0) = _
  norm_num

lemma w11 : witness (1,1) = (37 : ℝ)/405 := by
  change (if (1 : ℕ) = 1 then (37 : ℝ)/405 else
    if 1+1 = 1 ∨ 1+1 = 1 ∨ (1=0 ∧ 1=4) ∨ (1=4 ∧ 1=0)
    then 22/405 else 0) = _
  norm_num

lemma w12 : witness (1,2) = (22 : ℝ)/405 := by
  change (if (1 : ℕ) = 2 then (37 : ℝ)/405 else
    if 1+1 = 2 ∨ 2+1 = 1 ∨ (1=0 ∧ 2=4) ∨ (1=4 ∧ 2=0)
    then 22/405 else 0) = _
  norm_num

lemma w13 : witness (1,3) = (0 : ℝ)/405 := by
  change (if (1 : ℕ) = 3 then (37 : ℝ)/405 else
    if 1+1 = 3 ∨ 3+1 = 1 ∨ (1=0 ∧ 3=4) ∨ (1=4 ∧ 3=0)
    then 22/405 else 0) = _
  norm_num

lemma w14 : witness (1,4) = (0 : ℝ)/405 := by
  change (if (1 : ℕ) = 4 then (37 : ℝ)/405 else
    if 1+1 = 4 ∨ 4+1 = 1 ∨ (1=0 ∧ 4=4) ∨ (1=4 ∧ 4=0)
    then 22/405 else 0) = _
  norm_num

lemma w20 : witness (2,0) = (0 : ℝ)/405 := by
  change (if (2 : ℕ) = 0 then (37 : ℝ)/405 else
    if 2+1 = 0 ∨ 0+1 = 2 ∨ (2=0 ∧ 0=4) ∨ (2=4 ∧ 0=0)
    then 22/405 else 0) = _
  norm_num

lemma w21 : witness (2,1) = (22 : ℝ)/405 := by
  change (if (2 : ℕ) = 1 then (37 : ℝ)/405 else
    if 2+1 = 1 ∨ 1+1 = 2 ∨ (2=0 ∧ 1=4) ∨ (2=4 ∧ 1=0)
    then 22/405 else 0) = _
  norm_num

lemma w22 : witness (2,2) = (37 : ℝ)/405 := by
  change (if (2 : ℕ) = 2 then (37 : ℝ)/405 else
    if 2+1 = 2 ∨ 2+1 = 2 ∨ (2=0 ∧ 2=4) ∨ (2=4 ∧ 2=0)
    then 22/405 else 0) = _
  norm_num

lemma w23 : witness (2,3) = (22 : ℝ)/405 := by
  change (if (2 : ℕ) = 3 then (37 : ℝ)/405 else
    if 2+1 = 3 ∨ 3+1 = 2 ∨ (2=0 ∧ 3=4) ∨ (2=4 ∧ 3=0)
    then 22/405 else 0) = _
  norm_num

lemma w24 : witness (2,4) = (0 : ℝ)/405 := by
  change (if (2 : ℕ) = 4 then (37 : ℝ)/405 else
    if 2+1 = 4 ∨ 4+1 = 2 ∨ (2=0 ∧ 4=4) ∨ (2=4 ∧ 4=0)
    then 22/405 else 0) = _
  norm_num

lemma w30 : witness (3,0) = (0 : ℝ)/405 := by
  change (if (3 : ℕ) = 0 then (37 : ℝ)/405 else
    if 3+1 = 0 ∨ 0+1 = 3 ∨ (3=0 ∧ 0=4) ∨ (3=4 ∧ 0=0)
    then 22/405 else 0) = _
  norm_num

lemma w31 : witness (3,1) = (0 : ℝ)/405 := by
  change (if (3 : ℕ) = 1 then (37 : ℝ)/405 else
    if 3+1 = 1 ∨ 1+1 = 3 ∨ (3=0 ∧ 1=4) ∨ (3=4 ∧ 1=0)
    then 22/405 else 0) = _
  norm_num

lemma w32 : witness (3,2) = (22 : ℝ)/405 := by
  change (if (3 : ℕ) = 2 then (37 : ℝ)/405 else
    if 3+1 = 2 ∨ 2+1 = 3 ∨ (3=0 ∧ 2=4) ∨ (3=4 ∧ 2=0)
    then 22/405 else 0) = _
  norm_num

lemma w33 : witness (3,3) = (37 : ℝ)/405 := by
  change (if (3 : ℕ) = 3 then (37 : ℝ)/405 else
    if 3+1 = 3 ∨ 3+1 = 3 ∨ (3=0 ∧ 3=4) ∨ (3=4 ∧ 3=0)
    then 22/405 else 0) = _
  norm_num

lemma w34 : witness (3,4) = (22 : ℝ)/405 := by
  change (if (3 : ℕ) = 4 then (37 : ℝ)/405 else
    if 3+1 = 4 ∨ 4+1 = 3 ∨ (3=0 ∧ 4=4) ∨ (3=4 ∧ 4=0)
    then 22/405 else 0) = _
  norm_num

lemma w40 : witness (4,0) = (22 : ℝ)/405 := by
  change (if (4 : ℕ) = 0 then (37 : ℝ)/405 else
    if 4+1 = 0 ∨ 0+1 = 4 ∨ (4=0 ∧ 0=4) ∨ (4=4 ∧ 0=0)
    then 22/405 else 0) = _
  norm_num

lemma w41 : witness (4,1) = (0 : ℝ)/405 := by
  change (if (4 : ℕ) = 1 then (37 : ℝ)/405 else
    if 4+1 = 1 ∨ 1+1 = 4 ∨ (4=0 ∧ 1=4) ∨ (4=4 ∧ 1=0)
    then 22/405 else 0) = _
  norm_num

lemma w42 : witness (4,2) = (0 : ℝ)/405 := by
  change (if (4 : ℕ) = 2 then (37 : ℝ)/405 else
    if 4+1 = 2 ∨ 2+1 = 4 ∨ (4=0 ∧ 2=4) ∨ (4=4 ∧ 2=0)
    then 22/405 else 0) = _
  norm_num

lemma w43 : witness (4,3) = (22 : ℝ)/405 := by
  change (if (4 : ℕ) = 3 then (37 : ℝ)/405 else
    if 4+1 = 3 ∨ 3+1 = 4 ∨ (4=0 ∧ 3=4) ∨ (4=4 ∧ 3=0)
    then 22/405 else 0) = _
  norm_num

lemma w44 : witness (4,4) = (37 : ℝ)/405 := by
  change (if (4 : ℕ) = 4 then (37 : ℝ)/405 else
    if 4+1 = 4 ∨ 4+1 = 4 ∨ (4=0 ∧ 4=4) ∨ (4=4 ∧ 4=0)
    then 22/405 else 0) = _
  norm_num

lemma witness_probability : symmetricProbability witness := by
  refine ⟨?_, ?_, ?_⟩
  · intro i j; fin_cases i <;> fin_cases j <;> norm_num [witness]
  · intro i j; fin_cases i <;> fin_cases j <;> norm_num [witness]
  · norm_num [sum_five, w00, w01, w02, w03, w04, w10, w11, w12, w13, w14, w20, w21, w22, w23, w24, w30, w31, w32, w33, w34, w40, w41, w42, w43, w44]

lemma witness_expectation (h : Fin 5 → ℝ) : 0 ≤ expectation witness h := by
  have he : expectation witness h =
      ((4*h 0+2*h 1-h 2+4*h 4)^2 +
       (4*h 0+4*h 1+2*h 2-h 3)^2 +
       (4*h 1+4*h 2+2*h 3-h 4)^2 +
       (-h 0+4*h 2+4*h 3+2*h 4)^2 +
       (2*h 0-h 1+4*h 3+4*h 4)^2) / 405 := by
    norm_num [expectation, sum_five, w00, w01, w02, w03, w04, w10, w11, w12, w13, w14, w20, w21, w22, w23, w24, w30, w31, w32, w33, w34, w40, w41, w42, w43, w44]
    ring
  rw [he]
  positivity

lemma witness_cycle : cycleGap witness = -7/81 := by
  norm_num [cycleGap, sum_five, w00, w01, w02, w03, w04, w10, w11, w12, w13, w14, w20, w21, w22, w23, w24, w30, w31, w32, w33, w34, w40, w41, w42, w43, w44]

lemma root :
    (∀ (n : ℕ) (P : Joint n), P ∈ mixtures n →
      ∀ h : Fin n → ℝ, 0 ≤ expectation P h) ∧
    (∀ P ∈ mixtures 5, 0 ≤ cycleGap P) ∧
    (∃ P : Joint 5, symmetricProbability P ∧
      (∀ h : Fin 5 → ℝ, 0 ≤ expectation P h) ∧ cycleGap P < 0 ∧ P ∉ mixtures 5) := by
  refine ⟨fun n P hP h => mixture_expectation hP h,
    fun P hP => mixture_cycle hP,
    witness, witness_probability, witness_expectation, ?_, ?_⟩
  · rw [witness_cycle]; norm_num
  · intro hh
    have hh' := mixture_cycle hh
    rw [witness_cycle] at hh'
    norm_num at hh'

end D7Dependence121922

theorem OMA.solution : type_of% @OMA.S_mo_121922.main := D7Dependence121922.root
