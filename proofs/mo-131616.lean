import OMAStatements.S_mo_131616

namespace OMA.X_mo_131616

open OMA.S_mo_131616 Real Finset

lemma exponential_lower {a b : ℝ} (ha : 0 < a) (hb : 0 < b) (t : ℝ) :
    min 1 b * |t| ≤ a * exp (t + t) / 2 - b * t + (b + 1) ^ 2 / (4 * a) := by
  by_cases ht : 0 ≤ t
  · have he := quadratic_le_exp_of_nonneg (show 0 ≤ t + t by positivity)
    have hm := mul_le_mul_of_nonneg_left he (show 0 ≤ a / 2 by positivity)
    have hc := mul_nonneg (show 0 ≤ 1 / (4 * a) by positivity)
      (sq_nonneg (2 * a * t - (b + 1)))
    have hq : 0 ≤ a * t ^ 2 - (b + 1) * t + (b + 1) ^ 2 / (4 * a) := by
      rw [show a * t ^ 2 - (b + 1) * t + (b + 1) ^ 2 / (4 * a) =
        1 / (4 * a) * (2 * a * t - (b + 1)) ^ 2 by field_simp; ring]
      exact hc
    rw [abs_of_nonneg ht]
    calc
      min 1 b * t ≤ 1 * t := mul_le_mul_of_nonneg_right (min_le_left _ _) ht
      _ ≤ a * exp (t + t) / 2 - b * t + (b + 1) ^ 2 / (4 * a) := by nlinarith only [hm, hq, ha.le, mul_nonneg ha.le ht]
  · rw [abs_of_nonpos (le_of_not_ge ht)]
    calc
      min 1 b * -t ≤ b * -t := mul_le_mul_of_nonneg_right (min_le_right _ _) (by linarith)
      _ ≤ a * exp (t + t) / 2 - b * t + (b + 1) ^ 2 / (4 * a) := by
        have h₁ : 0 ≤ a * exp (t + t) / 2 := by positivity
        have h₂ : 0 ≤ (b + 1) ^ 2 / (4 * a) := by positivity
        linarith only [h₁, h₂]

lemma energy_bound {n : ℕ} {A : Matrix (Fin n) (Fin n) ℝ} {b : Fin n → ℝ}
    (hA : ∀ i j, 0 < A i j) (hb : ∀ i, 0 < b i) (y : Fin n → ℝ) :
    (∑ i, min 1 (b i) * |y i|) ≤ energy A b y + ∑ i, (b i + 1) ^ 2 / (4 * A i i) := by
  have hdiag : (∑ i, A i i * exp (y i + y i)) ≤ ∑ i, ∑ j, A i j * exp (y i + y j) := by
    apply Finset.sum_le_sum
    intro i _
    exact Finset.single_le_sum (f := fun j => A i j * exp (y i + y j))
      (fun j _ => mul_nonneg (hA i j).le (exp_pos _).le) (mem_univ i)
  have hpoint := Finset.sum_le_sum (s := Finset.univ) (fun i _ => exponential_lower (hA i i) (hb i) (y i))
  rw [Finset.sum_add_distrib, Finset.sum_sub_distrib, ← Finset.sum_div] at hpoint
  unfold energy
  linarith only [hpoint, hdiag]

lemma exists_minimizer {n : ℕ} {A : Matrix (Fin n) (Fin n) ℝ} {b : Fin n → ℝ}
    (hA : ∀ i j, 0 < A i j) (hb : ∀ i, 0 < b i) :
    ∃ y : Fin n → ℝ, ∀ z, energy A b y ≤ energy A b z := by
  let E := energy A b
  let C := ∑ i, (b i + 1) ^ 2 / (4 * A i i)
  let S : Set (Fin n → ℝ) := {y | E y ≤ E 0}
  let R := fun i => (E 0 + C) / min 1 (b i)
  have hS : S ⊆ Set.Icc (-R) R := by
    intro y hy
    change E y ≤ E 0 at hy
    have hbound (i : Fin n) : |y i| ≤ R i := by
      have hp : 0 < min 1 (b i) := lt_min zero_lt_one (hb i)
      have hcoord : min 1 (b i) * |y i| ≤ ∑ j, min 1 (b j) * |y j| :=
        Finset.single_le_sum (fun j _ => mul_nonneg (le_min zero_le_one (hb j).le) (abs_nonneg _))
          (mem_univ i)
      have hyE : energy A b y ≤ E 0 := hy
      exact (le_div_iff₀' hp).mpr (hcoord.trans ((energy_bound hA hb y).trans (by
        linarith only [hyE])))
    exact ⟨fun i => (abs_le.mp (hbound i)).1, fun i => (abs_le.mp (hbound i)).2⟩
  have hE : Continuous E := by unfold E energy; fun_prop
  have hcompact : IsCompact S := isCompact_Icc.of_isClosed_subset (isClosed_le hE continuous_const) hS
  have h0 : (0 : Fin n → ℝ) ∈ S := by change E 0 ≤ E 0; exact le_rfl
  obtain ⟨y, hy, hmin⟩ := hcompact.exists_isMinOn ⟨0, h0⟩ hE.continuousOn
  refine ⟨y, fun z => ?_⟩
  by_cases hz : z ∈ S
  · exact hmin hz
  · exact (hmin h0).trans (le_of_not_ge hz)

def coordStep {n : ℕ} (i j : Fin n) : ℝ := if i = j then 1 else 0

noncomputable def shifted {n : ℕ} (y : Fin n → ℝ) (i : Fin n) (t : ℝ) : Fin n → ℝ :=
  fun j => y j + t * coordStep i j

lemma shifted_deriv {n : ℕ} (y : Fin n → ℝ) (i j : Fin n) :
    HasDerivAt (fun t => shifted y i t j) (coordStep i j) 0 := by
  simpa [shifted] using ((hasDerivAt_id (0 : ℝ)).mul_const (coordStep i j)).const_add (y j)

lemma quadratic_term_deriv {n : ℕ} (A : Matrix (Fin n) (Fin n) ℝ) (y : Fin n → ℝ) (i j k : Fin n) :
    HasDerivAt (fun t => A j k * exp (shifted y i t j + shifted y i t k))
      (A j k * (exp (y j + y k) * (coordStep i j + coordStep i k))) 0 := by
  simpa [shifted] using ((shifted_deriv y i j |>.add (shifted_deriv y i k)).exp).const_mul (A j k)

lemma sum_symmetric_derivative {n : ℕ} {A : Matrix (Fin n) (Fin n) ℝ}
    (hA : ∀ i j, A i j = A j i) (y : Fin n → ℝ) (i : Fin n) :
    (∑ j, ∑ k, A j k * (exp (y j + y k) * (coordStep i j + coordStep i k))) =
      2 * ∑ j, A i j * exp (y i + y j) := by
  classical
  simp_rw [← mul_assoc, mul_add, Finset.sum_add_distrib]
  have h₁ : (∑ j, ∑ k, A j k * exp (y j + y k) * coordStep i j) =
      ∑ k, A i k * exp (y i + y k) := by
    simp_rw [← Finset.sum_mul]
    simp [coordStep, mul_ite]
  have h₂ : (∑ j, ∑ k, A j k * exp (y j + y k) * coordStep i k) =
      ∑ j, A i j * exp (y i + y j) := by
    simp only [coordStep, mul_ite, mul_one, mul_zero, Finset.sum_ite_eq, mem_univ, if_true]
    apply Finset.sum_congr rfl
    intro j _
    rw [hA j i, add_comm (y j)]
  rw [h₁, h₂, two_mul]

lemma energy_deriv {n : ℕ} {A : Matrix (Fin n) (Fin n) ℝ} {b : Fin n → ℝ}
    (hA : ∀ i j, A i j = A j i) (y : Fin n → ℝ) (i : Fin n) :
    HasDerivAt (fun t => energy A b (shifted y i t))
      ((∑ j, A i j * exp (y i) * exp (y j)) - b i) 0 := by
  have hD := HasDerivAt.fun_sum (u := Finset.univ) (fun j (_ : j ∈ Finset.univ) =>
    HasDerivAt.fun_sum (u := Finset.univ) (fun k (_ : k ∈ Finset.univ) => quadratic_term_deriv A y i j k))
  have hB := HasDerivAt.fun_sum (u := Finset.univ) (fun j (_ : j ∈ Finset.univ) =>
    (shifted_deriv y i j).const_mul (b j))
  refine ((hD.div_const 2).sub hB).congr_deriv ?_
  rw [sum_symmetric_derivative hA]
  simp only [coordStep, mul_ite, mul_one, mul_zero, Finset.sum_ite_eq, mem_univ, if_true]
  simp_rw [exp_add, mul_assoc]
  ring

end OMA.X_mo_131616

open OMA.S_mo_131616 OMA.X_mo_131616

theorem OMA.solution : type_of% @OMA.S_mo_131616.main := by
  intro n A b hA hSym hb
  obtain ⟨y, hy⟩ := exists_minimizer hA hb
  refine ⟨y, hy, fun i => ?_⟩
  have hzero : shifted y i 0 = y := by
    funext j
    simp [shifted]
  have hL : IsLocalMin (fun t => energy A b (shifted y i t)) 0 :=
    Filter.Eventually.of_forall fun t => by
      change energy A b (shifted y i 0) ≤ energy A b (shifted y i t)
      rw [hzero]
      exact hy _
  have hz := hL.hasDerivAt_eq_zero (energy_deriv hSym y i)
  exact sub_eq_zero.mp hz
