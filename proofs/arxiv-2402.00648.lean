import OMAStatements.S_arxiv_2402_00648

open scoped BigOperators
open OMA.S_arxiv_2402_00648

namespace MobiusAlignment

noncomputable section

private def numerator (m : Fin 4 → ℂ) (x : ℂ) := m 0 * x + m 1

private def denominator (m : Fin 4 → ℂ) (x : ℂ) := m 2 * x + m 3

private def determinant (m : Fin 4 → ℂ) := m 0 * m 3 - m 1 * m 2

private def normalized (m : Fin 4 → ℂ) : Prop :=
  ∃ j, m j = 1 ∧ ∀ k < j, m k = 0

private def stationary {n : ℕ} (x y : Fin n → ℂ) (m : Fin 4 → ℂ) : Prop :=
  ∀ v : Fin 4 → ℂ,
    ∑ i, (numerator m (x i) / denominator m (x i) - y i) *
      ((numerator v (x i) * denominator m (x i) -
        numerator m (x i) * denominator v (x i)) / denominator m (x i) ^ 2) = 0

private lemma critical_iff {n : ℕ} (x y : Fin n → ℝ) (m : Fin 4 → ℂ) :
    IsCritical x y m ↔ normalized m ∧ determinant m ≠ 0 ∧
      (∀ i, denominator m (x i) ≠ 0) ∧
      stationary (fun i => x i) (fun i => y i) m := by
  simp only [IsCritical, normalized, determinant, numerator, denominator, stationary, sub_ne_zero]

private def scale (s : ℂ) (m : Fin 4 → ℂ) : Fin 4 → ℂ := fun i => s * m i

private lemma numerator_scale (s : ℂ) (m : Fin 4 → ℂ) (x : ℂ) :
    numerator (scale s m) x = s * numerator m x := by
  unfold numerator scale
  ring

private lemma denominator_scale (s : ℂ) (m : Fin 4 → ℂ) (x : ℂ) :
    denominator (scale s m) x = s * denominator m x := by
  unfold denominator scale
  ring

private lemma determinant_scale (s : ℂ) (m : Fin 4 → ℂ) :
    determinant (scale s m) = s ^ 2 * determinant m := by
  unfold determinant scale
  ring

private lemma normalized_scale_unique (s : ℂ) (hs : s ≠ 0) (m : Fin 4 → ℂ)
    (hm : normalized m) (hsm : normalized (scale s m)) : s = 1 := by
  obtain ⟨j, hj, hjzero⟩ := hm
  obtain ⟨k, hk, hkzero⟩ := hsm
  have hkj : k = j := by
    rcases lt_trichotomy k j with h | h | h
    · simp [scale, hjzero k h] at hk
    · exact h
    · have hz := hkzero j h
      simp [scale, hj, hs] at hz
  subst k
  simpa [scale, hj] using hk

private lemma exists_normalized_scale (m : Fin 4 → ℂ) (hm : m ≠ 0) :
    ∃ s : ℂ, s ≠ 0 ∧ normalized (scale s m) := by
  classical
  have h : ∃ k : ℕ, ∃ hk : k < 4, m ⟨k, hk⟩ ≠ 0 := by
    by_contra! hn
    apply hm
    funext i
    exact hn i i.isLt
  obtain ⟨hj, hne⟩ := Nat.find_spec h
  let j : Fin 4 := ⟨Nat.find h, hj⟩
  refine ⟨(m j)⁻¹, inv_ne_zero hne, j, inv_mul_cancel₀ hne, ?_⟩
  intro k hk
  have hz : m k = 0 := by
    by_contra hnk
    exact Nat.find_min h hk ⟨k.isLt, hnk⟩
  simp [scale, hz]

private lemma stationary_scale_iff {n : ℕ} (x y : Fin n → ℂ)
    (m : Fin 4 → ℂ) (hd : ∀ i, denominator m (x i) ≠ 0) (s : ℂ) (hs : s ≠ 0) :
    stationary x y (scale s m) ↔ stationary x y m := by
  unfold stationary
  have heq (v : Fin 4 → ℂ) :
      (∑ i, (numerator (scale s m) (x i) / denominator (scale s m) (x i) - y i) *
        ((numerator v (x i) * denominator (scale s m) (x i) -
          numerator (scale s m) (x i) * denominator v (x i)) /
            denominator (scale s m) (x i) ^ 2)) =
      s⁻¹ * ∑ i, (numerator m (x i) / denominator m (x i) - y i) *
        ((numerator v (x i) * denominator m (x i) -
          numerator m (x i) * denominator v (x i)) / denominator m (x i) ^ 2) := by
    rw [Finset.mul_sum]
    apply Finset.sum_congr rfl
    intro i _
    rw [numerator_scale, denominator_scale]
    field_simp [hd i, hs]
  simp only [heq, mul_eq_zero, inv_eq_zero, hs, false_or]

-- A nonaffine Möbius map has a unique pole and can be written as a + b / (x - t).
private def chart (a b t : ℂ) : Fin 4 → ℂ := ![a, b - a * t, 1, -t]

private lemma chart_det (a b t : ℂ) : determinant (chart a b t) = -b := by
  simp [determinant, chart]
  ring

private lemma chart_den (a b t z : ℂ) : denominator (chart a b t) z = z - t := by
  simp [denominator, chart, sub_eq_add_neg]

private lemma chart_num (a b t z : ℂ) : numerator (chart a b t) z = a * (z - t) + b := by
  simp [numerator, chart]
  ring

private lemma chart_ratio (a b t z : ℂ) (h : z - t ≠ 0) :
    numerator (chart a b t) z / denominator (chart a b t) z =
      a + b / (z - t) := by
  rw [chart_num, chart_den]
  field_simp

private lemma chart_repr (m : Fin 4 → ℂ) (hc : m 2 ≠ 0) :
    m = scale (m 2) (chart (m 0 / m 2) ((m 1 - m 0 * (m 3 / m 2)) / m 2)
      (-(m 3 / m 2))) := by
  funext j
  fin_cases j <;> simp [chart, scale] <;> field_simp <;> ring

private lemma chart_direction (a b t z : ℂ) (h : z - t ≠ 0) (v : Fin 4 → ℂ) :
    (numerator v z * denominator (chart a b t) z -
      numerator (chart a b t) z * denominator v z) / denominator (chart a b t) z ^ 2 =
    (v 0 - a * v 2) +
      ((v 0 - a * v 2) * t + v 1 - a * v 3 - b * v 2) / (z - t) -
      b * (v 2 * t + v 3) / (z - t) ^ 2 := by
  rw [chart_num, chart_den]
  unfold numerator denominator
  field_simp
  ring

private lemma chart_stationary {n : ℕ} (x y : Fin n → ℂ) (a b t : ℂ)
    (hb : b ≠ 0) (hd : ∀ i, x i - t ≠ 0) :
    stationary x y (chart a b t) ↔
      let r := fun i => a + b / (x i - t) - y i
      (∑ i, r i) = 0 ∧ (∑ i, r i / (x i - t)) = 0 ∧
        (∑ i, r i / (x i - t) ^ 2) = 0 := by
  let r := fun i => a + b / (x i - t) - y i
  change _ ↔ (∑ i, r i) = 0 ∧ (∑ i, r i / (x i - t)) = 0 ∧
    (∑ i, r i / (x i - t) ^ 2) = 0
  unfold stationary
  have hsum (v : Fin 4 → ℂ) :
      (∑ i, (numerator (chart a b t) (x i) / denominator (chart a b t) (x i) - y i) *
        ((numerator v (x i) * denominator (chart a b t) (x i) -
          numerator (chart a b t) (x i) * denominator v (x i)) /
            denominator (chart a b t) (x i) ^ 2)) =
      (v 0 - a * v 2) * (∑ i, r i) +
        ((v 0 - a * v 2) * t + v 1 - a * v 3 - b * v 2) *
          (∑ i, r i / (x i - t)) -
        b * (v 2 * t + v 3) * (∑ i, r i / (x i - t) ^ 2) := by
    simp_rw [Finset.mul_sum, ← Finset.sum_add_distrib, ← Finset.sum_sub_distrib]
    apply Finset.sum_congr rfl
    intro i _
    rw [chart_direction a b t _ (hd i), chart_ratio a b t _ (hd i)]
    change r i * _ = _
    simp only [div_eq_mul_inv]
    ring
  simp only [hsum]
  constructor
  · intro h
    refine ⟨?_, ?_, ?_⟩
    · simpa using h ![1, -t, 0, 0]
    · simpa using h ![0, 1, 0, 0]
    · simpa [hb] using h ![0, a, 0, 1]
  · rintro ⟨h₀, h₁, h₂⟩ v
    simp [h₀, h₁, h₂]

open Polynomial

private def polePoly {R : Type*} [CommRing R] {n : ℕ} (x : Fin n → R) : R[X] :=
  ∏ i, (X - C (x i))

private def lagrangePoly {R : Type*} [CommRing R] {n : ℕ} (x : Fin n → R) (i : Fin n) :
    R[X] := ∏ j ∈ Finset.univ.erase i, (X - C (x j))

-- Clear the common pole denominator after subtracting the mean.
private def centeredPoly {R : Type*} [CommRing R] {n : ℕ} (x : Fin n → R) (i : Fin n) :
    R[X] := C (n : R) * lagrangePoly x i - ∑ j, lagrangePoly x j

private def projectionPoly {R : Type*} [CommRing R] {n : ℕ} (x y : Fin n → R) : R[X] :=
  ∑ i, C (y i) * centeredPoly x i

private def normPoly {R : Type*} [CommRing R] {n : ℕ} (x : Fin n → R) : R[X] :=
  ∑ i, centeredPoly x i ^ 2

private def criticalPoly {R : Type*} [CommRing R] {n : ℕ} (x y : Fin n → R) : R[X] :=
  2 * (projectionPoly x y).derivative * normPoly x -
    projectionPoly x y * (normPoly x).derivative

private lemma pole_factor {R : Type*} [CommRing R] {n : ℕ} (x : Fin n → R) (i : Fin n) :
    polePoly x = (X - C (x i)) * lagrangePoly x i := by
  symm
  exact Finset.mul_prod_erase Finset.univ (fun j : Fin n => X - C (x j)) (Finset.mem_univ i)

private lemma centered_sum {R : Type*} [CommRing R] {n : ℕ} (x : Fin n → R) :
    ∑ i, centeredPoly x i = 0 := by
  simp [centeredPoly, Finset.sum_sub_distrib, ← Finset.mul_sum]

private lemma centered_eval {n : ℕ} (x : Fin n → ℂ) (t : ℂ)
    (h : ∀ i, t - x i ≠ 0) (i : Fin n) :
    (centeredPoly x i).eval t =
      (polePoly x).eval t * ((n : ℂ) / (t - x i) - ∑ j, 1 / (t - x j)) := by
  have hL (j : Fin n) : (lagrangePoly x j).eval t = (polePoly x).eval t / (t - x j) := by
    rw [pole_factor x j]
    simp [h j]
  simp only [centeredPoly, eval_sub, eval_mul, eval_C, eval_finsetSum, hL]
  rw [mul_sub, Finset.mul_sum]
  congr 1
  · ring
  · congr 1
    funext j
    ring

private lemma centered_derivative_eval {n : ℕ} (x : Fin n → ℂ) (t : ℂ)
    (h : ∀ i, t - x i ≠ 0) (i : Fin n) :
    (centeredPoly x i).derivative.eval t =
      (polePoly x).derivative.eval t * ((n : ℂ) / (t - x i) - ∑ j, 1 / (t - x j)) -
      (polePoly x).eval t * ((n : ℂ) / (t - x i) ^ 2 - ∑ j, 1 / (t - x j) ^ 2) := by
  have hL (j : Fin n) : (lagrangePoly x j).derivative.eval t =
      (polePoly x).derivative.eval t / (t - x j) - (polePoly x).eval t / (t - x j) ^ 2 := by
    rw [pole_factor x j, derivative_mul]
    simp only [derivative_sub, derivative_X, derivative_C, sub_zero, one_mul, eval_add,
      eval_mul, eval_sub, eval_X, eval_C]
    field_simp [h j]
    ring
  simp only [centeredPoly, derivative_sub, derivative_C_mul, map_sum, eval_sub, eval_mul, eval_C,
    eval_finsetSum, hL, Finset.sum_sub_distrib, mul_sub]
  simp_rw [Finset.mul_sum, div_eq_mul_inv, one_mul]
  ring

private lemma norm_derivative {R : Type*} [CommRing R] {n : ℕ} (x : Fin n → R) :
    (normPoly x).derivative = 2 * ∑ i, centeredPoly x i * (centeredPoly x i).derivative := by
  simp only [normPoly, map_sum, derivative_pow, Nat.cast_ofNat, C_ofNat, Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro i _
  ring

private lemma pole_eval_ne_zero {n : ℕ} (x : Fin n → ℂ) (t : ℂ)
    (h : ∀ i, t - x i ≠ 0) : (polePoly x).eval t ≠ 0 := by
  simp only [polePoly, eval_prod, eval_sub, eval_X, eval_C]
  exact Finset.prod_ne_zero_iff.mpr (fun i _ => h i)

private lemma chartFit {n : ℕ} (x y : Fin n → ℂ) (a b t : ℂ)
    (hn : (n : ℂ) ≠ 0) (hb : b ≠ 0) (hx : ∀ i, t - x i ≠ 0) :
    stationary x y (chart a b t) ↔
      a = ((∑ i, y i) + b * ∑ i, 1 / (t - x i)) / n ∧
      (-b / ((n : ℂ) * (polePoly x).eval t)) * (normPoly x).eval t =
        (projectionPoly x y).eval t ∧
      (-b / ((n : ℂ) * (polePoly x).eval t)) * (normPoly x).derivative.eval t =
        2 * (projectionPoly x y).derivative.eval t := by
  let P := (polePoly x).eval t
  let Q := (polePoly x).derivative.eval t
  let u := fun i => 1 / (t - x i)
  let v := fun i => 1 / (t - x i) ^ 2
  let w := fun i => (centeredPoly x i).eval t
  let dw := fun i => (centeredPoly x i).derivative.eval t
  let r := fun i => a - b * u i - y i
  let β := -b / ((n : ℂ) * P)
  have hP : P ≠ 0 := pole_eval_ne_zero x t hx
  have hu (i) : u i = -(1 / (x i - t)) := by
    dsimp [u]
    rw [← neg_sub, div_neg]
  have hv (i) : v i = 1 / (x i - t) ^ 2 := by
    dsimp [v]
    rw [← neg_sub, neg_sq]
  have hw (i) : w i = P * ((n : ℂ) * u i - ∑ j, u j) := by
    simpa only [u, div_eq_mul_inv, one_mul] using centered_eval x t hx i
  have hdw (i) : dw i = Q * ((n : ℂ) * u i - ∑ j, u j) -
      P * ((n : ℂ) * v i - ∑ j, v j) := by
    simpa only [u, v, div_eq_mul_inv, one_mul] using centered_derivative_eval x t hx i
  have hsumw : ∑ i, w i = 0 := by
    simpa only [w, ← eval_finsetSum, centered_sum, eval_zero]
  have hsumdw : ∑ i, dw i = 0 := by
    simp only [dw, ← eval_finsetSum, ← map_sum, centered_sum, derivative_zero, eval_zero]
  have hr (i) : a + b / (x i - t) - y i = r i := by
    rw [show r i = a - b * u i - y i from rfl, hu]
    ring
  rw [chart_stationary x y a b t hb (fun i => sub_ne_zero.mpr (Ne.symm (sub_ne_zero.mp (hx i))))]
  simp only [hr]
  have hru : (∑ i, r i / (x i - t)) = -(∑ i, r i * u i) := by
    simp_rw [hu, mul_neg, Finset.sum_neg_distrib, neg_neg, div_eq_mul_inv, one_mul]
  have hrv : (∑ i, r i / (x i - t) ^ 2) = ∑ i, r i * v i := by
    simp_rw [hv, div_eq_mul_inv, one_mul]
  rw [hru, hrv, neg_eq_zero]
  change (_ ∧ _ ∧ _) ↔ a = _ ∧ β * _ = _ ∧ β * _ = _
  have hzero : (∑ i, r i) = 0 ↔ a = ((∑ i, y i) + b * ∑ i, u i) / n := by
    change _ ↔ a = _
    simp only [r, Finset.sum_sub_distrib, Finset.sum_const, Finset.card_univ,
      Fintype.card_fin, nsmul_eq_mul, ← Finset.mul_sum]
    rw [eq_div_iff hn]
    constructor <;> intro he <;> linear_combination he
  rw [hzero]
  refine and_congr_right fun ha => ?_
  have hrzero := hzero.mpr ha
  have hprodw : (∑ i, r i * w i) = P * (n : ℂ) * (∑ i, r i * u i) := by
    calc
      _ = ∑ i, (P * (n : ℂ) * (r i * u i) - (P * ∑ j, u j) * r i) := by
        apply Finset.sum_congr rfl
        intro i _
        rw [hw]
        ring
      _ = _ := by
        rw [Finset.sum_sub_distrib, ← Finset.mul_sum, ← Finset.mul_sum, hrzero, mul_zero, sub_zero]
  have hproddw : (∑ i, r i * dw i) =
      Q * (n : ℂ) * (∑ i, r i * u i) - P * (n : ℂ) * (∑ i, r i * v i) := by
    calc
      _ = ∑ i, (Q * (n : ℂ) * (r i * u i) - P * (n : ℂ) * (r i * v i) -
        (Q * (∑ j, u j) - P * (∑ j, v j)) * r i) := by
        apply Finset.sum_congr rfl
        intro i _
        rw [hdw]
        ring
      _ = _ := by
        simp only [Finset.sum_sub_distrib, ← Finset.mul_sum, hrzero, mul_zero, sub_zero]
  have hfit (i) : r i = β * w i + (∑ j, y j) / n - y i := by
    rw [show r i = a - b * u i - y i from rfl, ha, hw]
    dsimp only [β]
    field_simp
    ring
  have hdot (z : Fin n → ℂ) (hz : ∑ i, z i = 0) :
      (∑ i, r i * z i) = β * (∑ i, w i * z i) - ∑ i, y i * z i := by
    simp only [hfit, sub_mul, add_mul, Finset.sum_sub_distrib, Finset.sum_add_distrib]
    rw [← Finset.mul_sum, hz, mul_zero, add_zero, Finset.mul_sum]
    congr 1
    apply Finset.sum_congr rfl
    intro i _
    ring
  have hfitw : (∑ i, r i * w i) =
      β * (normPoly x).eval t - (projectionPoly x y).eval t := by
    simpa only [normPoly, projectionPoly, eval_finsetSum, eval_pow, eval_mul, eval_C,
      pow_two, w] using hdot w hsumw
  have hfitdw : 2 * (∑ i, r i * dw i) =
      β * (normPoly x).derivative.eval t - 2 * (projectionPoly x y).derivative.eval t := by
    rw [hdot dw hsumdw, norm_derivative]
    simp only [projectionPoly, map_sum, derivative_C_mul, eval_mul, eval_ofNat,
      eval_finsetSum, eval_C, w, dw]
    ring
  constructor
  · rintro ⟨h₁, h₂⟩
    rw [h₁, mul_zero] at hprodw
    rw [h₁, h₂, mul_zero, mul_zero, sub_zero] at hproddw
    rw [hprodw] at hfitw
    rw [hproddw, mul_zero] at hfitdw
    exact ⟨sub_eq_zero.mp hfitw.symm, sub_eq_zero.mp hfitdw.symm⟩
  · rintro ⟨h₁, h₂⟩
    rw [h₁, sub_self, hprodw] at hfitw
    have hu0 := (mul_eq_zero.mp hfitw).resolve_left (mul_ne_zero hP hn)
    rw [h₂, sub_self, hproddw, hu0, mul_zero, zero_sub] at hfitdw
    have hv0 := (mul_eq_zero.mp hfitdw).resolve_left (by norm_num)
    rw [neg_eq_zero] at hv0
    exact ⟨hu0, (mul_eq_zero.mp hv0).resolve_left (mul_ne_zero hP hn)⟩



private lemma normalized_scale_eq (m : Fin 4 → ℂ) (s₁ s₂ : ℂ)
    (hs₁ : s₁ ≠ 0) (hs₂ : s₂ ≠ 0)
    (h₁ : normalized (scale s₁ m)) (h₂ : normalized (scale s₂ m)) :
    scale s₁ m = scale s₂ m := by
  have he : scale (s₂ / s₁) (scale s₁ m) = scale s₂ m := by
    funext i
    simp [scale, div_mul_cancel₀ s₂ hs₁, div_mul_eq_mul_div, mul_assoc]
    field_simp
  have hs := normalized_scale_unique (s₂ / s₁) (div_ne_zero hs₂ hs₁) _ h₁ (he ▸ h₂)
  rw [hs, show scale 1 (scale s₁ m) = scale s₁ m from by funext i; simp [scale]] at he
  exact he

private def fittedB {n : ℕ} (x y : Fin n → ℂ) (t : ℂ) : ℂ :=
  -((n : ℂ) * (polePoly x).eval t) * ((projectionPoly x y).eval t / (normPoly x).eval t)

private def fittedA {n : ℕ} (x y : Fin n → ℂ) (t : ℂ) : ℂ :=
  ((∑ i, y i) + fittedB x y t * ∑ i, 1 / (t - x i)) / n

private lemma fittedB_ne_zero {n : ℕ} (x y : Fin n → ℂ) (t : ℂ)
    (hn : (n : ℂ) ≠ 0) (hP : (polePoly x).eval t ≠ 0)
    (hA : (projectionPoly x y).eval t ≠ 0) (hB : (normPoly x).eval t ≠ 0) :
    fittedB x y t ≠ 0 :=
  mul_ne_zero (neg_ne_zero.mpr (mul_ne_zero hn hP)) (div_ne_zero hA hB)

private lemma fitted_iff {n : ℕ} (x y : Fin n → ℂ) (a b t : ℂ)
    (hn : (n : ℂ) ≠ 0) (hb : b ≠ 0) (hx : ∀ i, t - x i ≠ 0)
    (hB : (normPoly x).eval t ≠ 0) :
    stationary x y (chart a b t) ↔
      a = fittedA x y t ∧ b = fittedB x y t ∧ (criticalPoly x y).eval t = 0 := by
  rw [chartFit x y a b t hn hb hx]
  have hP := pole_eval_ne_zero x t hx
  have he₁ : -b / ((n : ℂ) * (polePoly x).eval t) * (normPoly x).eval t =
      (projectionPoly x y).eval t ↔ b = fittedB x y t := by
    unfold fittedB
    field_simp
    constructor <;> intro h <;> linear_combination -h
  have he₂ (h : b = fittedB x y t) :
      -b / ((n : ℂ) * (polePoly x).eval t) * (normPoly x).derivative.eval t =
        2 * (projectionPoly x y).derivative.eval t ↔ (criticalPoly x y).eval t = 0 := by
    subst b
    simp only [fittedB, neg_mul, neg_neg, criticalPoly, eval_sub, eval_mul, eval_ofNat]
    field_simp
    constructor <;> intro h <;> linear_combination -h
  constructor
  · rintro ⟨ha, h₁, h₂⟩
    rw [he₁] at h₁
    exact ⟨by simpa only [fittedA, h₁] using ha, h₁, (he₂ h₁).mp h₂⟩
  · rintro ⟨ha, h₁, h₂⟩
    exact ⟨by simpa only [fittedA, h₁] using ha, he₁.mpr h₁, (he₂ h₁).mpr h₂⟩



private def finiteCriticalEquiv {n : ℕ} (X Y : Fin n → ℝ) (hn : (n : ℂ) ≠ 0)
    (hfinite : ∀ m, IsCritical X Y m → m 2 ≠ 0)
    (hAB : ∀ t, (projectionPoly (fun i => (X i : ℂ)) (fun i => (Y i : ℂ))).eval t = 0 →
      (normPoly (fun i => (X i : ℂ))).eval t ≠ 0)
    (hroots : ∀ t, (criticalPoly (fun i => (X i : ℂ)) (fun i => (Y i : ℂ))).eval t = 0 →
      (∀ i, t - (X i : ℂ) ≠ 0) ∧
      (projectionPoly (fun i => (X i : ℂ)) (fun i => (Y i : ℂ))).eval t ≠ 0 ∧
      (normPoly (fun i => (X i : ℂ))).eval t ≠ 0) :
    {m : Fin 4 → ℂ // IsCritical X Y m} ≃
      {t : ℂ // (criticalPoly (fun i => (X i : ℂ)) (fun i => (Y i : ℂ))).eval t = 0} := by
  let x : Fin n → ℂ := fun i => X i
  let y : Fin n → ℂ := fun i => Y i
  have reduced (m : Fin 4 → ℂ) (hm : IsCritical X Y m) :
      let t := -(m 3 / m 2)
      (criticalPoly x y).eval t = 0 ∧
        m = scale (m 2) (chart (fittedA x y t) (fittedB x y t) t) := by
    let t := -(m 3 / m 2)
    let a := m 0 / m 2
    let b := (m 1 - m 0 * (m 3 / m 2)) / m 2
    have hc := hfinite m hm
    have hre : m = scale (m 2) (chart a b t) := chart_repr m hc
    obtain ⟨_, hdet, hd, hs⟩ := (critical_iff X Y m).mp hm
    rw [hre, determinant_scale, chart_det] at hdet
    have hb : b ≠ 0 := by
      intro hzero
      simp [hzero] at hdet
    rw [hre] at hd hs
    have hx (i) : t - x i ≠ 0 := by
      specialize hd i
      change denominator (scale (m 2) (chart a b t)) (x i) ≠ 0 at hd
      rw [denominator_scale, chart_den, mul_ne_zero_iff] at hd
      rw [← neg_sub]
      exact neg_ne_zero.mpr hd.2
    have hstationary : stationary x y (chart a b t) :=
      (stationary_scale_iff x y _ (fun i => by rw [chart_den, ← neg_sub]; exact neg_ne_zero.mpr (hx i))
        (m 2) hc).mp hs
    have hfit := (chartFit x y a b t hn hb hx).mp hstationary
    have hB : (normPoly x).eval t ≠ 0 := by
      intro hz
      have haz : (projectionPoly x y).eval t = 0 := by
        simpa [hz] using hfit.2.1.symm
      exact hAB t haz hz
    obtain ⟨ha, hb', ht⟩ := (fitted_iff x y a b t hn hb hx hB).mp hstationary
    refine ⟨ht, ?_⟩
    rw [← ha, ← hb']
    exact hre
  apply Equiv.ofBijective (fun m => ⟨-(m.val 3 / m.val 2), (reduced m.val m.property).1⟩)
  constructor
  · intro m m' he
    have hv : -(m.val 3 / m.val 2) = -(m'.val 3 / m'.val 2) := congrArg Subtype.val he
    let t := -(m.val 3 / m.val 2)
    let c := chart (fittedA x y t) (fittedB x y t) t
    have hm₁ : m.val = scale (m.val 2) c := (reduced m.val m.property).2
    have hm₂ : m'.val = scale (m'.val 2) c := by
      simpa only [← hv] using (reduced m'.val m'.property).2
    have hm₁n := (critical_iff X Y m.val).mp m.property |>.1
    have hm₂n := (critical_iff X Y m'.val).mp m'.property |>.1
    apply Subtype.ext
    exact hm₁.trans ((normalized_scale_eq c (m.val 2) (m'.val 2)
      (hfinite _ m.property) (hfinite _ m'.property) (hm₁ ▸ hm₁n) (hm₂ ▸ hm₂n)).trans hm₂.symm)
  · intro ⟨t, ht⟩
    obtain ⟨hx, hA, hB⟩ := hroots t ht
    let a := fittedA x y t
    let b := fittedB x y t
    let c := chart a b t
    have hc : c ≠ 0 := by
      intro h
      have h' := congrFun h (2 : Fin 4)
      simp [c, chart] at h'
    obtain ⟨s, hs, hnrm⟩ := exists_normalized_scale c hc
    have hb : b ≠ 0 := fittedB_ne_zero x y t hn (pole_eval_ne_zero x t hx) hA hB
    have hd : ∀ i, denominator c (x i) ≠ 0 := fun i => by
      change denominator (chart a b t) (x i) ≠ 0
      rw [chart_den, ← neg_sub]
      exact neg_ne_zero.mpr (hx i)
    have hm : IsCritical X Y (scale s c) := by
      apply (critical_iff X Y _).mpr
      refine ⟨hnrm, ?_, ?_, ?_⟩
      · simp [c, determinant_scale, chart_det, hs, hb]
      · intro i
        exact (denominator_scale s c (x i)).symm ▸ mul_ne_zero hs (hd i)
      · apply (stationary_scale_iff x y c hd s hs).mpr
        exact (fitted_iff x y a b t hn hb hx hB).mpr ⟨rfl, rfl, ht⟩
    refine ⟨⟨scale s c, hm⟩, Subtype.ext ?_⟩
    change -(scale s c 3 / scale s c 2) = t
    simp [scale, c, chart, neg_div, mul_comm s t, hs]



private lemma pole_derivative {R : Type*} [CommRing R] {n : ℕ} (x : Fin n → R) :
    (polePoly x).derivative = ∑ i, lagrangePoly x i := by
  classical
  rw [polePoly, derivative_prod_finset]
  simp [lagrangePoly]

private lemma norm_by_pole {R : Type*} [CommRing R] {n : ℕ} (x : Fin n → R) :
    normPoly x =
      C (n : R) * ((C (n : R) - 1) * (polePoly x).derivative ^ 2 -
        C (n : R) * polePoly x * (polePoly x).derivative.derivative) := by
  let P := polePoly x
  let L := lagrangePoly x
  have hQ : P.derivative = ∑ i, L i := pole_derivative x
  have hL (i : Fin n) : P * (L i).derivative =
      P.derivative * L i - L i ^ 2 := by
    change polePoly x * (lagrangePoly x i).derivative =
      (polePoly x).derivative * lagrangePoly x i - lagrangePoly x i ^ 2
    rw [pole_factor x i, derivative_mul, derivative_sub, derivative_X, derivative_C]
    ring
  have hP : P * P.derivative.derivative = P.derivative ^ 2 - ∑ i, L i ^ 2 := by
    calc
      _ = P * ∑ i, (L i).derivative := by rw [congrArg derivative hQ, map_sum]
      _ = ∑ i, (P.derivative * L i - L i ^ 2) := by simp_rw [Finset.mul_sum, hL]
      _ = _ := by rw [Finset.sum_sub_distrib, ← Finset.mul_sum, ← hQ, pow_two]
  have hs : ∑ i, L i ^ 2 = P.derivative ^ 2 - P * P.derivative.derivative := by
    linear_combination hP
  change (∑ i, (C (n : R) * L i - ∑ j, L j) ^ 2) = _
  change _ = C (n : R) * ((C (n : R) - 1) * P.derivative ^ 2 -
    C (n : R) * P * P.derivative.derivative)
  rw [← hQ]
  calc
    _ = ∑ i, (C (n : R) ^ 2 * L i ^ 2 -
        (2 * C (n : R) * P.derivative) * L i + P.derivative ^ 2) := by
      apply Finset.sum_congr rfl
      intro i _
      ring
    _ = _ := by
      simp only [Finset.sum_add_distrib, Finset.sum_sub_distrib, ← Finset.mul_sum,
        ← hQ, hs, Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul, C_eq_natCast]
      ring

private lemma lagrange_degree {R : Type*} [CommRing R] [IsDomain R] {n : ℕ}
    (x : Fin n → R) (i : Fin n) :
    (lagrangePoly x i).natDegree = n - 1 := by
  unfold lagrangePoly
  rw [natDegree_prod _ _ fun j _ => X_sub_C_ne_zero (x j)]
  simp

private lemma lagrange_monic {R : Type*} [CommRing R] {n : ℕ} (x : Fin n → R) (i : Fin n) :
    (lagrangePoly x i).Monic := by
  exact monic_prod_of_monic _ _ fun j _ => monic_X_sub_C (x j)

private lemma centered_degree {R : Type*} [CommRing R] [IsDomain R] {n : ℕ}
    (hn : 2 ≤ n) (x : Fin n → R) (i : Fin n) :
    (centeredPoly x i).natDegree ≤ n - 2 := by
  apply natDegree_le_iff_coeff_eq_zero.mpr
  intro k hk
  have hci (j : Fin n) : (lagrangePoly x j).coeff k = if k = n - 1 then 1 else 0 := by
    split_ifs with h
    · rw [h, ← lagrange_degree x j, coeff_natDegree, (lagrange_monic x j).leadingCoeff]
    · apply coeff_eq_zero_of_natDegree_lt
      rw [lagrange_degree]
      omega
  simp [centeredPoly, coeff_sub, coeff_C_mul, finsetSum_coeff, hci, nsmul_eq_mul]

private lemma projection_degree {R : Type*} [CommRing R] [IsDomain R] {n : ℕ} (hn : 2 ≤ n)
    (x y : Fin n → R) : (projectionPoly x y).natDegree ≤ n - 2 := by
  apply natDegree_sum_le_of_forall_le
  intro i _
  exact (natDegree_mul_le.trans (by simpa using centered_degree hn x i))

private lemma norm_degree {R : Type*} [CommRing R] [IsDomain R] {n : ℕ} (hn : 2 ≤ n)
    (x : Fin n → R) : (normPoly x).natDegree ≤ 2 * (n - 2) := by
  apply natDegree_sum_le_of_forall_le
  intro i _
  exact natDegree_pow_le.trans (Nat.mul_le_mul_left 2 (centered_degree hn x i))



private lemma avoid_finite_linear (S : Set ℂ) (hS : S.Finite) (f g : ℂ → ℂ)
    (hne : ∀ z ∈ S, g z = 0 → f z ≠ 0) (bad : Set ℂ) (hbad : bad.Finite) :
    ∃ c : ℂ, c ∉ bad ∧ ∀ z ∈ S, f z + c * g z ≠ 0 := by
  obtain ⟨c, hc⟩ := (hbad.union (hS.image fun z => -f z / g z)).exists_notMem
  refine ⟨c, fun h => hc (Or.inl h), ?_⟩
  intro z hz hcz
  by_cases hg : g z = 0
  · exact hne z hz hg (by simpa [hg] using hcz)
  apply hc
  right
  refine ⟨z, hz, (div_eq_iff hg).mpr ?_⟩
  linear_combination -hcz

private lemma pencil_simple (F G : ℂ[X])
    (hcommon : ∀ z, G.eval z = 0 → F.eval z ≠ 0)
    (hW : F.derivative * G - F * G.derivative ≠ 0)
    (S : Set ℂ) (hS : S.Finite) (bad : Set ℂ) (hbad : bad.Finite) :
    ∃ c : ℂ, c ∉ bad ∧
      (∀ z, (F + C c * G).eval z = 0 → (F + C c * G).derivative.eval z ≠ 0) ∧
      ∀ z ∈ S, (F + C c * G).eval z ≠ 0 := by
  let W := F.derivative * G - F * G.derivative
  obtain ⟨c, hc, havoid⟩ := avoid_finite_linear
    (S ∪ {z | IsRoot W z}) (hS.union (finite_setOfPred_isRoot hW))
    F.eval G.eval (fun z _ => hcommon z) bad hbad
  refine ⟨c, hc, ?_, fun z hz => by simpa using havoid z (Or.inl hz)⟩
  intro z h1 h2
  simp only [eval_add, eval_mul, eval_C, derivative_add, derivative_C_mul] at h1 h2
  have hw : z ∈ {z | IsRoot W z} := by
    change W.eval z = 0
    simp only [W, eval_sub, eval_mul]
    linear_combination G.eval z * h2 - G.derivative.eval z * h1
  exact havoid z (Or.inr hw) h1

private lemma wronskian_ne_zero {F G : ℂ[X]} (hF : F ≠ 0) (hG : G ≠ 0)
    (hdeg : G.natDegree < F.natDegree) : F.derivative * G - F * G.derivative ≠ 0 := by
  intro he
  have he' := sub_eq_zero.mp he
  by_cases hg : G.natDegree = 0
  · have hg' : G.derivative = 0 := by
      rw [eq_C_of_natDegree_eq_zero hg, derivative_C]
    rw [hg', mul_zero, mul_eq_zero] at he'
    rcases he' with h | h
    · exact (ne_of_gt (hg ▸ hdeg)) ((derivative_eq_zero.mp h))
    · exact hG h
  have hdf : F.derivative ≠ 0 := by
    intro h
    have hh := derivative_eq_zero.mp h
    omega
  have hdg : G.derivative ≠ 0 := fun h => hg (derivative_eq_zero.mp h)
  have hl := congrArg leadingCoeff he'
  rw [leadingCoeff_mul, leadingCoeff_mul, leadingCoeff_derivative, leadingCoeff_derivative] at hl
  have hca := leadingCoeff_ne_zero.mpr hF
  have hcb := leadingCoeff_ne_zero.mpr hG
  have ht : ((F.natDegree : ℂ) - G.natDegree) * (F.leadingCoeff * G.leadingCoeff) = 0 := by
    linear_combination hl
  have hz := sub_eq_zero.mp ((mul_eq_zero.mp ht).resolve_right (mul_ne_zero hca hcb))
  exact (ne_of_gt hdeg) (Nat.cast_injective hz)



private def hessianPoly (n : ℕ) (P : ℂ[X]) : ℂ[X] :=
  (C (n : ℂ) - 1) * P.derivative ^ 2 - C (n : ℂ) * P * P.derivative.derivative

private lemma special_derivatives (k : ℕ) (b : ℂ) :
    let P : ℂ[X] := X ^ (k + 4) + X ^ (k + 2) + C b * X
    P.derivative = C (k + 4 : ℂ) * X ^ (k + 3) + C (k + 2 : ℂ) * X ^ (k + 1) + C b ∧
    P.derivative.derivative =
      C ((k + 4 : ℂ) * (k + 3)) * X ^ (k + 2) +
      C ((k + 2 : ℂ) * (k + 1)) * X ^ k := by
  dsimp only
  have h1 : (X ^ (k + 4) + X ^ (k + 2) + C b * X : ℂ[X]).derivative =
      C (k + 4 : ℂ) * X ^ (k + 3) + C (k + 2 : ℂ) * X ^ (k + 1) + C b := by
    simp only [derivative_add, derivative_X_pow, derivative_C_mul, derivative_X, mul_one]
    rw [show k + 4 - 1 = k + 3 by omega, show k + 2 - 1 = k + 1 by omega]
    simp only [Nat.cast_add, Nat.cast_ofNat]
  refine ⟨h1, ?_⟩
  rw [h1]
  simp only [derivative_add, derivative_C_mul, derivative_C, derivative_X_pow, add_zero]
  rw [show k + 3 - 1 = k + 2 by omega, show k + 1 - 1 = k by omega]
  simp only [Nat.cast_add, Nat.cast_ofNat, Nat.cast_one, map_mul, mul_assoc]

private lemma special_hessian_coeff (k : ℕ) (b c : ℂ) :
    (hessianPoly (k + 4) (X ^ (k + 4) + X ^ (k + 2) + C b * X + C c)).coeff
      (2 * k + 4) = -2 * (k + 4 : ℂ) := by
  let L : ℂ[X] := X ^ (k + 4) + X ^ (k + 2) + C b * X
  let U : ℂ[X] := C (k + 4 : ℂ) * X ^ (k + 3) + C (k + 2 : ℂ) * X ^ (k + 1)
  let V : ℂ[X] := C ((k + 4 : ℂ) * (k + 3)) * X ^ (k + 2) +
    C ((k + 2 : ℂ) * (k + 1)) * X ^ k
  have hD : L.derivative = U + C b := (special_derivatives k b).1
  have hDD : L.derivative.derivative = V := (special_derivatives k b).2
  have hv : V.natDegree ≤ k + 2 := by
    dsimp only [V]
    refine (natDegree_add_le _ _).trans (max_le ?_ ?_)
    · exact natDegree_mul_le.trans (by simp only [natDegree_C, natDegree_X_pow, zero_add]; omega)
    · exact natDegree_mul_le.trans (by simp only [natDegree_C, natDegree_X_pow, zero_add]; omega)
  have hu : U.natDegree ≤ k + 3 := by
    dsimp only [U]
    refine (natDegree_add_le _ _).trans (max_le ?_ ?_) <;>
      exact natDegree_mul_le.trans (by simp only [natDegree_C, natDegree_X_pow, zero_add]; omega)
  have hw :
      (C (k + 3 : ℂ)) * U ^ 2 -
        C (k + 4 : ℂ) * (X ^ (k + 4) + X ^ (k + 2)) * V =
      C (-2 * (k + 4 : ℂ)) * X ^ (2 * k + 4) +
        C (2 * (k + 2 : ℂ)) * X ^ (2 * k + 2) := by
    dsimp only [U, V]
    rw [show 2 * k + 4 = k + k + 4 by omega, show 2 * k + 2 = k + k + 2 by omega]
    simp only [pow_add, map_add, map_mul, map_neg, map_ofNat, map_natCast, map_one]
    ring
  let low := C (k + 3 : ℂ) * (2 * U * C b + C b ^ 2) -
    C (k + 4 : ℂ) * (C b * X + C c) * V
  have hlow : low.natDegree ≤ k + 3 := by
    dsimp only [low]
    refine (natDegree_sub_le _ _).trans (max_le ?_ ?_)
    · apply natDegree_mul_le.trans
      simp only [natDegree_C, zero_add]
      refine (natDegree_add_le _ _).trans (max_le ?_ ?_)
      · exact natDegree_mul_le.trans (by
          simp only [natDegree_C, add_zero, natDegree_ofNat]
          exact natDegree_mul_le.trans (by simpa using hu))
      · simp
    · apply natDegree_mul_le.trans
      have hb : (C b * X + C c : ℂ[X]).natDegree ≤ 1 :=
        (natDegree_add_le _ _).trans (max_le (natDegree_mul_le.trans (by simp)) (by simp))
      have hh : (C (k + 4 : ℂ) * (C b * X + C c)).natDegree ≤ 1 :=
        natDegree_mul_le.trans (by simpa using hb)
      omega
  change (hessianPoly (k + 4) (L + C c)).coeff _ = _
  have he :
      hessianPoly (k + 4) (L + C c) =
        ((C (k + 3 : ℂ)) * U ^ 2 -
          C (k + 4 : ℂ) * (X ^ (k + 4) + X ^ (k + 2)) * V) + low := by
    have hDc : (L + C c).derivative = L.derivative := by simp
    rw [hessianPoly, hDc, hDD, hD]
    dsimp only [L, low]
    simp only [Nat.cast_add, Nat.cast_ofNat, map_add, map_ofNat]
    ring
  rw [he, hw, coeff_add, coeff_add, coeff_eq_zero_of_natDegree_lt (show low.natDegree < 2 * k + 4 by omega)]
  simp only [coeff_C_mul, coeff_X_pow, if_true, if_neg (show 2 * k + 4 ≠ 2 * k + 2 by omega), mul_zero, mul_one, add_zero, zero_add]



private lemma nodup_of_simple (P : ℂ[X]) (hP : P ≠ 0)
    (hs : ∀ z, P.eval z = 0 → P.derivative.eval z ≠ 0) : P.roots.Nodup := by
  classical
  apply Multiset.nodup_iff_count_le_one.mpr
  intro z
  rw [count_roots]
  apply le_of_not_gt
  intro hz
  obtain ⟨h₁, h₂⟩ := (one_lt_rootMultiplicity_iff_isRoot hP).mp hz
  exact hs z h₁ h₂

private def rootEquiv (P : ℂ[X]) (hP : P ≠ 0)
    (hs : ∀ z, P.eval z = 0 → P.derivative.eval z ≠ 0) (d : ℕ) (hd : P.natDegree = d) :
    {z : ℂ // P.eval z = 0} ≃ Fin d := by
  classical
  have he : {z : ℂ // P.eval z = 0} ≃ ↥P.roots.toFinset :=
    Equiv.subtypeEquivRight (fun z => by
      exact ((Multiset.mem_toFinset).trans (mem_roots hP)).symm)
  refine he.trans (Fintype.equivFinOfCardEq ?_)
  rw [Fintype.card_coe, Multiset.toFinset_card_of_nodup (nodup_of_simple P hP hs),
    ← (IsAlgClosed.splits P).natDegree_eq_card_roots, hd]

private lemma split_pole (P : ℂ[X]) (hm : P.Monic) (hs : ∀ z, P.eval z = 0 →
    P.derivative.eval z ≠ 0) (d : ℕ) (hd : P.natDegree = d) :
    ∃ x : Fin d → ℂ, Function.Injective x ∧ polePoly x = P := by
  classical
  let f := (rootEquiv P hm.ne_zero hs d hd).symm
  let x := fun i => (f i).val
  have hx : Function.Injective x := Subtype.val_injective.comp f.injective
  refine ⟨x, hx, ?_⟩
  let S := P.roots.toFinset
  have hS : Finset.univ.map ⟨x, hx⟩ = S := by
    ext z
    simp only [Finset.mem_map, Finset.mem_univ, true_and, S, Multiset.mem_toFinset, mem_roots hm.ne_zero]
    constructor
    · rintro ⟨i, rfl⟩
      exact (f i).property
    · intro hz
      obtain ⟨i, hi⟩ := f.surjective ⟨z, hz⟩
      exact ⟨i, congrArg Subtype.val hi⟩
  rw [(IsAlgClosed.splits P).eq_prod_roots_of_monic hm]
  change (∏ i, (X - C (x i))) = _
  have hval : S.val = P.roots := by
    change P.roots.toFinset.val = P.roots
    rw [Multiset.toFinset_val, Multiset.dedup_eq_self.mpr (nodup_of_simple P hm.ne_zero hs)]
  rw [← hval]
  change _ = ∏ z ∈ S, (X - C z)
  rw [← hS, Finset.prod_map]
  rfl

-- Vary the linear and constant terms of a monic pole polynomial to get a simple Hessian.
set_option maxHeartbeats 300000 in
private lemma norm_witness (k : ℕ) : ∃ x : Fin (k + 4) → ℂ, Function.Injective x ∧
    (normPoly x).natDegree = 2 * k + 4 ∧
    (∀ z, (normPoly x).eval z = 0 → (normPoly x).derivative.eval z ≠ 0) ∧
    (∀ z, (polePoly x).eval z = 0 → (normPoly x).eval z ≠ 0) := by
  classical
  let n := k + 4
  have hn : (n : ℂ) ≠ 0 := by dsimp [n]; exact_mod_cast (by omega : k + 4 ≠ 0)
  have hk₀ : (k : ℂ) + 4 ≠ 0 := by simpa only [n, Nat.cast_add, Nat.cast_ofNat] using hn
  have hn₁ : (n : ℂ) - 1 ≠ 0 := by
    apply sub_ne_zero.mpr
    exact_mod_cast (by omega : k + 4 ≠ 1)
  let P₀ : ℂ[X] := X ^ (k + 4) + X ^ (k + 2)
  have hPm : P₀.Monic := monic_X_pow_add (by
    rw [degree_X_pow]
    exact_mod_cast (by omega : k + 2 < k + 4))
  have hPd : P₀.natDegree = k + 4 := by
    dsimp [P₀]
    rw [natDegree_add_eq_left_of_natDegree_lt (by simp), natDegree_X_pow]
  have hDD : P₀.derivative.derivative.natDegree = k + 2 := by
    rw [natDegree_derivative, natDegree_derivative, hPd]
    omega
  have hDDne : P₀.derivative.derivative ≠ 0 := by
    intro hz
    rw [hz, natDegree_zero] at hDD
    omega
  obtain ⟨b, _, hb⟩ := avoid_finite_linear {z | IsRoot P₀.derivative.derivative z}
    (finite_setOfPred_isRoot hDDne) P₀.derivative.eval (fun _ => 1)
    (by simp) ∅ Set.finite_empty
  let P₁ := P₀ + C b * X
  have hP₁' : P₁.derivative = P₀.derivative + C b := by simp [P₁, derivative_C_mul]
  have hP₁'' : P₁.derivative.derivative = P₀.derivative.derivative := by rw [hP₁']; simp
  have hP₁d (c : ℂ) : (P₁ + C c).natDegree = k + 4 := by
    have hl : (C b * X + C c : ℂ[X]).natDegree ≤ 1 :=
      (natDegree_add_le _ _).trans (max_le (natDegree_mul_le.trans (by simp)) (by simp))
    rw [show P₁ + C c = P₀ + (C b * X + C c) by simp [P₁, add_assoc]]
    rw [natDegree_add_eq_left_of_natDegree_lt (by omega), hPd]
  have hP₁m (c : ℂ) : (P₁ + C c).Monic := by
    have hl : (C b * X + C c : ℂ[X]).natDegree ≤ 1 :=
      (natDegree_add_le _ _).trans (max_le (natDegree_mul_le.trans (by simp)) (by simp))
    rw [show P₁ + C c = P₀ + (C b * X + C c) by simp [P₁, add_assoc]]
    apply hPm.add_of_left
    rw [degree_eq_natDegree hPm.ne_zero, hPd]
    exact degree_le_natDegree.trans_lt (WithBot.coe_lt_coe.mpr (show (C b * X + C c : ℂ[X]).natDegree < k + 4 by omega))
  have hP₁ne : P₁.derivative ≠ 0 := by
    apply derivative_ne_zero.mpr
    have h := hP₁d 0
    simp at h
    omega
  let F := hessianPoly n P₁
  let G := -(C (n : ℂ)) * P₁.derivative.derivative
  have hG : G ≠ 0 := mul_ne_zero (neg_ne_zero.mpr (C_ne_zero.mpr hn)) (by rw [hP₁'']; exact hDDne)
  have hGd : G.natDegree = k + 2 := by
    rw [show G = C (-(n : ℂ)) * P₁.derivative.derivative by simp [G],
      natDegree_C_mul (neg_ne_zero.mpr hn), hP₁'', hDD]
  have hFc : F.coeff (2 * k + 4) = -2 * (k + 4 : ℂ) := by
    simpa [F, n, P₁, P₀] using special_hessian_coeff k b 0
  have hFtop : F.coeff (2 * k + 4) ≠ 0 := by
    rw [hFc]
    exact mul_ne_zero (by norm_num) hk₀
  have hF : F ≠ 0 := fun he => hFtop (by simp [he])
  have hGF : G.natDegree < F.natDegree := by
    have := le_natDegree_of_ne_zero hFtop
    omega
  have hcommon (z : ℂ) (hz : G.eval z = 0) : F.eval z ≠ 0 := by
    have hDDz : P₁.derivative.derivative.eval z = 0 := by
      simpa [G, hn] using hz
    have hDz : P₁.derivative.eval z ≠ 0 := by
      simpa [hP₁', hP₁''] using hb z (show P₀.derivative.derivative.eval z = 0 by rw [← hP₁'']; exact hDDz)
    simpa [F, hessianPoly, hDDz, hDz] using
      mul_ne_zero hn₁ (pow_ne_zero 2 hDz)
  let bad := (fun z => -P₁.eval z) '' {z | IsRoot P₁.derivative z}
  have hbdf : bad.Finite := (finite_setOfPred_isRoot hP₁ne).image _
  obtain ⟨c, hc, hs, _⟩ := pencil_simple F G hcommon (wronskian_ne_zero hF hG hGF)
    ∅ Set.finite_empty bad hbdf
  let P := P₁ + C c
  have hPs : ∀ z, P.eval z = 0 → P.derivative.eval z ≠ 0 := by
    intro z hz hdz
    apply hc
    refine ⟨z, ?_, ?_⟩
    · simpa [P, IsRoot] using hdz
    · simp only [P, eval_add, eval_C] at hz
      linear_combination -hz
  obtain ⟨x, hx, hxp⟩ := split_pole P (hP₁m c) hPs n (hP₁d c)
  have hH : hessianPoly n P = F + C c * G := by
    simp only [P, hessianPoly, derivative_add, derivative_C, add_zero, F, G]
    ring
  have hN : normPoly x = C (n : ℂ) * hessianPoly n P := by
    rw [norm_by_pole, hxp]
    rfl
  refine ⟨x, hx, ?_, ?_, ?_⟩
  · apply natDegree_eq_of_le_of_coeff_ne_zero
    · exact (norm_degree (by omega) x).trans (by change 2 * (k + 4 - 2) ≤ _; omega)
    · rw [hN, coeff_C_mul]
      exact mul_ne_zero hn (by
        rw [show hessianPoly n P = hessianPoly (k + 4)
          (X ^ (k + 4) + X ^ (k + 2) + C b * X + C c) from rfl, special_hessian_coeff]
        exact mul_ne_zero (by norm_num) hk₀)
  · intro z hz
    simp only [hN, eval_mul, eval_C, mul_eq_zero, hn, false_or, hH] at hz
    simpa [hN, hH, derivative_C_mul, hn] using hs z hz
  · intro z hz
    rw [hxp] at hz
    simp only [hN, hessianPoly, eval_mul, eval_C, eval_sub, eval_one, eval_pow, hz, zero_mul, mul_zero, sub_zero]
    exact mul_ne_zero hn (mul_ne_zero hn₁ (pow_ne_zero _ (hPs z hz)))



private lemma lagrange_at {n : ℕ} (x : Fin n → ℂ) (hx : Function.Injective x) (i : Fin n) :
    (lagrangePoly x i).eval (x i) ≠ 0 := by
  simp only [lagrangePoly, eval_prod, eval_sub, eval_X, eval_C]
  apply Finset.prod_ne_zero_iff.mpr
  intro j hj
  exact sub_ne_zero.mpr (fun he => (Finset.mem_erase.mp hj).1 (hx he.symm))

private lemma lagrange_off {n : ℕ} (x : Fin n → ℂ) {i j : Fin n} (hij : i ≠ j) :
    (lagrangePoly x j).eval (x i) = 0 := by
  simp only [lagrangePoly, eval_prod, eval_sub, eval_X, eval_C]
  exact Finset.prod_eq_zero (Finset.mem_erase.mpr ⟨hij, Finset.mem_univ _⟩) (sub_self _)

private lemma projection_surj {n : ℕ} (hn : 2 ≤ n) (x : Fin n → ℂ) (hx : Function.Injective x)
    (A : ℂ[X]) (hA : A.natDegree ≤ n - 2) : ∃ y, projectionPoly x y = A := by
  classical
  let v := fun i => A.eval (x i) / (lagrangePoly x i).eval (x i)
  have hL : (∑ i, C (v i) * lagrangePoly x i) = A := by
    apply eq_of_natDegree_lt_card_of_eval_eq _ _ hx
    · intro i
      simp only [eval_finsetSum, eval_mul, eval_C]
      rw [Finset.sum_eq_single i]
      · exact div_mul_cancel₀ _ (lagrange_at x hx i)
      · intro j _ hji
        rw [lagrange_off x (Ne.symm hji), mul_zero]
      · simp
    · rw [Fintype.card_fin, max_lt_iff]
      constructor
      · apply lt_of_le_of_lt (b := n - 1) _ (by omega)
        apply natDegree_sum_le_of_forall_le
        intro i _
        exact natDegree_mul_le.trans (by simp only [natDegree_C, lagrange_degree, zero_add, le_refl])
      · omega
  have hsum : ∑ i, v i = 0 := by
    have hcoeff := congrArg (fun p : ℂ[X] => p.coeff (n - 1)) hL
    simp only [finsetSum_coeff, coeff_C_mul,
      show ∀ i, (lagrangePoly x i).coeff (n - 1) = 1 from fun i => by
        rw [← lagrange_degree x i, coeff_natDegree, (lagrange_monic x i).leadingCoeff],
      mul_one, coeff_eq_zero_of_natDegree_lt (show A.natDegree < n - 1 by omega)] at hcoeff
    exact hcoeff
  have hn₀ : (n : ℂ) ≠ 0 := by exact_mod_cast (by omega : n ≠ 0)
  let y := fun i => v i / (n : ℂ)
  have hy : ∑ i, C (y i) = (0 : ℂ[X]) := by
    rw [← map_sum]
    simp only [y, ← Finset.sum_div, hsum, zero_div, map_zero]
  refine ⟨y, ?_⟩
  simp only [projectionPoly, centeredPoly, mul_sub, Finset.sum_sub_distrib]
  rw [← Finset.sum_mul, hy, zero_mul, sub_zero, ← hL]
  apply Finset.sum_congr rfl
  intro i _
  rw [← mul_assoc, ← map_mul, div_mul_cancel₀ _ hn₀]

private def equation {R : Type*} [CommRing R] (A B : R[X]) : R[X] :=
  2 * A.derivative * B - A * B.derivative

private lemma equation_add {R : Type*} [CommRing R] (A₁ A₂ B : R[X]) :
    equation (A₁ + A₂) B = equation A₁ B + equation A₂ B := by
  unfold equation
  rw [derivative_add]
  ring

private lemma equation_C_mul {R : Type*} [CommRing R] (r : R) (A B : R[X]) :
    equation (C r * A) B = C r * equation A B := by
  rw [equation, equation, derivative_C_mul]
  ring

private lemma equation_degree {R : Type*} [CommRing R] [IsDomain R]
    (A B : R[X]) (d : ℕ) (hd : 2 ≤ d) (hA : A.natDegree ≤ d)
    (hB : B.natDegree ≤ 2 * d) : (equation A B).natDegree ≤ 3 * d - 2 := by
  have hd₁ := (natDegree_derivative_le A).trans (Nat.sub_le_sub_right hA 1)
  have hd₂ := (natDegree_derivative_le B).trans (Nat.sub_le_sub_right hB 1)
  have hm : (2 * A.derivative : R[X]).natDegree ≤ d - 1 := natDegree_mul_le.trans (by simpa using hd₁)
  have h₁ : (2 * A.derivative * B : R[X]).natDegree ≤ 3 * d - 1 :=
    natDegree_mul_le.trans (by omega)
  have h₂ : (A * B.derivative).natDegree ≤ 3 * d - 1 := natDegree_mul_le.trans (by omega)
  apply natDegree_le_iff_coeff_eq_zero.mpr
  intro j hj
  by_cases he : j = 3 * d - 1
  · subst j
    simp only [equation, coeff_sub]
    rw [show 3 * d - 1 = (d - 1) + 2 * d by omega,
      coeff_mul_add_eq_of_natDegree_le hm hB,
      show (d - 1) + 2 * d = d + (2 * d - 1) by omega,
      coeff_mul_add_eq_of_natDegree_le hA hd₂,
      show (2 * A.derivative : R[X]).coeff (d - 1) = 2 * A.derivative.coeff (d - 1) from by
        rw [← C_ofNat, coeff_C_mul],
      coeff_derivative, coeff_derivative]
    have h₁' : d - 1 + 1 = d := by omega
    have h₂' : 2 * d - 1 + 1 = 2 * d := by omega
    rw [h₁', h₂', ← Nat.cast_succ, ← Nat.cast_succ, Nat.succ_eq_add_one, Nat.succ_eq_add_one,
      h₁', h₂', Nat.cast_mul, Nat.cast_ofNat]
    ring
  · simp only [equation, coeff_sub, coeff_eq_zero_of_natDegree_lt (show _ < j by omega : (2 * A.derivative * B : R[X]).natDegree < j),
      coeff_eq_zero_of_natDegree_lt (show _ < j by omega : (A * B.derivative).natDegree < j), sub_self]

private lemma equation_monomial_coeff (B : ℂ[X]) (d : ℕ) (hd : 2 ≤ d)
    (hB : B.natDegree = 2 * d) :
    (equation (X ^ (d - 1)) B).coeff (3 * d - 2) = -2 * B.leadingCoeff := by
  have hder : (X ^ (d - 1) : ℂ[X]).derivative = C ((d - 1 : ℕ) : ℂ) * X ^ (d - 2) := by
    rw [derivative_X_pow, show d - 1 - 1 = d - 2 by omega]
  unfold equation
  rw [coeff_sub, hder, ← mul_assoc, ← C_ofNat, ← map_mul]
  rw [show 3 * d - 2 = (d - 2) + 2 * d by omega,
    coeff_mul_add_eq_of_natDegree_le
      (natDegree_mul_le.trans (by simp only [natDegree_C, natDegree_X_pow, zero_add, le_refl] : (C (2 * ((d - 1 : ℕ) : ℂ)) : ℂ[X]).natDegree +
        (X ^ (d - 2) : ℂ[X]).natDegree ≤ d - 2)) hB.le,
    show (d - 2) + 2 * d = (d - 1) + (2 * d - 1) by omega,
    coeff_mul_add_eq_of_natDegree_le (by simp) (by rw [natDegree_derivative, hB]),
    coeff_C_mul, coeff_X_pow_self, coeff_X_pow_self, coeff_derivative,
    show 2 * d - 1 + 1 = 2 * d by omega, ← hB, coeff_natDegree,
    Nat.cast_sub (by omega : 1 ≤ d)]
  rw [hB, Nat.cast_sub (by omega : 1 ≤ 2 * d)]
  push_cast
  ring



-- Vary the projection polynomial so the stationary equation has simple, admissible roots.
set_option maxHeartbeats 300000 in
private lemma equation_witness (P B : ℂ[X]) (d : ℕ) (hd : 2 ≤ d)
    (hP : P ≠ 0) (hB : B.natDegree = 2 * d)
    (hBs : ∀ z, B.eval z = 0 → B.derivative.eval z ≠ 0) :
    ∃ A : ℂ[X], A.natDegree ≤ d ∧
      (equation A B).natDegree = 3 * d - 2 ∧
      (∀ z, B.eval z = 0 → A.eval z ≠ 0) ∧
      (∀ z, (equation A B).eval z = 0 →
        (equation A B).derivative.eval z ≠ 0 ∧ P.eval z ≠ 0 ∧ A.eval z ≠ 0 ∧ B.eval z ≠ 0) := by
  let m := 3 * d - 2
  have hB₀ : B ≠ 0 := by
    intro he
    rw [he, natDegree_zero] at hB
    omega
  have hB' : B.derivative ≠ 0 := derivative_ne_zero.mpr (by omega)
  let T : ℂ[X] := X ^ (d - 1)
  let u := (equation T B).coeff m
  let v := (equation X B).coeff m
  have hu : u ≠ 0 := by
    dsimp only [u, T, m]
    rw [equation_monomial_coeff B d hd hB]
    exact mul_ne_zero (by norm_num) (leadingCoeff_ne_zero.mpr hB₀)
  obtain ⟨b, hbad, hb⟩ := avoid_finite_linear {z | IsRoot B.derivative z}
    (finite_setOfPred_isRoot hB') T.derivative.eval (fun _ => 1) (by simp)
    {-u / v} (Set.finite_singleton _)
  let A₁ := T + C b * X
  let F := equation A₁ B
  let G := -(B.derivative)
  have hA₁ : A₁.natDegree ≤ d := by
    refine (natDegree_add_le _ _).trans (max_le ?_ ?_)
    · simp [T]
    · exact natDegree_mul_le.trans (by simp; omega)
  have hFc : F.coeff m = u + b * v := by
    simp only [F, A₁, equation_add, equation_C_mul, coeff_add, coeff_C_mul, u, v]
  have hFtop : F.coeff m ≠ 0 := by
    rw [hFc]
    intro hz
    by_cases hv : v = 0
    · exact hu (by simpa [hv] using hz)
    · apply hbad
      exact (div_eq_iff hv).mpr (by linear_combination -hz) |>.symm
  have hF : F ≠ 0 := fun he => hFtop (by simp [he])
  have hGd : G.natDegree = 2 * d - 1 := by simp [G, natDegree_derivative, hB]
  have hG : G ≠ 0 := neg_ne_zero.mpr hB'
  have hGF : G.natDegree < F.natDegree := by
    have := le_natDegree_of_ne_zero hFtop
    dsimp [m] at this
    omega
  have hcommon (z : ℂ) (hz : G.eval z = 0) : F.eval z ≠ 0 := by
    have hbz : B.derivative.eval z = 0 := by simpa [G] using hz
    have hAz : A₁.derivative.eval z ≠ 0 := by
      simpa [A₁, derivative_C_mul] using hb z hbz
    simp only [F, equation, eval_sub, eval_mul, eval_ofNat, hbz, mul_zero, sub_zero]
    exact mul_ne_zero (mul_ne_zero (by norm_num) hAz) (fun he => hBs z he hbz)
  have hA₁' : A₁.derivative ≠ 0 := by
    intro he
    have hFle : F.natDegree ≤ 2 * d - 1 := by
      simp only [F, equation, he, mul_zero, zero_mul, zero_sub, natDegree_neg]
      have h₁ := derivative_eq_zero.mp he
      exact natDegree_mul_le.trans (by rw [h₁, natDegree_derivative, hB, zero_add])
    omega
  let bad := (fun z => -A₁.eval z) '' ({z | IsRoot A₁.derivative z} ∪ {z | IsRoot B z})
  have hbadf : bad.Finite :=
    ((finite_setOfPred_isRoot hA₁').union (finite_setOfPred_isRoot hB₀)).image _
  obtain ⟨c, hc, hsimple, havoid⟩ := pencil_simple F G hcommon
    (wronskian_ne_zero hF hG hGF) {z | IsRoot P z} (finite_setOfPred_isRoot hP) bad hbadf
  let A := A₁ + C c
  have hAc (z : ℂ) (hz : z ∈ ({z | IsRoot A₁.derivative z} ∪ {z | IsRoot B z})) : A.eval z ≠ 0 := by
    intro he
    apply hc
    refine ⟨z, hz, ?_⟩
    simp only [A, eval_add, eval_C] at he
    linear_combination -he
  have hAs (z : ℂ) (hz : A.eval z = 0) : A.derivative.eval z ≠ 0 := by
    intro he
    apply hAc z (Or.inl ?_) hz
    simpa [A, IsRoot] using he
  have hAB (z : ℂ) (hz : B.eval z = 0) : A.eval z ≠ 0 := hAc z (Or.inr hz)
  have hAd : A.natDegree ≤ d := (natDegree_add_le _ _).trans (max_le hA₁ (by simp))
  have heq : equation A B = F + C c * G := by
    rw [show A = A₁ + C c * 1 by simp [A], equation_add, equation_C_mul]
    simp [F, G, equation]
  refine ⟨A, hAd, ?_, hAB, ?_⟩
  · apply natDegree_eq_of_le_of_coeff_ne_zero (equation_degree A B d hd hAd hB.le)
    rw [heq, coeff_add, coeff_C_mul, coeff_eq_zero_of_natDegree_lt (show G.natDegree < m by
      dsimp [m]; omega), mul_zero, add_zero]
    exact hFtop
  · intro z hz
    have hz' : (F + C c * G).eval z = 0 := by rw [← heq]; exact hz
    have hs' := hsimple z hz'
    rw [← heq] at hs'
    refine ⟨hs', ?_, ?_, ?_⟩
    · intro hp
      exact havoid z (show P.IsRoot z from hp) hz'
    · intro ha
      have hbz : B.eval z ≠ 0 := fun hb => hAB z hb ha
      simp only [equation, eval_sub, eval_mul, eval_ofNat, ha, zero_mul, sub_zero] at hz
      exact mul_ne_zero (mul_ne_zero (by norm_num) (hAs z ha)) hbz hz
    · intro hbz
      simp only [equation, eval_sub, eval_mul, hbz, mul_zero, zero_sub, neg_eq_zero] at hz
      exact mul_ne_zero (hAB z hbz) (hBs z hbz) hz



private def covariance {R : Type*} [CommRing R] {n : ℕ} (u v : Fin n → R) : R :=
  (n : R) * (∑ i, u i * v i) - (∑ i, u i) * (∑ i, v i)

private def affineGuard {R : Type*} [CommRing R] {n : ℕ} (x y : Fin n → R) : R :=
  covariance x x * covariance y (fun i => x i ^ 2) -
    covariance y x * covariance x (fun i => x i ^ 2)

private lemma affine_guard_zero {n : ℕ} (X Y : Fin n → ℝ) (hn : 0 < n) (m : Fin 4 → ℂ)
    (hm : IsCritical X Y m) (hm₂ : m 2 = 0) :
    affineGuard (fun i => (X i : ℂ)) (fun i => (Y i : ℂ)) = 0 := by
  let x : Fin n → ℂ := fun i => X i
  let y : Fin n → ℂ := fun i => Y i
  obtain ⟨_, hdet, hden, hstat⟩ := (critical_iff X Y m).mp hm
  let i₀ : Fin n := ⟨0, hn⟩
  have hm₃ : m 3 ≠ 0 := by simpa [denominator, hm₂] using hden i₀
  have hm₀ : m 0 ≠ 0 := by
    simp only [determinant, hm₂, mul_zero, sub_zero, mul_ne_zero_iff] at hdet
    exact hdet.1
  let a := m 0 / m 3
  let b := m 1 / m 3
  let c : Fin 4 → ℂ := ![a, b, 0, 1]
  have hre : m = scale (m 3) c := by
    funext k
    fin_cases k <;> simp [scale, c, a, b, hm₂, hm₃, mul_comm (m 3)]
  have hden₁ (i : Fin n) : denominator c (x i) ≠ 0 := by simp [denominator, c]
  have hstat₁ : stationary x y c := by
    apply (stationary_scale_iff x y c hden₁ (m 3) hm₃).mp
    rwa [← hre]
  let r := fun i => a * x i + b - y i
  have hr₀ : ∑ i, r i = 0 := by
    simpa [numerator, denominator, c, r] using hstat₁ ![0, 1, 0, 0]
  have hr₁ : ∑ i, r i * x i = 0 := by
    simpa [numerator, denominator, c, r] using hstat₁ ![1, 0, 0, 0]
  have hr₂ : ∑ i, r i * (x i ^ 2) = 0 := by
    have he := hstat₁ ![b, 0, 1, 0]
    have hx (i : Fin n) : b * x i - (a * x i + b) * x i = -a * x i ^ 2 := by ring
    have he' : (∑ i, r i * (-a * x i ^ 2)) = 0 := by
      simpa [numerator, denominator, c, r, hx] using he
    have hsum : (∑ i, r i * (-a * x i ^ 2)) = -a * ∑ i, r i * x i ^ 2 := by
      rw [Finset.mul_sum]
      apply Finset.sum_congr rfl
      intro i _
      ring
    rw [hsum, mul_eq_zero] at he'
    exact he'.resolve_left (neg_ne_zero.mpr (div_ne_zero hm₀ hm₃))
  have hsum : (n : ℂ) * b = (∑ i, y i) - a * ∑ i, x i := by
    simp only [r, Finset.sum_sub_distrib, Finset.sum_add_distrib, ← Finset.mul_sum,
      Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul] at hr₀
    linear_combination hr₀
  have hcov (v : Fin n → ℂ) (hv : ∑ i, r i * v i = 0) :
      covariance y v = a * covariance x v := by
    have he : ∑ i, r i * v i =
        a * (∑ i, x i * v i) + b * (∑ i, v i) - ∑ i, y i * v i := by
      simp only [r, sub_mul, add_mul, Finset.sum_sub_distrib, Finset.sum_add_distrib,
        mul_assoc, ← Finset.mul_sum]
    dsimp only [covariance]
    rw [hv] at he
    linear_combination (n : ℂ) * he + (∑ i, v i) * hsum
  change affineGuard x y = 0
  rw [affineGuard, hcov x hr₁, hcov (fun i => x i ^ 2) hr₂]
  ring

private lemma affine_guard_witness (n : ℕ) (hn : 4 ≤ n) :
    ∃ x y : Fin n → ℂ, affineGuard x y ≠ 0 := by
  let i₀ : Fin n := ⟨0, by omega⟩
  let i₁ : Fin n := ⟨1, by omega⟩
  have hi : i₀ ≠ i₁ := fun h => by simpa [i₀, i₁] using congrArg Fin.val h
  let x : Fin n → ℂ := fun i => if i = i₀ then 1 else if i = i₁ then -1 else 0
  have hsum (k : ℕ) (hk : k ≠ 0) : (∑ i, x i ^ k) = 1 + (-1 : ℂ) ^ k := by
    have hp (i : Fin n) : x i ^ k =
        (if i = i₀ then (1 : ℂ) else 0) + (if i = i₁ then (-1 : ℂ) ^ k else 0) := by
      by_cases h₀ : i = i₀
      · subst i
        simp [x, hi]
      · by_cases h₁ : i = i₁ <;> simp [x, h₀, h₁, hk, hi.symm]
    simp only [hp, Finset.sum_add_distrib, Finset.sum_ite_eq', Finset.mem_univ, if_true]
  have h₁ : (∑ i, x i) = 0 := by simpa using hsum 1 one_ne_zero
  have h₂ : (∑ i, x i ^ 2) = 2 := (hsum 2 (by decide)).trans (by norm_num)
  have h₃ : (∑ i, x i ^ 3) = 0 := (hsum 3 (by decide)).trans (by norm_num)
  have h₄ : (∑ i, x i ^ 4) = 2 := (hsum 4 (by decide)).trans (by norm_num)
  refine ⟨x, fun i => x i ^ 2, ?_⟩
  have ha (i : Fin n) : x i * x i = x i ^ 2 := by ring
  have hb (i : Fin n) : x i ^ 2 * x i = x i ^ 3 := by ring
  have hc (i : Fin n) : x i * x i ^ 2 = x i ^ 3 := by ring
  have hd (i : Fin n) : x i ^ 2 * x i ^ 2 = x i ^ 4 := by ring
  simp only [affineGuard, covariance, ha, hb, hc, hd, h₁, h₂, h₃, h₄,
    zero_mul, mul_zero, sub_zero]
  have hn₁ : (n : ℂ) ≠ 0 := by exact_mod_cast (by omega : n ≠ 0)
  apply mul_ne_zero (mul_ne_zero hn₁ (by norm_num))
  intro he
  have hn₂ : (n : ℂ) = 2 := by linear_combination he / 2
  exact (show n ≠ 2 by omega) (by exact_mod_cast hn₂)



private lemma pole_degree {R : Type*} [CommRing R] [IsDomain R] {n : ℕ} (x : Fin n → R) :
    (polePoly x).natDegree = n := by
  unfold polePoly
  rw [natDegree_prod _ _ fun i _ => X_sub_C_ne_zero (x i)]
  simp

private def forbiddenPoly {R : Type*} [CommRing R] {n : ℕ} (x y : Fin n → R) : R[X] :=
  (criticalPoly x y).derivative * polePoly x * projectionPoly x y * normPoly x

private lemma critical_degree {R : Type*} [CommRing R] [IsDomain R] {n : ℕ} (hn : 4 ≤ n)
    (x y : Fin n → R) : (criticalPoly x y).natDegree ≤ 3 * n - 8 := by
  have h := equation_degree (projectionPoly x y) (normPoly x) (n - 2)
    (by omega) (projection_degree (by omega) x y) (norm_degree (by omega) x)
  change (criticalPoly x y).natDegree ≤ _ at h
  omega

private lemma forbidden_degree {R : Type*} [CommRing R] [IsDomain R] {n : ℕ} (hn : 4 ≤ n)
    (x y : Fin n → R) :
    (forbiddenPoly x y).natDegree ≤ (3 * n - 8 - 1) + n + (n - 2) + 2 * (n - 2) := by
  have h₁ := (natDegree_derivative_le (criticalPoly x y)).trans
    (Nat.sub_le_sub_right (critical_degree hn x y) 1)
  have h₂ := pole_degree x
  have h₃ := projection_degree (by omega) x y
  have h₄ := norm_degree (by omega) x
  unfold forbiddenPoly
  apply natDegree_mul_le.trans
  have h₅ := @natDegree_mul_le R _ ((criticalPoly x y).derivative * polePoly x) (projectionPoly x y)
  have h₆ := @natDegree_mul_le R _ ((criticalPoly x y).derivative) (polePoly x)
  omega

private def discriminantGuard {R : Type*} [CommRing R] {n : ℕ} (x y : Fin n → R) : R :=
  let E := criticalPoly x y
  let m := 3 * n - 8
  E.coeff m * E.resultant (forbiddenPoly x y) m (m - 1 + n + (n - 2) + 2 * (n - 2))

private lemma resultant_iff_root {F G : ℂ[X]} (hF : F ≠ 0) (b : ℕ) (hb : G.natDegree ≤ b) :
    F.resultant G F.natDegree b ≠ 0 ↔ ∀ z, F.eval z = 0 → G.eval z ≠ 0 := by
  rw [resultant_eq_prod_eval F G b hb (IsAlgClosed.splits F)]
  rw [mul_ne_zero_iff]
  have hl : F.leadingCoeff ^ b ≠ 0 := pow_ne_zero _ (leadingCoeff_ne_zero.mpr hF)
  constructor
  · intro h z hz
    intro he
    apply h.2
    rw [Multiset.prod_eq_zero_iff]
    exact Multiset.mem_map.mpr ⟨z, (mem_roots hF).mpr hz, he⟩
  · intro h
    refine ⟨hl, Multiset.prod_ne_zero ?_⟩
    intro hm
    obtain ⟨z, hz, hv⟩ := Multiset.mem_map.mp hm
    exact h z ((mem_roots hF).mp hz) hv

set_option maxHeartbeats 300000 in
private lemma discr_witness (n : ℕ) (hn : 4 ≤ n) :
    ∃ x y : Fin n → ℂ, discriminantGuard x y ≠ 0 := by
  let k := n - 4
  have hk : n = k + 4 := by dsimp only [k]; omega
  clear_value k
  subst n
  let n := k + 4
  let d := k + 2
  have hd : 2 ≤ d := by dsimp [d]; omega
  obtain ⟨x, hx, hBd, hBs, _⟩ := norm_witness k
  let P := polePoly x
  let B := normPoly x
  have hP : P ≠ 0 := by
    intro he
    have h := pole_degree x
    change P.natDegree = _ at h
    rw [he, natDegree_zero] at h
    omega
  have hB : B.natDegree = 2 * d := by
    change (normPoly x).natDegree = 2 * (k + 2)
    rw [hBd]
    omega
  obtain ⟨A, hAd, hEd, _, hs⟩ := equation_witness P B d hd hP hB hBs
  obtain ⟨y, hy⟩ := projection_surj (by omega : 2 ≤ k + 4) x hx A (by
    change A.natDegree ≤ k + 4 - 2
    exact hAd.trans (by dsimp [d]; omega))
  let E := criticalPoly x y
  have hE : E = equation A B := by
    change equation (projectionPoly x y) B = _
    rw [hy]
  have hEd' : E.natDegree = 3 * n - 8 := by
    rw [hE, hEd]
    dsimp [n, d]
    omega
  have hE₀ : E ≠ 0 := by
    intro he
    rw [he, natDegree_zero] at hEd'
    dsimp [n] at hEd'
    omega
  refine ⟨x, y, ?_⟩
  change E.coeff (3 * n - 8) * _ ≠ 0
  rw [← hEd']
  apply mul_ne_zero (by rw [coeff_natDegree]; exact leadingCoeff_ne_zero.mpr hE₀)
  rw [hEd']
  change E.resultant (forbiddenPoly x y) (3 * n - 8) _ ≠ 0
  have hf := forbidden_degree hn x y
  have hres := (resultant_iff_root hE₀ _ hf).mpr (fun z hz => by
    have hz' : (equation A B).eval z = 0 := by rw [← hE]; exact hz
    obtain ⟨h₁, h₂, h₃, h₄⟩ := hs z hz'
    rw [forbiddenPoly, hy]
    change (E.derivative * P * A * B).eval z ≠ 0
    rw [hE]
    simp only [eval_mul]
    exact mul_ne_zero (mul_ne_zero (mul_ne_zero h₁ h₂) h₃) h₄)
  rwa [hEd'] at hres

private lemma map_lagrange {R T : Type*} [CommRing R] [CommRing T] (f : R →+* T) {n : ℕ}
    (x : Fin n → R) (i : Fin n) :
    (lagrangePoly x i).map f = lagrangePoly (f ∘ x) i := by
  simp [lagrangePoly, Polynomial.map_prod, Polynomial.map_sub]

private lemma map_pole {R T : Type*} [CommRing R] [CommRing T] (f : R →+* T) {n : ℕ}
    (x : Fin n → R) : (polePoly x).map f = polePoly (f ∘ x) := by
  simp [polePoly, Polynomial.map_prod, Polynomial.map_sub]

private lemma map_centered {R T : Type*} [CommRing R] [CommRing T] (f : R →+* T) {n : ℕ}
    (x : Fin n → R) (i : Fin n) :
    (centeredPoly x i).map f = centeredPoly (f ∘ x) i := by
  have hC : (C (n : R)).map f = C (n : T) :=
    (Polynomial.map_C f).trans (congrArg C (_root_.map_natCast f n))
  unfold centeredPoly
  rw [Polynomial.map_sub, Polynomial.map_mul, hC, map_lagrange, Polynomial.map_sum]
  simp only [map_lagrange]

private lemma map_projection {R T : Type*} [CommRing R] [CommRing T] (f : R →+* T) {n : ℕ}
    (x y : Fin n → R) : (projectionPoly x y).map f = projectionPoly (f ∘ x) (f ∘ y) := by
  simp [projectionPoly, Polynomial.map_sum, Polynomial.map_mul, map_centered]

private lemma map_norm {R T : Type*} [CommRing R] [CommRing T] (f : R →+* T) {n : ℕ}
    (x : Fin n → R) : (normPoly x).map f = normPoly (f ∘ x) := by
  simp [normPoly, Polynomial.map_sum, Polynomial.map_pow, map_centered]

private lemma map_critical {R T : Type*} [CommRing R] [CommRing T] (f : R →+* T) {n : ℕ}
    (x y : Fin n → R) : (criticalPoly x y).map f = criticalPoly (f ∘ x) (f ∘ y) := by
  simp [criticalPoly, Polynomial.map_sub, Polynomial.map_mul, ← Polynomial.derivative_map,
    map_projection, map_norm]

private lemma map_forbidden {R T : Type*} [CommRing R] [CommRing T] (f : R →+* T) {n : ℕ}
    (x y : Fin n → R) : (forbiddenPoly x y).map f = forbiddenPoly (f ∘ x) (f ∘ y) := by
  simp [forbiddenPoly, Polynomial.map_mul, ← Polynomial.derivative_map, map_pole, map_critical,
    map_projection, map_norm]

private lemma map_discriminant {R T : Type*} [CommRing R] [CommRing T] (f : R →+* T) {n : ℕ}
    (x y : Fin n → R) : f (discriminantGuard x y) = discriminantGuard (f ∘ x) (f ∘ y) := by
  unfold discriminantGuard
  rw [map_mul, ← coeff_map, ← resultant_map_map, map_critical, map_forbidden]

private lemma map_affine {R T : Type*} [CommRing R] [CommRing T] (f : R →+* T) {n : ℕ}
    (x y : Fin n → R) : f (affineGuard x y) = affineGuard (f ∘ x) (f ∘ y) := by
  simp [affineGuard, covariance, map_mul, map_sub, map_sum, map_pow, Function.comp_def]

set_option maxHeartbeats 300000 in
private lemma generic_count (n : ℕ) (hn : 4 ≤ n) :
    ∃ p : MvPolynomial (Fin n ⊕ Fin n) ℝ, p ≠ 0 ∧
      ∀ X Y : Fin n → ℝ, p.eval (Sum.elim X Y) ≠ 0 →
        Nonempty ({m : Fin 4 → ℂ // IsCritical X Y m} ≃ Fin (3 * n - 8)) := by
  classical
  let u : Fin n → MvPolynomial (Fin n ⊕ Fin n) ℝ := fun i => MvPolynomial.X (.inl i)
  let v : Fin n → MvPolynomial (Fin n ⊕ Fin n) ℝ := fun i => MvPolynomial.X (.inr i)
  let p := affineGuard u v * discriminantGuard u v
  have specialization (x y : Fin n → ℂ) :
      let f := MvPolynomial.eval₂Hom Complex.ofRealHom (Sum.elim x y)
      f (affineGuard u v) = affineGuard x y ∧
        f (discriminantGuard u v) = discriminantGuard x y := by
    dsimp only
    constructor
    · rw [map_affine]
      simp [Function.comp_def, u, v]
    · rw [map_discriminant]
      simp [Function.comp_def, u, v]
  refine ⟨p, ?_, ?_⟩
  · obtain ⟨x, y, hxy⟩ := affine_guard_witness n hn
    obtain ⟨x', y', hxy'⟩ := discr_witness n hn
    apply mul_ne_zero
    · intro he
      exact hxy ((specialization x y).1.symm.trans (by rw [he, map_zero]))
    · intro he
      exact hxy' ((specialization x' y').2.symm.trans (by rw [he, map_zero]))
  · intro X Y hp
    let x : Fin n → ℂ := fun i => X i
    let y : Fin n → ℂ := fun i => Y i
    have hpc : Complex.ofRealHom (p.eval (Sum.elim X Y)) ≠ 0 :=
      fun h => hp (Complex.ofReal_injective (h.trans Complex.ofReal_zero.symm))
    have hh : affineGuard x y * discriminantGuard x y ≠ 0 := by
      rw [← (specialization x y).1, ← (specialization x y).2, ← map_mul]
      change MvPolynomial.eval₂ Complex.ofRealHom (Sum.elim x y) p ≠ 0
      have he : (fun i => Complex.ofRealHom (Sum.elim X Y i)) = Sum.elim x y := by
        funext i
        cases i <;> rfl
      have h := MvPolynomial.map_eval₂Hom (RingHom.id ℝ) (Sum.elim X Y) Complex.ofRealHom p
      rw [RingHom.comp_id, he] at h
      exact fun hz => hpc (h.trans hz)
    obtain ⟨ha, hdisc⟩ := mul_ne_zero_iff.mp hh
    let E := criticalPoly x y
    let m := 3 * n - 8
    have hd : E.natDegree = m := natDegree_eq_of_le_of_coeff_ne_zero (critical_degree hn x y)
      (mul_ne_zero_iff.mp hdisc).1
    have hc : E.coeff m ≠ 0 := (mul_ne_zero_iff.mp hdisc).1
    have hE₀ : E ≠ 0 := fun he => hc (by rw [he, coeff_zero])
    have hres := (mul_ne_zero_iff.mp hdisc).2
    change E.resultant (forbiddenPoly x y) m _ ≠ 0 at hres
    have hres' : E.resultant (forbiddenPoly x y) E.natDegree
        (3 * n - 8 - 1 + n + (n - 2) + 2 * (n - 2)) ≠ 0 := by
      rw [hd]
      exact hres
    have hroot := (resultant_iff_root hE₀ _ (forbidden_degree hn x y)).mp hres'
    have hparts (z : ℂ) (hz : E.eval z = 0) :
        E.derivative.eval z ≠ 0 ∧ (polePoly x).eval z ≠ 0 ∧
        (projectionPoly x y).eval z ≠ 0 ∧ (normPoly x).eval z ≠ 0 := by
      have h := hroot z hz
      simp only [forbiddenPoly, eval_mul, mul_ne_zero_iff] at h
      exact ⟨h.1.1.1, h.1.1.2, h.1.2, h.2⟩
    have hAB (z : ℂ) (haz : (projectionPoly x y).eval z = 0)
        (hbz : (normPoly x).eval z = 0) : False := by
      have he : E.eval z = 0 := by
        simp [E, criticalPoly, haz, hbz]
      exact (hparts z he).2.2.1 haz
    have hfinite (m : Fin 4 → ℂ) (hm : IsCritical X Y m) : m 2 ≠ 0 :=
      fun he => ha (affine_guard_zero X Y (by omega) m hm he)
    have hn₀ : (n : ℂ) ≠ 0 := by exact_mod_cast (by omega : n ≠ 0)
    have he := finiteCriticalEquiv X Y hn₀ hfinite hAB (fun z hz => by
      obtain ⟨_, hpz, haz, hbz⟩ := hparts z hz
      refine ⟨fun i hi => hpz ?_, haz, hbz⟩
      rw [pole_factor x i, eval_mul, eval_sub, eval_X, eval_C, hi, zero_mul])
    exact ⟨he.trans (rootEquiv E hE₀ (fun z hz => (hparts z hz).1) m hd)⟩

end
end MobiusAlignment

theorem OMA.solution : type_of% @OMA.S_arxiv_2402_00648.main := by
  intro n hn
  obtain ⟨p, hp, h⟩ := MobiusAlignment.generic_count n hn
  exact ⟨p, hp, fun X y hy _ => h X y hy⟩

