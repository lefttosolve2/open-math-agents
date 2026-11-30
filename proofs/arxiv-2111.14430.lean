import OMAStatements.S_arxiv_2111_14430

-- Problem: autoconvolution identities behind the update map of Algorithm 4.1 (arXiv 2111.14430)
-- Proof: ∑_i g(i) (x * x)(i) = ∑_{a,b ≤ m} x_a x_b g(a + b), since every a + b ≤ 2m occurs once.
-- With g = 1 this is (∑ x)^2; with g = y / (x * x) and (x * x)(i) > 0 it gives ∑ update = √(∑ y).

namespace OMA.P2111_14430

open OMA.S_arxiv_2111_14430

theorem weighted (m : ℕ) (x g : ℕ → ℝ) :
    ∑ i ∈ Finset.range (2 * m + 1), g i * autoconv m x i =
      ∑ a ∈ Finset.range (m + 1), ∑ b ∈ Finset.range (m + 1), x a * x b * g (a + b) := by
  unfold autoconv
  simp only [Finset.mul_sum]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun a ha => ?_
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun b hb => ?_
  simp only [mul_ite, mul_zero]
  rw [Finset.sum_ite_eq]
  rw [if_pos (by simp only [Finset.mem_range] at ha hb ⊢; omega)]
  ring

theorem autoconv_nonneg (m : ℕ) (x : ℕ → ℝ) (hx : ∀ j ≤ m, 0 < x j) (i : ℕ) :
    0 ≤ autoconv m x i := by
  unfold autoconv
  refine Finset.sum_nonneg fun a ha => Finset.sum_nonneg fun b hb => ?_
  simp only [Finset.mem_range] at ha hb
  split_ifs
  · exact (mul_pos (hx a (by omega)) (hx b (by omega))).le
  · exact le_rfl

theorem autoconv_pos (m : ℕ) (x : ℕ → ℝ) (hx : ∀ j ≤ m, 0 < x j) (i : ℕ) (hi : i ≤ 2 * m) :
    0 < autoconv m x i := by
  unfold autoconv
  set a := min i m
  have ha : a ∈ Finset.range (m + 1) := by simp only [Finset.mem_range]; omega
  have hb : i - a ∈ Finset.range (m + 1) := by simp only [Finset.mem_range]; omega
  have hterm : 0 < (if a + (i - a) = i then x a * x (i - a) else 0) := by
    rw [if_pos (by omega)]
    exact mul_pos (hx a (by omega)) (hx (i - a) (by omega))
  have hnn : ∀ a ∈ Finset.range (m + 1), ∀ b ∈ Finset.range (m + 1),
      0 ≤ (if a + b = i then x a * x b else 0) := by
    intro a ha b hb
    simp only [Finset.mem_range] at ha hb
    split_ifs
    · exact (mul_pos (hx a (by omega)) (hx b (by omega))).le
    · exact le_rfl
  calc (0 : ℝ) < (if a + (i - a) = i then x a * x (i - a) else 0) := hterm
    _ ≤ ∑ b ∈ Finset.range (m + 1), (if a + b = i then x a * x b else 0) :=
        Finset.single_le_sum (hnn a ha) hb
    _ ≤ ∑ a ∈ Finset.range (m + 1), ∑ b ∈ Finset.range (m + 1),
          (if a + b = i then x a * x b else 0) :=
        Finset.single_le_sum (fun a ha => Finset.sum_nonneg (hnn a ha)) ha

end OMA.P2111_14430

open OMA.S_arxiv_2111_14430 OMA.P2111_14430 in
theorem OMA.solution : type_of% @OMA.S_arxiv_2111_14430.main := by
  intro m x y
  have h1 : ∑ i ∈ Finset.range (2 * m + 1), autoconv m x i =
      (∑ j ∈ Finset.range (m + 1), x j) ^ 2 := by
    have := weighted m x (fun _ => 1)
    simp only [one_mul, mul_one] at this
    rw [this, sq, Finset.sum_mul_sum]
  refine ⟨h1, fun hx hy => ?_⟩
  set Y := ∑ i ∈ Finset.range (2 * m + 1), y i with hY
  have hsum : ∑ j ∈ Finset.range (m + 1), ∑ l ∈ Finset.range (m + 1),
      x j * x l * (y (l + j) / autoconv m x (l + j)) = Y := by
    have := weighted m x (fun i => y i / autoconv m x i)
    have e2 : ∑ j ∈ Finset.range (m + 1), ∑ l ∈ Finset.range (m + 1),
        x j * x l * (y (l + j) / autoconv m x (l + j)) =
        ∑ j ∈ Finset.range (m + 1), ∑ l ∈ Finset.range (m + 1),
        x j * x l * (y (j + l) / autoconv m x (j + l)) := by
      refine Finset.sum_congr rfl fun j _ => Finset.sum_congr rfl fun l _ => ?_
      rw [add_comm l j]
    rw [e2, ← this, hY]
    refine Finset.sum_congr rfl fun i hi => ?_
    simp only [Finset.mem_range] at hi
    have := autoconv_pos m x hx i (by omega)
    field_simp
  refine ⟨fun j hj => ?_, ?_, fun hyx j hj => ?_⟩
  · unfold update
    rw [← hY]
    refine mul_nonneg (mul_nonneg (hx j hj).le (by positivity)) ?_
    refine Finset.sum_nonneg fun l hl => ?_
    simp only [Finset.mem_range] at hl
    exact div_nonneg (mul_nonneg (hx l (by omega)).le (hy _ (by omega)))
      (autoconv_nonneg m x hx _)
  · unfold update
    rw [← hY]
    have e : ∑ j ∈ Finset.range (m + 1), x j * (1 / Real.sqrt Y) *
        ∑ l ∈ Finset.range (m + 1), x l * y (l + j) / autoconv m x (l + j) =
        (1 / Real.sqrt Y) * ∑ j ∈ Finset.range (m + 1), ∑ l ∈ Finset.range (m + 1),
          x j * x l * (y (l + j) / autoconv m x (l + j)) := by
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun j _ => ?_
      rw [Finset.mul_sum, Finset.mul_sum]
      refine Finset.sum_congr rfl fun l _ => ?_
      ring
    rw [e, hsum]
    have hY0 : 0 ≤ Y := Finset.sum_nonneg fun i hi => hy i (by simp only [Finset.mem_range] at hi; omega)
    rcases hY0.eq_or_lt with h0 | hpos
    · rw [← h0]; simp
    · have hs := Real.sqrt_pos.2 hpos
      field_simp
      rw [Real.sq_sqrt hY0]
  · unfold update
    rw [← hY]
    have hS : 0 < ∑ j ∈ Finset.range (m + 1), x j :=
      Finset.sum_pos (fun j hj => hx j (by simp only [Finset.mem_range] at hj; omega))
        Finset.nonempty_range_add_one
    have hYe : Y = (∑ j ∈ Finset.range (m + 1), x j) ^ 2 := by
      rw [hY, ← h1]
      exact Finset.sum_congr rfl fun i hi => hyx i (by simp only [Finset.mem_range] at hi; omega)
    have inner : ∑ l ∈ Finset.range (m + 1), x l * y (l + j) / autoconv m x (l + j) =
        ∑ l ∈ Finset.range (m + 1), x l := by
      refine Finset.sum_congr rfl fun l hl => ?_
      simp only [Finset.mem_range] at hl
      have hp := autoconv_pos m x hx (l + j) (by omega)
      rw [hyx _ (by omega)]
      field_simp
    rw [inner, hYe, Real.sqrt_sq hS.le]
    field_simp
