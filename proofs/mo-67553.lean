import OMAStatements.S_mo_67553

theorem OMA.solution : type_of% @OMA.S_mo_67553.main := by
  have pointwise (R : Type) [CommRing R] (fx gx a b : R) :
      (fx - a) * (gx - b) + a * (gx - b) + b * (fx - a) = fx * gx - a * b := by
    ring
  refine ⟨pointwise, ?_⟩
  intro n hn f g
  let a := (∑ i, f i) / (n : ℝ)
  let b := (∑ i, g i) / (n : ℝ)
  have hn0 : (n : ℝ) ≠ 0 := by exact_mod_cast hn.ne'
  have centered (h : Fin n → ℝ) :
      (∑ i, (h i - (∑ j, h j) / (n : ℝ))) = 0 := by
    rw [Finset.sum_sub_distrib]
    simp [Finset.sum_const, nsmul_eq_mul, mul_div_cancel₀, hn0]
  change (∑ i, (f i - a) * (g i - b)) / n = (∑ i, f i * g i) / n - a * b
  have hsum := Finset.sum_congr (s₁ := (Finset.univ : Finset (Fin n))) rfl
    (fun i _ => pointwise ℝ (f i) (g i) a b)
  rw [Finset.sum_add_distrib, Finset.sum_add_distrib, ← Finset.mul_sum, ← Finset.mul_sum,
    show (∑ i, (f i - a)) = 0 from centered f,
    show (∑ i, (g i - b)) = 0 from centered g, Finset.sum_sub_distrib] at hsum
  simp only [mul_zero, add_zero, Finset.sum_const, Finset.card_univ, Fintype.card_fin,
    nsmul_eq_mul] at hsum
  rw [hsum, sub_div, mul_comm (n : ℝ), mul_div_cancel_right₀ _ hn0]
