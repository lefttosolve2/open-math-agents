import OMAStatements.S_mo_416906

/- Crux:
  ∀ (μ : List ℕ) (n : ℕ), (∀ a ∈ OMA.S_mo_416906.shifted μ, a ≤ n) →
    0 ≤ ((OMA.S_mo_416906.shifted μ).map (fun a => (n : ℚ) - (a : ℚ))).prod ∧
    ((OMA.S_mo_416906.shifted μ).map (fun a => (n : ℚ) - (a : ℚ))).prod ≤
      (n.descFactorial μ.length : ℚ).
-/

open Polynomial OMA.S_mo_416906

private def shiftedProduct (μ : List ℕ) (n : ℕ) : ℚ :=
  ((shifted μ).map (fun a => (n : ℚ) - (a : ℚ))).prod

private theorem shiftedProduct_bounds (μ : List ℕ) (n : ℕ)
    (h : ∀ a ∈ shifted μ, a ≤ n) :
    0 ≤ shiftedProduct μ n ∧ shiftedProduct μ n ≤ (n.descFactorial μ.length : ℚ) := by
  induction μ with
  | nil => simp [shiftedProduct, shifted]
  | cons a μ ih =>
    have ha : a + μ.length ≤ n := h _ (by simp [shifted])
    have ht : ∀ b ∈ shifted μ, b ≤ n := fun b hb => h b (by simp [shifted, hb])
    obtain ⟨hp0, hp⟩ := ih ht
    have hlen : μ.length ≤ n := by omega
    have hf : 0 ≤ (n : ℚ) - ((a + μ.length : ℕ) : ℚ) :=
      sub_nonneg.mpr (by exact_mod_cast ha)
    have hg : (n : ℚ) - ((a + μ.length : ℕ) : ℚ) ≤ (n - μ.length : ℕ) := by
      push_cast [Nat.cast_sub hlen]
      linarith [show (0 : ℚ) ≤ (a : ℚ) by positivity]
    rw [show shiftedProduct (a :: μ) n =
      ((n : ℚ) - ((a + μ.length : ℕ) : ℚ)) * shiftedProduct μ n from rfl,
      List.length_cons, Nat.descFactorial_succ, Nat.cast_mul]
    exact ⟨mul_nonneg hf hp0, mul_le_mul hg hp hp0 (by positivity)⟩


private theorem shifted_le_add_length (μ : List ℕ) (b : ℕ)
    (h : ∀ a ∈ μ, a ≤ b) (a : ℕ) (ha : a ∈ shifted μ) : a ≤ b + μ.length := by
  induction μ with
  | nil => simp [shifted] at ha
  | cons c μ ih =>
    rw [shifted, List.mem_cons] at ha
    rw [List.length_cons]
    have hc : c ≤ b := h c (by simp)
    rcases ha with rfl | ha
    · omega
    · have htail := ih (fun x hx => h x (by simp [hx])) ha
      omega

private theorem le_headD_of_pairwise (μ : List ℕ)
    (h : μ.Pairwise (fun a b => b ≤ a)) : ∀ a ∈ μ, a ≤ μ.headD 0 := by
  cases μ with
  | nil => simp
  | cons b μ =>
    intro a ha
    simp only [List.headD_cons]
    rcases List.mem_cons.mp ha with rfl | ha
    · exact le_rfl
    · exact (List.pairwise_cons.mp h).1 a ha

private theorem vandermonde_shifted_nonneg (μ : List ℕ)
    (h : μ.Pairwise (fun a b => b ≤ a)) : 0 ≤ vandermonde (shifted μ) := by
  induction μ with
  | nil => simp [shifted, vandermonde]
  | cons a μ ih =>
    obtain ⟨hhead, htail⟩ := List.pairwise_cons.mp h
    rw [shifted, vandermonde]
    refine mul_nonneg (List.prod_nonneg ?_) (ih htail)
    intro x hx
    obtain ⟨b, hb, rfl⟩ := List.mem_map.mp hx
    change b ∈ (shifted μ).flatMap (fun t : ℕ => [(t : ℚ)]) at hb
    rw [← List.map_eq_flatMap] at hb
    obtain ⟨c, hc, rfl⟩ := List.mem_map.mp hb
    exact sub_nonneg.mpr (by exact_mod_cast shifted_le_add_length μ a hhead c hc)

private def shapeCoefficient (μ : List ℕ) : ℚ :=
  vandermonde (shifted μ) / ((shifted μ).map (fun a => (a.factorial : ℚ))).prod

private theorem dimension_eq_factorial_mul_coefficient (μ : List ℕ) :
    dimension μ = (μ.sum.factorial : ℚ) * shapeCoefficient μ := by
  rw [dimension, shapeCoefficient, mul_div_assoc]

private theorem shapeCoefficient_nonneg (μ : List ℕ)
    (h : μ.Pairwise (fun a b => b ≤ a)) : 0 ≤ shapeCoefficient μ := by
  refine div_nonneg (vandermonde_shifted_nonneg μ h) (List.prod_nonneg ?_)
  intro x hx
  obtain ⟨a, _, rfl⟩ := List.mem_map.mp hx
  positivity

private theorem eval_fixedPointFormula (μ : List ℕ) (m : ℕ)
    (hm : μ.sum ≤ m) (hl : μ.length ≤ μ.sum) :
    (fixedPointFormula μ).eval (m : ℚ) =
      shapeCoefficient μ * (m.descFactorial (μ.sum - μ.length) : ℚ) *
        shiftedProduct μ (m - μ.sum + μ.length) := by
  have hc : dimension μ / (μ.sum.factorial : ℚ) = shapeCoefficient μ := by
    rw [dimension_eq_factorial_mul_coefficient]
    exact mul_div_cancel_left₀ _ (by positivity)
  have hf :
      (fun a : ℚ => (m : ℚ) - ((μ.sum - μ.length : ℕ) + a)) =
        fun a : ℚ => ((m - μ.sum + μ.length : ℕ) : ℚ) - a := by
    funext a
    rw [← show m - (μ.sum - μ.length) = m - μ.sum + μ.length by omega,
      Nat.cast_sub (show μ.sum - μ.length ≤ m by omega)]
    ring
  simp only [fixedPointFormula, eval_mul, eval_C, descPochhammer_eval_eq_descFactorial,
    eval_list_prod, List.map_map, Function.comp_def, eval_sub, eval_X, hc, hf, shiftedProduct]

private theorem dimension_cons_eq (μ : List ℕ) (m : ℕ)
    (hm : μ.sum ≤ m) (hl : μ.length ≤ μ.sum) :
    dimension ((m - μ.sum) :: μ) =
      shapeCoefficient μ * (m.descFactorial (μ.sum - μ.length) : ℚ) *
        shiftedProduct μ (m - μ.sum + μ.length) := by
  have hfac := Nat.factorial_mul_descFactorial
    (n := m) (k := μ.sum - μ.length) (by omega)
  rw [show m - (μ.sum - μ.length) = m - μ.sum + μ.length by omega] at hfac
  have hratio : (m.descFactorial (μ.sum - μ.length) : ℚ) =
      (m.factorial : ℚ) / ((m - μ.sum + μ.length).factorial : ℚ) := by
    apply (eq_div_iff (by positivity)).2
    rw [mul_comm]
    exact_mod_cast hfac
  rw [hratio]
  simp only [dimension, List.sum_cons, Nat.sub_add_cancel hm, shifted, vandermonde,
    List.map_cons, List.prod_cons, shapeCoefficient, shiftedProduct]
  rw [mul_div_mul_comm]
  ring

private theorem fixedPointFormula_specializes (μ : List ℕ) (hl : μ.length ≤ μ.sum) :
    IsFixedPointSpecialization μ (fixedPointFormula μ) := by
  intro m hm
  have hs : μ.sum ≤ m := by omega
  rw [eval_fixedPointFormula μ m hs hl, dimension_cons_eq μ m hs hl]

private theorem fixedPointFormula_bound (μ : List ℕ)
    (h : μ.Pairwise (fun a b => b ≤ a)) (hl : μ.length ≤ μ.sum)
    (m : ℕ) (hm : μ.sum + μ.headD 0 ≤ m) :
    |(fixedPointFormula μ).eval (m : ℚ)| ≤ (m.choose μ.sum : ℚ) * dimension μ := by
  have hs : μ.sum ≤ m := by omega
  have ht (a : ℕ) (ha : a ∈ shifted μ) : a ≤ m - μ.sum + μ.length :=
    (shifted_le_add_length μ (μ.headD 0) (le_headD_of_pairwise μ h) a ha).trans (by omega)
  obtain ⟨hp0, hp⟩ := shiftedProduct_bounds μ (m - μ.sum + μ.length) ht
  have hc : 0 ≤ shapeCoefficient μ := shapeCoefficient_nonneg μ h
  have hbase : 0 ≤ shapeCoefficient μ * (m.descFactorial (μ.sum - μ.length) : ℚ) :=
    mul_nonneg hc (by positivity)
  have hsplit := Nat.descFactorial_mul_descFactorial
    (n := m) (m := μ.sum) (k := μ.sum - μ.length) (by omega)
  rw [show m - (μ.sum - μ.length) = m - μ.sum + μ.length by omega,
    show μ.sum - (μ.sum - μ.length) = μ.length by omega] at hsplit
  have hcombine :
      (m.descFactorial (μ.sum - μ.length) : ℚ) *
        ((m - μ.sum + μ.length).descFactorial μ.length : ℚ) =
          (m.descFactorial μ.sum : ℚ) := by
    rw [mul_comm]
    exact_mod_cast hsplit
  rw [eval_fixedPointFormula μ m hs hl, abs_of_nonneg (mul_nonneg hbase hp0)]
  calc
    _ ≤ shapeCoefficient μ * (m.descFactorial (μ.sum - μ.length) : ℚ) *
        ((m - μ.sum + μ.length).descFactorial μ.length : ℚ) :=
      mul_le_mul_of_nonneg_left hp hbase
    _ = (m.choose μ.sum : ℚ) * dimension μ := by
      rw [mul_assoc, hcombine, Nat.descFactorial_eq_factorial_mul_choose, Nat.cast_mul,
        dimension_eq_factorial_mul_coefficient]
      ring

theorem OMA.solution : type_of% @OMA.S_mo_416906.main := by
  refine ⟨?_, fixedPointFormula_specializes [1, 1] (by decide), ?_, ?_⟩
  · intro μ p h hp hspec
    have hl : μ.length ≤ μ.sum := List.length_le_sum_of_one_le μ hp
    have hf := fixedPointFormula_specializes μ hl
    let threshold := μ.sum + μ.headD 0
    let f : ℕ → ℚ := fun i => ((threshold + i : ℕ) : ℚ)
    have heq : p = fixedPointFormula μ := by
      apply eq_of_infinite_eval_eq
      refine (Set.infinite_range_of_injective (f := f) ?_).mono ?_
      · intro a b hab
        change ((threshold + a : ℕ) : ℚ) = ((threshold + b : ℕ) : ℚ) at hab
        have hab' : threshold + a = threshold + b := by exact_mod_cast hab
        omega
      · rintro _ ⟨i, rfl⟩
        have hi : μ.sum + μ.headD 0 ≤ threshold + i := by dsimp [threshold]; omega
        exact (hspec _ hi).trans (hf _ hi).symm
    refine ⟨heq, ?_⟩
    rw [heq]
    exact fixedPointFormula_bound μ h hl
  · norm_num [fixedPointFormula, dimension, shifted, vandermonde, Nat.factorial_succ]
  · norm_num

