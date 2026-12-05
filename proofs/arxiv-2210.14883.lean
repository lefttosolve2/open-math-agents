import OMAStatements.S_arxiv_2210_14883

open OMA.S_arxiv_2210_14883 in
theorem OMA.solution : type_of% @OMA.S_arxiv_2210_14883.main := by
  intro K _ n u v w
  have e12_mul : ∀ a b : Mat2 K n, e12 (a * b) = e12 a * e12 b := by
    intro a b
    ext ⟨i1, i2, i3⟩ ⟨j1, j2, j3⟩
    simp only [e12, Matrix.of_apply, Matrix.mul_apply, Fintype.sum_prod_type, Matrix.one_apply]
    simp [Finset.mul_sum, mul_comm]
  have e23_mul : ∀ a b : Mat2 K n, e23 (a * b) = e23 a * e23 b := by
    intro a b
    ext ⟨i1, i2, i3⟩ ⟨j1, j2, j3⟩
    simp only [e23, Matrix.of_apply, Matrix.mul_apply, Fintype.sum_prod_type, Matrix.one_apply]
    simp [Finset.mul_sum, mul_comm]
  have e12_one : e12 (1 : Mat2 K n) = 1 := by
    ext ⟨i1, i2, i3⟩ ⟨j1, j2, j3⟩
    simp only [e12, Matrix.of_apply, Matrix.one_apply, Prod.ext_iff]
    by_cases h1 : i1 = j1 <;> by_cases h2 : i2 = j2 <;> by_cases h3 : i3 = j3 <;> simp [*]
  have e23_one : e23 (1 : Mat2 K n) = 1 := by
    ext ⟨i1, i2, i3⟩ ⟨j1, j2, j3⟩
    simp only [e23, Matrix.of_apply, Matrix.one_apply, Prod.ext_iff]
    by_cases h1 : i1 = j1 <;> by_cases h2 : i2 = j2 <;> by_cases h3 : i3 = j3 <;> simp [*]
  have c12 : ∀ (a : (Mat2 K n)ˣ), (∀ X : Mat3 K n,
      e12 (a : Mat2 K n) * (e12 ((a⁻¹ : (Mat2 K n)ˣ) : Mat2 K n) * X) = X) ∧
      (∀ X : Mat3 K n, e12 ((a⁻¹ : (Mat2 K n)ˣ) : Mat2 K n) * (e12 (a : Mat2 K n) * X) = X) ∧
      e12 (a : Mat2 K n) * e12 ((a⁻¹ : (Mat2 K n)ˣ) : Mat2 K n) = 1 ∧
      e12 ((a⁻¹ : (Mat2 K n)ˣ) : Mat2 K n) * e12 (a : Mat2 K n) = 1 := by
    intro a
    refine ⟨fun X => ?_, fun X => ?_, ?_, ?_⟩ <;> simp [← e12_mul, ← mul_assoc, e12_one]
  have c23 : ∀ (a : (Mat2 K n)ˣ), (∀ X : Mat3 K n,
      e23 (a : Mat2 K n) * (e23 ((a⁻¹ : (Mat2 K n)ˣ) : Mat2 K n) * X) = X) ∧
      (∀ X : Mat3 K n, e23 ((a⁻¹ : (Mat2 K n)ˣ) : Mat2 K n) * (e23 (a : Mat2 K n) * X) = X) ∧
      e23 (a : Mat2 K n) * e23 ((a⁻¹ : (Mat2 K n)ˣ) : Mat2 K n) = 1 ∧
      e23 ((a⁻¹ : (Mat2 K n)ˣ) : Mat2 K n) * e23 (a : Mat2 K n) = 1 := by
    intro a
    refine ⟨fun X => ?_, fun X => ?_, ?_, ?_⟩ <;> simp [← e23_mul, ← mul_assoc, e23_one]
  have L1 : ∀ u v w : (Mat2 K n)ˣ,
      ybc (u : Mat2 K n) w v * e23 ((u⁻¹ : (Mat2 K n)ˣ) : Mat2 K n) +
        e12 (u : Mat2 K n) * ybc ((u⁻¹ : (Mat2 K n)ˣ) : Mat2 K n) v w = 0 := by
    intro u v w
    obtain ⟨a1, a2, a3, a4⟩ := c12 u
    obtain ⟨b1, b2, b3, b4⟩ := c23 u
    simp only [ybc, mul_sub, sub_mul, mul_assoc, a1, a2, a3, a4, b1, b2, b3, b4, mul_one]
    abel
  have L2 : ∀ u v w : (Mat2 K n)ˣ,
      ybc (u : Mat2 K n) w v * e12 ((v⁻¹ : (Mat2 K n)ˣ) : Mat2 K n) +
        e23 (v : Mat2 K n) * ybc (w : Mat2 K n) u ((v⁻¹ : (Mat2 K n)ˣ) : Mat2 K n) = 0 := by
    intro u v w
    obtain ⟨a1, a2, a3, a4⟩ := c12 v
    obtain ⟨b1, b2, b3, b4⟩ := c23 v
    simp only [ybc, mul_sub, sub_mul, mul_assoc, a1, a2, a3, a4, b1, b2, b3, b4, mul_one]
    abel
  have G1 : ∀ (a : (Mat2 K n)ˣ) (X Y : Mat3 K n),
      X * e23 ((a⁻¹ : (Mat2 K n)ˣ) : Mat2 K n) + e12 (a : Mat2 K n) * Y = 0 → (X = 0 ↔ Y = 0) := by
    intro a X Y h
    obtain ⟨a1, a2, a3, a4⟩ := c12 a
    obtain ⟨b1, b2, b3, b4⟩ := c23 a
    constructor
    · rintro rfl
      have : e12 (a : Mat2 K n) * Y = 0 := by simpa using h
      calc Y = e12 ((a⁻¹ : (Mat2 K n)ˣ) : Mat2 K n) * (e12 (a : Mat2 K n) * Y) := (a2 Y).symm
        _ = 0 := by rw [this, mul_zero]
    · rintro rfl
      have : X * e23 ((a⁻¹ : (Mat2 K n)ˣ) : Mat2 K n) = 0 := by simpa using h
      calc X = X * (e23 ((a⁻¹ : (Mat2 K n)ˣ) : Mat2 K n) * e23 (a : Mat2 K n)) := by
            rw [b4, mul_one]
        _ = 0 := by rw [← mul_assoc, this, zero_mul]
  have G2 : ∀ (a : (Mat2 K n)ˣ) (X Y : Mat3 K n),
      X * e12 ((a⁻¹ : (Mat2 K n)ˣ) : Mat2 K n) + e23 (a : Mat2 K n) * Y = 0 → (X = 0 ↔ Y = 0) := by
    intro a X Y h
    obtain ⟨a1, a2, a3, a4⟩ := c12 a
    obtain ⟨b1, b2, b3, b4⟩ := c23 a
    constructor
    · rintro rfl
      have : e23 (a : Mat2 K n) * Y = 0 := by simpa using h
      calc Y = e23 ((a⁻¹ : (Mat2 K n)ˣ) : Mat2 K n) * (e23 (a : Mat2 K n) * Y) := (b2 Y).symm
        _ = 0 := by rw [this, mul_zero]
    · rintro rfl
      have : X * e12 ((a⁻¹ : (Mat2 K n)ˣ) : Mat2 K n) = 0 := by simpa using h
      calc X = X * (e12 ((a⁻¹ : (Mat2 K n)ˣ) : Mat2 K n) * e12 (a : Mat2 K n)) := by
            rw [a4, mul_one]
        _ = 0 := by rw [← mul_assoc, this, zero_mul]
  have h12 := G2 v _ _ (L2 u v w)
  have h13 := G1 u _ _ (L1 u v w)
  have h35 := G2 w _ _ (L2 u⁻¹ w v)
  have h54 := G1 v _ _ (L1 v w⁻¹ u⁻¹)
  have h26 := G1 w _ _ (L1 w v⁻¹ u)
  refine ⟨⟨L1 u v w, L2 u v w⟩, h12, h13, ?_, ?_, ?_, ?_⟩
  · exact h13.trans (h35.trans h54)
  · exact h13.trans h35
  · exact h12.trans h26
  · obtain ⟨a1, a2, a3, a4⟩ := c12 u
    obtain ⟨b1, b2, b3, b4⟩ := c23 u
    refine ⟨?_, ?_, ?_, ?_⟩ <;>
      simp only [ybc, e12_one, e23_one, one_mul, mul_one, a3, a4, b3, b4, sub_self]
