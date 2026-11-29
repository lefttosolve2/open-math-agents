import OMAStatements.S_mo_164034

/-!
# Injectivity of a rectangular logistic network

Source: https://mathoverflow.net/questions/164034
Credit: @marcusbuffett

We prove that if `A` has injective `mulVec` and `B = A.transpose`, then
`x ↦ B.mulVec (fun i => Real.sigmoid (A.mulVec x i + b i))` is injective.
The proof pairs `x - y` against the image difference via the dot product,
transfers `A.transpose` to `A` on the left, and uses strict monotonicity of
`Real.sigmoid` to deduce `A.mulVec x = A.mulVec y`.
-/

private lemma strictMono_sigmoid : StrictMono Real.sigmoid := by
  intro u v huv
  have h1 : Real.exp (-v) < Real.exp (-u) := Real.exp_lt_exp.mpr (neg_lt_neg huv)
  have h2 : 0 < 1 + Real.exp (-v) := by positivity
  unfold Real.sigmoid
  exact inv_strictAnti₀ h2 (by linarith)

private lemma mul_sub_sigmoid_nonneg (c u v : ℝ) :
    0 ≤ (u - v) * (Real.sigmoid (u + c) - Real.sigmoid (v + c)) := by
  rcases lt_trichotomy u v with h | rfl | h
  · have h1 : u - v < 0 := sub_neg.mpr h
    have h2 : Real.sigmoid (u + c) - Real.sigmoid (v + c) < 0 :=
      sub_neg.mpr (strictMono_sigmoid (by linarith))
    exact mul_nonneg_of_nonpos_of_nonpos h1.le h2.le
  · simp
  · have h1 : 0 < u - v := sub_pos.mpr h
    have h2 : 0 < Real.sigmoid (u + c) - Real.sigmoid (v + c) :=
      sub_pos.mpr (strictMono_sigmoid (by linarith))
    exact mul_nonneg h1.le h2.le

private lemma eq_of_mul_sub_sigmoid_eq_zero {c u v : ℝ}
    (h : (u - v) * (Real.sigmoid (u + c) - Real.sigmoid (v + c)) = 0) : u = v := by
  rcases mul_eq_zero.mp h with h1 | h2
  · exact sub_eq_zero.mp h1
  · exact add_right_cancel (strictMono_sigmoid.injective (sub_eq_zero.mp h2))

theorem OMA.solution : type_of% @OMA.S_mo_164034.main := by
  intro n p _ A B hA hB b x y hxy
  subst hB
  dsimp only at hxy
  let d : Fin p → ℝ := fun i =>
    Real.sigmoid (A.mulVec x i + b i) - Real.sigmoid (A.mulVec y i + b i)
  have hd : A.transpose.mulVec d = 0 := by
    change A.transpose.mulVec ((fun i => Real.sigmoid (A.mulVec x i + b i)) -
      (fun i => Real.sigmoid (A.mulVec y i + b i))) = 0
    rw [Matrix.mulVec_sub, hxy, sub_self]
  have hsum : ∑ i : Fin p,
      (A.mulVec x i - A.mulVec y i) *
      (Real.sigmoid (A.mulVec x i + b i) - Real.sigmoid (A.mulVec y i + b i)) = 0 := by
    have h1 : dotProduct (x - y) (A.transpose.mulVec d) = 0 := by
      rw [hd, dotProduct_zero]
    rw [Matrix.dotProduct_mulVec, Matrix.vecMul_transpose, Matrix.mulVec_sub] at h1
    simpa [dotProduct, d, Pi.sub_apply] using h1
  have hzero : ∀ i : Fin p,
      (A.mulVec x i - A.mulVec y i) *
      (Real.sigmoid (A.mulVec x i + b i) - Real.sigmoid (A.mulVec y i + b i)) = 0 := by
    have hnonneg : ∀ i ∈ (Finset.univ : Finset (Fin p)),
        0 ≤ (A.mulVec x i - A.mulVec y i) *
        (Real.sigmoid (A.mulVec x i + b i) - Real.sigmoid (A.mulVec y i + b i)) :=
      fun i _ => mul_sub_sigmoid_nonneg (b i) (A.mulVec x i) (A.mulVec y i)
    exact fun i => (Finset.sum_eq_zero_iff_of_nonneg hnonneg).mp hsum i (Finset.mem_univ i)
  have hAx : A.mulVec x = A.mulVec y := funext fun i =>
    eq_of_mul_sub_sigmoid_eq_zero (hzero i)
  exact hA hAx
