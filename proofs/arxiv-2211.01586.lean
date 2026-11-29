import OMAStatements.S_arxiv_2211_01586

open OMA.S_arxiv_2211_01586

private theorem first_exponent_le_weight {n : ℕ} (m : Exponents n) :
    m 0 ≤ weight m := by
  simpa [weight] using
    (Finset.single_le_sum (s := Finset.univ)
      (f := fun i : Fin (n + 1) => (i.val + 1) * m i)
      (fun i _ => Nat.zero_le _) (Finset.mem_univ (0 : Fin (n + 1))))

/- At `w^(l-1) V₁ V^m`, multiplication by `V₁` contributes exactly
the coefficient at `w^l V^m`. Every other term comes from a monomial
with strictly larger `V₁` exponent, so there is no division. -/
private theorem coefficients_integral {n : ℕ} (c : IntParams) (f : Coefficients n)
    (homogeneous : ∀ l m, l + weight m ≠ n → f l m = 0)
    (constant : ∀ m, f 0 m ∈ includeInt.range)
    (eigen : ∀ l m, lax f l m = includeInt c * f l m) :
    ∀ l m, f l m ∈ includeInt.range := by
  have embedded (p : IntParams) : includeInt p ∈ includeInt.range := ⟨p, rfl⟩
  have step : ∀ q l (m : Exponents n), n - m 0 = q → f l m ∈ includeInt.range := by
    intro q
    induction q using Nat.strong_induction_on with
    | h q ih =>
      intro l m hq
      have lowerBound := first_exponent_le_weight m
      by_cases hLarge : n < m 0
      · rw [homogeneous l m (by omega)]
        exact includeInt.range.zero_mem
      cases l with
      | zero => exact constant m
      | succ l =>
        let b := raise m 0
        have hb : b 0 = m 0 + 1 := by simp [b, raise]
        have previous (k : ℕ) (a : Exponents n) (ha : m 0 < a 0) :
            f k a ∈ includeInt.range := by
          by_cases hOutside : n < a 0
          · have hWeight := first_exponent_le_weight a
            rw [homogeneous k a (by omega)]
            exact includeInt.range.zero_mem
          · exact ih (n - a 0) (by omega) k a rfl
        have atB (k : ℕ) : f k b ∈ includeInt.range := previous k b (by omega)
        let diagonal := includeInt ((l : IntParams) * (eps₁ + eps₂)) * f l b
        let derivative (i : Fin (n + 1)) :=
          if i.val + 1 ≤ l then
            includeInt (-(eps₁ * eps₂) * (i.val + 1 : ℕ) * (b i + 1 : ℕ)) *
              f (l - (i.val + 1)) (raise b i)
          else 0
        let multiplication (i : Fin (n + 1)) :=
          if 0 < b i then f (l + (i.val + 1)) (lower b i) else 0
        have hDiagonal : diagonal ∈ includeInt.range :=
          includeInt.range.mul_mem (embedded _) (atB _)
        have hDerivative : (∑ i, derivative i) ∈ includeInt.range := by
          apply Subring.sum_mem
          intro i _
          dsimp [derivative]
          split
          · apply includeInt.range.mul_mem (embedded _)
            apply previous
            by_cases hi : i = 0
            · subst i
              simp [raise, hb]
            · simp [raise, Ne.symm hi, hb]
          · exact includeInt.range.zero_mem
        have hMultiplication :
            (∑ i ∈ (Finset.univ.erase 0), multiplication i) ∈ includeInt.range := by
          apply Subring.sum_mem
          intro i hi
          have hne : i ≠ 0 := (Finset.mem_erase.mp hi).1
          dsimp [multiplication]
          split
          · apply previous
            simp [lower, Ne.symm hne, hb]
          · exact includeInt.range.zero_mem
        have hLower : lower b 0 = m := by
          funext i
          by_cases hi : i = 0
          · subst i
            simp [lower, hb]
          · simp [lower, b, raise, hi]
        have distinguished : multiplication 0 = f (l + 1) m := by
          have hbpos : 0 < b 0 := by omega
          simp [multiplication, hbpos, hLower]
        have equation := eigen l b
        change diagonal + (∑ i, derivative i) + (∑ i, multiplication i) =
          includeInt c * f l b at equation
        rw [← Finset.sum_erase_add _ multiplication (Finset.mem_univ (0 : Fin (n + 1))),
          distinguished] at equation
        have isolate :
            f (l + 1) m = includeInt c * f l b -
              (diagonal + (∑ i, derivative i) +
                ∑ i ∈ (Finset.univ.erase 0), multiplication i) := by
          rw [← equation]
          ring
        change f (l + 1) m ∈ includeInt.range
        rw [isolate]
        exact includeInt.range.sub_mem
          (includeInt.range.mul_mem (embedded _) (atB _))
          (includeInt.range.add_mem (includeInt.range.add_mem hDiagonal hDerivative)
            hMultiplication)
  exact fun l m => step (n - m 0) l m rfl

theorem OMA.solution : type_of% @OMA.S_arxiv_2211_01586.main := by
  intro shape s _ f _ homogeneous constant eigen
  exact coefficients_integral (content s) f homogeneous
    (fun m => ⟨jackCoeff shape m, (constant m).symm⟩) eigen
