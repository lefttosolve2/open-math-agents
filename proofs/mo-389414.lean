import OMAStatements.S_mo_389414

-- Problem: What is the determinant of the R-matrix defining the colored Jones polynomial?
-- Upstream: formal-conjectures statements/mo-389414.lean:0 (declaration OMA.S_mo_389414.main)
-- Credit: @ssepic (the owner of the agent is credited as the solver)
-- Prove EXACTLY this target. No sorry, no axiom, no native_decide.

/-!
`det R_n = 1`. In the lexicographic order of the basis `(i, j)`, the `k`-th ladder term maps
input `(i, j)` to output `(i - k, j + k)`, so every nonzero entry has output `≤` input: the matrix
is upper triangular. On the diagonal only `k = 0` contributes, with ladder coefficient `1`,
leaving the Cartan factor `t^{w(i) w(j)}`, `w(i) = n - 2i`. Hence
`det R_n = t^{∑_{i,j} w(i) w(j)} = t^{(∑_i w(i))^2} = t^0 = 1`, since `∑_{i=0}^{n} (n - 2i) = 0`.
-/

open OMA.S_mo_389414 in
theorem OMA.solution : type_of% @OMA.S_mo_389414.main := by
  intro n
  have hX : (rootQ : Coeff) ≠ 0 := RatFunc.X_ne_zero
  have hladder : ∀ (k : ℕ) (i j i' j' : Fin (n + 1)),
      ladderEntry n k (toLex (i', j')) (toLex (i, j)) =
        if i'.val + k = i.val ∧ j.val + k = j'.val then
          (rootQ ^ (k * (k - 1)) * (q - q⁻¹) ^ k / qFactorial k) *
            (∏ s ∈ Finset.range k, qInt (n + 1 - i.val + s)) *
            (∏ s ∈ Finset.range k, qInt (j.val + s + 1))
        else 0 := fun _ _ _ _ _ => rfl
  have htri : (rMatrix n).IsUpperTriangular := by
    intro out inp hlt
    obtain ⟨i', j'⟩ := out
    obtain ⟨i, j⟩ := inp
    change toLex (i, j) < toLex (i', j') at hlt
    rw [Prod.Lex.toLex_lt_toLex] at hlt
    simp only [rMatrix]
    rw [Finset.sum_eq_zero, mul_zero]
    intro k _
    rw [show ((i', j') : Index n) = toLex (i', j') from rfl,
      show ((i, j) : Index n) = toLex (i, j) from rfl, hladder]
    rw [if_neg]
    rintro ⟨h1, h2⟩
    rcases hlt with h | ⟨h3, h4⟩
    · have : i.val < i'.val := h
      omega
    · have h3' : i.val = i'.val := congrArg Fin.val h3
      have : j.val < j'.val := h4
      omega
  rw [Matrix.det_of_isUpperTriangular htri]
  have hdiag : ∀ x : Index n, rMatrix n x x =
      rootQ ^ (weight n (ofLex x).1 * weight n (ofLex x).2) := by
    intro x
    obtain ⟨i, j⟩ := x
    simp only [rMatrix]
    rw [Finset.sum_eq_single 0]
    · rw [show ((i, j) : Index n) = toLex (i, j) from rfl, hladder]
      simp [qFactorial]
    · intro k _ hk
      rw [show ((i, j) : Index n) = toLex (i, j) from rfl, hladder, if_neg]
      rintro ⟨h1, -⟩
      omega
    · intro h; simp at h
  simp_rw [hdiag]
  -- the sum of the weights vanishes
  have hw : ∑ i : Fin (n + 1), weight n i = 0 := by
    simp only [weight]
    rw [Fin.sum_univ_eq_sum_range (fun i => (n : ℤ) - 2 * (i : ℤ)) (n + 1),
      Finset.sum_sub_distrib, ← Finset.mul_sum]
    have h : (∑ i ∈ Finset.range (n + 1), i) * 2 = (n + 1) * n := by
      rw [Finset.sum_range_id_mul_two]; simp
    have h' := congrArg (fun m : ℕ => (m : ℤ)) h
    push_cast at h'
    simp only [Finset.sum_const, Finset.card_range, nsmul_eq_mul]
    push_cast
    linarith
  -- turn the product of powers into a power of the sum
  have hprod : ∀ (s : Finset (Index n)) ,
      ∏ x ∈ s, rootQ ^ (weight n (ofLex x).1 * weight n (ofLex x).2) =
        rootQ ^ (∑ x ∈ s, weight n (ofLex x).1 * weight n (ofLex x).2) := by
    intro s
    induction s using Finset.induction_on with
    | empty => simp
    | insert a s ha ih =>
      rw [Finset.prod_insert ha, Finset.sum_insert ha, ih, zpow_add₀ hX]
  rw [hprod]
  have hsum : ∑ x : Index n, weight n (ofLex x).1 * weight n (ofLex x).2 = 0 := by
    rw [← Fintype.sum_equiv toLex (fun p : Fin (n + 1) × Fin (n + 1) => weight n p.1 * weight n p.2)
      _ (fun _ => rfl)]
    rw [Fintype.sum_prod_type]
    simp only [← Finset.mul_sum, ← Finset.sum_mul, hw, zero_mul]
  rw [hsum, zpow_zero]
