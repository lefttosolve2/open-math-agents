import OMAReductions.R_mo_108852_R1

-- Step mo-108852.R1.H3: hypothesis H3 of reduction mo-108852.R1
-- Credit: @para1lel
-- H3 := ∀ (R : Type) [CommRing R] (n : ℕ) (x : Fin n → R),     ∃ (P : (Matrix (Fin n) (Fin n) R)ˣ) (B : Matrix (Fin n) (Fin n) R),       B.IsLowerTriangular ∧ (∀ i, B i i = x i) ∧       companion n (chernPoly x).coeff * P.val = P.val * B

open Matrix Polynomial OMA.S_mo_108852

namespace NewtonBasis

variable {R : Type} [CommRing R]
noncomputable section

-- The Newton polynomials and their coefficient formula are due to @evnsnclr.
-- Source: https://github.com/lefttosolve2/open-math-agents/blob/7866666847d18f38c7ddbd2d9e3de812a2872058/proofs/mo-108852.lean#L222-L223 (via LTS Wiki)
private def extendRoots {n : ℕ} (x : Fin n → R) (i : ℕ) : R :=
  if h : i < n then x ⟨i, h⟩ else 0

-- Source: https://github.com/lefttosolve2/open-math-agents/blob/7866666847d18f38c7ddbd2d9e3de812a2872058/proofs/mo-108852.lean#L225-L226 (via LTS Wiki)
private def newton (a : ℕ → R) (j : ℕ) : Polynomial R :=
  ∏ i ∈ Finset.range j, (X - C (a i))

-- Source: https://github.com/lefttosolve2/open-math-agents/blob/7866666847d18f38c7ddbd2d9e3de812a2872058/proofs/mo-108852.lean#L228-L230 (via LTS Wiki)
private theorem newton_succ (a : ℕ → R) (j : ℕ) :
    newton a (j + 1) = newton a j * (X - C (a j)) := by
  exact Finset.prod_range_succ _ _

-- Source: https://github.com/lefttosolve2/open-math-agents/blob/7866666847d18f38c7ddbd2d9e3de812a2872058/proofs/mo-108852.lean#L232-L238 (via LTS Wiki)
private theorem newton_degree (a : ℕ → R) (j : ℕ) :
    (newton a j).natDegree ≤ j := by
  induction j with
  | zero => simp [newton]
  | succ j ih =>
    rw [newton_succ]
    exact natDegree_mul_le.trans (Nat.add_le_add ih (natDegree_X_sub_C_le _))

-- Source: https://github.com/lefttosolve2/open-math-agents/blob/7866666847d18f38c7ddbd2d9e3de812a2872058/proofs/mo-108852.lean#L240-L247 (via LTS Wiki)
private theorem newton_diag (a : ℕ → R) (j : ℕ) :
    (newton a j).coeff j = 1 := by
  induction j with
  | zero => simp [newton]
  | succ j ih =>
    rw [newton_succ, mul_sub, coeff_sub, coeff_mul_X, coeff_mul_C, ih,
      coeff_eq_zero_of_natDegree_lt (lt_of_le_of_lt (newton_degree a j) (Nat.lt_succ_self _))]
    simp

-- Source: https://github.com/lefttosolve2/open-math-agents/blob/7866666847d18f38c7ddbd2d9e3de812a2872058/proofs/mo-108852.lean#L249-L259 (via LTS Wiki)
private theorem reflect_newton (a : ℕ → R) (j : ℕ) :
    (newton a j).reflect j =
      (∏ i ∈ Finset.range j, (1 + X * C (a i))).comp (-X) := by
  induction j with
  | zero => simp [newton, reflect_one]
  | succ j ih =>
    rw [newton_succ, reflect_mul _ _ (newton_degree a j) (natDegree_X_sub_C_le _), ih,
      Finset.prod_range_succ, mul_comp_neg_X]
    congr 1
    rw [reflect_sub, reflect_one_X, reflect_C, pow_one, add_comp, one_comp, mul_comp, X_comp, C_comp]
    ring

-- Source: https://github.com/lefttosolve2/open-math-agents/blob/7866666847d18f38c7ddbd2d9e3de812a2872058/proofs/mo-108852.lean#L261-L273 (via LTS Wiki)
private theorem newton_coeff {n : ℕ} (x : Fin n → R) (i : Fin n) :
    (newton (extendRoots x) n).coeff i.val =
      (-1 : R) ^ (n - i.val) * (chernPoly x).coeff (n - i.val) := by
  have hp : (∏ j ∈ Finset.range n, (1 + X * C (extendRoots x j))) = chernPoly x := by
    rw [chernPoly, ← Fin.prod_univ_eq_prod_range]
    simp [extendRoots]
  have h := congrArg (fun p : Polynomial R => p.coeff (n - i.val))
    (reflect_newton (extendRoots x) n)
  rw [hp] at h
  have hn : n - (n - i.val) = i.val := by omega
  have he : -(X : Polynomial R) = C (-1) * X := by simp
  simp only [coeff_reflect, revAt_le (Nat.sub_le _ _), hn, he, comp_C_mul_X_coeff] at h
  exact h.trans (mul_comm _ _)

-- Source: https://github.com/lefttosolve2/open-math-agents/blob/7866666847d18f38c7ddbd2d9e3de812a2872058/proofs/mo-108852.lean#L275-L276 (via LTS Wiki)
private def newtonMatrix {n : ℕ} (x : Fin n → R) : Matrix (Fin n) (Fin n) R :=
  fun i j => (newton (extendRoots x) j.val).coeff i.val

-- Source: https://github.com/lefttosolve2/open-math-agents/blob/7866666847d18f38c7ddbd2d9e3de812a2872058/proofs/mo-108852.lean#L278-L279 (via LTS Wiki)
private def rootMatrix {n : ℕ} (x : Fin n → R) : Matrix (Fin n) (Fin n) R :=
  fun i j => (if i = j then x j else 0) + (if i.val = j.val + 1 then 1 else 0)

-- Source: https://github.com/lefttosolve2/open-math-agents/blob/7866666847d18f38c7ddbd2d9e3de812a2872058/proofs/mo-108852.lean#L281-L283 (via LTS Wiki)
private theorem newton_upper {n : ℕ} (x : Fin n → R) (i j : Fin n) (h : j < i) :
    newtonMatrix x i j = 0 :=
  coeff_eq_zero_of_natDegree_lt ((newton_degree _ _).trans_lt h)

-- Source: https://github.com/lefttosolve2/open-math-agents/blob/7866666847d18f38c7ddbd2d9e3de812a2872058/proofs/mo-108852.lean#L285-L287 (via LTS Wiki)
private theorem newton_one {n : ℕ} (x : Fin n → R) (i : Fin n) :
    newtonMatrix x i i = 1 :=
  newton_diag _ _

-- Source: https://github.com/lefttosolve2/open-math-agents/blob/7866666847d18f38c7ddbd2d9e3de812a2872058/proofs/mo-108852.lean#L289-L292 (via LTS Wiki)
private theorem root_lower {n : ℕ} (x : Fin n → R) (i j : Fin n) (h : i < j) :
    rootMatrix x i j = 0 := by
  have hn : i.val ≠ j.val + 1 := by omega
  simp [rootMatrix, h.ne, hn]

-- Source: https://github.com/lefttosolve2/open-math-agents/blob/7866666847d18f38c7ddbd2d9e3de812a2872058/proofs/mo-108852.lean#L294-L296 (via LTS Wiki)
private theorem root_diag {n : ℕ} (x : Fin n → R) (i : Fin n) :
    rootMatrix x i i = x i := by
  simp [rootMatrix]

-- Source: https://github.com/lefttosolve2/open-math-agents/blob/7866666847d18f38c7ddbd2d9e3de812a2872058/proofs/mo-108852.lean#L298-L308 (via LTS Wiki)
private theorem sum_shift_left {n : ℕ} (p : Polynomial R) (i : Fin n) :
    (∑ a : Fin n, (if i.val = a.val + 1 then p.coeff a.val else 0)) =
      (X * p).coeff i.val := by
  by_cases hi : i.val = 0
  · simp [hi]
  · let a : Fin n := ⟨i.val - 1, by omega⟩
    have ha : i.val = a.val + 1 := by dsimp [a]; omega
    rw [Finset.sum_eq_single_of_mem a (Finset.mem_univ _) (fun b _ hb => ?_), if_pos ha]
    · conv_rhs => rw [ha, coeff_X_mul]
    · have hne : i.val ≠ b.val + 1 := fun h => hb (Fin.ext (by omega))
      simp [hne]

-- Multiplication by X in the Newton basis uses the next polynomial in each column.
-- Source: https://github.com/lefttosolve2/open-math-agents/blob/7866666847d18f38c7ddbd2d9e3de812a2872058/proofs/mo-108852.lean#L311-L371 (via LTS Wiki)
private theorem newton_intertwine {n : ℕ} (x : Fin n → R) :
    companion n (chernPoly x).coeff * newtonMatrix x = newtonMatrix x * rootMatrix x := by
  ext i j
  let a := extendRoots x
  let p := newton a j.val
  have ha : a j.val = x j := by simp [a, extendRoots, j.isLt]
  have hc (b : Fin n) : companion n (chernPoly x).coeff i b =
      (if i.val = b.val + 1 then 1 else 0) +
      (if b.val + 1 = n then -(newton a n).coeff i.val else 0) := by
    by_cases hb : b.val + 1 = n
    · have hi : i.val ≠ n := Nat.ne_of_lt i.isLt
      simp [companion, hb, hi, a, newton_coeff]
    · simp [companion, hb]
  have hn : 0 < n := Nat.zero_lt_of_lt i.isLt
  let last : Fin n := ⟨n - 1, by omega⟩
  have hl : last.val + 1 = n := by dsimp [last]; omega
  have hlast :
      (∑ b : Fin n, if b.val + 1 = n then -(newton a n).coeff i.val * p.coeff b.val else 0) =
        -(newton a n).coeff i.val * p.coeff last.val := by
    rw [Finset.sum_eq_single_of_mem last (Finset.mem_univ _) (fun b _ hb => ?_), if_pos hl]
    have hne : b.val + 1 ≠ n := fun h => hb (Fin.ext (by omega))
    simp [hne]
  have hleft :
      (companion n (chernPoly x).coeff * newtonMatrix x) i j =
        (X * p).coeff i.val - (newton a n).coeff i.val * p.coeff last.val := by
    simp only [Matrix.mul_apply, hc, add_mul, Finset.sum_add_distrib, ite_mul, one_mul, zero_mul]
    change (∑ b : Fin n, if i.val = b.val + 1 then p.coeff b.val else 0) +
      (∑ b : Fin n, if b.val + 1 = n then -(newton a n).coeff i.val * p.coeff b.val else 0) = _
    rw [sum_shift_left, hlast, neg_mul, sub_eq_add_neg]
  have hright :
      (newtonMatrix x * rootMatrix x) i j =
        p.coeff i.val * x j +
          if j.val + 1 < n then (newton a (j.val + 1)).coeff i.val else 0 := by
    simp only [Matrix.mul_apply, rootMatrix, mul_add, Finset.sum_add_distrib, mul_ite, mul_one, mul_zero,
      Finset.sum_ite_eq', Finset.mem_univ, if_true]
    change p.coeff i.val * x j +
      (∑ b : Fin n, if b.val = j.val + 1 then (newton a b.val).coeff i.val else 0) = _
    congr 1
    split_ifs with hj
    · let next : Fin n := ⟨j.val + 1, hj⟩
      rw [Finset.sum_eq_single_of_mem next (Finset.mem_univ _) (fun b _ hb => ?_), if_pos rfl]
      have hne : b.val ≠ j.val + 1 := fun h => hb (Fin.ext h)
      simp [hne]
    · apply Finset.sum_eq_zero
      intro b _
      have hne : b.val ≠ j.val + 1 := by omega
      simp [hne]
  have hs : (newton a (j.val + 1)).coeff i.val =
      (X * p).coeff i.val - p.coeff i.val * x j := by
    rw [newton_succ, mul_sub, coeff_sub, coeff_mul_C, ha, mul_comm p X]
  rw [hleft, hright]
  split_ifs with hj
  · have hz : p.coeff last.val = 0 :=
      coeff_eq_zero_of_natDegree_lt ((newton_degree _ _).trans_lt (by omega))
    rw [hz, hs]
    ring
  · have he : j.val + 1 = n := by omega
    have hjl : last.val = j.val := by omega
    have hcoeff := congrArg (fun l : ℕ => (newton a l).coeff i.val) he.symm
    rw [hcoeff, hjl, show p.coeff j.val = 1 from newton_diag _ _, mul_one, hs]
    ring

-- The Newton polynomials are monic with consecutive degrees. In particular,
-- their change of basis is invertible even if some of the roots coincide.
private theorem newton_unit {n : ℕ} (x : Fin n → R) : IsUnit (newtonMatrix x) := by
  have h : (newtonMatrix x).IsUpperTriangular := fun {i j} hij => newton_upper x i j hij
  rw [Matrix.isUnit_iff_isUnit_det, Matrix.det_of_upperTriangular h]
  simp [newton_one]

end
end NewtonBasis

open NewtonBasis in
theorem OMA.solution : OMA.R_mo_108852_R1.H3 := by
  intro R _ n x
  obtain ⟨P, hP⟩ := newton_unit x
  refine ⟨P, rootMatrix x, fun {i j} hij => root_lower x i j hij, root_diag x, ?_⟩
  rw [hP]
  exact newton_intertwine x

