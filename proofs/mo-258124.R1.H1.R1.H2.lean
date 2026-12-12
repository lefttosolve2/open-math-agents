import OMAReductions.R_mo_258124_R1_H1_R1

/-!
Right column elimination over a noncommutative domain with right Euclidean
division. The minimal pivot is chosen over all reachable matrices fixing the
already completed rows. This avoids row operations, swaps and determinants.
For one central indeterminate, cancel leading coefficients on the right.
-/
namespace OMA.OneVariableColumns
open Polynomial

private lemma right_remainder {D : Type} [DivisionRing D] (a b : D[X]) (hb : b ≠ 0) :
    ∃ c, a + b * c = 0 ∨ (a + b * c).natDegree < b.natDegree := by
  classical
  by_cases ha : a = 0
  · exact ⟨0, Or.inl (by simp [ha])⟩
  by_cases small : a.natDegree < b.natDegree
  · exact ⟨0, Or.inr (by simpa using small)⟩
  let c := b.leadingCoeff⁻¹ * a.leadingCoeff
  let t := monomial (a.natDegree - b.natDegree) c
  have hb' := leadingCoeff_ne_zero.mpr hb
  have hc : c ≠ 0 := mul_ne_zero (inv_ne_zero hb') (leadingCoeff_ne_zero.mpr ha)
  have ht : t ≠ 0 := leadingCoeff_ne_zero.mp (by simpa [t] using hc)
  have deg : a.degree = (b*t).degree := by
    rw [degree_eq_natDegree ha, degree_eq_natDegree (mul_ne_zero hb ht),
      natDegree_mul hb ht, show t.natDegree = a.natDegree - b.natDegree from by simp [t, natDegree_monomial, hc],
      Nat.add_sub_of_le (le_of_not_gt small)]
  have lc : a.leadingCoeff = (b*t).leadingCoeff := by
    rw [leadingCoeff_mul, leadingCoeff_monomial]
    exact (mul_inv_cancel_left₀ hb' _).symm
  have drop := degree_sub_lt_left deg ha lc
  by_cases h : a - b*t = 0
  · exact ⟨-t, Or.inl (by rw [mul_neg, ← sub_eq_add_neg, h])⟩
  obtain ⟨q,hq⟩ := right_remainder (a-b*t) b hb
  refine ⟨q-t, ?_⟩
  rw [mul_sub, ← add_sub_assoc, add_sub_right_comm]
  exact hq
termination_by a.natDegree
decreasing_by exact natDegree_lt_natDegree h drop

variable {R : Type} [Ring R] {m : ℕ}
private abbrev Mat (m : ℕ) (R : Type) := Matrix (Fin m) (Fin m) R
private def reached (M A : Mat m R) : Prop :=
  (∃ B, A * B = 1) ∧ ∃ L : List (Mat m R),
    (∀ T ∈ L, ∃ (i j : Fin m) (c : R), i ≠ j ∧ T = 1 + Matrix.single i j c) ∧
    M * L.prod = A

private def ready (s : Finset (Fin m)) (A : Mat m R) : Prop :=
  ∀ i ∈ s, IsUnit (A i i) ∧ ∀ j, j ≠ i → A i j = 0

private lemma shear {M A : Mat m R} {s : Finset (Fin m)} (hA : reached M A)
    (hs : ready s A) {u v : Fin m} (hu : u ∉ s) (ne : u ≠ v) (c : R) :
    ∃ W, reached M W ∧ ready s W ∧ (∀ r, W r v = A r v + A r u * c) ∧
      ∀ r j, j ≠ v → W r j = A r j := by
  obtain ⟨⟨B,hB⟩,L,good,prod⟩ := hA
  let T : Mat m R := 1 + Matrix.single u v c
  let U : Mat m R := 1 + Matrix.single u v (-c)
  have inv : T * U = 1 := by
    simp [T, U, mul_add, add_mul, ne.symm, ← Matrix.single_neg, add_assoc]
  have atV (r : Fin m) : (A*T) r v = A r v + A r u * c := by
    simp [T, mul_add, Matrix.mul_single_apply_same]
  have off (r j : Fin m) (hj : j ≠ v) : (A*T) r j = A r j := by
    simp [T, mul_add, Matrix.mul_single_apply_of_ne c u v r j hj A]
  refine ⟨A*T, ⟨⟨U*B, ?_⟩, L ++ [T], ?_, ?_⟩, ?_, atV, off⟩
  · rw [mul_assoc, ← mul_assoc T, inv, one_mul, hB]
  · intro Z hZ
    rcases List.mem_append.mp hZ with hZ | hZ
    · exact good Z hZ
    exact ⟨u,v,c,ne,List.mem_singleton.mp hZ⟩
  · rw [List.prod_append, List.prod_singleton, ← mul_assoc, prod]
  · intro i hi
    have same (j : Fin m) : (A*T) i j = A i j := by
      by_cases hj : j = v
      · rw [hj, atV, (hs i hi).2 u (by rintro rfl; contradiction), zero_mul, add_zero]
      exact off i j hj
    exact ⟨by rw [same]; exact (hs i hi).1,
      fun j hj => (same j).trans ((hs i hi).2 j hj)⟩

/-- The incomplete columns of a fresh row still generate the unit right ideal. -/
private lemma outside_span {M A : Mat m R} {s : Finset (Fin m)} (hA : reached M A)
    (hs : ready s A) {i : Fin m} (hi : i ∉ s) :
    ∃ b : Fin m → R, (∀ j ∈ s, b j = 0) ∧ ∑ j, A i j * b j = 1 := by
  obtain ⟨B,hB⟩ := hA.1
  refine ⟨fun j => B j i, ?_, ?_⟩
  · intro j hj
    have ne : j ≠ i := by rintro rfl; contradiction
    have eq := congrArg (fun Z : Mat m R => Z j i) hB
    change (A*B) j i = (1 : Mat m R) j i at eq
    rw [Matrix.mul_apply, Matrix.one_apply_ne ne, Finset.sum_eq_single j] at eq
    · exact (hs j hj).1.mul_right_inj.mp (eq.trans (mul_zero _).symm)
    · intro k _ hkj
      rw [(hs j hj).2 k hkj, zero_mul]
    · simp
  · change (A*B) i i = _
    rw [hB, Matrix.one_apply_eq]

variable [IsDomain R]

/-- Minimize across matrices as well as indices. A nonzero remainder would
be available in the column being reduced, contradicting minimality. -/
private lemma get_pivot (δ : R → ℕ)
    (div : ∀ a b : R, b ≠ 0 → ∃ c, a + b * c = 0 ∨ δ (a + b * c) < δ b)
    {M A : Mat m R} {s : Finset (Fin m)} (hA : reached M A)
    (hs : ready s A) {i : Fin m} (hi : i ∉ s) :
    ∃ W, reached M W ∧ ready s W ∧ IsUnit (W i i) := by
  classical
  let P (n : ℕ) := ∃ (Y : Mat m R) (k : Fin m), reached M Y ∧ ready s Y ∧
    k ∉ s ∧ Y i k ≠ 0 ∧ δ (Y i k) = n
  have someP : ∃ n, P n := by
    obtain ⟨b,hb,sum⟩ := outside_span hA hs hi
    have someK : ∃ k, k ∉ s ∧ A i k ≠ 0 := by
      by_contra! no
      have zero : ∑ j, A i j * b j = 0 := by
        apply Finset.sum_eq_zero
        intro j _
        by_cases hj : j ∈ s
        · rw [hb j hj, mul_zero]
        rw [no j hj, zero_mul]
      exact zero_ne_one (zero.symm.trans sum)
    obtain ⟨k,hk,h⟩ := someK
    exact ⟨_,A,k,hA,hs,hk,h,rfl⟩
  obtain ⟨Y,k,hY,ok,hk,nonzero,hδ⟩ := Nat.find_spec someP
  obtain ⟨b,hb,sum⟩ := outside_span hY ok hi
  have span (j : Fin m) : ∃ z, Y i j * b j = Y i k * z := by
    by_cases hj : j ∈ s
    · exact ⟨0, by rw [hb j hj, mul_zero, mul_zero]⟩
    by_cases ne : k = j
    · exact ⟨b j, by rw [ne]⟩
    obtain ⟨c,hc⟩ := div (Y i j) (Y i k) nonzero
    have canc : Y i j + Y i k * c = 0 := by
      by_contra hn
      obtain ⟨Z,hZ,zs,atJ,_⟩ := shear hY ok hk ne c
      have low := Nat.find_min' someP (m := δ (Y i j + Y i k * c))
        ⟨Z,j,hZ,zs,hj,by rw [atJ]; exact hn,by rw [atJ]⟩
      rw [← hδ] at low
      exact low.not_gt (hc.resolve_left hn)
    refine ⟨(-c)*b j, ?_⟩
    rw [← mul_assoc, mul_neg]
    exact congrArg (· * b j) (eq_neg_of_add_eq_zero_left canc)
  choose q hq using span
  have inv : Y i k * (∑ j, q j) = 1 := by
    rw [Finset.mul_sum]
    exact (Finset.sum_congr rfl fun j _ => (hq j).symm).trans sum
  have unit : IsUnit (Y i k) := by
    refine ⟨⟨Y i k, _, inv, ?_⟩, rfl⟩
    apply mul_left_cancel₀ nonzero
    rw [← mul_assoc, inv, one_mul, mul_one]
  by_cases ne : k = i
  · exact ⟨Y,hY,ok,ne ▸ unit⟩
  obtain ⟨Z,hZ,zs,atI,_⟩ := shear hY ok hk ne ((∑ j, q j) * (1 - Y i i))
  refine ⟨Z,hZ,zs,?_⟩
  rw [atI, ← mul_assoc, inv, one_mul, add_sub_cancel]
  exact isUnit_one

omit [IsDomain R] in
private lemma finish_row {M A : Mat m R} {s : Finset (Fin m)} (hA : reached M A)
    (hs : ready s A) {i : Fin m} (hi : i ∉ s) (hu : IsUnit (A i i)) :
    ∃ W, reached M W ∧ ready (insert i s) W := by
  have clear (t : Finset (Fin m)) :
      ∃ W, reached M W ∧ ready s W ∧ IsUnit (W i i) ∧
        ∀ j ∈ t, j ≠ i → W i j = 0 := by
    induction t using Finset.induction_on with
    | empty => exact ⟨A,hA,hs,hu,by simp⟩
    | @insert j t _ ih =>
      obtain ⟨Y,hY,ok,u,done⟩ := ih
      by_cases ne : i = j
      · refine ⟨Y,hY,ok,u,?_⟩
        intro k hk hki
        exact done k ((Finset.mem_insert.mp hk).resolve_left (by subst j; exact hki)) hki
      obtain ⟨v,hv⟩ := u
      obtain ⟨Z,hZ,zs,atJ,off⟩ := shear hY ok hi ne (↑v⁻¹ * (-Y i j))
      refine ⟨Z,hZ,zs,by rw [off i i ne, ← hv]; exact v.isUnit,?_⟩
      intro k hk hki
      by_cases eq : k = j
      · rw [eq, atJ, ← mul_assoc, ← hv, Units.mul_inv, one_mul, add_neg_cancel]
      rw [off i k eq]
      exact done k ((Finset.mem_insert.mp hk).resolve_left eq) hki
  obtain ⟨W,hW,ok,u,done⟩ := clear Finset.univ
  refine ⟨W,hW,?_⟩
  intro j hj
  rcases Finset.mem_insert.mp hj with rfl | mem
  · exact ⟨u,fun k => done k (Finset.mem_univ _)⟩
  exact ok j mem

private lemma eliminate (δ : R → ℕ)
    (div : ∀ a b : R, b ≠ 0 → ∃ c, a + b * c = 0 ∨ δ (a + b * c) < δ b)
    (U : (Mat m R)ˣ) :
    ∃ (d : Fin m → Rˣ) (L : List (Mat m R)),
      (∀ T ∈ L, ∃ (i j : Fin m) (c : R), i ≠ j ∧ T = 1 + Matrix.single i j c) ∧
      (U : Mat m R) * L.prod = Matrix.diagonal (fun i => (d i : R)) := by
  have rows (s : Finset (Fin m)) : ∃ W, reached (U : Mat m R) W ∧ ready s W := by
    induction s using Finset.induction_on with
    | empty =>
      exact ⟨U,⟨⟨↑U⁻¹,U.val_inv⟩,[],by simp,by simp⟩,by simp [ready]⟩
    | @insert i s hi ih =>
      obtain ⟨A,hA,hs⟩ := ih
      obtain ⟨W,hW,ok,u⟩ := get_pivot δ div hA hs hi
      exact finish_row hW ok hi u
  obtain ⟨W,⟨_,L,good,prod⟩,hs⟩ := rows Finset.univ
  have units (i : Fin m) : IsUnit (W i i) := (hs i (Finset.mem_univ i)).1
  refine ⟨fun i => (units i).unit, L, good, ?_⟩
  rw [prod]
  ext i j
  rw [Matrix.diagonal_apply]
  split
  · subst j; rfl
  · exact (hs i (Finset.mem_univ i)).2 j (Ne.symm (by assumption))

end OMA.OneVariableColumns

theorem OMA.solution : OMA.R_mo_258124_R1_H1_R1.H2 := by
  intro D _ m _ U
  exact OMA.OneVariableColumns.eliminate Polynomial.natDegree
    OMA.OneVariableColumns.right_remainder U
