import OMAStatements.S_mo_63828

open Polynomial

namespace OMA.Mo63828

/-- The entry equation has at least `(q - 2) / 2` roots in the algebraic closure. -/
private lemma grid {F K : Type*} [Field F] [Fintype F] [Field K] [Algebra F K]
    [IsAlgClosed K] (hq : 2 < Fintype.card F) :
    ∃ S : Finset K, (Fintype.card F - 2) / 2 ≤ S.card ∧
      ∀ x ∈ S, x ^ (Fintype.card F - 1) = x := by
  classical
  let q := Fintype.card F
  change 2 < q at hq
  have hcast : (q : K) = 0 := by
    rw [← map_natCast (algebraMap F K), FiniteField.cast_card_eq_zero F, map_zero]
  obtain ⟨m, hm, hcastm, hlarge, hdvd⟩ :
      ∃ m : ℕ, 0 < m ∧ (m : K) ≠ 0 ∧ (q - 2) / 2 ≤ m ∧ m ∣ q - 2 := by
    by_cases htwo : (2 : K) = 0
    · have htwoF : (2 : F) = 0 := (algebraMap F K).injective (by rw [map_ofNat, map_zero, htwo])
      let : CharP F 2 :=
        (CharP.charP_iff_prime_eq_zero (R := F) Nat.prime_two).2 htwoF
      obtain ⟨e, _, he⟩ := FiniteField.card F 2
      have he' : q = 2 ^ (e : ℕ) := he
      have he2 : 2 ≤ (e : ℕ) := by
        by_contra! h
        have hle : (e : ℕ) ≤ 1 := by omega
        have hpow : 2 ^ (e : ℕ) ≤ 2 ^ (1 : ℕ) :=
          Nat.pow_le_pow_right (by decide) hle
        omega
      have heq : q = 2 ^ ((e : ℕ) - 2) * 4 := by
        conv_lhs => rw [he']
        conv_lhs => rw [show (e : ℕ) = ((e : ℕ) - 2) + 2 by omega, pow_add]
        rfl
      let k := 2 ^ ((e : ℕ) - 2)
      change q = k * 4 at heq
      refine ⟨2 * k - 1, by omega, ?_, by omega, ⟨2, by omega⟩⟩
      rw [Nat.cast_sub (by omega : 1 ≤ 2 * k), Nat.cast_mul, Nat.cast_two, htwo,
        zero_mul, Nat.cast_one, zero_sub]
      exact neg_ne_zero.mpr one_ne_zero
    · refine ⟨q - 2, by omega, ?_, by omega, dvd_rfl⟩
      rw [Nat.cast_sub hq.le, hcast, Nat.cast_two, zero_sub]
      exact neg_ne_zero.mpr htwo
  let P : K[X] := X ^ m - C 1
  have hP : P ≠ 0 := X_pow_sub_C_ne_zero hm 1
  have hnodup : P.roots.Nodup :=
    nodup_roots (separable_X_pow_sub_C 1 hcastm one_ne_zero)
  refine ⟨P.roots.toFinset, ?_, ?_⟩
  · rw [Multiset.toFinset_card_of_nodup hnodup, IsAlgClosed.card_roots_eq_natDegree,
      natDegree_X_pow_sub_C]
    exact hlarge
  · intro x hx
    have hr := (mem_roots hP).1 (Multiset.mem_toFinset.1 hx)
    have hxpow : x ^ m = 1 := by
      simpa [P, IsRoot, sub_eq_zero] using hr
    obtain ⟨j, hj⟩ := hdvd
    change x ^ (q - 1) = x
    rw [show q - 1 = (q - 2) + 1 by omega, hj, pow_succ, pow_mul, hxpow, one_pow, one_mul]

private lemma exists_eval_ne_zero {K : Type*} [Field K] (S : Finset K) (P : K[X])
    (hP : P ≠ 0) (hS : P.natDegree < S.card) : ∃ x ∈ S, P.eval x ≠ 0 := by
  classical
  have hcard : P.roots.toFinset.card ≤ P.natDegree :=
    (Multiset.toFinset_card_le _).trans P.card_roots'
  obtain ⟨x, hx, hx'⟩ := Finset.exists_mem_notMem_of_card_lt_card (hcard.trans_lt hS)
  exact ⟨x, hx, fun h => hx' (Multiset.mem_toFinset.2 ((mem_roots hP).2 h))⟩

open Matrix

private noncomputable def diagonalPoint {K : Type*} [Zero K] {n : ℕ} (x y : K) :
    Matrix (Fin (n + 1)) (Fin (n + 1)) K :=
  diagonal (Fin.cases y fun _ => x)

/-- The coefficient of the first diagonal entry is the corresponding principal cofactor. -/
private lemma det_diagonalPoint {K : Type*} [Field K] {n : ℕ}
    (M : Matrix (Fin (n + 1)) (Fin (n + 1)) K) (x y : K) :
    (diagonalPoint x y - M).det =
      ((M.submatrix Fin.succ Fin.succ).charpoly.eval x) * y +
        (diagonalPoint x 0 - M).det := by
  have hminor (z : K) :
      (diagonalPoint x z - M).submatrix Fin.succ Fin.succ =
        Matrix.scalar (Fin n) x - M.submatrix Fin.succ Fin.succ := by
    simp [diagonalPoint, submatrix_sub, submatrix_diagonal _ _ (Fin.succ_injective n),
      Matrix.scalar_apply]
  have htail (z : K) (j : Fin n) :
      (diagonalPoint x z - M).submatrix Fin.succ j.succ.succAbove =
        (diagonalPoint x 0 - M).submatrix Fin.succ j.succ.succAbove := by
    ext i k
    simp only [submatrix_apply, Matrix.sub_apply, diagonalPoint, diagonal_apply]
    split_ifs with h
    · simp [← h]
    · rfl
  have hrow (z : K) (j : Fin n) : (diagonalPoint (n := n) x z - M) 0 j.succ = -M 0 j.succ := by
    simp [diagonalPoint, Ne.symm (Fin.succ_ne_zero j)]
  have hzero : (0 : Fin (n + 1)).succAbove = Fin.succ := funext Fin.zero_succAbove
  rw [Matrix.det_succ_row_zero (diagonalPoint x y - M),
    Matrix.det_succ_row_zero (diagonalPoint x 0 - M)]
  simp only [Fin.sum_univ_succ, Fin.val_zero, pow_zero, one_mul, hzero,
    hminor, htail, hrow, Matrix.eval_charpoly]
  simp only [Matrix.sub_apply, diagonalPoint, diagonal_apply_eq, Fin.cases_zero]
  ring

private lemma all_eval_ne_zero {K : Type*} [Field K] {ι : Type*} [Fintype ι]
    (p : ι → K[X]) (S : Finset K) (hp : ∀ i, p i ≠ 0)
    {d : ℕ} (hdeg : ∀ i, (p i).natDegree ≤ d) (hS : Fintype.card ι * d < S.card) :
    ∃ x ∈ S, ∀ i, (p i).eval x ≠ 0 := by
  classical
  have hproddeg : (∏ i, p i).natDegree ≤ Fintype.card ι * d := by
    calc
      _ ≤ ∑ i, (p i).natDegree := natDegree_prod_le _ _
      _ ≤ ∑ _ : ι, d := Finset.sum_le_sum fun i _ => hdeg i
      _ = _ := by simp
  obtain ⟨x, hx, hx'⟩ := exists_eval_ne_zero S (∏ i, p i)
    (Finset.prod_ne_zero_iff.mpr fun i _ => hp i) (hproddeg.trans_lt hS)
  refine ⟨x, hx, ?_⟩
  have hprod : ∏ i, (p i).eval x ≠ 0 := by
    simpa only [eval_prod] using hx'
  exact fun i => Finset.prod_ne_zero_iff.mp hprod i (Finset.mem_univ _)

private lemma quadratic_degree {K : Type*} [Field K] (a b c : K) (ha : a ≠ 0) :
    (C a * X ^ 2 + (C b * X + C c)).natDegree = 2 := by
  have h₁ : (C a * X ^ 2).natDegree = 2 := by simp [natDegree_C_mul ha, natDegree_pow]
  have h₂ : (C b * X + C c).natDegree ≤ 1 := by
    by_cases hb : b = 0
    · simp [hb]
    · simp [natDegree_linear hb]
  exact (natDegree_add_eq_left_of_natDegree_lt (by omega)).trans h₁

private lemma card_pow_add {F K : Type*} [Field F] [Fintype F] [Field K] [Algebra F K]
    (x y : K) :
    (x + y) ^ Fintype.card F = x ^ Fintype.card F + y ^ Fintype.card F := by
  obtain ⟨p, hpF, e, hp, he⟩ := FiniteField.card' F
  let : CharP K p := charP_of_injective_algebraMap (algebraMap F K).injective p
  let : Fact p.Prime := ⟨hp⟩
  rw [he, add_pow_expChar_pow]

private lemma factors_choice {F K : Type*} [Field F] [Fintype F] [Field K] [Algebra F K]
    {t : ℕ} (S : Finset K)
    (hS : (t + t) * 2 < S.card) (hq : 2 < Fintype.card F)
    (hgrid : ∀ y ∈ S, y ^ (Fintype.card F - 1) = y)
    (a b : Fin t ⊕ Fin t → K) (ha : ∀ i, a i ≠ 0) :
    ∃ y ∈ S,
      (∀ i, a (.inl i) * y + b (.inl i) ≠ 0) ∧
      (∀ i, (a (.inr i) * y + b (.inr i)) ^ (Fintype.card F - 1) ≠ 1) := by
  let q := Fintype.card F
  -- On the grid, the q-th power of the variable equals its square.
  let p : Fin t ⊕ Fin t → K[X] := Sum.elim
    (fun i => C (a (.inl i)) * X + C (b (.inl i)))
    (fun i => C (a (.inr i) ^ q) * X ^ 2 +
      (C (-a (.inr i)) * X + C (b (.inr i) ^ q - b (.inr i))))
  have hlin (i : Fin t) : (p (.inl i)).natDegree = 1 :=
    natDegree_linear (ha (.inl i))
  have hquad (i : Fin t) : (p (.inr i)).natDegree = 2 :=
    quadratic_degree _ _ _ (pow_ne_zero _ (ha (.inr i)))
  have hp (i : Fin t ⊕ Fin t) : 0 < (p i).natDegree ∧ (p i).natDegree ≤ 2 := by
    cases i with
    | inl i => rw [hlin]; decide
    | inr i => rw [hquad]; decide
  obtain ⟨y, hy, hev⟩ := all_eval_ne_zero p S
    (fun i => ne_zero_of_natDegree_gt (hp i).1) (fun i => (hp i).2)
    (by simpa using hS)
  refine ⟨y, hy, ?_, ?_⟩
  · intro i
    simpa [p] using hev (.inl i)
  · intro i h
    let u := a (.inr i)
    let v := b (.inr i)
    have hq' : q - 1 + 1 = q := by omega
    have hyq : y ^ q = y ^ 2 := by
      rw [← hq', pow_succ, hgrid y hy, pow_two]
    have huv : (u * y + v) ^ q = u * y + v := by
      calc
        _ = (u * y + v) ^ (q - 1 + 1) := by rw [hq']
        _ = _ := by rw [pow_succ, h, one_mul]
    have huv' : u ^ q * y ^ 2 + v ^ q = u * y + v := by
      rw [← hyq, ← mul_pow, ← card_pow_add (F := F), huv]
    apply hev (.inr i)
    change (C (u ^ q) * X ^ 2 + (C (-u) * X + C (v ^ q - v))).eval y = 0
    simp only [eval_add, eval_mul, eval_C, eval_pow, eval_X]
    linear_combination huv'

open OMA.S_mo_63828

private lemma nonmember_of_matrix {F K : Type*} [Field F] [Fintype F] [Field K]
    [Algebra F K] {n t : ℕ} (A B : Fin t → Matrix (Fin n) (Fin n) F)
    (Z : Matrix (Fin n) (Fin n) K)
    (hZ : ∀ i j, Z i j ^ (Fintype.card F - 1) = Z i j)
    (hA : ∀ i, (Z - (algebraMap F K).mapMatrix (A i)).det ≠ 0)
    (hB : ∀ i, (Z - (algebraMap F K).mapMatrix (B i)).det ^ (Fintype.card F - 1) ≠ 1) :
    (∏ i, d (A i)) * (∏ i, (d (B i) ^ (Fintype.card F - 1) - 1)) ∉ I F n := by
  let e := MvPolynomial.eval₂Hom (algebraMap F K) (fun ij : Fin n × Fin n => Z ij.1 ij.2)
  have he (M : Matrix (Fin n) (Fin n) F) :
      e (d M) = (Z - (algebraMap F K).mapMatrix M).det := by
    rw [d, RingHom.map_det]
    congr 1
    ext i j
    simp [e, RingHom.mapMatrix_apply, Matrix.sub_apply]
  have hI : I F n ≤ RingHom.ker e := by
    apply Ideal.span_le.mpr
    rintro _ ⟨⟨i, j⟩, rfl⟩
    apply RingHom.mem_ker.mpr
    rw [map_sub, map_pow]
    simp only [e, MvPolynomial.eval₂Hom_X', sub_eq_zero]
    exact hZ i j
  intro h
  have hh := RingHom.mem_ker.mp (hI h)
  rw [map_mul, map_prod, map_prod] at hh
  simp only [map_sub, map_pow, map_one, he] at hh
  apply mul_ne_zero (Finset.prod_ne_zero_iff.mpr fun i _ => hA i)
    (Finset.prod_ne_zero_iff.mpr fun i _ => sub_ne_zero.mpr (hB i)) hh

private lemma diagonalPoint_grid {K : Type*} [Field K] {n : ℕ} {e : ℕ} (he : e ≠ 0)
    {x y : K} (hx : x ^ e = x) (hy : y ^ e = y) (i j : Fin (n + 1)) :
    diagonalPoint x y i j ^ e = diagonalPoint x y i j := by
  by_cases hij : i = j
  · subst j
    simp only [diagonalPoint, diagonal_apply_eq]
    exact Fin.cases hy (fun _ => hx) i
  · simp [diagonalPoint, diagonal_apply_ne _ hij, zero_pow he]

end OMA.Mo63828

open OMA.S_mo_63828 OMA.Mo63828

theorem OMA.solution : type_of% @OMA.S_mo_63828.main := by
  intro t
  refine ⟨2 * ((t + t) * (2 * t) + (t + t) * 2) + 3, ?_⟩
  intro F _ _ hq A B _
  let K := AlgebraicClosure F
  cases t with
  | zero =>
    exact nonmember_of_matrix A B (0 : Matrix (Fin 0) (Fin 0) K)
      (fun i => Fin.elim0 i) (fun i => Fin.elim0 i) (fun i => Fin.elim0 i)
  | succ t =>
    let n := 2 * t + 1
    have hq₂ : 2 < Fintype.card F := by omega
    obtain ⟨S, hS, hgrid⟩ := grid (K := K) hq₂
    have hcofactor : (t + 1 + (t + 1)) * n < S.card := by
      have hb : (t + 1 + (t + 1)) * n ≤ (t + 1 + (t + 1)) * (2 * (t + 1)) :=
        Nat.mul_le_mul_left _ (by dsimp [n]; omega)
      omega
    have hfactor : (t + 1 + (t + 1)) * 2 < S.card := by omega
    let M : Fin (t + 1) ⊕ Fin (t + 1) → Matrix (Fin (n + 1)) (Fin (n + 1)) K :=
      fun i => (algebraMap F K).mapMatrix (Sum.elim A B i)
    -- The trailing diagonal entries make the first principal cofactor nonzero for each shift.
    let p (i : Fin (t + 1) ⊕ Fin (t + 1)) :=
      (M i |>.submatrix Fin.succ Fin.succ).charpoly
    obtain ⟨x, hx, hpx⟩ := all_eval_ne_zero p S (d := n)
      (fun i => (Matrix.charpoly_monic _).ne_zero)
      (fun i => by simp [p, Matrix.charpoly_natDegree_eq_dim])
      (by simpa using hcofactor)
    let a (i : Fin (t + 1) ⊕ Fin (t + 1)) := (p i).eval x
    let b (i : Fin (t + 1) ⊕ Fin (t + 1)) := (diagonalPoint x 0 - M i).det
    obtain ⟨y, hy, hA, hB⟩ := factors_choice S hfactor hq₂ hgrid a b hpx
    apply nonmember_of_matrix A B (diagonalPoint x y)
      (diagonalPoint_grid (by omega) (hgrid x hx) (hgrid y hy))
    · intro i
      change (diagonalPoint x y - M (.inl i)).det ≠ 0
      rw [det_diagonalPoint]
      exact hA i
    · intro i
      change (diagonalPoint x y - M (.inr i)).det ^ (Fintype.card F - 1) ≠ 1
      rw [det_diagonalPoint]
      exact hB i
