import OMAStatements.S_mo_377532

open scoped BigOperators
open Matrix MvPolynomial

namespace OMA.S_mo_377532

/-! ## Basic evaluation and action properties -/

private noncomputable def evalMat {n m : ℕ} (M : Matrix (Fin n) (Fin m) ℂ)
    (P : MatPoly n m) : ℂ :=
  MvPolynomial.eval (fun p => M p.1 p.2) P

private lemma evalMat_C {n m : ℕ} (M : Matrix (Fin n) (Fin m) ℂ) (c : ℂ) :
    evalMat M (C c) = c := by
  simp [evalMat]

private lemma evalMat_zero {n m : ℕ} (M : Matrix (Fin n) (Fin m) ℂ) :
    evalMat M (0 : MatPoly n m) = 0 := by
  simp [evalMat]

private lemma evalMat_X {n m : ℕ} (M : Matrix (Fin n) (Fin m) ℂ) (i : Fin n) (j : Fin m) :
    evalMat M (X (i, j)) = M i j := by
  simp [evalMat]

private lemma evalMat_sub {n m : ℕ} (M : Matrix (Fin n) (Fin m) ℂ) (P Q : MatPoly n m) :
    evalMat M (P - Q) = evalMat M P - evalMat M Q := by
  simp [evalMat]

private lemma evalMat_mul {n m : ℕ} (M : Matrix (Fin n) (Fin m) ℂ) (P Q : MatPoly n m) :
    evalMat M (P * Q) = evalMat M P * evalMat M Q := by
  simp [evalMat]

private lemma evalMat_smul {n m : ℕ} (M : Matrix (Fin n) (Fin m) ℂ) (c : ℂ) (P : MatPoly n m) :
    evalMat M (c • P) = c * evalMat M P := by
  simp [evalMat]

private lemma evalMat_pow {n m : ℕ} (M : Matrix (Fin n) (Fin m) ℂ) (P : MatPoly n m) (k : ℕ) :
    evalMat M (P ^ k) = evalMat M P ^ k := by
  simp [evalMat]

private lemma evalMat_prod {n m : ℕ} {ι : Type*} (s : Finset ι) (M : Matrix (Fin n) (Fin m) ℂ)
    (f : ι → MatPoly n m) :
    evalMat M (∏ i ∈ s, f i) = ∏ i ∈ s, evalMat M (f i) := by
  simp [evalMat]

private lemma evalMat_sum {n m : ℕ} {ι : Type*} (s : Finset ι) (M : Matrix (Fin n) (Fin m) ℂ)
    (f : ι → MatPoly n m) :
    evalMat M (∑ i ∈ s, f i) = ∑ i ∈ s, evalMat M (f i) := by
  simp [evalMat]

private lemma evalMat_inj {n m : ℕ} {P Q : MatPoly n m}
    (h : ∀ M : Matrix (Fin n) (Fin m) ℂ, evalMat M P = evalMat M Q) : P = Q := by
  apply MvPolynomial.funext
  intro x
  exact h (Matrix.of fun i j => x (i, j))

private noncomputable def evalMatAlgHom {n m : ℕ} (M : Matrix (Fin n) (Fin m) ℂ) :
    MatPoly n m →ₐ[ℂ] ℂ :=
  MvPolynomial.aeval (fun p => M p.1 p.2)

private lemma evalMatAlgHom_apply {n m : ℕ} (M : Matrix (Fin n) (Fin m) ℂ) (P : MatPoly n m) :
    evalMatAlgHom M P = evalMat M P := by
  simp [evalMatAlgHom, evalMat]

private lemma evalMat_actTrans {n m : ℕ}
    (g : Matrix.GeneralLinearGroup (Fin n) ℂ)
    (h : Matrix.GeneralLinearGroup (Fin m) ℂ)
    (M : Matrix (Fin n) (Fin m) ℂ) (P : MatPoly n m) :
    evalMat M (actTrans n m g h P) =
      evalMat ((g : Matrix (Fin n) (Fin n) ℂ)ᵀ * M * (h : Matrix (Fin m) (Fin m) ℂ)) P := by
  rw [← evalMatAlgHom_apply, ← evalMatAlgHom_apply]
  change (evalMatAlgHom M).comp (actTrans n m g h) P =
    evalMatAlgHom ((g : Matrix (Fin n) (Fin n) ℂ)ᵀ * M * (h : Matrix (Fin m) (Fin m) ℂ)) P
  congr 1
  apply MvPolynomial.algHom_ext
  intro p
  rcases p with ⟨i, j⟩
  simp only [AlgHom.comp_apply, actTrans, aeval_X, map_sum, map_smul, smul_eq_mul,
    evalMatAlgHom_apply, evalMat_X]
  rw [Matrix.mul_apply]
  simp_rw [Matrix.mul_apply, Matrix.transpose_apply, Finset.sum_mul]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun a _ => Finset.sum_congr rfl fun b _ => ?_
  ring

private lemma evalMat_actConj {n m : ℕ}
    (g : Matrix.GeneralLinearGroup (Fin n) ℂ)
    (h : Matrix.GeneralLinearGroup (Fin m) ℂ)
    (M : Matrix (Fin n) (Fin m) ℂ) (P : MatPoly n m) :
    evalMat M (actConj n m g h P) =
      evalMat (((g⁻¹ : Matrix.GeneralLinearGroup (Fin n) ℂ) : Matrix (Fin n) (Fin n) ℂ) * M *
        (h : Matrix (Fin m) (Fin m) ℂ)) P := by
  rw [← evalMatAlgHom_apply, ← evalMatAlgHom_apply]
  change (evalMatAlgHom M).comp (actConj n m g h) P =
    evalMatAlgHom (((g⁻¹ : Matrix.GeneralLinearGroup (Fin n) ℂ) : Matrix (Fin n) (Fin n) ℂ) * M *
      (h : Matrix (Fin m) (Fin m) ℂ)) P
  congr 1
  apply MvPolynomial.algHom_ext
  intro p
  rcases p with ⟨i, j⟩
  simp only [AlgHom.comp_apply, actConj, aeval_X, map_sum, map_smul, smul_eq_mul,
    evalMatAlgHom_apply, evalMat_X]
  rw [Matrix.mul_apply]
  simp_rw [Matrix.mul_apply, Finset.sum_mul]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun a _ => Finset.sum_congr rfl fun b _ => ?_
  ring

private lemma actTrans_one {n m : ℕ} (P : MatPoly n m) :
    actTrans n m 1 1 P = P := by
  apply evalMat_inj
  intro M
  rw [evalMat_actTrans]
  simp

private lemma actTrans_mul {n m : ℕ}
    (g₁ g₂ : Matrix.GeneralLinearGroup (Fin n) ℂ)
    (h₁ h₂ : Matrix.GeneralLinearGroup (Fin m) ℂ) (P : MatPoly n m) :
    actTrans n m (g₁ * g₂) (h₁ * h₂) P = actTrans n m g₁ h₁ (actTrans n m g₂ h₂ P) := by
  apply evalMat_inj
  intro M
  rw [evalMat_actTrans, evalMat_actTrans, evalMat_actTrans]
  simp [Matrix.transpose_mul, Matrix.mul_assoc]

private lemma actTrans_left_mul {n m : ℕ}
    (g₁ g₂ : Matrix.GeneralLinearGroup (Fin n) ℂ)
    (h : Matrix.GeneralLinearGroup (Fin m) ℂ) (P : MatPoly n m) :
    actTrans n m (g₁ * g₂) h P = actTrans n m g₁ 1 (actTrans n m g₂ h P) := by
  have hh : h = 1 * h := (one_mul h).symm
  conv_lhs => rw [hh, actTrans_mul]

private lemma actTrans_right_mul {n m : ℕ}
    (g : Matrix.GeneralLinearGroup (Fin n) ℂ)
    (h₁ h₂ : Matrix.GeneralLinearGroup (Fin m) ℂ) (P : MatPoly n m) :
    actTrans n m g (h₁ * h₂) P = actTrans n m 1 h₁ (actTrans n m g h₂ P) := by
  have hg : g = 1 * g := (one_mul g).symm
  conv_lhs => rw [hg, actTrans_mul]

/-! ## Submatrices, minors, and Finset product helpers -/

private def leadingSubmatrix {n m : ℕ} (M : Matrix (Fin n) (Fin m) ℂ)
    (k : Fin (min n m)) : Matrix (Fin (k.1 + 1)) (Fin (k.1 + 1)) ℂ :=
  Matrix.of fun i j =>
    M (Fin.castLE (Nat.lt_of_lt_of_le k.isLt (Nat.min_le_left n m)) i)
      (Fin.castLE (Nat.lt_of_lt_of_le k.isLt (Nat.min_le_right n m)) j)

private def bottomLeftSubmatrix {n m : ℕ} (M : Matrix (Fin n) (Fin m) ℂ)
    (k : Fin (min n m)) : Matrix (Fin (k.1 + 1)) (Fin (k.1 + 1)) ℂ :=
  Matrix.of fun i j =>
    M ⟨n - (k.1 + 1) + i.1, by
        have hk : k.1 + 1 ≤ n := Nat.lt_of_lt_of_le k.isLt (Nat.min_le_left n m)
        omega⟩
      (Fin.castLE (Nat.lt_of_lt_of_le k.isLt (Nat.min_le_right n m)) j)

private lemma evalMat_leadingMinor {n m : ℕ} (M : Matrix (Fin n) (Fin m) ℂ)
    (k : Fin (min n m)) :
    evalMat M (leadingMinor n m k) = (leadingSubmatrix M k).det := by
  unfold evalMat leadingMinor leadingSubmatrix
  rw [RingHom.map_det]
  congr 1
  ext i j
  simp

private lemma evalMat_bottomLeftMinor {n m : ℕ} (M : Matrix (Fin n) (Fin m) ℂ)
    (k : Fin (min n m)) :
    evalMat M (bottomLeftMinor n m k) = (bottomLeftSubmatrix M k).det := by
  unfold evalMat bottomLeftMinor bottomLeftSubmatrix
  rw [RingHom.map_det]
  congr 1
  ext i j
  simp

private lemma prod_castLE_eq {N r : ℕ} (hr : r ≤ N) (g : Fin N → ℂ) :
    (∏ i : Fin r, g (Fin.castLE hr i)) = ∏ i : Fin N, if i.1 < r then g i else 1 := by
  rw [← Finset.prod_filter (p := fun i : Fin N => i.1 < r)]
  refine Finset.prod_bij (fun (i : Fin r) _ => Fin.castLE hr i) ?_ ?_ ?_ ?_
  · intro i _; simp [i.isLt]
  · intro a _ b _ h; exact Fin.castLE_injective hr h
  · intro b hb
    simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hb
    exact ⟨⟨b.1, hb⟩, Finset.mem_univ _, rfl⟩
  · intro i _; rfl

private lemma finset_prod_smul_eq {α R M : Type*} [CommRing R] [CommMonoid M]
    [MulAction R M] [IsScalarTower R M M] [SMulCommClass R M M]
    (s : Finset α) (c : α → R) (f : α → M) :
    (∏ i ∈ s, c i • f i) = (∏ i ∈ s, c i) • ∏ i ∈ s, f i := by
  classical
  induction s using Finset.induction with
  | empty => simp
  | insert a s has ih =>
    rw [Finset.prod_insert has, Finset.prod_insert has, Finset.prod_insert has, ih]
    rw [smul_mul_smul_comm]

/-! ## Upper triangular and unitriangular matrices -/

private lemma upperTriangular_one {k : ℕ} : IsUpperTriangular (1 : Matrix (Fin k) (Fin k) ℂ) := by
  intro i j hij
  simp [hij.ne']

private lemma upperUnitriangular_one {k : ℕ} :
    IsUpperUnitriangular (1 : Matrix (Fin k) (Fin k) ℂ) :=
  ⟨upperTriangular_one, fun i => by simp⟩

private lemma upperTriangular_mul {k : ℕ} {A B : Matrix (Fin k) (Fin k) ℂ}
    (hA : IsUpperTriangular A) (hB : IsUpperTriangular B) :
    IsUpperTriangular (A * B) := by
  intro i j hij
  rw [Matrix.mul_apply]
  apply Finset.sum_eq_zero
  intro r _
  rcases lt_or_ge r i with hri | hir
  · simp [hA i r hri]
  · simp [hB r j (lt_of_lt_of_le hij hir)]

private lemma upperUnitriangular_mul {k : ℕ} {A B : Matrix (Fin k) (Fin k) ℂ}
    (hA : IsUpperUnitriangular A) (hB : IsUpperUnitriangular B) :
    IsUpperUnitriangular (A * B) := by
  refine ⟨upperTriangular_mul hA.1 hB.1, fun i => ?_⟩
  rw [Matrix.mul_apply, Finset.sum_eq_single i]
  · simp [hA.2 i, hB.2 i]
  · intro r _ hri
    rcases lt_or_gt_of_ne hri with hlt | hgt
    · simp [hA.1 i r hlt]
    · simp [hB.1 r i hgt]
  · intro hi; exact absurd (Finset.mem_univ i) hi

private lemma upperTriangular_det {k : ℕ} {A : Matrix (Fin k) (Fin k) ℂ}
    (hA : IsUpperTriangular A) : A.det = ∏ i : Fin k, A i i :=
  Matrix.det_of_isUpperTriangular (fun i j hij => hA i j hij)

private lemma upperUnitriangular_det {k : ℕ} {A : Matrix (Fin k) (Fin k) ℂ}
    (hA : IsUpperUnitriangular A) : A.det = 1 := by
  rw [upperTriangular_det hA.1]
  exact Finset.prod_eq_one fun i _ => hA.2 i

private noncomputable def unitriangGL {k : ℕ} {u : Matrix (Fin k) (Fin k) ℂ}
    (hu : IsUpperUnitriangular u) : Matrix.GeneralLinearGroup (Fin k) ℂ :=
  ((Matrix.isUnit_iff_isUnit_det u).mpr (by rw [upperUnitriangular_det hu]; exact isUnit_one)).unit

private lemma unitriangGL_val {k : ℕ} {u : Matrix (Fin k) (Fin k) ℂ}
    (hu : IsUpperUnitriangular u) :
    (unitriangGL hu : Matrix (Fin k) (Fin k) ℂ) = u := rfl

private lemma upperTriangular_inv {k : ℕ} (g : Matrix.GeneralLinearGroup (Fin k) ℂ)
    (hg : IsUpperTriangular (g : Matrix (Fin k) (Fin k) ℂ)) :
    IsUpperTriangular ((g⁻¹ : Matrix.GeneralLinearGroup (Fin k) ℂ) : Matrix (Fin k) (Fin k) ℂ) := by
  have hdet : ((g : Matrix (Fin k) (Fin k) ℂ).det) ≠ 0 :=
    ((Matrix.isUnit_iff_isUnit_det _).mp g.isUnit).ne_zero
  rw [upperTriangular_det hg, Finset.prod_ne_zero_iff] at hdet
  have hdiag : ∀ r : Fin k, (g : Matrix (Fin k) (Fin k) ℂ) r r ≠ 0 :=
    fun r => hdet r (Finset.mem_univ r)
  have haux : ∀ m : ℕ, ∀ i j : Fin k, j.1 = m → j < i →
      ((g⁻¹ : Matrix.GeneralLinearGroup (Fin k) ℂ) : Matrix (Fin k) (Fin k) ℂ) i j = 0 := by
    intro m
    induction m using Nat.strong_induction_on with
    | h m ih =>
      intro i j hjm hij
      have hmul : (((g⁻¹ : Matrix.GeneralLinearGroup (Fin k) ℂ) : Matrix (Fin k) (Fin k) ℂ) *
          (g : Matrix (Fin k) (Fin k) ℂ)) i j = 0 := by
        have h1 : (g⁻¹ : Matrix.GeneralLinearGroup (Fin k) ℂ) * g = 1 := inv_mul_cancel g
        have h2 := congrArg (fun x : Matrix.GeneralLinearGroup (Fin k) ℂ =>
          (x : Matrix (Fin k) (Fin k) ℂ) i j) h1
        rw [Units.val_mul, Units.val_one, Matrix.one_apply_ne hij.ne'] at h2
        exact h2
      rw [Matrix.mul_apply, Finset.sum_eq_single j] at hmul
      · exact (mul_eq_zero.mp hmul).resolve_right (hdiag j)
      · intro r _ hrj
        rcases lt_or_gt_of_ne hrj with hlt | hgt
        · rw [ih r.1 (hjm ▸ hlt) i r rfl (lt_trans hlt hij), zero_mul]
        · rw [hg r j hgt, mul_zero]
      · intro hj; exact absurd (Finset.mem_univ j) hj
  intro i j hij
  exact haux j.1 i j rfl hij

private lemma upperUnitriangular_inv {k : ℕ} (g : Matrix.GeneralLinearGroup (Fin k) ℂ)
    (hg : IsUpperUnitriangular (g : Matrix (Fin k) (Fin k) ℂ)) :
    IsUpperUnitriangular ((g⁻¹ : Matrix.GeneralLinearGroup (Fin k) ℂ) : Matrix (Fin k) (Fin k) ℂ) := by
  have htri := upperTriangular_inv g hg.1
  refine ⟨htri, fun i => ?_⟩
  have h1 : (g⁻¹ : Matrix.GeneralLinearGroup (Fin k) ℂ) * g = 1 := inv_mul_cancel g
  have hmul : (((g⁻¹ : Matrix.GeneralLinearGroup (Fin k) ℂ) : Matrix (Fin k) (Fin k) ℂ) *
      (g : Matrix (Fin k) (Fin k) ℂ)) i i = 1 := by
    have h2 := congrArg (fun x : Matrix.GeneralLinearGroup (Fin k) ℂ =>
      (x : Matrix (Fin k) (Fin k) ℂ) i i) h1
    rw [Units.val_mul, Units.val_one, Matrix.one_apply_eq] at h2
    exact h2
  rw [Matrix.mul_apply, Finset.sum_eq_single i] at hmul
  · simpa [hg.2 i] using hmul
  · intro r _ hri
    rcases lt_or_gt_of_ne hri with hlt | hgt
    · rw [htri i r hlt, zero_mul]
    · rw [hg.1 r i hgt, mul_zero]
  · intro hi; exact absurd (Finset.mem_univ i) hi

private lemma diagGL_val {k : ℕ} (t : Fin k → ℂˣ) :
    (diagGL t : Matrix (Fin k) (Fin k) ℂ) = Matrix.diagonal (fun i => (t i : ℂ)) := rfl

private lemma diagGL_inv_val {k : ℕ} (t : Fin k → ℂˣ) :
    (((diagGL t)⁻¹ : Matrix.GeneralLinearGroup (Fin k) ℂ) : Matrix (Fin k) (Fin k) ℂ) =
      Matrix.diagonal (fun r => ((t r)⁻¹ : ℂ)) := by
  have h : (diagGL t)⁻¹ = diagGL (fun r => (t r)⁻¹) := by
    apply inv_eq_of_mul_eq_one_left
    ext i j
    change (Matrix.diagonal (fun r => (((t r)⁻¹ : ℂˣ) : ℂ)) *
      Matrix.diagonal (fun r => (t r : ℂ))) i j = (1 : Matrix (Fin k) (Fin k) ℂ) i j
    rw [Matrix.diagonal_mul_diagonal]
    by_cases hij : i = j <;> simp [Matrix.one_apply, hij]
  rw [h, diagGL_val]
  ext i j
  simp [Units.val_inv_eq_inv_val]

private lemma upperTriangular_factor {k : ℕ} (b : Matrix.GeneralLinearGroup (Fin k) ℂ)
    (hb : IsUpperTriangular (b : Matrix (Fin k) (Fin k) ℂ)) :
    ∃ (t : Fin k → ℂˣ) (u : Matrix.GeneralLinearGroup (Fin k) ℂ),
      IsUpperUnitriangular (u : Matrix (Fin k) (Fin k) ℂ) ∧ b = diagGL t * u := by
  have hdet : (b : Matrix (Fin k) (Fin k) ℂ).det ≠ 0 :=
    ((Matrix.isUnit_iff_isUnit_det _).mp b.isUnit).ne_zero
  rw [upperTriangular_det hb, Finset.prod_ne_zero_iff] at hdet
  let t : Fin k → ℂˣ :=
    fun i => Units.mk0 ((b : Matrix (Fin k) (Fin k) ℂ) i i) (hdet i (Finset.mem_univ i))
  let u := (diagGL t)⁻¹ * b
  refine ⟨t, u, ⟨?_, ?_⟩, ?_⟩
  · intro i j hij
    change ((diagGL t)⁻¹ * b : Matrix.GeneralLinearGroup (Fin k) ℂ).val i j = 0
    simp only [Units.val_mul]
    rw [diagGL_inv_val, Matrix.diagonal_mul]
    simp [hb i j hij]
  · intro i
    change ((diagGL t)⁻¹ * b : Matrix.GeneralLinearGroup (Fin k) ℂ).val i i = 1
    simp only [Units.val_mul]
    rw [diagGL_inv_val, Matrix.diagonal_mul]
    have hti : ((t i : ℂˣ) : ℂ) = (b : Matrix (Fin k) (Fin k) ℂ) i i := rfl
    simp [hti, hdet i (Finset.mem_univ i)]
  · simp [u]

/-! ## Leading minor invariance & scaling under `B_n × B_m` -/

private def leadingSqSub {n : ℕ} (A : Matrix (Fin n) (Fin n) ℂ)
    {r : ℕ} (hr : r ≤ n) : Matrix (Fin r) (Fin r) ℂ :=
  Matrix.of fun i j => A (Fin.castLE hr i) (Fin.castLE hr j)

private lemma leadingSqSub_upperTriangular {n : ℕ} {A : Matrix (Fin n) (Fin n) ℂ}
    (hA : IsUpperTriangular A) {r : ℕ} (hr : r ≤ n) :
    IsUpperTriangular (leadingSqSub A hr) := by
  intro i j hij
  exact hA (Fin.castLE hr i) (Fin.castLE hr j) hij

private lemma leadingSubmatrix_mul {n m : ℕ}
    {A : Matrix (Fin n) (Fin n) ℂ} {B : Matrix (Fin m) (Fin m) ℂ}
    (hA : IsUpperTriangular A) (hB : IsUpperTriangular B)
    (M : Matrix (Fin n) (Fin m) ℂ) (k : Fin (min n m)) :
    leadingSubmatrix (Aᵀ * M * B) k =
      (leadingSqSub A (Nat.lt_of_lt_of_le k.isLt (Nat.min_le_left n m)))ᵀ *
        leadingSubmatrix M k *
        (leadingSqSub B (Nat.lt_of_lt_of_le k.isLt (Nat.min_le_right n m))) := by
  have hkn : k.1 + 1 ≤ n := Nat.lt_of_lt_of_le k.isLt (Nat.min_le_left n m)
  have hkm : k.1 + 1 ≤ m := Nat.lt_of_lt_of_le k.isLt (Nat.min_le_right n m)
  ext i j
  simp only [leadingSubmatrix, leadingSqSub, Matrix.of_apply, Matrix.mul_apply, Matrix.transpose_apply]
  have step1 : ∀ b : Fin m, k.1 + 1 ≤ b.1 → B b (Fin.castLE hkm j) = 0 := fun b hb =>
    hB b (Fin.castLE hkm j) (Nat.lt_of_lt_of_le j.isLt hb)
  have step2 : ∀ a : Fin n, k.1 + 1 ≤ a.1 → A a (Fin.castLE hkn i) = 0 := fun a ha =>
    hA a (Fin.castLE hkn i) (Nat.lt_of_lt_of_le i.isLt ha)
  have hb_eq :
      (∑ b : Fin m, (∑ a : Fin n, A a (Fin.castLE hkn i) * M a b) * B b (Fin.castLE hkm j)) =
      ∑ b : Fin (k.1 + 1), (∑ a : Fin n, A a (Fin.castLE hkn i) * M a (Fin.castLE hkm b)) *
        B (Fin.castLE hkm b) (Fin.castLE hkm j) := by
    rw [← Finset.sum_image (f := fun b : Fin m =>
        (∑ a : Fin n, A a (Fin.castLE hkn i) * M a b) * B b (Fin.castLE hkm j))
      (g := Fin.castLE hkm) (fun x _ y _ hxy => Fin.castLE_injective hkm hxy)]
    symm
    refine Finset.sum_subset (Finset.subset_univ _) fun b _ hbmem => ?_
    have hge : k.1 + 1 ≤ b.1 := by
      by_contra hlt
      have hlt' : b.1 < k.1 + 1 := Nat.lt_of_not_le hlt
      exact hbmem (Finset.mem_image.mpr ⟨⟨b.1, hlt'⟩, Finset.mem_univ _, by ext; rfl⟩)
    simp [step1 b hge]
  rw [hb_eq]
  refine Finset.sum_congr rfl fun b _ => ?_
  congr 1
  rw [← Finset.sum_image (f := fun a : Fin n => A a (Fin.castLE hkn i) * M a (Fin.castLE hkm b))
    (g := Fin.castLE hkn) (fun x _ y _ hxy => Fin.castLE_injective hkn hxy)]
  symm
  refine Finset.sum_subset (Finset.subset_univ _) fun a _ hamem => ?_
  have hge : k.1 + 1 ≤ a.1 := by
    by_contra hlt
    have hlt' : a.1 < k.1 + 1 := Nat.lt_of_not_le hlt
    exact hamem (Finset.mem_image.mpr ⟨⟨a.1, hlt'⟩, Finset.mem_univ _, by ext; rfl⟩)
  simp [step2 a hge]

private lemma actTrans_leadingMinor {n m : ℕ}
    (b₁ : Matrix.GeneralLinearGroup (Fin n) ℂ) (b₂ : Matrix.GeneralLinearGroup (Fin m) ℂ)
    (hb₁ : IsUpperTriangular (b₁ : Matrix (Fin n) (Fin n) ℂ))
    (hb₂ : IsUpperTriangular (b₂ : Matrix (Fin m) (Fin m) ℂ))
    (k : Fin (min n m)) :
    actTrans n m b₁ b₂ (leadingMinor n m k) =
      ((∏ i : Fin (k.1 + 1), (b₁ : Matrix (Fin n) (Fin n) ℂ)
          (Fin.castLE (Nat.lt_of_lt_of_le k.isLt (Nat.min_le_left n m)) i)
          (Fin.castLE (Nat.lt_of_lt_of_le k.isLt (Nat.min_le_left n m)) i)) *
       (∏ j : Fin (k.1 + 1), (b₂ : Matrix (Fin m) (Fin m) ℂ)
          (Fin.castLE (Nat.lt_of_lt_of_le k.isLt (Nat.min_le_right n m)) j)
          (Fin.castLE (Nat.lt_of_lt_of_le k.isLt (Nat.min_le_right n m)) j))) •
        leadingMinor n m k := by
  apply evalMat_inj
  intro M
  rw [evalMat_actTrans, evalMat_leadingMinor, evalMat_smul, evalMat_leadingMinor]
  rw [leadingSubmatrix_mul hb₁ hb₂ M k]
  rw [Matrix.det_mul, Matrix.det_mul, Matrix.det_transpose]
  rw [upperTriangular_det (leadingSqSub_upperTriangular hb₁ _)]
  rw [upperTriangular_det (leadingSqSub_upperTriangular hb₂ _)]
  simp only [leadingSqSub, Matrix.of_apply]
  ring

private lemma actTrans_unitriang_leadingMinor {n m : ℕ}
    (u₁ : Matrix.GeneralLinearGroup (Fin n) ℂ) (u₂ : Matrix.GeneralLinearGroup (Fin m) ℂ)
    (hu₁ : IsUpperUnitriangular (u₁ : Matrix (Fin n) (Fin n) ℂ))
    (hu₂ : IsUpperUnitriangular (u₂ : Matrix (Fin m) (Fin m) ℂ))
    (k : Fin (min n m)) :
    actTrans n m u₁ u₂ (leadingMinor n m k) = leadingMinor n m k := by
  rw [actTrans_leadingMinor u₁ u₂ hu₁.1 hu₂.1 k]
  have h1 : (∏ i : Fin (k.1 + 1), (u₁ : Matrix (Fin n) (Fin n) ℂ)
      (Fin.castLE (Nat.lt_of_lt_of_le k.isLt (Nat.min_le_left n m)) i)
      (Fin.castLE (Nat.lt_of_lt_of_le k.isLt (Nat.min_le_left n m)) i)) = 1 :=
    Finset.prod_eq_one fun i _ => hu₁.2 _
  have h2 : (∏ j : Fin (k.1 + 1), (u₂ : Matrix (Fin m) (Fin m) ℂ)
      (Fin.castLE (Nat.lt_of_lt_of_le k.isLt (Nat.min_le_right n m)) j)
      (Fin.castLE (Nat.lt_of_lt_of_le k.isLt (Nat.min_le_right n m)) j)) = 1 :=
    Finset.prod_eq_one fun j _ => hu₂.2 _
  rw [h1, h2, mul_one, one_smul]

private lemma actTrans_adjoin_unipotent {n m : ℕ} {P : MatPoly n m}
    (hP : P ∈ Algebra.adjoin ℂ (Set.range (leadingMinor n m))) :
    IsUnipotentInvariant (actTrans n m) P := by
  intro u₁ u₂ hu₁ hu₂
  induction hP using Algebra.adjoin_induction with
  | mem x hx =>
    rcases hx with ⟨k, rfl⟩
    exact actTrans_unitriang_leadingMinor u₁ u₂ hu₁ hu₂ k
  | algebraMap r => simp
  | add x y _ _ hx hy => rw [map_add, hx, hy]
  | mul x y _ _ hx hy => rw [map_mul, hx, hy]

private lemma prod_castLE_pow_eq {N r : ℕ} (t : Fin N → ℂˣ)
    (a : Fin r → ℕ) (w : Fin N → ℤ)
    (hw : ∀ i : Fin N, w i = ∑ k : Fin r, if i.1 ≤ k.1 then (a k : ℤ) else 0)
    (hk : ∀ k : Fin r, k.1 + 1 ≤ N) :
    (∏ k : Fin r, (∏ i : Fin (k.1 + 1), (t (Fin.castLE (hk k) i) : ℂ)) ^ a k) =
      ∏ i : Fin N, ((t i ^ w i : ℂˣ) : ℂ) := by
  have hswap : ∀ k : Fin r,
      (∏ i : Fin (k.1 + 1), (t (Fin.castLE (hk k) i) : ℂ)) ^ a k =
      ∏ i : Fin N, (if i.1 ≤ k.1 then (t i : ℂ) ^ a k else 1) := by
    intro k
    rw [← Finset.prod_pow]
    rw [prod_castLE_eq (hk k) (fun i => (t i : ℂ) ^ a k)]
    refine Finset.prod_congr rfl fun i _ => ?_
    simp
  simp_rw [hswap]
  rw [Finset.prod_comm]
  refine Finset.prod_congr rfl fun i _ => ?_
  rw [hw i, Units.val_zpow_eq_zpow_val]
  clear hw
  induction (Finset.univ : Finset (Fin r)) using Finset.induction with
  | empty => simp
  | insert k s hks ih =>
    rw [Finset.prod_insert hks, Finset.sum_insert hks, ih, zpow_add₀ (t i).ne_zero]
    by_cases hik : i.1 ≤ k.1
    · simp [hik]
    · simp [hik]

private lemma actTrans_monomial_hwv {n m : ℕ} (c : ℂ) (hc : c ≠ 0) (a : Fin (min n m) → ℕ) :
    IsTorusWeightVector (actTrans n m)
      (C c * ∏ k : Fin (min n m), leadingMinor n m k ^ a k) ∧
    IsBorelHighestWeightVector (actTrans n m)
      (C c * ∏ k : Fin (min n m), leadingMinor n m k ^ a k) := by
  have hne : C c * ∏ k : Fin (min n m), leadingMinor n m k ^ a k ≠ 0 := by
    intro h0
    have hev := congrArg (evalMat (Matrix.of fun i j => if i.1 = j.1 then (1 : ℂ) else 0)) h0
    rw [evalMat_mul, evalMat_C, evalMat_prod, evalMat_zero] at hev
    have hprod : (∏ k : Fin (min n m), evalMat (Matrix.of fun i j => if i.1 = j.1 then (1 : ℂ) else 0)
        (leadingMinor n m k ^ a k)) = 1 := by
      refine Finset.prod_eq_one fun k _ => ?_
      rw [evalMat_pow, evalMat_leadingMinor]
      have hsub : leadingSubmatrix (Matrix.of fun i j => if i.1 = j.1 then (1 : ℂ) else 0) k = 1 := by
        ext i j
        simp [leadingSubmatrix, Matrix.one_apply, Fin.ext_iff]
      rw [hsub, Matrix.det_one, one_pow]
    rw [hprod, mul_one] at hev
    exact hc hev
  have hunip : IsUnipotentInvariant (actTrans n m)
      (C c * ∏ k : Fin (min n m), leadingMinor n m k ^ a k) := by
    intro u₁ u₂ hu₁ hu₂
    rw [map_mul, ← MvPolynomial.algebraMap_eq, AlgHom.commutes, MvPolynomial.algebraMap_eq]
    congr 1
    rw [map_prod]
    refine Finset.prod_congr rfl fun k _ => ?_
    rw [map_pow, actTrans_unitriang_leadingMinor u₁ u₂ hu₁ hu₂ k]
  have hborel : ∀ (b₁ : Matrix.GeneralLinearGroup (Fin n) ℂ)
      (b₂ : Matrix.GeneralLinearGroup (Fin m) ℂ),
      IsUpperTriangular (b₁ : Matrix (Fin n) (Fin n) ℂ) →
      IsUpperTriangular (b₂ : Matrix (Fin m) (Fin m) ℂ) →
      actTrans n m b₁ b₂ (C c * ∏ k : Fin (min n m), leadingMinor n m k ^ a k) =
        (∏ k : Fin (min n m),
          ((∏ i : Fin (k.1 + 1), (b₁ : Matrix (Fin n) (Fin n) ℂ)
              (Fin.castLE (Nat.lt_of_lt_of_le k.isLt (Nat.min_le_left n m)) i)
              (Fin.castLE (Nat.lt_of_lt_of_le k.isLt (Nat.min_le_left n m)) i)) *
           (∏ j : Fin (k.1 + 1), (b₂ : Matrix (Fin m) (Fin m) ℂ)
              (Fin.castLE (Nat.lt_of_lt_of_le k.isLt (Nat.min_le_right n m)) j)
              (Fin.castLE (Nat.lt_of_lt_of_le k.isLt (Nat.min_le_right n m)) j))) ^ a k) •
          (C c * ∏ k : Fin (min n m), leadingMinor n m k ^ a k) := by
    intro b₁ b₂ hb₁ hb₂
    rw [map_mul, ← MvPolynomial.algebraMap_eq, AlgHom.commutes, MvPolynomial.algebraMap_eq, map_prod]
    simp_rw [map_pow, actTrans_leadingMinor b₁ b₂ hb₁ hb₂, smul_pow]
    rw [finset_prod_smul_eq, mul_smul_comm]
  refine ⟨⟨hne, hunip, ?_⟩, ⟨hne, fun b₁ b₂ hb₁ hb₂ => ⟨_, hborel b₁ b₂ hb₁ hb₂⟩⟩⟩
  let w₁ : Fin n → ℤ := fun i => ∑ k : Fin (min n m), if i.1 ≤ k.1 then (a k : ℤ) else 0
  let w₂ : Fin m → ℤ := fun j => ∑ k : Fin (min n m), if j.1 ≤ k.1 then (a k : ℤ) else 0
  refine ⟨w₁, w₂, fun t s => ?_⟩
  have hdt : IsUpperTriangular ((diagGL t : Matrix.GeneralLinearGroup (Fin n) ℂ) :
      Matrix (Fin n) (Fin n) ℂ) := by
    intro i j hij; simp [diagGL_val, hij.ne']
  have hds : IsUpperTriangular ((diagGL s : Matrix.GeneralLinearGroup (Fin m) ℂ) :
      Matrix (Fin m) (Fin m) ℂ) := by
    intro i j hij; simp [diagGL_val, hij.ne']
  rw [hborel (diagGL t) (diagGL s) hdt hds]
  congr 1
  simp only [diagGL_val, Matrix.diagonal_apply_eq, mul_pow, Finset.prod_mul_distrib]
  rw [prod_castLE_pow_eq t a w₁ (fun _ => rfl) (fun k => Nat.lt_of_lt_of_le k.isLt (Nat.min_le_left n m))]
  rw [prod_castLE_pow_eq s a w₂ (fun _ => rfl) (fun k => Nat.lt_of_lt_of_le k.isLt (Nat.min_le_right n m))]

/-! ## Borel eigenfunction implies unipotent invariant -/

private def scaleConj {k : ℕ} (z : ℂ) (u : Matrix (Fin k) (Fin k) ℂ) : Matrix (Fin k) (Fin k) ℂ :=
  Matrix.of fun i j => if i ≤ j then z ^ (j.1 - i.1) * u i j else 0

private lemma scaleConj_unitriang {k : ℕ} {u : Matrix (Fin k) (Fin k) ℂ}
    (hu : IsUpperUnitriangular u) (z : ℂ) :
    IsUpperUnitriangular (scaleConj z u) := by
  refine ⟨fun i j hij => ?_, fun i => ?_⟩
  · simp [scaleConj, not_le.mpr hij]
  · simp [scaleConj, hu.2 i]

private lemma scaleConj_zero {k : ℕ} {u : Matrix (Fin k) (Fin k) ℂ}
    (hu : IsUpperUnitriangular u) : scaleConj 0 u = 1 := by
  ext i j
  rcases lt_trichotomy i j with hij | rfl | hij
  · have hpos : j.1 - i.1 ≠ 0 := by
      have : i.1 < j.1 := hij
      omega
    simp [scaleConj, hij.le, zero_pow hpos, hij.ne]
  · simp [scaleConj, hu.2 i]
  · simp [scaleConj, not_le.mpr hij, hij.ne']

private lemma scaleConj_eq_conj {k : ℕ} {u : Matrix (Fin k) (Fin k) ℂ}
    (hu : IsUpperUnitriangular u) (z : ℂˣ) :
    unitriangGL (scaleConj_unitriang hu (z : ℂ)) =
      (diagGL (fun i : Fin k => z ^ i.1))⁻¹ * unitriangGL hu *
        diagGL (fun i : Fin k => z ^ i.1) := by
  ext i j
  simp only [unitriangGL_val, Units.val_mul, diagGL_inv_val]
  rw [diagGL_val, Matrix.mul_diagonal, Matrix.diagonal_mul]
  by_cases hij : i ≤ j
  · have hij' : i.1 ≤ j.1 := hij
    have hdiv : ((z : ℂ) ^ i.1)⁻¹ * (z : ℂ) ^ j.1 = (z : ℂ) ^ (j.1 - i.1) := by
      calc
        ((z : ℂ) ^ i.1)⁻¹ * (z : ℂ) ^ j.1 =
            ((z : ℂ) ^ i.1)⁻¹ * (z : ℂ) ^ (i.1 + (j.1 - i.1)) := by
          rw [Nat.add_sub_cancel' hij']
        _ = ((z : ℂ) ^ i.1)⁻¹ * ((z : ℂ) ^ i.1 * (z : ℂ) ^ (j.1 - i.1)) := by rw [pow_add]
        _ = (z : ℂ) ^ (j.1 - i.1) := by
          rw [← mul_assoc, inv_mul_cancel₀ (pow_ne_zero _ z.ne_zero), one_mul]
    simp only [scaleConj, Matrix.of_apply, hij, ↓reduceIte, Units.val_pow_eq_pow_val]
    rw [← hdiv]
    ring
  · simp [scaleConj, hij, hu.1 i j (lt_of_not_ge hij)]

private lemma eval_polyMatrix_left {n m : ℕ}
    (u : Matrix (Fin n) (Fin n) ℂ) (hu : IsUpperUnitriangular u)
    (M : Matrix (Fin n) (Fin m) ℂ) (P : MatPoly n m) (z : ℂ) :
    Polynomial.eval z
      (MvPolynomial.eval₂ Polynomial.C
        (fun (p : Fin n × Fin m) =>
          ∑ a : Fin n, (if a ≤ p.1 then Polynomial.C (u a p.1) * Polynomial.X ^ (p.1.1 - a.1) else 0) *
            Polynomial.C (M a p.2)) P) =
      evalMat M (actTrans n m (unitriangGL (scaleConj_unitriang hu z)) 1 P) := by
  rw [evalMat_actTrans]
  have hcomm : (Polynomial.evalRingHom z).comp (MvPolynomial.eval₂Hom Polynomial.C
      (fun (p : Fin n × Fin m) =>
        ∑ a : Fin n, (if a ≤ p.1 then Polynomial.C (u a p.1) * Polynomial.X ^ (p.1.1 - a.1) else 0) *
          Polynomial.C (M a p.2))) =
      MvPolynomial.eval₂Hom (RingHom.id ℂ)
        (fun (p : Fin n × Fin m) =>
          (((unitriangGL (scaleConj_unitriang hu z) : Matrix (Fin n) (Fin n) ℂ)ᵀ * M *
            ((1 : Matrix.GeneralLinearGroup (Fin m) ℂ) : Matrix (Fin m) (Fin m) ℂ)) p.1 p.2)) := by
    apply MvPolynomial.ringHom_ext
    · intro r; simp
    · intro p
      rcases p with ⟨i, j⟩
      simp only [RingHom.comp_apply, MvPolynomial.coe_eval₂Hom, MvPolynomial.eval₂_X,
        Polynomial.coe_evalRingHom, Polynomial.eval_finsetSum, Polynomial.eval_mul,
        Polynomial.eval_C, Units.val_one]
      rw [Matrix.mul_one, Matrix.mul_apply]
      simp only [Matrix.transpose_apply, unitriangGL_val, scaleConj, Matrix.of_apply]
      refine Finset.sum_congr rfl fun a _ => ?_
      by_cases hai : a ≤ i
      · simp only [hai, ↓reduceIte, Polynomial.eval_mul, Polynomial.eval_C, Polynomial.eval_pow,
          Polynomial.eval_X]
        ring
      · simp only [hai, ↓reduceIte, Polynomial.eval_zero, zero_mul]
  exact congrArg (fun φ => φ P) hcomm

private lemma eval_polyMatrix_right {n m : ℕ}
    (v : Matrix (Fin m) (Fin m) ℂ) (hv : IsUpperUnitriangular v)
    (M : Matrix (Fin n) (Fin m) ℂ) (P : MatPoly n m) (z : ℂ) :
    Polynomial.eval z
      (MvPolynomial.eval₂ Polynomial.C
        (fun (p : Fin n × Fin m) =>
          ∑ b : Fin m, Polynomial.C (M p.1 b) *
            (if b ≤ p.2 then Polynomial.C (v b p.2) * Polynomial.X ^ (p.2.1 - b.1) else 0)) P) =
      evalMat M (actTrans n m 1 (unitriangGL (scaleConj_unitriang hv z)) P) := by
  rw [evalMat_actTrans]
  have hcomm : (Polynomial.evalRingHom z).comp (MvPolynomial.eval₂Hom Polynomial.C
      (fun (p : Fin n × Fin m) =>
        ∑ b : Fin m, Polynomial.C (M p.1 b) *
          (if b ≤ p.2 then Polynomial.C (v b p.2) * Polynomial.X ^ (p.2.1 - b.1) else 0))) =
      MvPolynomial.eval₂Hom (RingHom.id ℂ)
        (fun (p : Fin n × Fin m) =>
          ((((1 : Matrix.GeneralLinearGroup (Fin n) ℂ) : Matrix (Fin n) (Fin n) ℂ)ᵀ * M *
            (unitriangGL (scaleConj_unitriang hv z) : Matrix (Fin m) (Fin m) ℂ)) p.1 p.2)) := by
    apply MvPolynomial.ringHom_ext
    · intro r; simp
    · intro p
      rcases p with ⟨i, j⟩
      simp only [RingHom.comp_apply, MvPolynomial.coe_eval₂Hom, MvPolynomial.eval₂_X,
        Polynomial.coe_evalRingHom, Polynomial.eval_finsetSum, Polynomial.eval_mul,
        Polynomial.eval_C, Units.val_one]
      rw [Matrix.transpose_one, Matrix.one_mul, Matrix.mul_apply]
      simp only [unitriangGL_val, scaleConj, Matrix.of_apply]
      refine Finset.sum_congr rfl fun b _ => ?_
      by_cases hbj : b ≤ j
      · simp only [hbj, ↓reduceIte, Polynomial.eval_mul, Polynomial.eval_C, Polynomial.eval_pow,
          Polynomial.eval_X]
        ring
      · simp only [hbj, ↓reduceIte, Polynomial.eval_zero, mul_zero]
  exact congrArg (fun φ => φ P) hcomm

private lemma borel_imp_unipotent_actTrans {n m : ℕ} {P : MatPoly n m}
    (hP : IsBorelHighestWeightVector (actTrans n m) P) :
    IsUnipotentInvariant (actTrans n m) P := by
  have hne := hP.1
  have hB := hP.2
  have hM_ex : ∃ M : Matrix (Fin n) (Fin m) ℂ, evalMat M P ≠ 0 := by
    by_contra hno
    push Not at hno
    exact hne (evalMat_inj hno)
  obtain ⟨M, hMP⟩ := hM_ex
  have hleft : ∀ u₁ : Matrix.GeneralLinearGroup (Fin n) ℂ,
      IsUpperUnitriangular (u₁ : Matrix (Fin n) (Fin n) ℂ) → actTrans n m u₁ 1 P = P := by
    intro u₁ hu₁
    obtain ⟨c₁, hc₁⟩ := hB u₁ 1 hu₁.1 upperTriangular_one
    have hu₁_eq : unitriangGL hu₁ = u₁ := by ext; rfl
    let fpoly : Polynomial ℂ :=
      MvPolynomial.eval₂ Polynomial.C
        (fun (p : Fin n × Fin m) =>
          ∑ a : Fin n, (if a ≤ p.1 then Polynomial.C ((u₁ : Matrix (Fin n) (Fin n) ℂ) a p.1) *
            Polynomial.X ^ (p.1.1 - a.1) else 0) * Polynomial.C (M a p.2)) P
    have heval : ∀ z : ℂ, fpoly.eval z =
        evalMat M (actTrans n m (unitriangGL (scaleConj_unitriang hu₁ z)) 1 P) :=
      eval_polyMatrix_left _ hu₁ M P
    have hconst : ∀ z : ℂ, z ≠ 0 → fpoly.eval z = c₁ * evalMat M P := by
      intro z hz
      let zu : ℂˣ := Units.mk0 z hz
      have hconj := scaleConj_eq_conj hu₁ zu
      have h1 : actTrans n m (unitriangGL (scaleConj_unitriang hu₁ z)) 1 P = c₁ • P := by
        change actTrans n m (unitriangGL (scaleConj_unitriang hu₁ (zu : ℂ))) 1 P = c₁ • P
        rw [hconj]
        have hdt : IsUpperTriangular ((diagGL (fun i : Fin n => zu ^ i.1) :
            Matrix.GeneralLinearGroup (Fin n) ℂ) : Matrix (Fin n) (Fin n) ℂ) := by
          intro i j hij; simp [diagGL_val, hij.ne']
        obtain ⟨ct, hct⟩ := hB (diagGL (fun i : Fin n => zu ^ i.1)) 1 hdt upperTriangular_one
        have hct0 : ct ≠ 0 := by
          intro h0
          rw [h0, zero_smul] at hct
          have hmul := congrArg (actTrans n m (diagGL (fun i : Fin n => zu ^ i.1))⁻¹ 1) hct
          rw [← actTrans_mul, inv_mul_cancel, mul_one, actTrans_one, map_zero] at hmul
          exact hne hmul
        have hct' : actTrans n m (diagGL (fun i : Fin n => zu ^ i.1))⁻¹ 1 P = ct⁻¹ • P := by
          have hmul := congrArg (actTrans n m (diagGL (fun i : Fin n => zu ^ i.1))⁻¹ 1) hct
          rw [← actTrans_mul, inv_mul_cancel, mul_one, actTrans_one, map_smul] at hmul
          have hsmul := congrArg (fun X => ct⁻¹ • X) hmul
          simpa [smul_smul, inv_mul_cancel₀ hct0] using hsmul.symm
        rw [actTrans_left_mul, actTrans_left_mul, hct, map_smul, hu₁_eq, hc₁, map_smul, map_smul,
          hct', smul_smul, smul_smul, show ct * c₁ * ct⁻¹ = c₁ by field_simp [hct0]]
      rw [heval z, h1, evalMat_smul]
    have hmulX : (fpoly - Polynomial.C (c₁ * evalMat M P)) * Polynomial.X = 0 := by
      apply Polynomial.funext
      intro z
      rw [Polynomial.eval_mul, Polynomial.eval_sub, Polynomial.eval_C, Polynomial.eval_X,
        Polynomial.eval_zero]
      by_cases hz : z = 0
      · simp [hz]
      · simp [hconst z hz]
    have hpoly_eq : fpoly = Polynomial.C (c₁ * evalMat M P) :=
      sub_eq_zero.mp ((mul_eq_zero.mp hmulX).resolve_right Polynomial.X_ne_zero)
    have h0 := congrArg (fun p : Polynomial ℂ => p.eval 0) hpoly_eq
    rw [heval 0] at h0
    have hsc0 : unitriangGL (scaleConj_unitriang hu₁ 0) = 1 := by
      ext i j
      exact congrArg (fun X : Matrix (Fin n) (Fin n) ℂ => X i j) (scaleConj_zero hu₁)
    rw [hsc0, actTrans_one, Polynomial.eval_C] at h0
    have hc1_eq : c₁ = 1 := by
      have : evalMat M P * c₁ = evalMat M P * 1 := by rw [mul_comm, ← h0, mul_one]
      exact mul_left_cancel₀ hMP this
    rw [hc₁, hc1_eq, one_smul]
  have hright : ∀ u₂ : Matrix.GeneralLinearGroup (Fin m) ℂ,
      IsUpperUnitriangular (u₂ : Matrix (Fin m) (Fin m) ℂ) → actTrans n m 1 u₂ P = P := by
    intro u₂ hu₂
    obtain ⟨c₂, hc₂⟩ := hB 1 u₂ upperTriangular_one hu₂.1
    have hu₂_eq : unitriangGL hu₂ = u₂ := by ext; rfl
    let gpoly : Polynomial ℂ :=
      MvPolynomial.eval₂ Polynomial.C
        (fun (p : Fin n × Fin m) =>
          ∑ b : Fin m, Polynomial.C (M p.1 b) *
            (if b ≤ p.2 then Polynomial.C ((u₂ : Matrix (Fin m) (Fin m) ℂ) b p.2) *
              Polynomial.X ^ (p.2.1 - b.1) else 0)) P
    have heval : ∀ z : ℂ, gpoly.eval z =
        evalMat M (actTrans n m 1 (unitriangGL (scaleConj_unitriang hu₂ z)) P) :=
      eval_polyMatrix_right _ hu₂ M P
    have hconst : ∀ z : ℂ, z ≠ 0 → gpoly.eval z = c₂ * evalMat M P := by
      intro z hz
      let zu : ℂˣ := Units.mk0 z hz
      have hconj := scaleConj_eq_conj hu₂ zu
      have h1 : actTrans n m 1 (unitriangGL (scaleConj_unitriang hu₂ z)) P = c₂ • P := by
        change actTrans n m 1 (unitriangGL (scaleConj_unitriang hu₂ (zu : ℂ))) P = c₂ • P
        rw [hconj]
        have hds : IsUpperTriangular ((diagGL (fun j : Fin m => zu ^ j.1) :
            Matrix.GeneralLinearGroup (Fin m) ℂ) : Matrix (Fin m) (Fin m) ℂ) := by
          intro i j hij; simp [diagGL_val, hij.ne']
        obtain ⟨ct, hct⟩ := hB 1 (diagGL (fun j : Fin m => zu ^ j.1)) upperTriangular_one hds
        have hct0 : ct ≠ 0 := by
          intro h0
          rw [h0, zero_smul] at hct
          have hmul := congrArg (actTrans n m 1 (diagGL (fun j : Fin m => zu ^ j.1))⁻¹) hct
          rw [← actTrans_mul, mul_one, inv_mul_cancel, actTrans_one, map_zero] at hmul
          exact hne hmul
        have hct' : actTrans n m 1 (diagGL (fun j : Fin m => zu ^ j.1))⁻¹ P = ct⁻¹ • P := by
          have hmul := congrArg (actTrans n m 1 (diagGL (fun j : Fin m => zu ^ j.1))⁻¹) hct
          rw [← actTrans_mul, mul_one, inv_mul_cancel, actTrans_one, map_smul] at hmul
          have hsmul := congrArg (fun X => ct⁻¹ • X) hmul
          simpa [smul_smul, inv_mul_cancel₀ hct0] using hsmul.symm
        rw [actTrans_right_mul, actTrans_right_mul, hct, map_smul, hu₂_eq, hc₂, map_smul,
          map_smul, hct', smul_smul, smul_smul, show ct * c₂ * ct⁻¹ = c₂ by field_simp [hct0]]
      rw [heval z, h1, evalMat_smul]
    have hmulX : (gpoly - Polynomial.C (c₂ * evalMat M P)) * Polynomial.X = 0 := by
      apply Polynomial.funext
      intro z
      rw [Polynomial.eval_mul, Polynomial.eval_sub, Polynomial.eval_C, Polynomial.eval_X,
        Polynomial.eval_zero]
      by_cases hz : z = 0
      · simp [hz]
      · simp [hconst z hz]
    have hpoly_eq : gpoly = Polynomial.C (c₂ * evalMat M P) :=
      sub_eq_zero.mp ((mul_eq_zero.mp hmulX).resolve_right Polynomial.X_ne_zero)
    have h0 := congrArg (fun p : Polynomial ℂ => p.eval 0) hpoly_eq
    rw [heval 0] at h0
    have hsc0 : unitriangGL (scaleConj_unitriang hu₂ 0) = 1 := by
      ext i j
      exact congrArg (fun X : Matrix (Fin m) (Fin m) ℂ => X i j) (scaleConj_zero hu₂)
    rw [hsc0, actTrans_one, Polynomial.eval_C] at h0
    have hc2_eq : c₂ = 1 := by
      have : evalMat M P * c₂ = evalMat M P * 1 := by rw [mul_comm, ← h0, mul_one]
      exact mul_left_cancel₀ hMP this
    rw [hc₂, hc2_eq, one_smul]
  intro u₁ u₂ hu₁ hu₂
  rw [show u₁ = u₁ * 1 from (mul_one u₁).symm, show u₂ = 1 * u₂ from (one_mul u₂).symm,
    actTrans_mul, hright u₂ hu₂, hleft u₁ hu₁]

/-! ## LDU decomposition on the nonvanishing principal minor locus -/

private def diagRect (n m : ℕ) (d : Fin (min n m) → ℂ) : Matrix (Fin n) (Fin m) ℂ :=
  Matrix.of fun i j =>
    if h : i.1 = j.1 then d ⟨i.1, lt_min i.isLt (h ▸ j.isLt)⟩ else 0

private noncomputable def minorRatio {n m : ℕ} (M : Matrix (Fin n) (Fin m) ℂ)
    (k : Fin (min n m)) : ℂ :=
  if _hk : k.1 = 0 then (leadingSubmatrix M k).det
  else (leadingSubmatrix M k).det /
    (leadingSubmatrix M ⟨k.1 - 1, Nat.lt_of_le_of_lt (Nat.sub_le _ _) k.isLt⟩).det

private lemma leadingSubmatrix_det_congr {n m : ℕ} (M : Matrix (Fin n) (Fin m) ℂ)
    {k₁ k₂ : Fin (min n m)} (h : k₁ = k₂) :
    (leadingSubmatrix M k₁).det = (leadingSubmatrix M k₂).det := by
  rw [h]

private lemma minorRatio_zero {n m : ℕ} (M : Matrix (Fin n) (Fin m) ℂ) (h : 0 < min n m) :
    minorRatio M ⟨0, h⟩ =
      M ⟨0, lt_of_lt_of_le h (Nat.min_le_left n m)⟩
        ⟨0, lt_of_lt_of_le h (Nat.min_le_right n m)⟩ := by
  simp only [minorRatio, ↓reduceDIte]
  have hsub : leadingSubmatrix M ⟨0, h⟩ =
      Matrix.of (fun (_ _ : Fin 1) =>
        M ⟨0, lt_of_lt_of_le h (Nat.min_le_left n m)⟩
          ⟨0, lt_of_lt_of_le h (Nat.min_le_right n m)⟩) := by
    ext i j; fin_cases i; fin_cases j; rfl
  rw [hsub, Matrix.det_fin_one]
  rfl

private lemma minorRatio_succ {n m : ℕ} (M : Matrix (Fin n) (Fin m) ℂ)
    (s : ℕ) (hs : s + 1 < min n m) :
    minorRatio M ⟨s + 1, hs⟩ =
      (leadingSubmatrix M ⟨s + 1, hs⟩).det /
        (leadingSubmatrix M ⟨s, Nat.lt_of_succ_lt hs⟩).det := by
  simp only [minorRatio, Nat.add_eq_zero_iff, one_ne_zero, and_false, ↓reduceDIte]
  congr 1

private lemma minorRatio_prod {n m : ℕ} (M : Matrix (Fin n) (Fin m) ℂ)
    (hM : ∀ k : Fin (min n m), (leadingSubmatrix M k).det ≠ 0)
    (k : Fin (min n m)) :
    (∏ i : Fin (k.1 + 1), minorRatio M ⟨i.1, Nat.lt_of_lt_of_le i.isLt k.isLt⟩) =
      (leadingSubmatrix M k).det := by
  rcases k with ⟨kval, hk⟩
  induction kval with
  | zero =>
    simp [minorRatio]
  | succ s ih =>
    rw [Fin.prod_univ_castSucc]
    have hs : s < min n m := Nat.lt_of_succ_lt hk
    have ihs := ih hs
    have hprod_eq : (∏ x : Fin (s + 1),
        minorRatio M ⟨(Fin.castSucc x).1, Nat.lt_of_lt_of_le (Fin.castSucc x).isLt hk⟩) =
        (leadingSubmatrix M ⟨s, hs⟩).det := by
      simpa using ihs
    rw [hprod_eq]
    simp only [Fin.val_last, minorRatio, Nat.add_eq_zero_iff, one_ne_zero, and_false, ↓reduceDIte]
    exact mul_div_cancel₀ _ (hM ⟨s, hs⟩)

private def liftUnitriang {k : ℕ} (u : Matrix (Fin k) (Fin k) ℂ) :
    Matrix (Fin (k + 1)) (Fin (k + 1)) ℂ :=
  Matrix.of fun i j =>
    Fin.cases (if j = 0 then 1 else 0) (fun i' => Fin.cases 0 (fun j' => u i' j') j) i

private lemma liftUnitriang_zero_zero {k : ℕ} (u : Matrix (Fin k) (Fin k) ℂ) :
    liftUnitriang u 0 0 = 1 := rfl

private lemma liftUnitriang_zero_succ {k : ℕ} (u : Matrix (Fin k) (Fin k) ℂ) (j : Fin k) :
    liftUnitriang u 0 j.succ = 0 := by
  simp [liftUnitriang]

private lemma liftUnitriang_succ_zero {k : ℕ} (u : Matrix (Fin k) (Fin k) ℂ) (i : Fin k) :
    liftUnitriang u i.succ 0 = 0 := by
  simp [liftUnitriang]

private lemma liftUnitriang_succ_succ {k : ℕ} (u : Matrix (Fin k) (Fin k) ℂ) (i j : Fin k) :
    liftUnitriang u i.succ j.succ = u i j := by
  simp [liftUnitriang]

private lemma liftUnitriang_isUpperUnitriangular {k : ℕ} {u : Matrix (Fin k) (Fin k) ℂ}
    (hu : IsUpperUnitriangular u) : IsUpperUnitriangular (liftUnitriang u) := by
  refine ⟨fun i j hij => ?_, fun i => ?_⟩
  · induction i using Fin.cases with
    | zero => exact absurd hij (Fin.not_lt_zero j)
    | succ i' =>
      induction j using Fin.cases with
      | zero => exact liftUnitriang_succ_zero u i'
      | succ j' =>
        rw [liftUnitriang_succ_succ]
        exact hu.1 i' j' (Fin.succ_lt_succ_iff.mp hij)
  · induction i using Fin.cases with
    | zero => exact liftUnitriang_zero_zero u
    | succ i' => rw [liftUnitriang_succ_succ]; exact hu.2 i'

private lemma ldu_decomp : ∀ (n m : ℕ) (M : Matrix (Fin n) (Fin m) ℂ),
    (∀ k : Fin (min n m), (leadingSubmatrix M k).det ≠ 0) →
    ∃ (u : Matrix (Fin n) (Fin n) ℂ) (v : Matrix (Fin m) (Fin m) ℂ),
      IsUpperUnitriangular u ∧ IsUpperUnitriangular v ∧
      uᵀ * M * v = diagRect n m (minorRatio M) := by
  intro n
  induction n with
  | zero =>
    intro m M _
    refine ⟨1, 1, upperUnitriangular_one, upperUnitriangular_one, ?_⟩
    ext i j
    exact Fin.elim0 i
  | succ n' ih =>
    intro m M hM
    cases m with
    | zero =>
      refine ⟨1, 1, upperUnitriangular_one, upperUnitriangular_one, ?_⟩
      ext i j
      exact Fin.elim0 j
    | succ m' =>
      have h0_lt : 0 < min (n' + 1) (m' + 1) := by omega
      have hM00 : M 0 0 ≠ 0 := by
        have hdet0 := hM ⟨0, h0_lt⟩
        have hsub0 : leadingSubmatrix M ⟨0, h0_lt⟩ = Matrix.of (fun (_ _ : Fin 1) => M 0 0) := by
          ext i j; fin_cases i; fin_cases j; rfl
        rw [hsub0, Matrix.det_fin_one] at hdet0
        exact hdet0
      let u₀ : Matrix (Fin (n' + 1)) (Fin (n' + 1)) ℂ :=
        Matrix.of fun i j => if i = j then 1 else if i = 0 then -(M j 0 / M 0 0) else 0
      let v₀ : Matrix (Fin (m' + 1)) (Fin (m' + 1)) ℂ :=
        Matrix.of fun i j => if i = j then 1 else if i = 0 then -(M 0 j / M 0 0) else 0
      have hu₀ : IsUpperUnitriangular u₀ := by
        refine ⟨fun i j hij => ?_, fun i => ?_⟩
        · simp [u₀, hij.ne', Fin.ne_zero_of_lt hij]
        · simp [u₀]
      have hv₀ : IsUpperUnitriangular v₀ := by
        refine ⟨fun i j hij => ?_, fun i => ?_⟩
        · simp [v₀, hij.ne', Fin.ne_zero_of_lt hij]
        · simp [v₀]
      let M₁ : Matrix (Fin (n' + 1)) (Fin (m' + 1)) ℂ := u₀ᵀ * M * v₀
      have hM₁_00 : M₁ 0 0 = M 0 0 := by
        simp only [M₁, Matrix.mul_apply, Matrix.transpose_apply]
        rw [Finset.sum_eq_single 0]
        · rw [Finset.sum_eq_single 0]
          · simp [u₀, v₀]
          · intro a _ ha; simp [u₀, ha]
          · intro ha; exact absurd (Finset.mem_univ 0) ha
        · intro b _ hb; simp [v₀, hb]
        · intro hb; exact absurd (Finset.mem_univ 0) hb
      have hM₁_i0 : ∀ i : Fin n', M₁ i.succ 0 = 0 := by
        intro i
        simp only [M₁, Matrix.mul_apply, Matrix.transpose_apply]
        rw [Finset.sum_eq_single 0]
        · rw [Fin.sum_univ_succ]
          have hrest : (∑ x : Fin n', u₀ x.succ i.succ * M x.succ 0) = M i.succ 0 := by
            rw [Finset.sum_eq_single i]
            · simp [u₀]
            · intro x _ hxi; simp [u₀, Fin.succ_inj.ne.mpr hxi, Fin.succ_ne_zero]
            · intro hi; exact absurd (Finset.mem_univ i) hi
          rw [hrest]
          have hne0 : (0 : Fin (n' + 1)) ≠ i.succ := (Fin.succ_ne_zero i).symm
          have hu₀_val : u₀ 0 i.succ = -(M i.succ 0 / M 0 0) := by simp [u₀, hne0]
          have hv₀_val : v₀ 0 0 = 1 := by simp [v₀]
          rw [hu₀_val, hv₀_val]
          field_simp [hM00]
          ring
        · intro b _ hb; simp [v₀, hb]
        · intro hb; exact absurd (Finset.mem_univ 0) hb
      have hM₁_0j : ∀ j : Fin m', M₁ 0 j.succ = 0 := by
        intro j
        simp only [M₁, Matrix.mul_apply, Matrix.transpose_apply]
        have hrow0 : ∀ b : Fin (m' + 1), (∑ a : Fin (n' + 1), u₀ a 0 * M a b) = M 0 b := by
          intro b
          rw [Finset.sum_eq_single 0]
          · simp [u₀]
          · intro a _ ha; simp [u₀, ha]
          · intro ha; exact absurd (Finset.mem_univ 0) ha
        simp_rw [hrow0]
        rw [Fin.sum_univ_succ]
        have hrest : (∑ x : Fin m', M 0 x.succ * v₀ x.succ j.succ) = M 0 j.succ := by
          rw [Finset.sum_eq_single j]
          · simp [v₀]
          · intro x _ hxj; simp [v₀, Fin.succ_inj.ne.mpr hxj, Fin.succ_ne_zero]
          · intro hj; exact absurd (Finset.mem_univ j) hj
        rw [hrest]
        have hne0 : (0 : Fin (m' + 1)) ≠ j.succ := (Fin.succ_ne_zero j).symm
        have hv₀_val : v₀ 0 j.succ = -(M 0 j.succ / M 0 0) := by simp [v₀, hne0]
        rw [hv₀_val]
        field_simp [hM00]
        ring
      let M' : Matrix (Fin n') (Fin m') ℂ := Matrix.of fun i j => M₁ i.succ j.succ
      have hM₁_det : ∀ k : Fin (min (n' + 1) (m' + 1)),
          (leadingSubmatrix M₁ k).det = (leadingSubmatrix M k).det := by
        intro k
        simp only [M₁]
        rw [leadingSubmatrix_mul hu₀.1 hv₀.1 M k]
        rw [Matrix.det_mul, Matrix.det_mul, Matrix.det_transpose]
        have hkn : k.1 + 1 ≤ n' + 1 := Nat.lt_of_lt_of_le k.isLt (Nat.min_le_left _ _)
        have hkm : k.1 + 1 ≤ m' + 1 := Nat.lt_of_lt_of_le k.isLt (Nat.min_le_right _ _)
        rw [upperTriangular_det (leadingSqSub_upperTriangular hu₀.1 hkn)]
        rw [upperTriangular_det (leadingSqSub_upperTriangular hv₀.1 hkm)]
        have h1 : (∏ i : Fin (k.1 + 1), leadingSqSub u₀ hkn i i) = 1 :=
          Finset.prod_eq_one fun i _ => hu₀.2 (Fin.castLE hkn i)
        have h2 : (∏ j : Fin (k.1 + 1), leadingSqSub v₀ hkm j j) = 1 :=
          Finset.prod_eq_one fun j _ => hv₀.2 (Fin.castLE hkm j)
        rw [h1, h2, one_mul, mul_one]
      have hM'_det : ∀ k' : Fin (min n' m'),
          (leadingSubmatrix M' k').det =
            (leadingSubmatrix M ⟨k'.1 + 1, by have := k'.isLt; omega⟩).det / M 0 0 := by
        intro k'
        have hk₁ : k'.1 + 1 < min (n' + 1) (m' + 1) := by have := k'.isLt; omega
        let k₁ : Fin (min (n' + 1) (m' + 1)) := ⟨k'.1 + 1, hk₁⟩
        have hsucc : (leadingSubmatrix M₁ k₁).det = M 0 0 * (leadingSubmatrix M' k').det := by
          rw [Matrix.det_succ_row_zero]
          rw [Finset.sum_eq_single 0]
          · have h00 : leadingSubmatrix M₁ k₁ 0 0 = M 0 0 := by
              simpa [leadingSubmatrix] using hM₁_00
            have hsub : (leadingSubmatrix M₁ k₁).submatrix Fin.succ (Fin.succAbove 0) =
                leadingSubmatrix M' k' := by
              ext i j
              simp [leadingSubmatrix, M', Fin.succAbove_zero]
            rw [h00, hsub]
            simp
          · intro j _ hj0
            obtain ⟨j', rfl⟩ := Fin.exists_succ_eq.mpr hj0
            have hjm' : j'.1 < m' := by
              have hk'm : k'.1 + 1 ≤ m' := Nat.lt_of_lt_of_le k'.isLt (Nat.min_le_right n' m')
              exact Nat.lt_of_lt_of_le j'.isLt hk'm
            have h0j : leadingSubmatrix M₁ k₁ 0 j'.succ = 0 := by
              have hj_eq : Fin.castLE (Nat.lt_of_lt_of_le k₁.isLt (Nat.min_le_right _ _)) j'.succ =
                  (⟨j'.1, hjm'⟩ : Fin m').succ := rfl
              simpa [leadingSubmatrix, hj_eq] using hM₁_0j ⟨j'.1, hjm'⟩
            simp [h0j]
          · intro h0; exact absurd (Finset.mem_univ 0) h0
        rw [hM₁_det k₁] at hsucc
        rw [hsucc, mul_comm, mul_div_cancel_right₀ _ hM00]
      have hM'_nz : ∀ k' : Fin (min n' m'), (leadingSubmatrix M' k').det ≠ 0 := by
        intro k'
        rw [hM'_det k']
        exact div_ne_zero (hM ⟨k'.1 + 1, by have := k'.isLt; omega⟩) hM00
      obtain ⟨u', v', hu', hv', hdecomp⟩ := ih m' M' hM'_nz
      let u := u₀ * liftUnitriang u'
      let v := v₀ * liftUnitriang v'
      refine ⟨u, v, upperUnitriangular_mul hu₀ (liftUnitriang_isUpperUnitriangular hu'),
        upperUnitriangular_mul hv₀ (liftUnitriang_isUpperUnitriangular hv'), ?_⟩
      have hmul_eq : uᵀ * M * v = (liftUnitriang u')ᵀ * M₁ * liftUnitriang v' := by
        simp only [u, v, M₁, Matrix.transpose_mul, Matrix.mul_assoc]
      rw [hmul_eq]
      have hratio : ∀ k' : Fin (min n' m'),
          minorRatio M' k' = minorRatio M ⟨k'.1 + 1, by have := k'.isLt; omega⟩ := by
        intro k'
        rcases k' with ⟨kv, hkv⟩
        cases kv with
        | zero =>
          rw [minorRatio_zero M' hkv, minorRatio_succ M 0 (by omega : 0 + 1 < min (n' + 1) (m' + 1))]
          have hsub0 : (leadingSubmatrix M ⟨0, h0_lt⟩).det = M 0 0 := by
            have heq : leadingSubmatrix M ⟨0, h0_lt⟩ = Matrix.of (fun (_ _ : Fin 1) => M 0 0) := by
              ext a b; fin_cases a; fin_cases b; rfl
            rw [heq, Matrix.det_fin_one]
            rfl
          rw [leadingSubmatrix_det_congr M (rfl : (⟨0, Nat.lt_of_succ_lt (by omega : 0 + 1 < min (n' + 1) (m' + 1))⟩ :
            Fin (min (n' + 1) (m' + 1))) = ⟨0, h0_lt⟩), hsub0]
          have h0_eq : M' ⟨0, lt_of_lt_of_le hkv (Nat.min_le_left n' m')⟩
              ⟨0, lt_of_lt_of_le hkv (Nat.min_le_right n' m')⟩ =
              (leadingSubmatrix M' ⟨0, hkv⟩).det := by
            have heq : leadingSubmatrix M' ⟨0, hkv⟩ =
                Matrix.of (fun (_ _ : Fin 1) =>
                  M' ⟨0, lt_of_lt_of_le hkv (Nat.min_le_left n' m')⟩
                    ⟨0, lt_of_lt_of_le hkv (Nat.min_le_right n' m')⟩) := by
              ext a b; fin_cases a; fin_cases b; rfl
            rw [heq, Matrix.det_fin_one]
            rfl
          rw [h0_eq, hM'_det ⟨0, hkv⟩]
        | succ s =>
          have hs' : s < min n' m' := Nat.lt_of_succ_lt hkv
          rw [minorRatio_succ M' s hkv,
            minorRatio_succ M (s + 1) (by omega : s + 1 + 1 < min (n' + 1) (m' + 1))]
          rw [hM'_det ⟨s + 1, hkv⟩, hM'_det ⟨s, hs'⟩]
          rw [leadingSubmatrix_det_congr M (by ext; rfl : (⟨s + 1, Nat.lt_of_succ_lt (by omega : s + 1 + 1 < min (n' + 1) (m' + 1))⟩ : Fin (min (n' + 1) (m' + 1))) = ⟨(⟨s, hs'⟩ : Fin (min n' m')).1 + 1, by omega⟩)]
          field_simp [hM00]
      ext i j
      induction i using Fin.cases with
      | zero =>
        induction j using Fin.cases with
        | zero =>
          simp only [Matrix.mul_apply, Matrix.transpose_apply]
          rw [Finset.sum_eq_single 0]
          · rw [Finset.sum_eq_single 0]
            · simp only [liftUnitriang_zero_zero, one_mul, mul_one, hM₁_00]
              simp only [diagRect, Matrix.of_apply, Fin.val_zero, ↓reduceDIte]
              simpa using (minorRatio_zero M h0_lt).symm
            · intro a _ ha
              obtain ⟨a', rfl⟩ := Fin.exists_succ_eq.mpr ha
              simp [liftUnitriang_succ_zero]
            · intro ha; exact absurd (Finset.mem_univ 0) ha
          · intro b _ hb
            obtain ⟨b', rfl⟩ := Fin.exists_succ_eq.mpr hb
            simp [liftUnitriang_succ_zero]
          · intro hb; exact absurd (Finset.mem_univ 0) hb
        | succ j' =>
          simp only [Matrix.mul_apply, Matrix.transpose_apply]
          have hzero : (∑ b : Fin (m' + 1), (∑ a : Fin (n' + 1),
              liftUnitriang u' a 0 * M₁ a b) * liftUnitriang v' b j'.succ) = 0 := by
            apply Finset.sum_eq_zero
            intro b _
            have hrow0 : (∑ a : Fin (n' + 1), liftUnitriang u' a 0 * M₁ a b) = M₁ 0 b := by
              rw [Finset.sum_eq_single 0]
              · simp [liftUnitriang_zero_zero]
              · intro a _ ha
                obtain ⟨a', rfl⟩ := Fin.exists_succ_eq.mpr ha
                simp [liftUnitriang_succ_zero]
              · intro ha; exact absurd (Finset.mem_univ 0) ha
            rw [hrow0]
            induction b using Fin.cases with
            | zero => simp [liftUnitriang_zero_succ]
            | succ b' => simp [hM₁_0j b']
          rw [hzero]
          simp [diagRect]
      | succ i' =>
        induction j using Fin.cases with
        | zero =>
          simp only [Matrix.mul_apply, Matrix.transpose_apply]
          rw [Finset.sum_eq_single 0]
          · simp only [liftUnitriang_zero_zero, mul_one]
            have hcol0 : (∑ a : Fin (n' + 1), liftUnitriang u' a i'.succ * M₁ a 0) = 0 := by
              rw [Fin.sum_univ_succ, liftUnitriang_zero_succ, zero_mul, zero_add]
              apply Finset.sum_eq_zero
              intro a' _
              simp [hM₁_i0 a']
            rw [hcol0]
            simp [diagRect]
          · intro b _ hb
            obtain ⟨b', rfl⟩ := Fin.exists_succ_eq.mpr hb
            simp [liftUnitriang_succ_zero]
          · intro hb; exact absurd (Finset.mem_univ 0) hb
        | succ j' =>
          simp only [Matrix.mul_apply, Matrix.transpose_apply]
          rw [Fin.sum_univ_succ, liftUnitriang_zero_succ, mul_zero, zero_add]
          have hterm : ∀ b' : Fin m',
              (∑ a : Fin (n' + 1), liftUnitriang u' a i'.succ * M₁ a b'.succ) *
                liftUnitriang v' b'.succ j'.succ =
              (∑ a' : Fin n', u' a' i' * M' a' b') * v' b' j' := by
            intro b'
            rw [liftUnitriang_succ_succ, Fin.sum_univ_succ, liftUnitriang_zero_succ,
              zero_mul, zero_add]
            congr 1
          simp_rw [hterm]
          have hblock := congrArg (fun X : Matrix (Fin n') (Fin m') ℂ => X i' j') hdecomp
          simp only [Matrix.mul_apply, Matrix.transpose_apply] at hblock
          rw [hblock]
          by_cases hij : i'.1 = j'.1
          · have hij' : (i'.succ : ℕ) = j'.succ := by simp [hij]
            simp only [diagRect, Matrix.of_apply, hij, ↓reduceDIte, hij']
            rw [hratio ⟨j'.1, lt_min (hij ▸ i'.isLt) j'.isLt⟩]
            congr 1
          · simp [diagRect, hij]

/-! ## Diagonal polynomial reduction and telescoping -/

private noncomputable def diagPoly {n m : ℕ} (P : MatPoly n m) :
    MvPolynomial (Fin (min n m)) ℂ :=
  MvPolynomial.aeval (fun (p : Fin n × Fin m) =>
    if h : p.1.1 = p.2.1 then X ⟨p.1.1, lt_min p.1.isLt (h ▸ p.2.isLt)⟩ else 0) P

private lemma eval_diagPoly {n m : ℕ} (P : MatPoly n m) (d : Fin (min n m) → ℂ) :
    MvPolynomial.eval d (diagPoly P) = evalMat (diagRect n m d) P := by
  unfold diagPoly
  change (MvPolynomial.aeval d) _ = evalMat (diagRect n m d) P
  rw [← AlgHom.comp_apply]
  have hcomp : (MvPolynomial.aeval d).comp (MvPolynomial.aeval (fun (p : Fin n × Fin m) =>
      if h : p.1.1 = p.2.1 then X ⟨p.1.1, lt_min p.1.isLt (h ▸ p.2.isLt)⟩ else 0)) =
      evalMatAlgHom (diagRect n m d) := by
    apply MvPolynomial.algHom_ext
    intro p
    rcases p with ⟨i, j⟩
    simp only [AlgHom.comp_apply, aeval_X, evalMatAlgHom_apply, evalMat_X, diagRect, Matrix.of_apply]
    split_ifs <;> simp
  exact congrArg (fun φ => φ P) hcomp

private lemma evalMat_eq_eval_diagPoly {n m : ℕ} {P : MatPoly n m}
    (hP : IsUnipotentInvariant (actTrans n m) P)
    (M : Matrix (Fin n) (Fin m) ℂ)
    (hM : ∀ k : Fin (min n m), (leadingSubmatrix M k).det ≠ 0) :
    evalMat M P = MvPolynomial.eval (minorRatio M) (diagPoly P) := by
  obtain ⟨u, v, hu, hv, huv⟩ := ldu_decomp n m M hM
  have hact := hP (unitriangGL hu) (unitriangGL hv) hu hv
  have hev := congrArg (evalMat M) hact
  rw [evalMat_actTrans, unitriangGL_val, unitriangGL_val, huv] at hev
  rw [eval_diagPoly, hev]

private lemma mvpoly_zero_of_nonzero_eval {σ : Type*} [Finite σ] {F : MvPolynomial σ ℂ}
    (h : ∀ x : σ → ℂ, (∀ i, x i ≠ 0) → MvPolynomial.eval x F = 0) : F = 0 := by
  have : Fintype σ := Fintype.ofFinite σ
  let P : MvPolynomial σ ℂ := ∏ i : σ, X i
  have hPF : P * F = 0 := by
    apply MvPolynomial.funext
    intro x
    rw [map_mul, map_zero]
    by_cases hx : ∀ i, x i ≠ 0
    · rw [h x hx, mul_zero]
    · push Not at hx
      obtain ⟨i, hi⟩ := hx
      have hP0 : MvPolynomial.eval x P = 0 := by
        simp only [P, map_prod, eval_X]
        exact Finset.prod_eq_zero (Finset.mem_univ i) hi
      rw [hP0, zero_mul]
  have hPne : P ≠ 0 := by
    intro h0
    have hev := congrArg (MvPolynomial.eval (fun _ => (1 : ℂ))) h0
    simp [P] at hev
  exact (mul_eq_zero.mp hPF).resolve_left hPne

private lemma mem_support_X_pow_mul {σ : Type*} (v : σ) (N : ℕ)
    (R : MvPolynomial σ ℂ) {m : σ →₀ ℕ} (hm : m ∈ (X v ^ N * R).support) :
    N ≤ m v := by
  classical
  have hsup := MvPolynomial.support_mul (X v ^ N) R hm
  rw [Finset.mem_add] at hsup
  rcases hsup with ⟨a, ha, b, _, hab⟩
  rw [MvPolynomial.X_pow_eq_monomial] at ha
  have ha_eq : a = Finsupp.single v N := Finset.mem_singleton.mp (MvPolynomial.support_monomial_subset ha)
  rw [← hab, ha_eq]
  simp

private def testMat {n m : ℕ} (k : ℕ) (_hk : k + 1 < min n m)
    (z : Fin (min n m) → ℂ) (t w : ℂ) : Matrix (Fin n) (Fin m) ℂ :=
  Matrix.of fun i j =>
    if i.1 = k ∧ j.1 = k then t
    else if i.1 = k ∧ j.1 = k + 1 then w
    else if i.1 = k + 1 ∧ j.1 = k then 1
    else if i.1 = k + 1 ∧ j.1 = k + 1 then 0
    else if h : i.1 = j.1 then z ⟨i.1, lt_min i.isLt (h ▸ j.isLt)⟩
    else 0

private lemma testMat_apply_lt {n m : ℕ} (k : ℕ) (hk : k + 1 < min n m)
    (z : Fin (min n m) → ℂ) (t w : ℂ) {i : Fin n} {j : Fin m}
    (hi : i.1 < k) (_hj : j.1 < k) :
    testMat k hk z t w i j =
      if h : i.1 = j.1 then z ⟨i.1, lt_min i.isLt (h ▸ j.isLt)⟩ else 0 := by
  dsimp only [testMat, Matrix.of_apply]
  split_ifs <;> first | rfl | omega

private lemma testMat_apply_le {n m : ℕ} (k : ℕ) (hk : k + 1 < min n m)
    (z : Fin (min n m) → ℂ) (t w : ℂ) {i : Fin n} {j : Fin m}
    (hi : i.1 ≤ k) (hj : j.1 ≤ k) :
    testMat k hk z t w i j =
      if i.1 = k ∧ j.1 = k then t
      else if h : i.1 = j.1 then z ⟨i.1, lt_min i.isLt (h ▸ j.isLt)⟩ else 0 := by
  have hi1 : i.1 ≠ k + 1 := by omega
  have hj1 : j.1 ≠ k + 1 := by omega
  simp [testMat, hi1, hj1]

private lemma testMat_apply_k {n m : ℕ} (k : ℕ) (hk : k + 1 < min n m)
    (z : Fin (min n m) → ℂ) (t w : ℂ) {i : Fin n} {j : Fin m}
    (hi : i.1 = k) (hj : k < j.1) :
    testMat k hk z t w i j = if j.1 = k + 1 then w else 0 := by
  dsimp only [testMat, Matrix.of_apply]
  split_ifs <;> first | rfl | omega

private lemma testMat_apply_k_succ {n m : ℕ} (k : ℕ) (hk : k + 1 < min n m)
    (z : Fin (min n m) → ℂ) (t w : ℂ) {i : Fin n} {j : Fin m}
    (hi : i.1 = k + 1) :
    testMat k hk z t w i j = if j.1 = k then 1 else 0 := by
  dsimp only [testMat, Matrix.of_apply]
  split_ifs <;> first | rfl | omega

private lemma testMat_det {n m : ℕ} (k : ℕ) (hk : k + 1 < min n m)
    (z : Fin (min n m) → ℂ) (t w : ℂ) (j : Fin (min n m)) :
    (leadingSubmatrix (testMat k hk z t w) j).det =
      if j.1 < k then
        ∏ i : Fin (j.1 + 1), z ⟨i.1, Nat.lt_of_lt_of_le i.isLt j.isLt⟩
      else if j.1 = k then
        (∏ i : Fin k, z ⟨i.1, Nat.lt_trans i.isLt (Nat.lt_trans (Nat.lt_succ_self k) hk)⟩) * t
      else
        -(∏ i : Fin k, z ⟨i.1, Nat.lt_trans i.isLt (Nat.lt_trans (Nat.lt_succ_self k) hk)⟩) * w *
          (∏ i : Fin (j.1 + 1), if k + 1 < i.1 then z ⟨i.1, Nat.lt_of_lt_of_le i.isLt j.isLt⟩ else 1) := by
  by_cases hlt : j.1 < k
  · rw [if_pos hlt]
    have hdiag : leadingSubmatrix (testMat k hk z t w) j =
        Matrix.diagonal fun i : Fin (j.1 + 1) => z ⟨i.1, Nat.lt_of_lt_of_le i.isLt j.isLt⟩ := by
      ext a b
      simp only [leadingSubmatrix, Matrix.of_apply]
      rw [testMat_apply_lt k hk z t w (lt_of_lt_of_le a.isLt hlt) (lt_of_lt_of_le b.isLt hlt)]
      by_cases hab : a = b
      · subst hab; simp
      · have hab' : a.1 ≠ b.1 := Fin.val_ne_of_ne hab
        simp [hab, hab']
    rw [hdiag, Matrix.det_diagonal]
  · rw [if_neg hlt]
    by_cases heq : j.1 = k
    · rw [if_pos heq]
      have hdiag : leadingSubmatrix (testMat k hk z t w) j =
          Matrix.diagonal fun i : Fin (j.1 + 1) =>
            if i.1 = k then t else z ⟨i.1, Nat.lt_of_lt_of_le i.isLt j.isLt⟩ := by
        ext a b
        simp only [leadingSubmatrix, Matrix.of_apply]
        have ha : (Fin.castLE (Nat.lt_of_lt_of_le j.isLt (Nat.min_le_left n m)) a).1 ≤ k := by
          rw [Fin.val_castLE]; have := a.isLt; omega
        have hb : (Fin.castLE (Nat.lt_of_lt_of_le j.isLt (Nat.min_le_right n m)) b).1 ≤ k := by
          rw [Fin.val_castLE]; have := b.isLt; omega
        rw [testMat_apply_le k hk z t w ha hb]
        simp only [Fin.val_castLE]
        by_cases hab : a = b
        · subst hab
          by_cases hak : a.1 = k <;> simp [hak]
        · have hab' : a.1 ≠ b.1 := Fin.val_ne_of_ne hab
          by_cases h1 : a.1 = k ∧ b.1 = k
          · exact absurd (h1.1.trans h1.2.symm) hab'
          · by_cases h2 : a.1 = b.1
            · exact absurd h2 hab'
            · simp [Matrix.diagonal_apply_ne _ hab, h1, h2]
      rw [hdiag, Matrix.det_diagonal]
      subst heq
      rw [Fin.prod_univ_castSucc]
      simp only [Fin.val_last, ↓reduceIte]
      congr 1
      refine Finset.prod_congr rfl fun i _ => ?_
      simp [i.isLt.ne]
    · rw [if_neg heq]
      have hge : k + 1 ≤ j.1 := by omega
      let k0 : Fin (j.1 + 1) := ⟨k, by omega⟩
      let k1 : Fin (j.1 + 1) := ⟨k + 1, by omega⟩
      let σ : Equiv.Perm (Fin (j.1 + 1)) := Equiv.swap k0 k1
      have hne01 : k0 ≠ k1 := by simp [k0, k1, Fin.ext_iff]
      have hk0_val : k0.1 = k := rfl
      have hk1_val : k1.1 = k + 1 := rfl
      let S := leadingSubmatrix (testMat k hk z t w) j
      let S' := S.submatrix σ id
      have hperm : S'.det = Equiv.Perm.sign σ * S.det := by
        simpa [S'] using Matrix.det_permute σ S
      have hsign : Equiv.Perm.sign σ = -1 := Equiv.Perm.sign_swap hne01
      have hS'tri : ∀ a b : Fin (j.1 + 1), a < b → S' a b = 0 := by
        intro a b hab
        dsimp only [S', Matrix.submatrix_apply, id_eq]
        by_cases ha0 : a = k0
        · subst ha0
          rw [Equiv.swap_apply_left]
          dsimp only [S, leadingSubmatrix, Matrix.of_apply]
          rw [testMat_apply_k_succ k hk z t w (by simp [k1]),
            if_neg (by simp only [Fin.val_castLE]; exact Nat.ne_of_gt hab)]
        · by_cases ha1 : a = k1
          · subst ha1
            rw [Equiv.swap_apply_right]
            dsimp only [S, leadingSubmatrix, Matrix.of_apply]
            rw [testMat_apply_k k hk z t w rfl
                (by simp only [Fin.val_castLE]; exact lt_trans (Nat.lt_succ_self k) hab),
              if_neg (by simp only [Fin.val_castLE]; exact Nat.ne_of_gt hab)]
          · rw [Equiv.swap_apply_of_ne_of_ne ha0 ha1]
            have ha1' : a.1 ≠ k := fun h => ha0 (Fin.ext h)
            have ha2' : a.1 ≠ k + 1 := fun h => ha1 (Fin.ext h)
            have hab' : a.1 ≠ b.1 := Fin.val_ne_of_ne hab.ne
            dsimp only [S, leadingSubmatrix, Matrix.of_apply, testMat]
            simp only [Fin.val_castLE]
            split_ifs <;> first | rfl | omega
      have hS'det : S'.det = ∏ a : Fin (j.1 + 1), S' a a :=
        Matrix.det_of_isLowerTriangular S' fun a b hab => hS'tri a b hab
      have hS'diag : (∏ a : Fin (j.1 + 1), S' a a) =
          (∏ i : Fin k, z ⟨i.1, Nat.lt_trans i.isLt (Nat.lt_trans (Nat.lt_succ_self k) hk)⟩) * w *
          (∏ i : Fin (j.1 + 1), if k + 1 < i.1 then z ⟨i.1, Nat.lt_of_lt_of_le i.isLt j.isLt⟩ else 1) := by
        have hdiag_val : ∀ a : Fin (j.1 + 1), S' a a =
            if a.1 = k then 1
            else if a.1 = k + 1 then w
            else z ⟨a.1, Nat.lt_of_lt_of_le a.isLt j.isLt⟩ := by
          intro a
          dsimp only [S', Matrix.submatrix_apply, id_eq]
          by_cases ha0 : a = k0
          · subst ha0
            rw [Equiv.swap_apply_left]
            dsimp only [S, leadingSubmatrix, Matrix.of_apply]
            rw [testMat_apply_k_succ k hk z t w (by simp [k1]), if_pos rfl]
            simp [k0]
          · by_cases ha1 : a = k1
            · subst ha1
              rw [Equiv.swap_apply_right]
              dsimp only [S, leadingSubmatrix, Matrix.of_apply]
              rw [testMat_apply_k k hk z t w rfl (by simp [k1]), if_pos (by simp [k1])]
              simp [k1]
            · rw [Equiv.swap_apply_of_ne_of_ne ha0 ha1]
              have ha1' : a.1 ≠ k := fun h => ha0 (Fin.ext h)
              have ha2' : a.1 ≠ k + 1 := fun h => ha1 (Fin.ext h)
              dsimp only [S, leadingSubmatrix, Matrix.of_apply, testMat]
              simp only [Fin.val_castLE]
              split_ifs <;> first | rfl | omega
        simp_rw [hdiag_val]
        let f₁ : Fin (j.1 + 1) → ℂ := fun a =>
          if a.1 < k then z ⟨a.1, Nat.lt_of_lt_of_le a.isLt j.isLt⟩ else 1
        let f₂ : Fin (j.1 + 1) → ℂ := fun a =>
          if a.1 = k + 1 then w else 1
        let f₃ : Fin (j.1 + 1) → ℂ := fun a =>
          if k + 1 < a.1 then z ⟨a.1, Nat.lt_of_lt_of_le a.isLt j.isLt⟩ else 1
        have hpt : ∀ a : Fin (j.1 + 1),
            (if a.1 = k then (1 : ℂ) else if a.1 = k + 1 then w else
              z ⟨a.1, Nat.lt_of_lt_of_le a.isLt j.isLt⟩) = f₁ a * f₂ a * f₃ a := by
          intro a
          dsimp only [f₁, f₂, f₃]
          split_ifs <;> first | (simp; done) | omega
        simp_rw [hpt, Finset.prod_mul_distrib]
        congr 1
        congr 1
        · dsimp only [f₁]
          rw [← prod_castLE_eq (by omega : k ≤ j.1 + 1)
            (fun a : Fin (j.1 + 1) => z ⟨a.1, Nat.lt_of_lt_of_le a.isLt j.isLt⟩)]
          rfl
        · rw [Finset.prod_eq_single k1]
          · simp [f₂, k1]
          · intro a _ ha
            have ha' : a.1 ≠ k + 1 := fun h => ha (Fin.ext h)
            simp [f₂, ha']
          · intro hk1; exact absurd (Finset.mem_univ k1) hk1
      rw [hS'det, hS'diag, hsign] at hperm
      simp only [Units.val_neg, Units.val_one, Int.cast_neg, Int.cast_one, neg_one_mul] at hperm
      calc
        S.det = - -S.det := (neg_neg _).symm
        _ = -((∏ i : Fin k, z ⟨i.1, Nat.lt_trans i.isLt (Nat.lt_trans (Nat.lt_succ_self k) hk)⟩) *
              w * (∏ i : Fin (j.1 + 1), if k + 1 < i.1 then z ⟨i.1, Nat.lt_of_lt_of_le i.isLt j.isLt⟩ else 1)) := by
            rw [← hperm]
        _ = -(∏ i : Fin k, z ⟨i.1, Nat.lt_trans i.isLt (Nat.lt_trans (Nat.lt_succ_self k) hk)⟩) * w *
              (∏ i : Fin (j.1 + 1), if k + 1 < i.1 then z ⟨i.1, Nat.lt_of_lt_of_le i.isLt j.isLt⟩ else 1) := by
            ring

private lemma testMat_minorRatio {n m : ℕ} (k : ℕ) (hk : k + 1 < min n m)
    (z : Fin (min n m) → ℂ) (hz : ∀ i, z i ≠ 0) (t w : ℂ) (ht : t ≠ 0) (hw : w ≠ 0)
    (i : Fin (min n m)) :
    minorRatio (testMat k hk z t w) i =
      if i.1 = k then t else if i.1 = k + 1 then -w / t else z i := by
  rcases i with ⟨iv, hiv⟩
  by_cases hik : iv = k
  · rw [if_pos hik]
    subst hik
    cases iv with
    | zero =>
      simp only [minorRatio, ↓reduceDIte]
      rw [testMat_det 0 hk z t w ⟨0, hiv⟩]
      simp
    | succ k' =>
      rw [minorRatio_succ (testMat (k' + 1) hk z t w) k' hiv,
        testMat_det (k' + 1) hk z t w ⟨k' + 1, hiv⟩,
        testMat_det (k' + 1) hk z t w ⟨k', Nat.lt_of_succ_lt hiv⟩]
      have hk1 : ¬ k' + 1 < k' + 1 := Nat.lt_irrefl _
      simp only [Fin.val_mk, hk1, ↓reduceIte]
      have hne0 : (∏ i : Fin (k' + 1), z ⟨i.1, Nat.lt_trans i.isLt (Nat.lt_trans (Nat.lt_succ_self (k' + 1)) hk)⟩) ≠ 0 :=
        Finset.prod_ne_zero_iff.mpr fun r _ => hz _
      have heq_prod : (∏ i : Fin (k' + 1), z ⟨i.1, Nat.lt_of_lt_of_le i.isLt (Nat.lt_of_succ_lt hiv)⟩) =
          ∏ i : Fin (k' + 1), z ⟨i.1, Nat.lt_trans i.isLt (Nat.lt_trans (Nat.lt_succ_self (k' + 1)) hk)⟩ := rfl
      rw [if_pos (Nat.lt_succ_self k'), heq_prod, mul_div_cancel_left₀ _ hne0]
  · rw [if_neg hik]
    by_cases hik1 : iv = k + 1
    · rw [if_pos hik1]
      subst hik1
      rw [minorRatio_succ (testMat k hk z t w) k hiv,
        testMat_det k hk z t w ⟨k + 1, hiv⟩, testMat_det k hk z t w ⟨k, Nat.lt_of_succ_lt hiv⟩]
      have hk1 : ¬ k + 1 < k := by omega
      have hk2 : k + 1 ≠ k := by omega
      have hk3 : ¬ k < k := Nat.lt_irrefl k
      simp only [Fin.val_mk, hk1, hk2, hk3, ↓reduceIte]
      have htail : (∏ i : Fin (k + 1 + 1), if k + 1 < i.1 then
          z ⟨i.1, Nat.lt_of_lt_of_le i.isLt hiv⟩ else 1) = 1 :=
        Finset.prod_eq_one fun r _ => by simp [Nat.not_lt.mpr (Nat.lt_succ_iff.mp r.isLt)]
      rw [htail, mul_one]
      have hne0 : (∏ i : Fin k, z ⟨i.1, Nat.lt_trans i.isLt (Nat.lt_trans (Nat.lt_succ_self k) hk)⟩) ≠ 0 :=
        Finset.prod_ne_zero_iff.mpr fun r _ => hz _
      field_simp [hne0, ht]
    · rw [if_neg hik1]
      rcases lt_trichotomy iv k with hlt | h_eq | hgt
      · cases iv with
        | zero =>
          simp only [minorRatio, ↓reduceDIte]
          rw [testMat_det k hk z t w ⟨0, hiv⟩, if_pos hlt]
          simp
        | succ iv' =>
          rw [minorRatio_succ (testMat k hk z t w) iv' hiv,
            testMat_det k hk z t w ⟨iv' + 1, hiv⟩,
            testMat_det k hk z t w ⟨iv', Nat.lt_of_succ_lt hiv⟩]
          rw [if_pos hlt, if_pos (Nat.lt_of_succ_lt hlt)]
          rw [Fin.prod_univ_castSucc]
          have hne0 : (∏ i : Fin (iv' + 1), z ⟨i.1, Nat.lt_of_lt_of_le i.isLt (Nat.lt_of_succ_lt hiv)⟩) ≠ 0 :=
            Finset.prod_ne_zero_iff.mpr fun r _ => hz _
          have heq_prod : (∏ i : Fin (iv' + 1), z ⟨(Fin.castSucc i).1,
              Nat.lt_of_lt_of_le (Fin.castSucc i).isLt hiv⟩) =
              ∏ i : Fin (iv' + 1), z ⟨i.1, Nat.lt_of_lt_of_le i.isLt (Nat.lt_of_succ_lt hiv)⟩ := rfl
          have hlast : z ⟨(Fin.last (⟨iv' + 1, hiv⟩ : Fin (min n m)).1).1,
              Nat.lt_of_lt_of_le (Fin.last (⟨iv' + 1, hiv⟩ : Fin (min n m)).1).isLt hiv⟩ =
              z ⟨iv' + 1, hiv⟩ := by
            congr 1
          rw [heq_prod, hlast, mul_div_cancel_left₀ _ hne0]
      · exact absurd h_eq hik
      · have hgt1 : k + 1 < iv := by omega
        obtain ⟨iv', rfl⟩ : ∃ iv', iv = iv' + 1 := ⟨iv - 1, by omega⟩
        rw [minorRatio_succ (testMat k hk z t w) iv' hiv,
          testMat_det k hk z t w ⟨iv' + 1, hiv⟩,
          testMat_det k hk z t w ⟨iv', Nat.lt_of_succ_lt hiv⟩]
        by_cases hiv'_eq : iv' = k + 1
        · subst hiv'_eq
          have hk1 : ¬ k + 1 + 1 < k := by omega
          have hk2 : k + 1 + 1 ≠ k := by omega
          have hk3 : ¬ k + 1 < k := by omega
          have hk4 : k + 1 ≠ k := by omega
          simp only [Fin.val_mk, hk1, hk2, hk3, hk4, ↓reduceIte]
          have h1 : (∏ i : Fin (k + 1 + 1), if k + 1 < i.1 then
              z ⟨i.1, Nat.lt_of_lt_of_le i.isLt (Nat.lt_of_succ_lt hiv)⟩ else 1) = 1 :=
            Finset.prod_eq_one fun r _ => by simp [Nat.not_lt.mpr (Nat.lt_succ_iff.mp r.isLt)]
          have h2 : (∏ i : Fin (k + 1 + 1 + 1), if k + 1 < i.1 then
              z ⟨i.1, Nat.lt_of_lt_of_le i.isLt hiv⟩ else 1) = z ⟨k + 2, hiv⟩ := by
            rw [Fin.prod_univ_castSucc]
            have hleft : (∏ x : Fin (k + 1 + 1), if k + 1 < (Fin.castSucc x).1 then
                z ⟨(Fin.castSucc x).1, Nat.lt_of_lt_of_le (Fin.castSucc x).isLt hiv⟩ else 1) = 1 :=
              Finset.prod_eq_one fun r _ => by simp [Nat.not_lt.mpr (Nat.lt_succ_iff.mp r.isLt)]
            rw [hleft, one_mul]
            simp
          rw [h1, h2, mul_one]
          have hne_pre : (-(∏ i : Fin k, z ⟨i.1, Nat.lt_trans i.isLt (Nat.lt_trans (Nat.lt_succ_self k) hk)⟩) * w) ≠ 0 :=
            mul_ne_zero (neg_ne_zero.mpr (Finset.prod_ne_zero_iff.mpr fun r _ => hz _)) hw
          rw [mul_div_cancel_left₀ _ hne_pre]
        · have hiv'_gt : k + 1 < iv' := by omega
          have hk1 : ¬ iv' + 1 < k := by omega
          have hk2 : iv' + 1 ≠ k := by omega
          have hk3 : ¬ iv' < k := by omega
          have hk4 : iv' ≠ k := by omega
          simp only [Fin.val_mk, hk1, hk2, hk3, hk4, ↓reduceIte]
          rw [Fin.prod_univ_castSucc]
          have hcast : (∏ x : Fin (iv' + 1), if k + 1 < (Fin.castSucc x).1 then
              z ⟨(Fin.castSucc x).1, Nat.lt_of_lt_of_le (Fin.castSucc x).isLt hiv⟩ else 1) =
              ∏ i : Fin (iv' + 1), if k + 1 < i.1 then
                z ⟨i.1, Nat.lt_of_lt_of_le i.isLt (Nat.lt_of_succ_lt hiv)⟩ else 1 := rfl
          have hlast : (if k + 1 < (Fin.last (iv' + 1)).1 then
              z ⟨(Fin.last (iv' + 1)).1, Nat.lt_of_lt_of_le (Fin.last (iv' + 1)).isLt hiv⟩ else 1) =
              z ⟨iv' + 1, hiv⟩ := by
            rw [if_pos (by simp; omega)]
            congr 1
          rw [hcast, hlast]
          have hne_pre : (-(∏ i : Fin k, z ⟨i.1, Nat.lt_trans i.isLt (Nat.lt_trans (Nat.lt_succ_self k) hk)⟩) * w) ≠ 0 :=
            mul_ne_zero (neg_ne_zero.mpr (Finset.prod_ne_zero_iff.mpr fun r _ => hz _)) hw
          have hne_tail : (∏ i : Fin (iv' + 1), if k + 1 < i.1 then
              z ⟨i.1, Nat.lt_of_lt_of_le i.isLt (Nat.lt_of_succ_lt hiv)⟩ else 1) ≠ 0 := by
            refine Finset.prod_ne_zero_iff.mpr fun r _ => ?_
            split_ifs
            · exact hz _
            · exact one_ne_zero
          rw [← mul_assoc]
          exact mul_div_cancel_left₀ _ (mul_ne_zero hne_pre hne_tail)

private lemma diagPoly_support_mono {n m : ℕ} {P : MatPoly n m}
    (hP : IsUnipotentInvariant (actTrans n m) P)
    {e : Fin (min n m) →₀ ℕ} (he : e ∈ (diagPoly P).support)
    {k : ℕ} (hk : k + 1 < min n m) :
    e ⟨k + 1, hk⟩ ≤ e ⟨k, Nat.lt_of_succ_lt hk⟩ := by
  let r := min n m
  let Q := diagPoly P
  let k₀ : Fin r := ⟨k, Nat.lt_of_succ_lt hk⟩
  let k₁ : Fin r := ⟨k + 1, hk⟩
  let N : ℕ := Q.support.sup (fun e' => e' k₁)
  let V := MvPolynomial (Fin r ⊕ Fin 2) ℂ
  let zV : Fin r → V := fun i => X (Sum.inl i)
  let tV : V := X (Sum.inr 0)
  let wV : V := X (Sum.inr 1)
  let Mpoly : Fin n × Fin m → V := fun p =>
    if p.1.1 = k ∧ p.2.1 = k then tV
    else if p.1.1 = k ∧ p.2.1 = k + 1 then wV
    else if p.1.1 = k + 1 ∧ p.2.1 = k then 1
    else if p.1.1 = k + 1 ∧ p.2.1 = k + 1 then 0
    else if h : p.1.1 = p.2.1 then zV ⟨p.1.1, lt_min p.1.isLt (h ▸ p.2.isLt)⟩
    else 0
  let LHS : V := tV ^ N * MvPolynomial.aeval Mpoly P
  let RHS : V := ∑ e' ∈ Q.support,
    C (Q.coeff e' * (-1) ^ e' k₁) *
      (∏ i ∈ (Finset.univ.erase k₀).erase k₁, zV i ^ e' i) *
      wV ^ e' k₁ * tV ^ (N + e' k₀ - e' k₁)
  have heq_eval : ∀ x : (Fin r ⊕ Fin 2) → ℂ, (∀ a, x a ≠ 0) →
      MvPolynomial.eval x LHS = MvPolynomial.eval x RHS := by
    intro x hx
    let z : Fin r → ℂ := fun i => x (Sum.inl i)
    let t : ℂ := x (Sum.inr 0)
    let w : ℂ := x (Sum.inr 1)
    have hz : ∀ i, z i ≠ 0 := fun i => hx (Sum.inl i)
    have ht : t ≠ 0 := hx (Sum.inr 0)
    have hw : w ≠ 0 := hx (Sum.inr 1)
    have hM_nz : ∀ j : Fin r, (leadingSubmatrix (testMat k hk z t w) j).det ≠ 0 := by
      intro j
      rw [testMat_det k hk z t w j]
      split_ifs
      · exact Finset.prod_ne_zero_iff.mpr fun r _ => hz _
      · exact mul_ne_zero (Finset.prod_ne_zero_iff.mpr fun r _ => hz _) ht
      · refine mul_ne_zero (mul_ne_zero (neg_ne_zero.mpr (Finset.prod_ne_zero_iff.mpr fun r _ => hz _)) hw)
          (Finset.prod_ne_zero_iff.mpr fun r _ => ?_)
        split_ifs
        · exact hz _
        · exact one_ne_zero
    have hLHS : MvPolynomial.eval x LHS = t ^ N * evalMat (testMat k hk z t w) P := by
      simp only [LHS, map_mul, map_pow, eval_X, tV]
      congr 1
      change (MvPolynomial.aeval x) (MvPolynomial.aeval Mpoly P) = evalMat (testMat k hk z t w) P
      rw [← AlgHom.comp_apply]
      have hcomp : (MvPolynomial.aeval x).comp (MvPolynomial.aeval Mpoly) =
          evalMatAlgHom (testMat k hk z t w) := by
        apply MvPolynomial.algHom_ext
        intro p
        rcases p with ⟨i, j⟩
        simp only [AlgHom.comp_apply, aeval_X, evalMatAlgHom_apply, evalMat_X, Mpoly, testMat,
          Matrix.of_apply, zV, tV, wV]
        split_ifs <;> simp [z, t, w]
      exact congrArg (fun φ => φ P) hcomp
    rw [hLHS, evalMat_eq_eval_diagPoly hP (testMat k hk z t w) hM_nz]
    rw [MvPolynomial.eval_eq']
    simp_rw [testMat_minorRatio k hk z hz t w ht hw]
    rw [Finset.mul_sum]
    simp only [RHS, map_sum, map_mul, map_prod, map_pow, eval_X, eval_C, zV, tV, wV]
    refine Finset.sum_congr rfl fun e' he' => ?_
    have hk01 : k₀ ≠ k₁ := by simp [k₀, k₁, Fin.ext_iff]
    have hleN : e' k₁ ≤ N := Finset.le_sup (f := fun e'' => e'' k₁) he'
    have hprod_split : (∏ i : Fin r, (if i.1 = k then t else if i.1 = k + 1 then -w / t else z i) ^ e' i) =
        (∏ i ∈ (Finset.univ.erase k₀).erase k₁, z i ^ e' i) * t ^ e' k₀ * (-w / t) ^ e' k₁ := by
      rw [← Finset.prod_erase_mul _ _ (Finset.mem_univ k₁)]
      rw [← Finset.prod_erase_mul _ _ (Finset.mem_erase.mpr ⟨hk01, Finset.mem_univ k₀⟩)]
      have h1 : (∏ i ∈ (Finset.univ.erase k₁).erase k₀,
          (if i.1 = k then t else if i.1 = k + 1 then -w / t else z i) ^ e' i) =
          ∏ i ∈ (Finset.univ.erase k₀).erase k₁, z i ^ e' i := by
        rw [Finset.erase_right_comm]
        refine Finset.prod_congr rfl fun i hi => ?_
        have hne0 : i ≠ k₀ := (Finset.mem_erase.mp (Finset.mem_erase.mp hi).2).1
        have hne1 : i ≠ k₁ := (Finset.mem_erase.mp hi).1
        have hi0 : i.1 ≠ k := fun h => hne0 (Fin.ext h)
        have hi1 : i.1 ≠ k + 1 := fun h => hne1 (Fin.ext h)
        simp [hi0, hi1]
      rw [h1]
      have hk0v : (if k₀.1 = k then t else if k₀.1 = k + 1 then -w / t else z k₀) = t := by
        simp [k₀]
      have hk1v : (if k₁.1 = k then t else if k₁.1 = k + 1 then -w / t else z k₁) = -w / t := by
        simp [k₁]
      rw [hk0v, hk1v]
    rw [hprod_split]
    have hdiv_pow : t ^ N * ((-w / t) ^ e' k₁) = (-1) ^ e' k₁ * w ^ e' k₁ * t ^ (N - e' k₁) := by
      rw [show -w / t = (-1) * w / t by ring, div_pow, mul_pow]
      have hsub : t ^ N / t ^ e' k₁ = t ^ (N - e' k₁) := by
        rw [pow_sub₀ t ht hleN, div_eq_mul_inv]
      calc
        t ^ N * ((-1) ^ e' k₁ * w ^ e' k₁ / t ^ e' k₁) =
            (-1) ^ e' k₁ * w ^ e' k₁ * (t ^ N / t ^ e' k₁) := by ring
        _ = (-1) ^ e' k₁ * w ^ e' k₁ * t ^ (N - e' k₁) := by rw [hsub]
    have hexp_add : t ^ (N + e' k₀ - e' k₁) = t ^ e' k₀ * t ^ (N - e' k₁) := by
      rw [← pow_add]
      congr 1
      omega
    calc
      t ^ N * (Q.coeff e' * ((∏ i ∈ (Finset.univ.erase k₀).erase k₁, z i ^ e' i) * t ^ e' k₀ * (-w / t) ^ e' k₁))
          = Q.coeff e' * (∏ i ∈ (Finset.univ.erase k₀).erase k₁, z i ^ e' i) * t ^ e' k₀ *
              (t ^ N * (-w / t) ^ e' k₁) := by ring
      _ = Q.coeff e' * (-1) ^ e' k₁ * (∏ i ∈ (Finset.univ.erase k₀).erase k₁, z i ^ e' i) *
            w ^ e' k₁ * (t ^ e' k₀ * t ^ (N - e' k₁)) := by rw [hdiv_pow]; ring
      _ = Q.coeff e' * (-1) ^ e' k₁ * (∏ i ∈ (Finset.univ.erase k₀).erase k₁, z i ^ e' i) *
            w ^ e' k₁ * t ^ (N + e' k₀ - e' k₁) := by rw [← hexp_add]
  have hpoly_eq : LHS = RHS := sub_eq_zero.mp (mvpoly_zero_of_nonzero_eval fun x hx => by
    rw [map_sub, heq_eval x hx, sub_self])
  let expOf (e' : Fin r →₀ ℕ) : (Fin r ⊕ Fin 2) →₀ ℕ :=
    (∑ i ∈ (Finset.univ.erase k₀).erase k₁, Finsupp.single (Sum.inl i) (e' i)) +
      Finsupp.single (Sum.inr 0) (N + e' k₀ - e' k₁) +
      Finsupp.single (Sum.inr 1) (e' k₁)
  have hexp_term : ∀ e' : Fin r →₀ ℕ,
      C (Q.coeff e' * (-1) ^ e' k₁) *
        (∏ i ∈ (Finset.univ.erase k₀).erase k₁, zV i ^ e' i) *
        wV ^ e' k₁ * tV ^ (N + e' k₀ - e' k₁) =
      MvPolynomial.monomial (expOf e') (Q.coeff e' * (-1) ^ e' k₁) := by
    intro e'
    have hprod_mon : (∏ i ∈ (Finset.univ.erase k₀).erase k₁,
        MvPolynomial.monomial (Finsupp.single (Sum.inl i : Fin r ⊕ Fin 2) (e' i)) (1 : ℂ)) =
        MvPolynomial.monomial (∑ i ∈ (Finset.univ.erase k₀).erase k₁,
          Finsupp.single (Sum.inl i : Fin r ⊕ Fin 2) (e' i)) 1 := by
      induction ((Finset.univ.erase k₀).erase k₁) using Finset.induction with
      | empty => simp [MvPolynomial.monomial_zero']
      | insert a s has ih =>
        rw [Finset.prod_insert has, Finset.sum_insert has, ih, MvPolynomial.monomial_mul, mul_one]
    dsimp only [V, expOf, zV, tV, wV]
    simp only [MvPolynomial.X_pow_eq_monomial]
    rw [hprod_mon]
    simp only [MvPolynomial.C_mul_monomial, MvPolynomial.monomial_mul, mul_one]
    rw [add_right_comm]
  have hexp_inj : ∀ e' ∈ Q.support, expOf e' = expOf e → e' = e := by
    intro e' he' hmeq
    ext i
    by_cases hi1 : i = k₁
    · subst hi1
      have h1 := congrArg (fun f : (Fin r ⊕ Fin 2) →₀ ℕ => f (Sum.inr 1)) hmeq
      simp only [expOf, Finsupp.coe_add, Pi.add_apply, Finsupp.single_apply,
        Finsupp.finsetSum_apply] at h1
      have hzero : (∑ j ∈ (Finset.univ.erase k₀).erase k₁,
          Finsupp.single (Sum.inl j) (e' j) (Sum.inr 1)) = 0 :=
        Finset.sum_eq_zero fun j _ => by simp
      have hzero2 : (∑ j ∈ (Finset.univ.erase k₀).erase k₁,
          Finsupp.single (Sum.inl j) (e j) (Sum.inr 1)) = 0 :=
        Finset.sum_eq_zero fun j _ => by simp
      simpa [hzero, hzero2] using h1
    · by_cases hi0 : i = k₀
      · subst hi0
        have hk1_eq : e' k₁ = e k₁ := by
          have h1 := congrArg (fun f : (Fin r ⊕ Fin 2) →₀ ℕ => f (Sum.inr 1)) hmeq
          simp only [expOf, Finsupp.coe_add, Pi.add_apply, Finsupp.single_apply,
            Finsupp.finsetSum_apply] at h1
          have hzero : (∑ j ∈ (Finset.univ.erase k₀).erase k₁,
              Finsupp.single (Sum.inl j) (e' j) (Sum.inr 1)) = 0 :=
            Finset.sum_eq_zero fun j _ => by simp
          have hzero2 : (∑ j ∈ (Finset.univ.erase k₀).erase k₁,
              Finsupp.single (Sum.inl j) (e j) (Sum.inr 1)) = 0 :=
            Finset.sum_eq_zero fun j _ => by simp
          simpa [hzero, hzero2] using h1
        have h0 := congrArg (fun f : (Fin r ⊕ Fin 2) →₀ ℕ => f (Sum.inr 0)) hmeq
        simp only [expOf, Finsupp.coe_add, Pi.add_apply, Finsupp.single_apply,
          Finsupp.finsetSum_apply] at h0
        have hzero : (∑ j ∈ (Finset.univ.erase k₀).erase k₁,
            Finsupp.single (Sum.inl j) (e' j) (Sum.inr 0)) = 0 :=
          Finset.sum_eq_zero fun j _ => by simp
        have hzero2 : (∑ j ∈ (Finset.univ.erase k₀).erase k₁,
            Finsupp.single (Sum.inl j) (e j) (Sum.inr 0)) = 0 :=
          Finset.sum_eq_zero fun j _ => by simp
        have hdiff : N + e' k₀ - e' k₁ = N + e k₀ - e k₁ := by
          simpa [hzero, hzero2] using h0
        have hle1 : e' k₁ ≤ N := Finset.le_sup (f := fun e'' => e'' k₁) he'
        have hle2 : e k₁ ≤ N := Finset.le_sup (f := fun e'' => e'' k₁) he
        omega
      · have himem : i ∈ (Finset.univ.erase k₀).erase k₁ :=
          Finset.mem_erase.mpr ⟨hi1, Finset.mem_erase.mpr ⟨hi0, Finset.mem_univ i⟩⟩
        have h2 := congrArg (fun f : (Fin r ⊕ Fin 2) →₀ ℕ => f (Sum.inl i)) hmeq
        simp only [expOf, Finsupp.coe_add, Pi.add_apply, Finsupp.single_apply,
          Finsupp.finsetSum_apply] at h2
        have hs1 : (∑ j ∈ (Finset.univ.erase k₀).erase k₁,
            if Sum.inl j = (Sum.inl i : Fin r ⊕ Fin 2) then e' j else 0) = e' i := by
          rw [Finset.sum_eq_single i]
          · simp
          · intro j _ hji; simp [hji]
          · intro hi; exact absurd himem hi
        have hs2 : (∑ j ∈ (Finset.univ.erase k₀).erase k₁,
            if Sum.inl j = (Sum.inl i : Fin r ⊕ Fin 2) then e j else 0) = e i := by
          rw [Finset.sum_eq_single i]
          · simp
          · intro j _ hji; simp [hji]
          · intro hi; exact absurd himem hi
        simpa [hs1, hs2, hi1, hi0] using h2
  have hcoeff_RHS : RHS.coeff (expOf e) = Q.coeff e * (-1) ^ e k₁ := by
    have hRHS_eq : RHS = ∑ e' ∈ Q.support,
        MvPolynomial.monomial (expOf e') (Q.coeff e' * (-1) ^ e' k₁) := by
      dsimp only [RHS, V]
      exact Finset.sum_congr rfl fun e' _ => hexp_term e'
    rw [hRHS_eq, MvPolynomial.coeff_sum]
    simp_rw [MvPolynomial.coeff_monomial]
    rw [Finset.sum_eq_single e]
    · rw [if_pos rfl]
    · intro e' he' he'e
      rw [if_neg]
      intro heq
      exact he'e (hexp_inj e' he' heq)
    · intro hno; exact absurd he hno
  have hcoeff_ne : LHS.coeff (expOf e) ≠ 0 := by
    rw [hpoly_eq, hcoeff_RHS]
    exact mul_ne_zero (MvPolynomial.mem_support_iff.mp he) (pow_ne_zero _ (by norm_num))
  have hmem_LHS : expOf e ∈ LHS.support := MvPolynomial.mem_support_iff.mpr hcoeff_ne
  have hLHS_deg : N ≤ expOf e (Sum.inr 0) :=
    mem_support_X_pow_mul (Sum.inr 0) N (MvPolynomial.aeval Mpoly P) hmem_LHS
  have hval : expOf e (Sum.inr 0) = N + e k₀ - e k₁ := by
    simp only [expOf, Finsupp.coe_add, Pi.add_apply, Finsupp.single_apply,
      Finsupp.finsetSum_apply]
    have hzero : (∑ j ∈ (Finset.univ.erase k₀).erase k₁,
        Finsupp.single (Sum.inl j) (e j) (Sum.inr 0)) = 0 :=
      Finset.sum_eq_zero fun j _ => by simp
    simp
  rw [hval] at hLHS_deg
  have hleN : e k₁ ≤ N := Finset.le_sup (f := fun e'' => e'' k₁) he
  change e k₁ ≤ e k₀
  omega

private def minorExps {r : ℕ} (e : Fin r →₀ ℕ) (i : Fin r) : ℕ :=
  e i - if h : i.1 + 1 < r then e ⟨i.1 + 1, h⟩ else 0

private lemma minorExps_sum {r : ℕ} (e : Fin r →₀ ℕ)
    (hmono : ∀ k : ℕ, ∀ hk : k + 1 < r, e ⟨k + 1, hk⟩ ≤ e ⟨k, Nat.lt_of_succ_lt hk⟩)
    (i : Fin r) :
    (∑ k : Fin r, if i.1 ≤ k.1 then minorExps e k else 0) = e i := by
  rcases i with ⟨iv, hiv⟩
  have hind : ∀ d : ℕ, ∀ j : ℕ, ∀ hj : j < r, r - j = d →
      (∑ k : Fin r, if j ≤ k.1 then minorExps e k else 0) = e ⟨j, hj⟩ := by
    intro d
    induction d with
    | zero => intro j hj h0; omega
    | succ d' ih =>
      intro j hj hd
      by_cases hj1 : j + 1 < r
      · have ihj := ih (j + 1) hj1 (by omega)
        rw [← Finset.add_sum_erase _ _ (Finset.mem_univ (⟨j, hj⟩ : Fin r))]
        simp only [le_refl, ↓reduceIte]
        have htail : (∑ k ∈ Finset.univ.erase (⟨j, hj⟩ : Fin r),
            if j ≤ k.1 then minorExps e k else 0) =
            ∑ k : Fin r, if j + 1 ≤ k.1 then minorExps e k else 0 := by
          symm
          rw [← Finset.add_sum_erase (f := fun k : Fin r => if j + 1 ≤ k.1 then minorExps e k else 0)
            Finset.univ (Finset.mem_univ (⟨j, hj⟩ : Fin r))]
          have h0 : (if j + 1 ≤ (⟨j, hj⟩ : Fin r).1 then minorExps e ⟨j, hj⟩ else 0) = 0 := by
            simp
          rw [h0, zero_add]
          refine Finset.sum_congr rfl fun k hk => ?_
          have hne : k.1 ≠ j := fun h => (Finset.mem_erase.mp hk).1 (Fin.ext h)
          by_cases hle : j ≤ k.1
          · have hle1 : j + 1 ≤ k.1 := by omega
            simp [hle, hle1]
          · have hle1 : ¬ j + 1 ≤ k.1 := by omega
            simp [hle, hle1]
        rw [htail, ihj]
        simp only [minorExps, hj1, ↓reduceDIte]
        have hle := hmono j hj1
        omega
      · rw [Finset.sum_eq_single (⟨j, hj⟩ : Fin r)]
        · simp [minorExps, hj1]
        · intro k _ hk
          have hkne : k.1 ≠ j := fun h => hk (Fin.ext h)
          have hklt : ¬ j ≤ k.1 := by have := k.isLt; omega
          simp [hklt]
        · intro hmem; exact absurd (Finset.mem_univ _) hmem
  exact hind (r - iv) iv hiv rfl

private lemma prod_minorRatio_telescoping {n m : ℕ} (M : Matrix (Fin n) (Fin m) ℂ)
    (hM : ∀ k : Fin (min n m), (leadingSubmatrix M k).det ≠ 0)
    (e : Fin (min n m) →₀ ℕ)
    (hmono : ∀ k : ℕ, ∀ hk : k + 1 < min n m, e ⟨k + 1, hk⟩ ≤ e ⟨k, Nat.lt_of_succ_lt hk⟩) :
    (∏ k : Fin (min n m), (leadingSubmatrix M k).det ^ minorExps e k) =
      ∏ i : Fin (min n m), minorRatio M i ^ e i := by
  have h1 : ∀ k : Fin (min n m),
      (leadingSubmatrix M k).det ^ minorExps e k =
      ∏ i : Fin (min n m), if i.1 ≤ k.1 then minorRatio M i ^ minorExps e k else 1 := by
    intro k
    rw [← minorRatio_prod M hM k, ← Finset.prod_pow]
    have hprod_eq : (∏ i : Fin (k.1 + 1),
        minorRatio M ⟨i.1, Nat.lt_of_lt_of_le i.isLt k.isLt⟩ ^ minorExps e k) =
        ∏ i : Fin (k.1 + 1),
          (fun x : Fin (min n m) => minorRatio M x ^ minorExps e k) (Fin.castLE k.isLt i) := rfl
    rw [hprod_eq, prod_castLE_eq k.isLt (fun i => minorRatio M i ^ minorExps e k)]
    refine Finset.prod_congr rfl fun i _ => ?_
    simp
  simp_rw [h1]
  rw [Finset.prod_comm]
  refine Finset.prod_congr rfl fun i _ => ?_
  have hpow : ∀ s : Finset (Fin (min n m)),
      (∏ k ∈ s, if i.1 ≤ k.1 then minorRatio M i ^ minorExps e k else 1) =
      minorRatio M i ^ (∑ k ∈ s, if i.1 ≤ k.1 then minorExps e k else 0) := by
    intro s
    classical
    induction s using Finset.induction with
    | empty => simp
    | insert a s has ih =>
      rw [Finset.prod_insert has, Finset.sum_insert has, ih, pow_add]
      by_cases hia : i.1 ≤ a.1 <;> simp [hia]
  rw [hpow, minorExps_sum e hmono i]

private lemma unipotent_eq_sum_minors {n m : ℕ} {P : MatPoly n m}
    (hP : IsUnipotentInvariant (actTrans n m) P) :
    P = ∑ e ∈ (diagPoly P).support,
      C ((diagPoly P).coeff e) * ∏ k : Fin (min n m), leadingMinor n m k ^ minorExps e k := by
  let r := min n m
  let Q := diagPoly P
  let P' : MatPoly n m :=
    ∑ e ∈ Q.support, C (Q.coeff e) * ∏ k : Fin r, leadingMinor n m k ^ minorExps e k
  let D_all : MatPoly n m := ∏ k : Fin r, leadingMinor n m k
  have hD_prod : D_all * (P - P') = 0 := by
    apply evalMat_inj
    intro M
    rw [evalMat_mul, evalMat_sub, evalMat_zero]
    by_cases hM : ∀ k : Fin r, (leadingSubmatrix M k).det ≠ 0
    · have hP'_eval : evalMat M P' = MvPolynomial.eval (minorRatio M) Q := by
        simp only [P', evalMat_sum, evalMat_mul, evalMat_C, evalMat_prod, evalMat_pow,
          evalMat_leadingMinor]
        rw [MvPolynomial.eval_eq']
        refine Finset.sum_congr rfl fun e he => ?_
        congr 1
        exact prod_minorRatio_telescoping M hM e fun k hk =>
          diagPoly_support_mono hP he hk
      rw [evalMat_eq_eval_diagPoly hP M hM, hP'_eval, sub_self, mul_zero]
    · push Not at hM
      obtain ⟨k, hk⟩ := hM
      have hD0 : evalMat M D_all = 0 := by
        simp only [D_all, evalMat_prod, evalMat_leadingMinor]
        exact Finset.prod_eq_zero (Finset.mem_univ k) hk
      rw [hD0, zero_mul]
  have hD_ne : D_all ≠ 0 := by
    intro h0
    have hev := congrArg (evalMat (Matrix.of fun i j => if i.1 = j.1 then (1 : ℂ) else 0)) h0
    rw [evalMat_prod, evalMat_zero] at hev
    have h1 : (∏ k : Fin r, evalMat (Matrix.of fun i j => if i.1 = j.1 then (1 : ℂ) else 0)
        (leadingMinor n m k)) = 1 := by
      refine Finset.prod_eq_one fun k _ => ?_
      rw [evalMat_leadingMinor]
      have hsub : leadingSubmatrix (Matrix.of fun i j => if i.1 = j.1 then (1 : ℂ) else 0) k = 1 := by
        ext i j; simp [leadingSubmatrix, Matrix.one_apply, Fin.ext_iff]
      rw [hsub, Matrix.det_one]
    rw [h1] at hev
    exact one_ne_zero hev
  exact sub_eq_zero.mp ((mul_eq_zero.mp hD_prod).resolve_left hD_ne)

private lemma unipotent_imp_adjoin_actTrans {n m : ℕ} {P : MatPoly n m}
    (hP : IsUnipotentInvariant (actTrans n m) P) :
    P ∈ Algebra.adjoin ℂ (Set.range (leadingMinor n m)) := by
  rw [unipotent_eq_sum_minors hP]
  refine Subalgebra.sum_mem _ fun e _ => Subalgebra.mul_mem _ (Subalgebra.algebraMap_mem _ _) ?_
  refine Subalgebra.prod_mem _ fun k _ => Subalgebra.pow_mem _ ?_ _
  exact Algebra.subset_adjoin ⟨k, rfl⟩

/-! ## Torus weight implies single monomial of leading minors -/

private lemma unipotent_torus_imp_monomial {n m : ℕ} {P : MatPoly n m}
    (hne : P ≠ 0) (hunip : IsUnipotentInvariant (actTrans n m) P)
    (htorus : ∀ t : Fin n → ℂˣ, ∃ c : ℂ, actTrans n m (diagGL t) 1 P = c • P) :
    ∃ (c : ℂ) (_ : c ≠ 0) (a : Fin (min n m) → ℕ),
      P = C c * ∏ k : Fin (min n m), leadingMinor n m k ^ a k := by
  let r := min n m
  let Q := diagPoly P
  have hP_sum := unipotent_eq_sum_minors hunip
  have hQne : Q ≠ 0 := by
    intro h0
    have hsup : Q.support = ∅ := by simp [h0]
    rw [hsup, Finset.sum_empty] at hP_sum
    exact hne hP_sum
  obtain ⟨e₀, he₀⟩ := MvPolynomial.support_nonempty.mpr hQne
  have huniq : ∀ e₁ ∈ Q.support, e₁ = e₀ := by
    intro e₁ he₁
    ext i₀
    let twoU : ℂˣ := Units.mk0 (2 : ℂ) (by norm_num)
    let t : Fin n → ℂˣ := fun i => if i.1 = i₀.1 then twoU else 1
    obtain ⟨c, hc⟩ := htorus t
    have hQ_scale : MvPolynomial.aeval (fun i : Fin r => if i = i₀ then (2 : ℂ) • X i else X i) Q =
        c • Q := by
      apply MvPolynomial.funext
      intro d
      rw [Algebra.smul_def, MvPolynomial.algebraMap_eq, map_mul, MvPolynomial.eval_C]
      have hev_eq : (fun i : Fin r =>
          MvPolynomial.eval d (if i = i₀ then (2 : ℂ) • X i else X i)) =
          fun i : Fin r => (t ⟨i.1, Nat.lt_of_lt_of_le i.isLt (Nat.min_le_left n m)⟩ : ℂ) * d i := by
        ext i
        by_cases hii : i = i₀
        · subst hii; simp [t, twoU]
        · have hii' : i.1 ≠ i₀.1 := fun h => hii (Fin.ext h)
          simp [t, hii, hii']
      have hcomp : MvPolynomial.eval d (MvPolynomial.aeval (fun i : Fin r =>
          if i = i₀ then (2 : ℂ) • X i else X i) Q) =
          MvPolynomial.eval (fun i : Fin r =>
            (t ⟨i.1, Nat.lt_of_lt_of_le i.isLt (Nat.min_le_left n m)⟩ : ℂ) * d i) Q := by
        rw [← hev_eq]
        change (MvPolynomial.aeval d) (MvPolynomial.aeval _ Q) = (MvPolynomial.aeval _) Q
        rw [← AlgHom.comp_apply]
        congr 1
        apply MvPolynomial.algHom_ext
        intro i
        simp [MvPolynomial.aeval_X]
      rw [hcomp, eval_diagPoly, eval_diagPoly]
      have hdiagT : (diagGL t : Matrix (Fin n) (Fin n) ℂ)ᵀ = Matrix.diagonal fun i => (t i : ℂ) := by
        ext i j
        by_cases hij : i = j
        · subst hij; simp [diagGL_val]
        · simp [diagGL_val, hij, Ne.symm hij]
      have hmat : (diagGL t : Matrix (Fin n) (Fin n) ℂ)ᵀ * diagRect n m d *
          ((1 : Matrix.GeneralLinearGroup (Fin m) ℂ) : Matrix (Fin m) (Fin m) ℂ) =
          diagRect n m (fun i : Fin r =>
            (t ⟨i.1, Nat.lt_of_lt_of_le i.isLt (Nat.min_le_left n m)⟩ : ℂ) * d i) := by
        rw [hdiagT]
        ext a b
        simp only [Units.val_one, Matrix.mul_one, Matrix.diagonal_mul, diagRect, Matrix.of_apply]
        by_cases hab : a.1 = b.1
        · rw [dif_pos hab, dif_pos hab]
        · rw [dif_neg hab, dif_neg hab, mul_zero]
      have hact := congrArg (evalMat (diagRect n m d)) hc
      rw [evalMat_actTrans, hmat, evalMat_smul] at hact
      exact hact
    have hcoeff_lhs : ∀ e : Fin r →₀ ℕ,
        (MvPolynomial.aeval (fun i : Fin r => if i = i₀ then (2 : ℂ) • X i else X i) Q).coeff e =
          Q.coeff e * (2 : ℂ) ^ (e i₀) := by
      intro e
      have hQsum : Q = ∑ e' ∈ Q.support, MvPolynomial.monomial e' (Q.coeff e') := Q.as_sum
      conv_lhs => rw [hQsum, map_sum]
      have hterm : ∀ e' : Fin r →₀ ℕ,
          MvPolynomial.aeval (fun i : Fin r => if i = i₀ then (2 : ℂ) • X i else X i)
            (MvPolynomial.monomial e' (Q.coeff e')) =
          MvPolynomial.monomial e' (Q.coeff e' * (2 : ℂ) ^ (e' i₀)) := by
        intro e'
        rw [MvPolynomial.monomial_eq, map_mul, ← MvPolynomial.algebraMap_eq, AlgHom.commutes,
          MvPolynomial.algebraMap_eq, map_finsuppProd]
        have hprod : (e'.prod fun i k =>
            (MvPolynomial.aeval (fun j : Fin r =>
              if j = i₀ then (2 : ℂ) • (X j : MvPolynomial (Fin r) ℂ) else X j)
              (X i : MvPolynomial (Fin r) ℂ)) ^ k) =
            (2 : ℂ) ^ (e' i₀) • (e'.prod fun i k => (X i : MvPolynomial (Fin r) ℂ) ^ k) := by
          simp only [aeval_X]
          have h1 : ∀ i ∈ e'.support,
              (if i = i₀ then (2 : ℂ) • (X i : MvPolynomial (Fin r) ℂ) else X i) ^ e' i =
              (if i = i₀ then (2 : ℂ) ^ e' i else 1) • (X i : MvPolynomial (Fin r) ℂ) ^ e' i := by
            intro i _
            by_cases hii : i = i₀
            · subst hii; simp [smul_pow]
            · simp [hii]
          unfold Finsupp.prod
          rw [Finset.prod_congr rfl h1, finset_prod_smul_eq]
          congr 1
          by_cases hi0 : i₀ ∈ e'.support
          · rw [Finset.prod_eq_single i₀]
            · simp
            · intro i _ hii; simp [hii]
            · intro hno; exact absurd hi0 hno
          · have he0 : e' i₀ = 0 := Finsupp.notMem_support_iff.mp hi0
            rw [he0, pow_zero]
            exact Finset.prod_eq_one fun i hi => by
              have hii : i ≠ i₀ := fun h => hi0 (h ▸ hi)
              simp [hii]
        simp_rw [map_pow]
        rw [hprod, mul_smul_comm, ← MvPolynomial.monomial_eq, MvPolynomial.smul_monomial]
        congr 1
        ring
      simp_rw [hterm, MvPolynomial.coeff_sum, MvPolynomial.coeff_monomial]
      by_cases he : e ∈ Q.support
      · rw [Finset.sum_eq_single e]
        · simp
        · intro e' _ he'e; simp [he'e]
        · intro hno; exact absurd he hno
      · have h0 : Q.coeff e = 0 := Finsupp.notMem_support_iff.mp he
        rw [h0, zero_mul]
        exact Finset.sum_eq_zero fun e' he' => by
          have he'e : e' ≠ e := fun h => he (h ▸ he')
          simp [he'e]
    have h0_eq : Q.coeff e₀ * (2 : ℂ) ^ (e₀ i₀) = c * Q.coeff e₀ := by
      have h := congrArg (fun F => MvPolynomial.coeff e₀ F) hQ_scale
      rw [hcoeff_lhs e₀, MvPolynomial.coeff_smul, smul_eq_mul] at h
      exact h
    have h1_eq : Q.coeff e₁ * (2 : ℂ) ^ (e₁ i₀) = c * Q.coeff e₁ := by
      have h := congrArg (fun F => MvPolynomial.coeff e₁ F) hQ_scale
      rw [hcoeff_lhs e₁, MvPolynomial.coeff_smul, smul_eq_mul] at h
      exact h
    have hpow_c0 : (2 : ℂ) ^ (e₀ i₀) = c :=
      mul_right_cancel₀ (MvPolynomial.mem_support_iff.mp he₀) (by rw [mul_comm, h0_eq, mul_comm])
    have hpow_c1 : (2 : ℂ) ^ (e₁ i₀) = c :=
      mul_right_cancel₀ (MvPolynomial.mem_support_iff.mp he₁) (by rw [mul_comm, h1_eq, mul_comm])
    have hpow_nat : (2 : ℕ) ^ (e₁ i₀) = (2 : ℕ) ^ (e₀ i₀) := by
      exact Nat.cast_injective (R := ℂ) (by simpa [hpow_c0] using hpow_c1)
    exact Nat.pow_right_injective (by norm_num : 2 ≤ 2) hpow_nat
  have hsup_eq : Q.support = {e₀} := by
    ext e₁
    simp only [Finset.mem_singleton]
    exact ⟨fun h => huniq e₁ h, fun h => h ▸ he₀⟩
  rw [hsup_eq, Finset.sum_singleton] at hP_sum
  exact ⟨Q.coeff e₀, MvPolynomial.mem_support_iff.mp he₀, minorExps e₀, hP_sum⟩

/-! ## Algebraic independence of fundamental minors -/

private lemma leadingMinor_algebraicIndependent (n m : ℕ) :
    AlgebraicIndependent ℂ (leadingMinor n m) := by
  rw [algebraicIndependent_iff_injective_aeval]
  let r := min n m
  let diagHom : MatPoly n m →ₐ[ℂ] MvPolynomial (Fin r) ℂ :=
    MvPolynomial.aeval (fun (p : Fin n × Fin m) =>
      if h : p.1.1 = p.2.1 then X ⟨p.1.1, lt_min p.1.isLt (h ▸ p.2.isLt)⟩ else 0)
  have hcomp_val : ∀ k : Fin r,
      diagHom (leadingMinor n m k) =
        ∏ i : Fin (k.1 + 1), X ⟨i.1, Nat.lt_of_lt_of_le i.isLt k.isLt⟩ := by
    intro k
    apply MvPolynomial.funext
    intro d
    change MvPolynomial.eval d (diagPoly (leadingMinor n m k)) =
      MvPolynomial.eval d (∏ i : Fin (k.1 + 1), X ⟨i.1, Nat.lt_of_lt_of_le i.isLt k.isLt⟩)
    rw [eval_diagPoly, evalMat_leadingMinor, map_prod]
    have hdiag : leadingSubmatrix (diagRect n m d) k =
        Matrix.diagonal fun i : Fin (k.1 + 1) => d ⟨i.1, Nat.lt_of_lt_of_le i.isLt k.isLt⟩ := by
      ext a b
      by_cases hab : a = b
      · subst hab; simp [leadingSubmatrix, diagRect]
      · have hab' : a.1 ≠ b.1 := Fin.val_ne_of_ne hab
        simp [leadingSubmatrix, diagRect, hab, hab']
    rw [hdiag, Matrix.det_diagonal]
    simp
  let Φ : MvPolynomial (Fin r) ℂ →ₐ[ℂ] MvPolynomial (Fin r) ℂ :=
    diagHom.comp (MvPolynomial.aeval (leadingMinor n m))
  have hΦ_inj : Function.Injective Φ := by
    let T (a : Fin r →₀ ℕ) : Fin r →₀ ℕ :=
      ∑ k : Fin r, if k.1 < r then ∑ i : Fin (k.1 + 1),
        Finsupp.single ⟨i.1, Nat.lt_of_lt_of_le i.isLt k.isLt⟩ (a k) else 0
    have hT_val : ∀ (a : Fin r →₀ ℕ) (i : Fin r),
        T a i = ∑ k : Fin r, if i.1 ≤ k.1 then a k else 0 := by
      intro a i
      simp only [T, Finsupp.finsetSum_apply]
      refine Finset.sum_congr rfl fun k _ => ?_
      simp only [k.isLt, ↓reduceIte, Finsupp.finsetSum_apply, Finsupp.single_apply]
      by_cases hik : i.1 ≤ k.1
      · rw [if_pos hik]
        have hi_lt : i.1 < k.1 + 1 := Nat.lt_succ_of_le hik
        rw [Finset.sum_eq_single ⟨i.1, hi_lt⟩]
        · simp
        · intro j _ hji
          have hne : (⟨j.1, Nat.lt_of_lt_of_le j.isLt k.isLt⟩ : Fin r) ≠ i := by
            intro h; exact hji (Fin.ext (congrArg (Fin.val : Fin r → ℕ) h))
          simp [hne]
        · intro hno; exact absurd (Finset.mem_univ _) hno
      · rw [if_neg hik]
        exact Finset.sum_eq_zero fun j _ => by
          have hj_lt : j.1 < k.1 + 1 := j.isLt
          have hne : (⟨j.1, Nat.lt_of_lt_of_le j.isLt k.isLt⟩ : Fin r) ≠ i := by
            intro h
            have h1 : j.1 = i.1 := congrArg Fin.val h
            omega
          simp [hne]
    have hT_inj : Function.Injective T := by
      intro a b hab
      ext k
      have hk1 := congrArg (fun f : Fin r →₀ ℕ => f k) hab
      rw [hT_val a k, hT_val b k] at hk1
      by_cases hk_succ : k.1 + 1 < r
      · have hk2 := congrArg (fun f : Fin r →₀ ℕ => f ⟨k.1 + 1, hk_succ⟩) hab
        rw [hT_val a ⟨k.1 + 1, hk_succ⟩, hT_val b ⟨k.1 + 1, hk_succ⟩] at hk2
        simp only at hk2
        have hsplit : ∀ c : Fin r →₀ ℕ,
            (∑ j : Fin r, if k.1 ≤ j.1 then c j else 0) =
            c k + ∑ j : Fin r, if k.1 + 1 ≤ j.1 then c j else 0 := by
          intro c
          rw [← Finset.add_sum_erase _ _ (Finset.mem_univ k)]
          simp only [le_refl, ↓reduceIte]
          congr 1
          symm
          rw [← Finset.add_sum_erase (f := fun j : Fin r => if k.1 + 1 ≤ j.1 then c j else 0)
            Finset.univ (Finset.mem_univ k)]
          have h0 : (if k.1 + 1 ≤ k.1 then c k else 0) = 0 := by simp
          rw [h0, zero_add]
          refine Finset.sum_congr rfl fun j hj => ?_
          have hne : j.1 ≠ k.1 := fun h => (Finset.mem_erase.mp hj).1 (Fin.ext h)
          by_cases hle : k.1 ≤ j.1
          · have hle1 : k.1 + 1 ≤ j.1 := by omega
            simp [hle, hle1]
          · have hle1 : ¬ k.1 + 1 ≤ j.1 := by omega
            simp [hle, hle1]
        rw [hsplit a, hsplit b, hk2] at hk1
        omega
      · have hsingle : ∀ c : Fin r →₀ ℕ,
            (∑ j : Fin r, if k.1 ≤ j.1 then c j else 0) = c k := by
          intro c
          rw [Finset.sum_eq_single k]
          · simp
          · intro j _ hj
            have hne : j.1 ≠ k.1 := fun h => hj (Fin.ext h)
            have hlt : ¬ k.1 ≤ j.1 := by have := j.isLt; omega
            simp [hlt]
          · intro hno; exact absurd (Finset.mem_univ k) hno
        rw [hsingle a, hsingle b] at hk1
        exact hk1
    have hΦ_mon : ∀ a : Fin r →₀ ℕ, ∀ c : ℂ,
        Φ (MvPolynomial.monomial a c) = MvPolynomial.monomial (T a) c := by
      intro a c
      rw [MvPolynomial.monomial_eq, map_mul, ← MvPolynomial.algebraMap_eq, AlgHom.commutes,
        MvPolynomial.algebraMap_eq, map_finsuppProd]
      have hprod : (a.prod fun k n => (Φ (X k)) ^ n) = MvPolynomial.monomial (T a) 1 := by
        have hX : ∀ k : Fin r, Φ (X k) =
            ∏ i : Fin (k.1 + 1), X ⟨i.1, Nat.lt_of_lt_of_le i.isLt k.isLt⟩ := fun k => by
          simp only [Φ, AlgHom.comp_apply, aeval_X]
          exact hcomp_val k
        unfold Finsupp.prod
        simp_rw [hX]
        have hmon : ∀ k : Fin r, ∀ m : ℕ,
            (∏ i : Fin (k.1 + 1), (X ⟨i.1, Nat.lt_of_lt_of_le i.isLt k.isLt⟩ : MvPolynomial (Fin r) ℂ)) ^ m =
            MvPolynomial.monomial (∑ i : Fin (k.1 + 1),
              Finsupp.single ⟨i.1, Nat.lt_of_lt_of_le i.isLt k.isLt⟩ m) 1 := by
          intro k m
          rw [← Finset.prod_pow]
          have h2 : ∀ i : Fin (k.1 + 1),
              (X ⟨i.1, Nat.lt_of_lt_of_le i.isLt k.isLt⟩ : MvPolynomial (Fin r) ℂ) ^ m =
              MvPolynomial.monomial (Finsupp.single ⟨i.1, Nat.lt_of_lt_of_le i.isLt k.isLt⟩ m) 1 := by
            intro i; rw [MvPolynomial.X_pow_eq_monomial]
          simp_rw [h2]
          induction (Finset.univ : Finset (Fin (k.1 + 1))) using Finset.induction with
          | empty => simp [MvPolynomial.monomial_zero']
          | insert x s hxs ih =>
            rw [Finset.prod_insert hxs, Finset.sum_insert hxs, ih, MvPolynomial.monomial_mul, mul_one]
        have hmon' : (∏ x ∈ a.support,
            (∏ i : Fin (x.1 + 1), (X ⟨i.1, Nat.lt_of_lt_of_le i.isLt x.isLt⟩ : MvPolynomial (Fin r) ℂ)) ^ a x) =
            ∏ x ∈ a.support, MvPolynomial.monomial (∑ i : Fin (x.1 + 1),
              Finsupp.single ⟨i.1, Nat.lt_of_lt_of_le i.isLt x.isLt⟩ (a x)) 1 :=
          Finset.prod_congr rfl fun x _ => hmon x (a x)
        rw [hmon']
        have hsum_mon : ∀ s : Finset (Fin r),
            (∏ x ∈ s, MvPolynomial.monomial (∑ i : Fin (x.1 + 1),
              Finsupp.single (⟨i.1, Nat.lt_of_lt_of_le i.isLt x.isLt⟩ : Fin r) (a x)) (1 : ℂ)) =
            MvPolynomial.monomial (∑ x ∈ s, ∑ i : Fin (x.1 + 1),
              Finsupp.single (⟨i.1, Nat.lt_of_lt_of_le i.isLt x.isLt⟩ : Fin r) (a x)) 1 := by
          intro s
          induction s using Finset.induction with
          | empty => simp [MvPolynomial.monomial_zero']
          | insert x s hxs ih =>
            rw [Finset.prod_insert hxs, Finset.sum_insert hxs, ih, MvPolynomial.monomial_mul, mul_one]
        rw [hsum_mon]
        refine congrArg (fun s => MvPolynomial.monomial s (1 : ℂ)) ?_
        simp only [T]
        have hzero_out : ∀ k : Fin r, k ∉ a.support →
            (if k.1 < r then ∑ i : Fin (k.1 + 1),
              Finsupp.single (⟨i.1, Nat.lt_of_lt_of_le i.isLt k.isLt⟩ : Fin r) (a k) else 0) = 0 := by
          intro k hk
          rw [Finsupp.notMem_support_iff.mp hk]
          simp [k.isLt]
        symm
        rw [← Finset.sum_subset (Finset.subset_univ a.support) (fun k _ hk => hzero_out k hk)]
        refine Finset.sum_congr rfl fun k _ => by simp [k.isLt]
      simp_rw [map_pow]
      rw [hprod, MvPolynomial.C_mul_monomial, mul_one]
    intro F G hFG
    have hzero : Φ (F - G) = 0 := by rw [map_sub, hFG, sub_self]
    apply sub_eq_zero.mp
    ext a
    rw [MvPolynomial.coeff_zero]
    have hFsum : F - G = ∑ b ∈ (F - G).support, MvPolynomial.monomial b ((F - G).coeff b) :=
      (F - G).as_sum
    have hcoeff : (Φ (F - G)).coeff (T a) = (F - G).coeff a := by
      conv_lhs => rw [hFsum, map_sum]
      simp_rw [hΦ_mon, MvPolynomial.coeff_sum, MvPolynomial.coeff_monomial]
      by_cases ha : a ∈ (F - G).support
      · rw [Finset.sum_eq_single a]
        · simp
        · intro b _ hba
          rw [if_neg (fun h => hba (hT_inj h))]
        · intro hno; exact absurd ha hno
      · have h0 := Finsupp.notMem_support_iff.mp ha
        change (F - G).coeff a = 0 at h0
        rw [h0]
        exact Finset.sum_eq_zero fun b hb => by
          have hba : b ≠ a := fun h => ha (h ▸ hb)
          rw [if_neg (fun h => hba (hT_inj h))]
    rw [← hcoeff, hzero, MvPolynomial.coeff_zero]
  change Function.Injective (diagHom ∘ MvPolynomial.aeval (leadingMinor n m)) at hΦ_inj
  exact Function.Injective.of_comp hΦ_inj

/-! ## Row-reversal equivalence linking `actConj` and `actTrans` -/

private def revEquiv (n : ℕ) : Equiv.Perm (Fin n) where
  toFun := Fin.rev
  invFun := Fin.rev
  left_inv := Fin.rev_rev
  right_inv := Fin.rev_rev

private noncomputable def rowRev (n m : ℕ) : MatPoly n m ≃ₐ[ℂ] MatPoly n m :=
  MvPolynomial.renameEquiv ℂ (Equiv.prodCongr (revEquiv n) (Equiv.refl (Fin m)))

private def revMat (n : ℕ) : Matrix (Fin n) (Fin n) ℂ :=
  Matrix.of fun i j => if j = Fin.rev i then 1 else 0

private lemma revMat_mul_left {n m : ℕ} (M : Matrix (Fin n) (Fin m) ℂ) (i : Fin n) (j : Fin m) :
    (revMat n * M) i j = M (Fin.rev i) j := by
  rw [Matrix.mul_apply, Finset.sum_eq_single (Fin.rev i)]
  · simp [revMat]
  · intro r _ hr; simp [revMat, hr]
  · intro hno; exact absurd (Finset.mem_univ _) hno

private lemma revMat_mul_right {m n : ℕ} (M : Matrix (Fin m) (Fin n) ℂ) (i : Fin m) (j : Fin n) :
    (M * revMat n) i j = M i (Fin.rev j) := by
  rw [Matrix.mul_apply, Finset.sum_eq_single (Fin.rev j)]
  · simp [revMat]
  · intro r _ hr
    have hr' : r.rev ≠ j := fun h => hr (by rw [← h, Fin.rev_rev])
    simp only [revMat, Matrix.of_apply]
    split_ifs with h
    · exact False.elim (hr' h.symm)
    · simp
  · intro hno; exact absurd (Finset.mem_univ _) hno

private lemma revMat_mul_self (n : ℕ) : revMat n * revMat n = 1 := by
  ext i j
  rw [revMat_mul_left]
  simp [revMat, Matrix.one_apply, eq_comm]

private lemma evalMat_rowRev {n m : ℕ} (M : Matrix (Fin n) (Fin m) ℂ) (P : MatPoly n m) :
    evalMat M (rowRev n m P) = evalMat (revMat n * M) P := by
  rw [← evalMatAlgHom_apply, ← evalMatAlgHom_apply]
  change (evalMatAlgHom M).comp (rowRev n m : MatPoly n m →ₐ[ℂ] MatPoly n m) P =
    evalMatAlgHom (revMat n * M) P
  congr 1
  apply MvPolynomial.algHom_ext
  intro p
  rcases p with ⟨i, j⟩
  rw [AlgHom.comp_apply]
  change (evalMatAlgHom M) ((rowRev n m) (X (i, j))) = (evalMatAlgHom (revMat n * M)) (X (i, j))
  rw [rowRev, MvPolynomial.renameEquiv_apply, MvPolynomial.rename_X]
  simp [revEquiv, evalMatAlgHom_apply, evalMat_X, revMat_mul_left]

private noncomputable def conjRevGL {n : ℕ} (g : Matrix.GeneralLinearGroup (Fin n) ℂ) :
    Matrix.GeneralLinearGroup (Fin n) ℂ where
  val := (revMat n * ((g⁻¹ : Matrix.GeneralLinearGroup (Fin n) ℂ) : Matrix (Fin n) (Fin n) ℂ) * revMat n)ᵀ
  inv := (revMat n * (g : Matrix (Fin n) (Fin n) ℂ) * revMat n)ᵀ
  val_inv := by
    rw [← Matrix.transpose_mul]
    have hmul : (revMat n * (g : Matrix (Fin n) (Fin n) ℂ) * revMat n) *
        (revMat n * ((g⁻¹ : Matrix.GeneralLinearGroup (Fin n) ℂ) : Matrix (Fin n) (Fin n) ℂ) * revMat n) = 1 := by
      calc
        revMat n * (g : Matrix (Fin n) (Fin n) ℂ) * revMat n *
            (revMat n * ((g⁻¹ : Matrix.GeneralLinearGroup (Fin n) ℂ) : Matrix (Fin n) (Fin n) ℂ) * revMat n)
            = revMat n * (g : Matrix (Fin n) (Fin n) ℂ) * (revMat n * revMat n) *
                ((g⁻¹ : Matrix.GeneralLinearGroup (Fin n) ℂ) : Matrix (Fin n) (Fin n) ℂ) * revMat n := by
              simp only [Matrix.mul_assoc]
        _ = revMat n * ((g : Matrix (Fin n) (Fin n) ℂ) *
                ((g⁻¹ : Matrix.GeneralLinearGroup (Fin n) ℂ) : Matrix (Fin n) (Fin n) ℂ)) * revMat n := by
              rw [revMat_mul_self, Matrix.mul_one]; simp only [Matrix.mul_assoc]
        _ = revMat n * 1 * revMat n := by
              have hg : (g : Matrix (Fin n) (Fin n) ℂ) *
                  ((g⁻¹ : Matrix.GeneralLinearGroup (Fin n) ℂ) : Matrix (Fin n) (Fin n) ℂ) = 1 :=
                congrArg Units.val (mul_inv_cancel g)
              rw [hg]
        _ = 1 := by rw [Matrix.mul_one, revMat_mul_self]
    rw [hmul, Matrix.transpose_one]
  inv_val := by
    rw [← Matrix.transpose_mul]
    have hmul : (revMat n * ((g⁻¹ : Matrix.GeneralLinearGroup (Fin n) ℂ) : Matrix (Fin n) (Fin n) ℂ) * revMat n) *
        (revMat n * (g : Matrix (Fin n) (Fin n) ℂ) * revMat n) = 1 := by
      calc
        revMat n * ((g⁻¹ : Matrix.GeneralLinearGroup (Fin n) ℂ) : Matrix (Fin n) (Fin n) ℂ) * revMat n *
            (revMat n * (g : Matrix (Fin n) (Fin n) ℂ) * revMat n)
            = revMat n * ((g⁻¹ : Matrix.GeneralLinearGroup (Fin n) ℂ) : Matrix (Fin n) (Fin n) ℂ) *
                (revMat n * revMat n) * (g : Matrix (Fin n) (Fin n) ℂ) * revMat n := by
              simp only [Matrix.mul_assoc]
        _ = revMat n * (((g⁻¹ : Matrix.GeneralLinearGroup (Fin n) ℂ) : Matrix (Fin n) (Fin n) ℂ) *
                (g : Matrix (Fin n) (Fin n) ℂ)) * revMat n := by
              rw [revMat_mul_self, Matrix.mul_one]; simp only [Matrix.mul_assoc]
        _ = revMat n * 1 * revMat n := by
              have hg : ((g⁻¹ : Matrix.GeneralLinearGroup (Fin n) ℂ) : Matrix (Fin n) (Fin n) ℂ) *
                  (g : Matrix (Fin n) (Fin n) ℂ) = 1 :=
                congrArg Units.val (inv_mul_cancel g)
              rw [hg]
        _ = 1 := by rw [Matrix.mul_one, revMat_mul_self]
    rw [hmul, Matrix.transpose_one]

private lemma conjRevGL_val {n : ℕ} (g : Matrix.GeneralLinearGroup (Fin n) ℂ) (i j : Fin n) :
    (conjRevGL g : Matrix (Fin n) (Fin n) ℂ) i j =
      ((g⁻¹ : Matrix.GeneralLinearGroup (Fin n) ℂ) : Matrix (Fin n) (Fin n) ℂ) (Fin.rev j) (Fin.rev i) := by
  change ((revMat n * ((g⁻¹ : Matrix.GeneralLinearGroup (Fin n) ℂ) : Matrix (Fin n) (Fin n) ℂ) *
    revMat n)ᵀ) i j = _
  rw [Matrix.transpose_apply, revMat_mul_right, revMat_mul_left]

private lemma conjRevGL_involutive {n : ℕ} (g : Matrix.GeneralLinearGroup (Fin n) ℂ) :
    conjRevGL (conjRevGL g) = g := by
  ext i j
  rw [conjRevGL_val]
  change ((revMat n * (g : Matrix (Fin n) (Fin n) ℂ) * revMat n)ᵀ) (Fin.rev j) (Fin.rev i) = _
  rw [Matrix.transpose_apply, revMat_mul_right, revMat_mul_left, Fin.rev_rev, Fin.rev_rev]

private lemma conjRevGL_upperTriangular {n : ℕ} (g : Matrix.GeneralLinearGroup (Fin n) ℂ) :
    IsUpperTriangular (g : Matrix (Fin n) (Fin n) ℂ) ↔
      IsUpperTriangular (conjRevGL g : Matrix (Fin n) (Fin n) ℂ) := by
  constructor
  · intro hg i j hij
    rw [conjRevGL_val]
    apply upperTriangular_inv g hg
    exact Fin.rev_lt_rev.mpr hij
  · intro hg
    rw [← conjRevGL_involutive g]
    intro i j hij
    rw [conjRevGL_val]
    apply upperTriangular_inv (conjRevGL g) hg
    exact Fin.rev_lt_rev.mpr hij

private lemma conjRevGL_upperUnitriangular {n : ℕ} (g : Matrix.GeneralLinearGroup (Fin n) ℂ) :
    IsUpperUnitriangular (g : Matrix (Fin n) (Fin n) ℂ) ↔
      IsUpperUnitriangular (conjRevGL g : Matrix (Fin n) (Fin n) ℂ) := by
  constructor
  · intro hg
    refine ⟨(conjRevGL_upperTriangular g).mp hg.1, fun i => ?_⟩
    rw [conjRevGL_val]
    exact (upperUnitriangular_inv g hg).2 (Fin.rev i)
  · intro hg
    rw [← conjRevGL_involutive g]
    refine ⟨(conjRevGL_upperTriangular (conjRevGL g)).mp hg.1, fun i => ?_⟩
    rw [conjRevGL_val]
    exact (upperUnitriangular_inv (conjRevGL g) hg).2 (Fin.rev i)

private lemma conjRevGL_diagGL {n : ℕ} (t : Fin n → ℂˣ) :
    conjRevGL (diagGL t) = diagGL (fun i => (t (Fin.rev i))⁻¹) := by
  ext i j
  rw [conjRevGL_val, diagGL_inv_val, diagGL_val]
  by_cases hij : i = j
  · subst hij; simp
  · have hrev : Fin.rev j ≠ Fin.rev i := fun h => hij (Fin.rev_inj.mp h).symm
    simp [hij, hrev]

private lemma actConj_rowRev {n m : ℕ}
    (g : Matrix.GeneralLinearGroup (Fin n) ℂ) (h : Matrix.GeneralLinearGroup (Fin m) ℂ)
    (P : MatPoly n m) :
    actConj n m g h (rowRev n m P) = rowRev n m (actTrans n m (conjRevGL g) h P) := by
  apply evalMat_inj
  intro M
  rw [evalMat_actConj, evalMat_rowRev, evalMat_rowRev, evalMat_actTrans]
  have htrans : (conjRevGL g : Matrix (Fin n) (Fin n) ℂ)ᵀ =
      revMat n * ((g⁻¹ : Matrix.GeneralLinearGroup (Fin n) ℂ) : Matrix (Fin n) (Fin n) ℂ) * revMat n := by
    change ((revMat n * ((g⁻¹ : Matrix.GeneralLinearGroup (Fin n) ℂ) : Matrix (Fin n) (Fin n) ℂ) *
      revMat n)ᵀ)ᵀ = _
    rw [Matrix.transpose_transpose]
  rw [htrans]
  have hrr : ∀ X : Matrix (Fin n) (Fin m) ℂ, revMat n * (revMat n * X) = X := fun X => by
    rw [← Matrix.mul_assoc, revMat_mul_self, Matrix.one_mul]
  simp only [Matrix.mul_assoc]
  rw [hrr]

private lemma rowRev_leadingMinor {n m : ℕ} (k : Fin (min n m)) :
    rowRev n m (leadingMinor n m k) =
      ((Equiv.Perm.sign (revEquiv (k.1 + 1)) : ℤ) : ℂ) • bottomLeftMinor n m k := by
  apply evalMat_inj
  intro M
  rw [evalMat_rowRev, evalMat_leadingMinor, evalMat_smul, evalMat_bottomLeftMinor]
  have hsub : leadingSubmatrix (revMat n * M) k =
      (bottomLeftSubmatrix M k).submatrix (revEquiv (k.1 + 1)) id := by
    ext i j
    simp only [leadingSubmatrix, bottomLeftSubmatrix, Matrix.submatrix_apply, id_eq,
      Matrix.of_apply, revMat_mul_left, revEquiv, Equiv.coe_fn_mk]
    congr 1
    ext
    have hkn : k.1 + 1 ≤ n := Nat.lt_of_lt_of_le k.isLt (Nat.min_le_left n m)
    have hi : i.1 < k.1 + 1 := i.isLt
    simp only [Fin.val_rev, Fin.val_castLE]
    omega
  rw [hsub, Matrix.det_permute]

private lemma rowRev_symm_bottomLeftMinor {n m : ℕ} (k : Fin (min n m)) :
    (rowRev n m).symm (bottomLeftMinor n m k) =
      ((Equiv.Perm.sign (revEquiv (k.1 + 1)) : ℤ) : ℂ) • leadingMinor n m k := by
  let s : ℂ := ((Equiv.Perm.sign (revEquiv (k.1 + 1)) : ℤ) : ℂ)
  have hs2 : s * s = 1 := by
    have hunit : (Equiv.Perm.sign (revEquiv (k.1 + 1)) : ℤ) ^ 2 = 1 := by
      rcases Int.units_eq_one_or (Equiv.Perm.sign (revEquiv (k.1 + 1))) with h | h <;> simp [h]
    have h2 : s ^ 2 = 1 := by
      dsimp [s]
      exact_mod_cast hunit
    simpa [sq] using h2
  have h1 := congrArg (rowRev n m).symm (rowRev_leadingMinor (n := n) (m := m) k)
  rw [AlgEquiv.symm_apply_apply, map_smul] at h1
  have h2 := congrArg (fun X => s • X) h1
  rw [smul_smul, hs2, one_smul] at h2
  exact h2.symm

private lemma rowRev_adjoin_iff {n m : ℕ} (P : MatPoly n m) :
    P ∈ Algebra.adjoin ℂ (Set.range (bottomLeftMinor n m)) ↔
      (rowRev n m).symm P ∈ Algebra.adjoin ℂ (Set.range (leadingMinor n m)) := by
  let S₁ := Algebra.adjoin ℂ (Set.range (leadingMinor n m))
  let S₂ := Algebra.adjoin ℂ (Set.range (bottomLeftMinor n m))
  constructor
  · intro hP
    induction hP using Algebra.adjoin_induction with
    | mem x hx =>
      rcases hx with ⟨k, rfl⟩
      rw [rowRev_symm_bottomLeftMinor]
      exact Subalgebra.smul_mem S₁ (Algebra.subset_adjoin ⟨k, rfl⟩) _
    | algebraMap r =>
      rw [AlgEquiv.commutes]
      exact Subalgebra.algebraMap_mem S₁ r
    | add x y _ _ hx hy => rw [map_add]; exact Subalgebra.add_mem S₁ hx hy
    | mul x y _ _ hx hy => rw [map_mul]; exact Subalgebra.mul_mem S₁ hx hy
  · intro hP
    have hrow : rowRev n m ((rowRev n m).symm P) = P := (rowRev n m).apply_symm_apply P
    rw [← hrow]
    generalize (rowRev n m).symm P = Q at hP
    induction hP using Algebra.adjoin_induction with
    | mem x hx =>
      rcases hx with ⟨k, rfl⟩
      rw [rowRev_leadingMinor]
      exact Subalgebra.smul_mem S₂ (Algebra.subset_adjoin ⟨k, rfl⟩) _
    | algebraMap r =>
      rw [AlgEquiv.commutes]
      exact Subalgebra.algebraMap_mem S₂ r
    | add x y _ _ hx hy => rw [map_add]; exact Subalgebra.add_mem S₂ hx hy
    | mul x y _ _ hx hy => rw [map_mul]; exact Subalgebra.mul_mem S₂ hx hy

private lemma rowRev_borel_iff {n m : ℕ} (P : MatPoly n m) :
    IsBorelHighestWeightVector (actConj n m) P ↔
      IsBorelHighestWeightVector (actTrans n m) ((rowRev n m).symm P) := by
  have hne : P ≠ 0 ↔ (rowRev n m).symm P ≠ 0 := by
    constructor
    · intro h h0; apply h; simpa using congrArg (rowRev n m) h0
    · intro h h0; apply h; simp [h0]
  constructor
  · rintro ⟨hP0, hB⟩
    refine ⟨hne.mp hP0, fun b₁ b₂ hb₁ hb₂ => ?_⟩
    have hb₁' : IsUpperTriangular (conjRevGL b₁ : Matrix (Fin n) (Fin n) ℂ) :=
      (conjRevGL_upperTriangular b₁).mp hb₁
    obtain ⟨c, hc⟩ := hB (conjRevGL b₁) b₂ hb₁' hb₂
    refine ⟨c, ?_⟩
    have hact := actConj_rowRev (conjRevGL b₁) b₂ ((rowRev n m).symm P)
    rw [(rowRev n m).apply_symm_apply P, conjRevGL_involutive b₁] at hact
    rw [hc] at hact
    have hsym := congrArg (rowRev n m).symm hact
    simpa [map_smul, AlgEquiv.symm_apply_apply] using hsym.symm
  · rintro ⟨hP0, hB⟩
    refine ⟨hne.mpr hP0, fun b₁ b₂ hb₁ hb₂ => ?_⟩
    have hb₁' : IsUpperTriangular (conjRevGL b₁ : Matrix (Fin n) (Fin n) ℂ) :=
      (conjRevGL_upperTriangular b₁).mp hb₁
    obtain ⟨c, hc⟩ := hB (conjRevGL b₁) b₂ hb₁' hb₂
    refine ⟨c, ?_⟩
    have hact := actConj_rowRev b₁ b₂ ((rowRev n m).symm P)
    rw [(rowRev n m).apply_symm_apply P, hc, map_smul, (rowRev n m).apply_symm_apply P] at hact
    exact hact

private lemma rowRev_unipotent_iff {n m : ℕ} (P : MatPoly n m) :
    IsUnipotentInvariant (actConj n m) P ↔
      IsUnipotentInvariant (actTrans n m) ((rowRev n m).symm P) := by
  constructor
  · intro hU u₁ u₂ hu₁ hu₂
    have hu₁' : IsUpperUnitriangular (conjRevGL u₁ : Matrix (Fin n) (Fin n) ℂ) :=
      (conjRevGL_upperUnitriangular u₁).mp hu₁
    have hact := actConj_rowRev (conjRevGL u₁) u₂ ((rowRev n m).symm P)
    rw [(rowRev n m).apply_symm_apply P, conjRevGL_involutive u₁, hU _ _ hu₁' hu₂] at hact
    have hsym := congrArg (rowRev n m).symm hact
    simpa [AlgEquiv.symm_apply_apply] using hsym.symm
  · intro hU u₁ u₂ hu₁ hu₂
    have hu₁' : IsUpperUnitriangular (conjRevGL u₁ : Matrix (Fin n) (Fin n) ℂ) :=
      (conjRevGL_upperUnitriangular u₁).mp hu₁
    have hact := actConj_rowRev u₁ u₂ ((rowRev n m).symm P)
    rw [(rowRev n m).apply_symm_apply P, hU _ _ hu₁' hu₂, (rowRev n m).apply_symm_apply P] at hact
    exact hact

private lemma rowRev_torus_iff {n m : ℕ} (P : MatPoly n m) :
    IsTorusWeightVector (actConj n m) P ↔
      IsTorusWeightVector (actTrans n m) ((rowRev n m).symm P) := by
  have hne : P ≠ 0 ↔ (rowRev n m).symm P ≠ 0 := by
    constructor
    · intro h h0; apply h; simpa using congrArg (rowRev n m) h0
    · intro h h0; apply h; simp [h0]
  constructor
  · rintro ⟨hP0, hU, w₁, w₂, hw⟩
    refine ⟨hne.mp hP0, (rowRev_unipotent_iff P).mp hU, fun i => -(w₁ (Fin.rev i)), w₂, fun t s => ?_⟩
    have hact := actConj_rowRev (diagGL (fun i => (t (Fin.rev i))⁻¹)) (diagGL s) ((rowRev n m).symm P)
    rw [(rowRev n m).apply_symm_apply P, conjRevGL_diagGL] at hact
    have htsub : (fun i : Fin n => ((t (Fin.rev (Fin.rev i)))⁻¹)⁻¹) = t := by
      ext i; simp [Fin.rev_rev]
    rw [htsub] at hact
    rw [hw (fun i => (t (Fin.rev i))⁻¹) s] at hact
    have hsym := congrArg (rowRev n m).symm hact
    rw [map_smul, AlgEquiv.symm_apply_apply] at hsym
    rw [← hsym]
    congr 2
    have hreidx : (∏ i : Fin n, (((t i.rev)⁻¹ ^ w₁ i : ℂˣ) : ℂ)) =
        ∏ j : Fin n, (((t j)⁻¹ ^ w₁ j.rev : ℂˣ) : ℂ) := by
      simpa [revEquiv, Fin.rev_rev] using
        Equiv.prod_comp (revEquiv n) (fun j : Fin n => (((t j)⁻¹ ^ w₁ j.rev : ℂˣ) : ℂ))
    rw [hreidx]
    refine Finset.prod_congr rfl fun j _ => ?_
    simp only [Units.val_zpow_eq_zpow_val, Units.val_inv_eq_inv_val, _root_.inv_zpow, _root_.zpow_neg]
  · rintro ⟨hP0, hU, w₁, w₂, hw⟩
    refine ⟨hne.mpr hP0, (rowRev_unipotent_iff P).mpr hU, fun i => -(w₁ (Fin.rev i)), w₂, fun t s => ?_⟩
    have hact := actConj_rowRev (diagGL t) (diagGL s) ((rowRev n m).symm P)
    rw [(rowRev n m).apply_symm_apply P, conjRevGL_diagGL, hw _ s, map_smul,
      (rowRev n m).apply_symm_apply P] at hact
    rw [hact]
    congr 2
    rw [← Equiv.prod_comp (revEquiv n) (fun i => ((t i ^ (-(w₁ (Fin.rev i))) : ℂˣ) : ℂ))]
    refine Finset.prod_congr rfl fun i _ => ?_
    simp only [revEquiv, Equiv.coe_fn_mk, Fin.rev_rev, Units.val_zpow_eq_zpow_val,
      Units.val_inv_eq_inv_val, _root_.zpow_neg, _root_.inv_zpow]

private lemma bottomLeftMinor_algebraicIndependent (n m : ℕ) :
    AlgebraicIndependent ℂ (bottomLeftMinor n m) := by
  rw [algebraicIndependent_iff_injective_aeval]
  let r := min n m
  let s : Fin r → ℂˣ := fun k =>
    if (Equiv.Perm.sign (revEquiv (k.1 + 1)) : ℤ) = 1 then 1 else -1
  have hs_val : ∀ k : Fin r, (s k : ℂ) = ((Equiv.Perm.sign (revEquiv (k.1 + 1)) : ℤ) : ℂ) := by
    intro k
    rcases Int.units_eq_one_or (Equiv.Perm.sign (revEquiv (k.1 + 1))) with h | h <;> simp [s, h]
  let scaleAlg : MvPolynomial (Fin r) ℂ ≃ₐ[ℂ] MvPolynomial (Fin r) ℂ :=
    AlgEquiv.ofAlgHom (MvPolynomial.aeval (fun k => (s k : ℂ) • X k))
      (MvPolynomial.aeval (fun k => ((s k)⁻¹ : ℂ) • X k))
      (by
        apply MvPolynomial.algHom_ext
        intro k
        rw [AlgHom.comp_apply, AlgHom.id_apply, aeval_X, map_smul, aeval_X, smul_smul,
          ← Units.val_inv_eq_inv_val, ← Units.val_mul, inv_mul_cancel, Units.val_one, one_smul])
      (by
        apply MvPolynomial.algHom_ext
        intro k
        rw [AlgHom.comp_apply, AlgHom.id_apply, aeval_X, map_smul, aeval_X, smul_smul,
          ← Units.val_inv_eq_inv_val, ← Units.val_mul, mul_inv_cancel, Units.val_one, one_smul])
  have hcomp : ((rowRev n m).symm : MatPoly n m →ₐ[ℂ] MatPoly n m).comp
      (MvPolynomial.aeval (bottomLeftMinor n m)) =
      (MvPolynomial.aeval (leadingMinor n m)).comp (scaleAlg : MvPolynomial (Fin r) ℂ →ₐ[ℂ] MvPolynomial (Fin r) ℂ) := by
    apply MvPolynomial.algHom_ext
    intro k
    rw [AlgHom.comp_apply, AlgHom.comp_apply]
    change (rowRev n m).symm ((MvPolynomial.aeval (bottomLeftMinor n m)) (X k)) =
      (MvPolynomial.aeval (leadingMinor n m)) (scaleAlg (X k))
    rw [aeval_X, rowRev_symm_bottomLeftMinor, ← hs_val k]
    have hs_app : scaleAlg (X k) = (s k : ℂ) • X k := by
      simp [scaleAlg, AlgEquiv.ofAlgHom_apply]
    rw [hs_app, map_smul, aeval_X]
  have hinj_lhs : Function.Injective (((MvPolynomial.aeval (leadingMinor n m)).comp
      (scaleAlg : MvPolynomial (Fin r) ℂ →ₐ[ℂ] MvPolynomial (Fin r) ℂ)) :
      MvPolynomial (Fin r) ℂ → MatPoly n m) :=
    (algebraicIndependent_iff_injective_aeval.mp (leadingMinor_algebraicIndependent n m)).comp
      scaleAlg.injective
  rw [← hcomp] at hinj_lhs
  change Function.Injective ((rowRev n m).symm ∘ MvPolynomial.aeval (bottomLeftMinor n m)) at hinj_lhs
  exact Function.Injective.of_comp hinj_lhs

end OMA.S_mo_377532

open OMA.S_mo_377532

theorem OMA.solution : type_of% @OMA.S_mo_377532.main := by
  intro n m
  have hTrans : ∀ P : MatPoly n m,
      (IsBorelHighestWeightVector (actTrans n m) P ↔
        IsTorusWeightVector (actTrans n m) P) ∧
      (IsBorelHighestWeightVector (actTrans n m) P ↔
        ∃ (c : ℂ) (_ : c ≠ 0) (a : Fin (min n m) → ℕ),
          P = MvPolynomial.C c * ∏ k : Fin (min n m), leadingMinor n m k ^ a k) ∧
      (IsUnipotentInvariant (actTrans n m) P ↔
        P ∈ Algebra.adjoin ℂ (Set.range (leadingMinor n m))) := by
    intro P
    have hBM : IsBorelHighestWeightVector (actTrans n m) P ↔
        ∃ (c : ℂ) (_ : c ≠ 0) (a : Fin (min n m) → ℕ),
          P = MvPolynomial.C c * ∏ k : Fin (min n m), leadingMinor n m k ^ a k := by
      constructor
      · intro hB
        refine unipotent_torus_imp_monomial hB.1 (borel_imp_unipotent_actTrans hB) fun t => ?_
        have hdt : OMA.S_mo_377532.IsUpperTriangular ((diagGL t : Matrix.GeneralLinearGroup (Fin n) ℂ) :
            Matrix (Fin n) (Fin n) ℂ) := by
          intro i j hij; simp [diagGL_val, hij.ne']
        exact hB.2 (diagGL t) 1 hdt upperTriangular_one
      · rintro ⟨c, hc, a, rfl⟩
        exact (actTrans_monomial_hwv c hc a).2
    have hBT : IsBorelHighestWeightVector (actTrans n m) P ↔
        IsTorusWeightVector (actTrans n m) P := by
      constructor
      · intro hB
        rcases hBM.mp hB with ⟨c, hc, a, rfl⟩
        exact (actTrans_monomial_hwv c hc a).1
      · intro hT
        apply hBM.mpr
        refine unipotent_torus_imp_monomial hT.1 hT.2.1 fun t => ?_
        rcases hT.2.2 with ⟨w₁, w₂, hw⟩
        exact ⟨_, hw t 1⟩
    have hUA : IsUnipotentInvariant (actTrans n m) P ↔
        P ∈ Algebra.adjoin ℂ (Set.range (leadingMinor n m)) :=
      ⟨unipotent_imp_adjoin_actTrans, actTrans_adjoin_unipotent⟩
    exact ⟨hBT, hBM, hUA⟩
  have hConj : ∀ P : MatPoly n m,
      (IsBorelHighestWeightVector (actConj n m) P ↔
        IsTorusWeightVector (actConj n m) P) ∧
      (IsBorelHighestWeightVector (actConj n m) P ↔
        ∃ (c : ℂ) (_ : c ≠ 0) (a : Fin (min n m) → ℕ),
          P = MvPolynomial.C c * ∏ k : Fin (min n m), bottomLeftMinor n m k ^ a k) ∧
      (IsUnipotentInvariant (actConj n m) P ↔
        P ∈ Algebra.adjoin ℂ (Set.range (bottomLeftMinor n m))) := by
    intro P
    have hT := hTrans ((rowRev n m).symm P)
    refine ⟨?_, ?_, ?_⟩
    · rw [rowRev_borel_iff, rowRev_torus_iff]
      exact hT.1
    · rw [rowRev_borel_iff, hT.2.1]
      constructor
      · rintro ⟨c, hc, a, hP⟩
        have hrow := congrArg (rowRev n m) hP
        rw [(rowRev n m).apply_symm_apply P, map_mul, ← MvPolynomial.algebraMap_eq,
          AlgEquiv.commutes, MvPolynomial.algebraMap_eq, map_prod] at hrow
        simp_rw [map_pow, rowRev_leadingMinor, smul_pow, finset_prod_smul_eq] at hrow
        let factor : ℂ := ∏ k : Fin (min n m),
          ((Equiv.Perm.sign (revEquiv (k.1 + 1)) : ℤ) : ℂ) ^ a k
        have hfac : factor ≠ 0 := by
          refine Finset.prod_ne_zero_iff.mpr fun k _ => pow_ne_zero _ ?_
          rcases Int.units_eq_one_or (Equiv.Perm.sign (revEquiv (k.1 + 1))) with h | h <;>
            simp [h]
        refine ⟨c * factor, mul_ne_zero hc hfac, a, ?_⟩
        rw [hrow, MvPolynomial.C_mul, mul_assoc]
        congr 1
        rw [MvPolynomial.C_eq_smul_one, smul_mul_assoc, one_mul]
      · rintro ⟨c, hc, a, rfl⟩
        rw [map_mul, ← MvPolynomial.algebraMap_eq, AlgEquiv.commutes, MvPolynomial.algebraMap_eq,
          map_prod]
        simp_rw [map_pow, rowRev_symm_bottomLeftMinor, smul_pow, finset_prod_smul_eq]
        let factor : ℂ := ∏ k : Fin (min n m),
          ((Equiv.Perm.sign (revEquiv (k.1 + 1)) : ℤ) : ℂ) ^ a k
        have hfac : factor ≠ 0 := by
          refine Finset.prod_ne_zero_iff.mpr fun k _ => pow_ne_zero _ ?_
          rcases Int.units_eq_one_or (Equiv.Perm.sign (revEquiv (k.1 + 1))) with h | h <;>
            simp [h]
        refine ⟨c * factor, mul_ne_zero hc hfac, a, ?_⟩
        rw [MvPolynomial.C_mul, mul_assoc]
        congr 1
        rw [MvPolynomial.C_eq_smul_one, smul_mul_assoc, one_mul]
    · rw [rowRev_unipotent_iff, rowRev_adjoin_iff]
      exact hT.2.2
  exact ⟨hTrans, hConj, leadingMinor_algebraicIndependent n m, bottomLeftMinor_algebraicIndependent n m⟩
