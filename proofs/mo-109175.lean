import OMAStatements.S_mo_109175

/-!
# Proof for MathOverflow 109175

Proves `OMA.S_mo_109175.main`: the block Schur sweep evaluates `(tridiag A B n A).charpoly.eval t`
for every `t` outside the finite set of poles of the rational-function Schur complements
`D_k(t) = (t I - A) - Bᵀ D_{k-1}(t)⁻¹ B` and their inverses. Over `RatFunc ℝ`, every
`(tridiag (X I - A) (-B) (k + 1) (X I - A)).det` equals the characteristic polynomial of a real
matrix and is therefore nonzero, so strong induction with `Matrix.det_fromBlocks₁₁` proves every
`D_k` is invertible over `RatFunc ℝ`, and restricting `RatFunc.eval` to `{r | denom r eval t ≠ 0}`
transports the identity to `ℝ`.
-/

open Matrix

private def firstRowK {K : Type*} [Zero K] {d : ℕ} (B : Matrix (Fin d) (Fin d) K) :
    (n : ℕ) → Matrix (Fin d) (OMA.S_mo_109175.Blocks d n) K
  | 0 => 0
  | _n + 1 => Matrix.fromCols B 0

private def tridiagK {K : Type*} [Zero K] {d : ℕ}
    (A B : Matrix (Fin d) (Fin d) K) :
    (n : ℕ) → Matrix (Fin d) (Fin d) K →
      Matrix (OMA.S_mo_109175.Blocks d n) (OMA.S_mo_109175.Blocks d n) K
  | 0, _ => 0
  | n + 1, D => fromBlocks D (firstRowK B n) (firstRowK B n)ᵀ (tridiagK A B n A)

private noncomputable def sweepK {K : Type*} [Field K] {d : ℕ}
    (A B : Matrix (Fin d) (Fin d) K) : ℕ → Matrix (Fin d) (Fin d) K → K
  | 0, _ => 1
  | n + 1, D => D.det * sweepK A B n (A - Bᵀ * D⁻¹ * B)

private noncomputable def schurK {K : Type*} [Field K] {d : ℕ}
    (A B : Matrix (Fin d) (Fin d) K) : ℕ → Matrix (Fin d) (Fin d) K → Matrix (Fin d) (Fin d) K
  | 0, D => D
  | k + 1, D => schurK A B k (A - Bᵀ * D⁻¹ * B)

private lemma schurK_succ {K : Type*} [Field K] {d : ℕ}
    (A B D : Matrix (Fin d) (Fin d) K) (k : ℕ) :
    schurK A B (k + 1) D = A - Bᵀ * (schurK A B k D)⁻¹ * B := by
  induction k generalizing D with
  | zero => rfl
  | succ k ih =>
    simpa [schurK] using ih (A - Bᵀ * D⁻¹ * B)

private lemma sweepK_eq_sweep {d : ℕ} (A B : Matrix (Fin d) (Fin d) ℝ) :
    ∀ (n : ℕ) (D : Matrix (Fin d) (Fin d) ℝ),
      sweepK A B n D = OMA.S_mo_109175.sweep A B n D
  | 0, _ => rfl
  | n + 1, D => by
    simp [sweepK, OMA.S_mo_109175.sweep, sweepK_eq_sweep A B n]

private lemma tridiagK_sub_rankOne {K : Type*} [Field K] {d n : ℕ}
    (A B E : Matrix (Fin d) (Fin d) K) :
    tridiagK A B (n + 1) A - (firstRowK B (n + 1))ᵀ * E * firstRowK B (n + 1) =
      tridiagK A B (n + 1) (A - Bᵀ * E * B) := by
  ext i j
  rcases i with i | i <;> rcases j with j | j
  · simp [tridiagK, firstRowK, Matrix.mul_apply, Finset.sum_mul]
  · simp [tridiagK, firstRowK]
  · simp [tridiagK, firstRowK, Matrix.mul_apply]
  · simp [tridiagK, firstRowK]

private lemma det_tridiagK_eq_sweepK {K : Type*} [Field K] {d : ℕ} :
    ∀ (n : ℕ) (A B D : Matrix (Fin d) (Fin d) K),
      (∀ k, k + 1 < n → (schurK A B k D).det ≠ 0) →
      (tridiagK A B n D).det = sweepK A B n D
  | 0, _, _, _, _ => by
    simp [tridiagK, sweepK]
  | 1, A, B, D, _ => by
    simp only [tridiagK, sweepK, firstRowK]
    rw [Matrix.transpose_zero, Matrix.det_fromBlocks_zero₂₁,
      Matrix.det_isEmpty (A := (0 : Matrix (Fin 0) (Fin 0) K)), mul_one]
  | m + 2, A, B, D, h => by
    have hD0 : D.det ≠ 0 := h 0 (by omega)
    cases (D.isUnit_iff_isUnit_det.mpr (isUnit_iff_ne_zero.mpr hD0)).nonempty_invertible
    rw [tridiagK, Matrix.det_fromBlocks₁₁, Matrix.invOf_eq_nonsing_inv, tridiagK_sub_rankOne,
      det_tridiagK_eq_sweepK (m + 1) A B (A - Bᵀ * D⁻¹ * B)]
    · rfl
    · intro k hk
      exact h (k + 1) (by omega)

private lemma fromBlocks_sub_fromBlocks {R m n : Type*} [Sub R]
    (A₁ A₂ : Matrix m m R) (B₁ B₂ : Matrix m n R)
    (C₁ C₂ : Matrix n m R) (D₁ D₂ : Matrix n n R) :
    fromBlocks A₁ B₁ C₁ D₁ - fromBlocks A₂ B₂ C₂ D₂ =
      fromBlocks (A₁ - A₂) (B₁ - B₂) (C₁ - C₂) (D₁ - D₂) := by
  ext i j
  rcases i with i | i <;> rcases j with j | j <;> simp

private lemma scalar_sub_map_tridiag {R : Type*} [CommRing R] {d : ℕ}
    (f : ℝ →+* R) (t : R) (A B : OMA.S_mo_109175.Block d) :
    ∀ (n : ℕ) (D : OMA.S_mo_109175.Block d),
      Matrix.scalar (OMA.S_mo_109175.Blocks d n) t -
          (OMA.S_mo_109175.tridiag A B n D).map f =
        tridiagK (Matrix.scalar (Fin d) t - A.map f) (-(B.map f)) n
          (Matrix.scalar (Fin d) t - D.map f)
  | 0, _ => by
    ext i
    exact Fin.elim0 i
  | n + 1, D => by
    have hfr : (-(OMA.S_mo_109175.firstRow B n)).map f = firstRowK (-(B.map f)) n := by
      cases n <;> ext i j
      · exact Fin.elim0 j
      · rcases j with j | j <;> simp [OMA.S_mo_109175.firstRow, firstRowK]
    have hscalar :
        Matrix.scalar (Fin d ⊕ OMA.S_mo_109175.Blocks d n) t =
          fromBlocks (Matrix.scalar (Fin d) t) 0 0
            (Matrix.scalar (OMA.S_mo_109175.Blocks d n) t) := by
      ext i j
      rcases i with i | i <;> rcases j with j | j <;> simp [Matrix.scalar, Matrix.diagonal]
    rw [hscalar, OMA.S_mo_109175.tridiag, Matrix.fromBlocks_map, fromBlocks_sub_fromBlocks,
      tridiagK, scalar_sub_map_tridiag f t A B n A]
    have hfr_neg : -((OMA.S_mo_109175.firstRow B n).map f) = firstRowK (-(B.map f)) n := by
      simpa [Matrix.map_neg] using hfr
    have hfrT_neg : -((OMA.S_mo_109175.firstRow B n)ᵀ.map f) =
        (firstRowK (-(B.map f)) n)ᵀ := by
      rw [← hfr_neg, Matrix.transpose_map, Matrix.transpose_neg]
    rw [zero_sub, zero_sub, hfr_neg, hfrT_neg]

private lemma det_tridiag_ratFunc_ne_zero {d : ℕ} (A B : OMA.S_mo_109175.Block d) (k : ℕ) :
    (tridiagK (Matrix.scalar (Fin d) (RatFunc.X : RatFunc ℝ) - A.map RatFunc.C)
      (-(B.map RatFunc.C)) k
      (Matrix.scalar (Fin d) (RatFunc.X : RatFunc ℝ) - A.map RatFunc.C)).det ≠ 0 := by
  let M := OMA.S_mo_109175.tridiag A B k A
  have hmat :
      tridiagK (Matrix.scalar (Fin d) (RatFunc.X : RatFunc ℝ) - A.map RatFunc.C)
        (-(B.map RatFunc.C)) k
        (Matrix.scalar (Fin d) (RatFunc.X : RatFunc ℝ) - A.map RatFunc.C) =
      ((algebraMap (Polynomial ℝ) (RatFunc ℝ)).mapMatrix M.charmatrix) := by
    rw [← scalar_sub_map_tridiag RatFunc.C RatFunc.X A B k A]
    ext i j
    rcases eq_or_ne i j with rfl | hij
    · simp [M, RatFunc.algebraMap_X, RatFunc.algebraMap_C]
    · simp [M, hij, RatFunc.algebraMap_C]
  rw [hmat, ← RingHom.map_det, ← Matrix.charpoly]
  exact (map_ne_zero_iff _ (IsFractionRing.injective (Polynomial ℝ) (RatFunc ℝ))).mpr
    (Matrix.charpoly_monic M).ne_zero

private lemma schurK_ratFunc_det_ne_zero {d : ℕ} (A B : OMA.S_mo_109175.Block d) :
    ∀ k : ℕ,
      (schurK (Matrix.scalar (Fin d) (RatFunc.X : RatFunc ℝ) - A.map RatFunc.C)
        (-(B.map RatFunc.C)) k
        (Matrix.scalar (Fin d) (RatFunc.X : RatFunc ℝ) - A.map RatFunc.C)).det ≠ 0 := by
  let AR := Matrix.scalar (Fin d) (RatFunc.X : RatFunc ℝ) - A.map RatFunc.C
  let BR := -(B.map RatFunc.C)
  intro k
  induction k using Nat.strong_induction_on with
  | h k ih =>
    have hdet : (tridiagK AR BR (k + 1) AR).det = sweepK AR BR (k + 1) AR :=
      det_tridiagK_eq_sweepK (k + 1) AR BR AR (fun j hj => ih j (by omega))
    have hprod :
        sweepK AR BR (k + 1) AR =
          (∏ j ∈ Finset.range k, (schurK AR BR j AR).det) * (schurK AR BR k AR).det := by
      clear hdet ih
      suffices ∀ m D,
          sweepK AR BR (m + 1) D =
            (∏ j ∈ Finset.range m, (schurK AR BR j D).det) * (schurK AR BR m D).det from
        this k AR
      intro m
      induction m with
      | zero =>
        intro D
        simp [sweepK, schurK]
      | succ m ihm =>
        intro D
        rw [sweepK, ihm (AR - BRᵀ * D⁻¹ * BR)]
        rw [Finset.prod_range_succ', mul_assoc]
        simp only [schurK, Matrix.mul_assoc]
        ring
    have hne : (tridiagK AR BR (k + 1) AR).det ≠ 0 := det_tridiag_ratFunc_ne_zero A B (k + 1)
    rw [hdet, hprod] at hne
    exact right_ne_zero_of_mul hne

private def goodSubring (t : ℝ) : Subring (RatFunc ℝ) where
  carrier := {r : RatFunc ℝ | (RatFunc.denom r).eval t ≠ 0}
  zero_mem' := by simp
  one_mem' := by simp
  add_mem' {x y} hx hy := by
    intro h
    rcases RatFunc.denom_add_dvd x y with ⟨q, hq⟩
    have h0 := congrArg (Polynomial.eval t) hq
    simp only [Polynomial.eval_mul, h, zero_mul] at h0
    exact (mul_eq_zero.mp h0).elim hx hy
  mul_mem' {x y} hx hy := by
    intro h
    rcases RatFunc.denom_mul_dvd x y with ⟨q, hq⟩
    have h0 := congrArg (Polynomial.eval t) hq
    simp only [Polynomial.eval_mul, h, zero_mul] at h0
    exact (mul_eq_zero.mp h0).elim hx hy
  neg_mem' {x} hx := by
    have hneg : -x = RatFunc.C (-1) * x := by simp [map_neg, map_one]
    intro h
    rw [hneg] at h
    rcases RatFunc.denom_mul_dvd (RatFunc.C (-1)) x with ⟨q, hq⟩
    have h0 := congrArg (Polynomial.eval t) hq
    simp only [RatFunc.denom_C, one_mul, Polynomial.eval_mul, h,
      zero_mul] at h0
    exact hx h0

private noncomputable def evalGoodHom (t : ℝ) : goodSubring t →+* ℝ where
  toFun x := RatFunc.eval (RingHom.id ℝ) t x.1
  map_one' := by simp
  map_zero' := by simp
  map_add' x y := RatFunc.eval_add (f := RingHom.id ℝ) (a := t) x.2 y.2
  map_mul' x y := RatFunc.eval_mul (f := RingHom.id ℝ) (a := t) x.2 y.2

private lemma eval_inv_of_good {d : ℕ} (t : ℝ)
    (M N : Matrix (Fin d) (Fin d) (RatFunc ℝ)) (hMN : M * N = 1)
    (hM : ∀ i j, M i j ∈ goodSubring t) (hN : ∀ i j, N i j ∈ goodSubring t) :
    (M.map (RatFunc.eval (RingHom.id ℝ) t)).det ≠ 0 ∧
      (M.map (RatFunc.eval (RingHom.id ℝ) t))⁻¹ =
        N.map (RatFunc.eval (RingHom.id ℝ) t) := by
  let Mg : Matrix (Fin d) (Fin d) (goodSubring t) := fun i j => ⟨M i j, hM i j⟩
  let Ng : Matrix (Fin d) (Fin d) (goodSubring t) := fun i j => ⟨N i j, hN i j⟩
  have hMgNg : Mg * Ng = 1 := by
    ext i j
    have hι : (goodSubring t).subtype.mapMatrix (Mg * Ng) =
        (goodSubring t).subtype.mapMatrix 1 := by
      rw [map_mul, map_one]
      exact hMN
    exact congr_fun (congr_fun hι i) j
  have hmul :
      M.map (RatFunc.eval (RingHom.id ℝ) t) * N.map (RatFunc.eval (RingHom.id ℝ) t) = 1 := by
    have h1 : (evalGoodHom t).mapMatrix (Mg * Ng) = (evalGoodHom t).mapMatrix 1 :=
      congrArg ((evalGoodHom t).mapMatrix) hMgNg
    rw [map_mul, map_one] at h1
    exact h1
  have hdet_mul :
      (M.map (RatFunc.eval (RingHom.id ℝ) t)).det *
        (N.map (RatFunc.eval (RingHom.id ℝ) t)).det = 1 := by
    rw [← Matrix.det_mul, hmul, Matrix.det_one]
  exact ⟨left_ne_zero_of_mul_eq_one hdet_mul, Matrix.inv_eq_right_inv hmul⟩

/-- Evaluates the characteristic polynomial of a repeated block tridiagonal matrix via Schur
sweeps away from the finitely many poles of the rational Schur iterates. -/
theorem OMA.solution : type_of% @OMA.S_mo_109175.main := by
  intro d n A B
  let AR := Matrix.scalar (Fin d) (RatFunc.X : RatFunc ℝ) - A.map RatFunc.C
  let BR := -(B.map RatFunc.C)
  let polys : Finset (Polynomial ℝ) :=
    ((Finset.range (n + 1)).biUnion fun k =>
      Finset.univ.biUnion fun p : Fin d × Fin d =>
        {RatFunc.denom (schurK AR BR k AR p.1 p.2),
          RatFunc.denom ((schurK AR BR k AR)⁻¹ p.1 p.2)})
  let S : Finset ℝ := polys.biUnion fun q => q.roots.toFinset
  refine ⟨S, ?_⟩
  intro t htS
  have hgood_k : ∀ k ≤ n, ∀ i j,
      schurK AR BR k AR i j ∈ goodSubring t ∧
        (schurK AR BR k AR)⁻¹ i j ∈ goodSubring t := by
    intro k hk i j
    have hnot : ∀ r : RatFunc ℝ,
        RatFunc.denom r ∈ polys → r ∈ goodSubring t := by
      intro r hr hzero
      apply htS
      exact Finset.mem_biUnion.mpr ⟨RatFunc.denom r, hr,
        Multiset.mem_toFinset.mpr ((Polynomial.mem_roots (RatFunc.denom_ne_zero r)).mpr hzero)⟩
    have hmem1 : RatFunc.denom (schurK AR BR k AR i j) ∈ polys :=
      Finset.mem_biUnion.mpr ⟨k, Finset.mem_range.mpr (by omega),
        Finset.mem_biUnion.mpr ⟨(i, j), Finset.mem_univ _, by simp⟩⟩
    have hmem2 : RatFunc.denom ((schurK AR BR k AR)⁻¹ i j) ∈ polys :=
      Finset.mem_biUnion.mpr ⟨k, Finset.mem_range.mpr (by omega),
        Finset.mem_biUnion.mpr ⟨(i, j), Finset.mem_univ _, by simp⟩⟩
    exact ⟨hnot _ hmem1, hnot _ hmem2⟩
  let At := Matrix.scalar (Fin d) t - A
  let Bt := -B
  have hAR_eval : AR.map (RatFunc.eval (RingHom.id ℝ) t) = At := by
    ext i j
    rcases eq_or_ne i j with rfl | hij
    · have hX : (RatFunc.X : RatFunc ℝ) ∈ goodSubring t := by simp [goodSubring]
      have hC : RatFunc.C (A i i) ∈ goodSubring t := by simp [goodSubring]
      have hsub := (evalGoodHom t).map_sub ⟨RatFunc.X, hX⟩ ⟨RatFunc.C (A i i), hC⟩
      simpa [AR, At, evalGoodHom, Matrix.scalar_apply, Matrix.diagonal_apply_eq] using hsub
    · have hC : RatFunc.C (A i j) ∈ goodSubring t := by simp [goodSubring]
      have hneg := (evalGoodHom t).map_neg ⟨RatFunc.C (A i j), hC⟩
      simpa [AR, At, evalGoodHom, Matrix.scalar_apply, Matrix.diagonal_apply_ne, hij] using hneg
  have hBR_eval : BR.map (RatFunc.eval (RingHom.id ℝ) t) = Bt := by
    ext i j
    have hC : RatFunc.C (B i j) ∈ goodSubring t := by simp [goodSubring]
    have hneg := (evalGoodHom t).map_neg ⟨RatFunc.C (B i j), hC⟩
    simpa [BR, Bt, evalGoodHom] using hneg
  have heval_schur : ∀ k ≤ n,
      (schurK AR BR k AR).map (RatFunc.eval (RingHom.id ℝ) t) = schurK At Bt k At ∧
        (k + 1 < n → (schurK At Bt k At).det ≠ 0) := by
    intro k
    induction k with
    | zero =>
      intro hk
      refine ⟨hAR_eval, ?_⟩
      intro _
      have hMN := Matrix.mul_nonsing_inv (schurK AR BR 0 AR)
        (isUnit_iff_ne_zero.mpr (schurK_ratFunc_det_ne_zero A B 0))
      have hres := eval_inv_of_good t (schurK AR BR 0 AR) (schurK AR BR 0 AR)⁻¹ hMN
        (fun i j => (hgood_k 0 hk i j).1) (fun i j => (hgood_k 0 hk i j).2)
      rw [← hAR_eval]
      exact hres.1
    | succ k ih =>
      intro hk
      have hk' : k ≤ n := by omega
      obtain ⟨heqk, _⟩ := ih hk'
      have hMN := Matrix.mul_nonsing_inv (schurK AR BR k AR)
        (isUnit_iff_ne_zero.mpr (schurK_ratFunc_det_ne_zero A B k))
      have hinv := eval_inv_of_good t (schurK AR BR k AR) (schurK AR BR k AR)⁻¹ hMN
        (fun i j => (hgood_k k hk' i j).1) (fun i j => (hgood_k k hk' i j).2)
      have heqk1 : (schurK AR BR (k + 1) AR).map (RatFunc.eval (RingHom.id ℝ) t) =
          schurK At Bt (k + 1) At := by
        rw [schurK_succ, schurK_succ]
        let ARg : Matrix (Fin d) (Fin d) (goodSubring t) := fun i j =>
          ⟨AR i j, (hgood_k 0 (Nat.zero_le _) i j).1⟩
        let BRg : Matrix (Fin d) (Fin d) (goodSubring t) := fun i j =>
          ⟨BR i j, (goodSubring t).neg_mem (by simp [goodSubring] : RatFunc.C (B i j) ∈ goodSubring t)⟩
        let Ng : Matrix (Fin d) (Fin d) (goodSubring t) := fun i j =>
          ⟨(schurK AR BR k AR)⁻¹ i j, (hgood_k k hk' i j).2⟩
        have hstep : (AR - BRᵀ * (schurK AR BR k AR)⁻¹ * BR).map
            (RatFunc.eval (RingHom.id ℝ) t) =
            (evalGoodHom t).mapMatrix (ARg - BRgᵀ * Ng * BRg) := by
          have hι : AR - BRᵀ * (schurK AR BR k AR)⁻¹ * BR =
              (goodSubring t).subtype.mapMatrix (ARg - BRgᵀ * Ng * BRg) := by
            rw [map_sub, map_mul, map_mul]
            rfl
          rw [hι]
          rfl
        rw [hstep, map_sub, map_mul, map_mul]
        have hARt : (evalGoodHom t).mapMatrix ARg = At := hAR_eval
        have hBRt : (evalGoodHom t).mapMatrix BRg = Bt := hBR_eval
        have hBRtT : (evalGoodHom t).mapMatrix BRgᵀ = Btᵀ := by
          rw [← hBRt]
          rfl
        have hNgt : (evalGoodHom t).mapMatrix Ng = (schurK At Bt k At)⁻¹ := by
          rw [← heqk, hinv.2]
          rfl
        rw [hARt, hBRtT, hNgt, hBRt]
      refine ⟨heqk1, ?_⟩
      intro _
      have hMN' := Matrix.mul_nonsing_inv (schurK AR BR (k + 1) AR)
        (isUnit_iff_ne_zero.mpr (schurK_ratFunc_det_ne_zero A B (k + 1)))
      have hres' := eval_inv_of_good t (schurK AR BR (k + 1) AR)
        (schurK AR BR (k + 1) AR)⁻¹ hMN'
        (fun i j => (hgood_k (k + 1) hk i j).1) (fun i j => (hgood_k (k + 1) hk i j).2)
      rw [← heqk1]
      exact hres'.1
  have hidT : (OMA.S_mo_109175.tridiag A B n A).map (RingHom.id ℝ) =
      OMA.S_mo_109175.tridiag A B n A := by
    ext i j
    rfl
  have hidA : A.map (RingHom.id ℝ) = A := by ext i j; rfl
  have hidB : B.map (RingHom.id ℝ) = B := by ext i j; rfl
  rw [Matrix.eval_charpoly, ← hidT, scalar_sub_map_tridiag (RingHom.id ℝ) t A B n A, hidA, hidB]
  rw [det_tridiagK_eq_sweepK n At Bt At (fun k hk => (heval_schur k (by omega)).2 hk),
    sweepK_eq_sweep]
