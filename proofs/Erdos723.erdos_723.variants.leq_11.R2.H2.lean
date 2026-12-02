import OMAReductions.R_Erdos723_erdos_723_variants_leq_11_R2

/-!
# Non-existence of a projective plane of order 6

Proof of `Erdos723.erdos_723.variants.leq_11.R2.H2`:
no finite projective plane has order 6.

Uses the incidence matrix extraction and mod-3 rank-nullity isotropic-subspace argument
(following the merged Apache-2.0 files `Erdos723.erdos_723.variants.leq_11.R1` and
`Erdos723.erdos_723.variants.leq_11.R1.H1` by `@avivorly`).
-/

-- Step Erdos723.erdos_723.variants.leq_11.R2.H2
-- Credit: @sn31122

namespace OMA_Erdos723_R2_H2

open Configuration Matrix Finset

private lemma incidence_of_order_six {P L : Type} [Membership P L] [Fintype P] [Fintype L]
    [ProjectivePlane P L] (hord : ProjectivePlane.order P L = 6) :
    ∃ inc : Fin 43 → Fin 43 → Bool,
      (∀ l, (Finset.univ.filter fun p => inc l p = true).card = 7) ∧
      (∀ l m, l ≠ m → ∃! p, inc l p = true ∧ inc m p = true) := by
  classical
  have hP : Fintype.card P = 43 := by
    rw [ProjectivePlane.card_points (P := P) L, hord]
    decide
  have hL : Fintype.card L = 43 := by
    rw [ProjectivePlane.card_lines P (L := L), hord]
    decide
  let eP : P ≃ Fin 43 := Fintype.equivFinOfCardEq hP
  let eL : L ≃ Fin 43 := Fintype.equivFinOfCardEq hL
  let inc (l p : Fin 43) : Bool := decide (eP.symm p ∈ eL.symm l)
  have hiff (l p : Fin 43) : inc l p = true ↔ eP.symm p ∈ eL.symm l := by simp [inc]
  refine ⟨inc, ?_, ?_⟩
  · intro l
    let S := Finset.univ.filter fun p => inc l p = true
    have heq : (↑S : Type) ≃ {p : P // p ∈ eL.symm l} :=
      eP.symm.subtypeEquiv (fun p => by simp [S, hiff])
    calc
      S.card = Fintype.card S := (Fintype.card_coe S).symm
      _ = Nat.card {p : P // p ∈ eL.symm l} :=
        (Fintype.card_congr heq).trans Nat.card_eq_fintype_card.symm
      _ = 7 := (ProjectivePlane.pointCount_eq P (eL.symm l)).trans (by rw [hord])
  · intro l m hne
    obtain ⟨p, hp, huniq⟩ := HasPoints.existsUnique_point P L (eL.symm l) (eL.symm m)
      (fun h => hne (eL.symm.injective h))
    refine ⟨eP p, ?_, ?_⟩
    · simpa only [hiff, Equiv.symm_apply_apply] using hp
    · intro q hq
      apply eP.symm.injective
      rw [Equiv.symm_apply_apply]
      exact huniq _ ⟨(hiff _ _).mp hq.1, (hiff _ _).mp hq.2⟩

private def incMat (inc : Fin 43 → Fin 43 → Bool) : Matrix (Fin 43) (Fin 43) ℤ :=
  Matrix.of fun i j => if inc i j = true then 1 else 0

private def onesMat {n : ℕ} {R : Type} [One R] : Matrix (Fin n) (Fin n) R :=
  Matrix.of fun _ _ => 1

private lemma inc_gram (inc : Fin 43 → Fin 43 → Bool)
    (hrow : ∀ i, (Finset.univ.filter fun j => inc i j = true).card = 7)
    (hpair : ∀ i j, i ≠ j → ∃! k, inc i k = true ∧ inc j k = true) :
    incMat inc * (incMat inc)ᵀ = (6 : ℤ) • (1 : Matrix (Fin 43) (Fin 43) ℤ) + onesMat := by
  ext i j
  rw [Matrix.mul_apply]
  have hsum :
      (∑ k : Fin 43, (if inc i k = true then (1 : ℤ) else 0) *
        (if inc j k = true then 1 else 0)) =
      ((Finset.univ.filter fun k => inc i k = true ∧ inc j k = true).card : ℤ) := by
    calc
      _ = ∑ k : Fin 43, if inc i k = true ∧ inc j k = true then (1 : ℤ) else 0 := by
        refine Finset.sum_congr rfl fun k _ => ?_
        by_cases hi : inc i k = true <;> by_cases hj : inc j k = true <;> simp [hi, hj]
      _ = _ := by rw [← Finset.sum_filter]; simp
  change (∑ k : Fin 43, (if inc i k = true then (1 : ℤ) else 0) *
    (if inc j k = true then 1 else 0)) =
      (6 : ℤ) * (1 : Matrix (Fin 43) (Fin 43) ℤ) i j + 1
  rw [hsum]
  by_cases hij : i = j
  · subst hij
    simp [hrow]
  · obtain ⟨pt, hpt, huniq⟩ := hpair i j hij
    have hfilt : (Finset.univ.filter fun k => inc i k = true ∧ inc j k = true) = {pt} := by
      ext k
      simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_singleton]
      exact ⟨huniq k, fun hk => hk ▸ hpt⟩
    simp [hfilt, hij]

private lemma inc_row_sum (inc : Fin 43 → Fin 43 → Bool)
    (hrow : ∀ i, (Finset.univ.filter fun j => inc i j = true).card = 7) (i : Fin 43) :
    ∑ j : Fin 43, incMat inc i j = 7 := by
  change ∑ j : Fin 43, (if inc i j = true then (1 : ℤ) else 0) = 7
  rw [← Finset.sum_filter]
  simp [hrow]

private def sumZero {n : ℕ} {R : Type} [CommRing R] (x : Fin n → R) : Fin (n + 1) → R :=
  Fin.cons (-∑ i, x i) x

private lemma sum_sumZero {n : ℕ} {R : Type} [CommRing R] (x : Fin n → R) :
    ∑ i, sumZero x i = 0 := by
  rw [Fin.sum_univ_succ]; simp [sumZero]

private def restrictMat {n : ℕ} {R : Type} [CommRing R]
    (A : Matrix (Fin (n + 1)) (Fin (n + 1)) R) : Matrix (Fin n) (Fin n) R :=
  Matrix.of fun i j => A i.succ j.succ - A i.succ 0

private lemma restrictMat_mulVec {n : ℕ} {R : Type} [CommRing R]
    (A : Matrix (Fin (n + 1)) (Fin (n + 1)) R) (c : R)
    (hcol : ∀ j, ∑ i, A i j = c) (x : Fin n → R) :
    A *ᵥ sumZero x = sumZero (restrictMat A *ᵥ x) := by
  have htail (i : Fin n) : (A *ᵥ sumZero x) i.succ = (restrictMat A *ᵥ x) i := by
    simp only [Matrix.mulVec, dotProduct, Fin.sum_univ_succ, sumZero, Fin.cons_zero,
      Fin.cons_succ, restrictMat, Matrix.of_apply, sub_mul, Finset.sum_sub_distrib, ← Finset.mul_sum]
    ring
  have htot : ∑ i, (A *ᵥ sumZero x) i = 0 := by
    simp only [Matrix.mulVec, dotProduct]
    rw [Finset.sum_comm]
    simp_rw [← Finset.sum_mul, hcol]
    rw [← Finset.mul_sum, sum_sumZero, mul_zero]
  rw [Fin.sum_univ_succ] at htot
  simp_rw [htail] at htot
  funext i
  refine Fin.cases ?_ (fun j => ?_) i
  · simpa only [sumZero, Fin.cons_zero] using eq_neg_of_add_eq_zero_left htot
  · simpa only [sumZero, Fin.cons_succ] using htail j

private lemma dot_sumZero {n : ℕ} {R : Type} [CommRing R] (x y : Fin n → R) :
    sumZero x ⬝ᵥ sumZero y = x ⬝ᵥ ((1 + onesMat) *ᵥ y) := by
  have h1 : onesMat *ᵥ y = fun _ => ∑ j, y j := by
    ext i; simp [onesMat, Matrix.mulVec, dotProduct]
  rw [Matrix.add_mulVec, Matrix.one_mulVec, h1, dotProduct_add]
  simp only [dotProduct, Fin.sum_univ_succ, sumZero, Fin.cons_zero, Fin.cons_succ,
    neg_mul_neg, ← Finset.sum_mul]
  exact add_comm _ _

private lemma pairing_six (inc : Fin 43 → Fin 43 → Bool)
    (hrow : ∀ i, (Finset.univ.filter fun j => inc i j = true).card = 7)
    (hpair : ∀ i j, i ≠ j → ∃! k, inc i k = true ∧ inc j k = true)
    (x y : Fin 42 → ℤ) :
    let B := restrictMat (incMat inc)ᵀ
    let G : Matrix (Fin 42) (Fin 42) ℤ := 1 + onesMat
    (B *ᵥ x) ⬝ᵥ (G *ᵥ (B *ᵥ y)) = 6 * (x ⬝ᵥ (G *ᵥ y)) := by
  intro B G
  have hcol : ∀ j, ∑ i, (incMat inc)ᵀ i j = 7 := fun j => inc_row_sum inc hrow j
  have hgram : ((incMat inc)ᵀ)ᵀ * (incMat inc)ᵀ = (6 : ℤ) • 1 + onesMat := by
    rw [Matrix.transpose_transpose]
    exact inc_gram inc hrow hpair
  have hones : ∀ u : Fin 43 → ℤ, onesMat *ᵥ u = fun _ => ∑ j, u j := fun u => by
    ext i; simp [onesMat, Matrix.mulVec, dotProduct]
  rw [← dot_sumZero, ← dot_sumZero, ← restrictMat_mulVec _ 7 hcol x,
    ← restrictMat_mulVec _ 7 hcol y]
  have hmv : ((incMat inc)ᵀ *ᵥ sumZero x) ⬝ᵥ ((incMat inc)ᵀ *ᵥ sumZero y) =
      sumZero x ⬝ᵥ ((((incMat inc)ᵀ)ᵀ * (incMat inc)ᵀ) *ᵥ sumZero y) := by
    rw [← Matrix.mulVec_mulVec, dotProduct_mulVec (sumZero x), vecMul_transpose]
  rw [hmv, hgram, Matrix.add_mulVec, Matrix.smul_mulVec, Matrix.one_mulVec, hones, sum_sumZero]
  change sumZero x ⬝ᵥ ((6 : ℤ) • sumZero y + 0) = 6 * (sumZero x ⬝ᵥ sumZero y)
  rw [add_zero, dotProduct_smul, smul_eq_mul]

private def mod3 {n : ℕ} (M : Matrix (Fin n) (Fin n) ℤ) : Matrix (Fin n) (Fin n) (ZMod 3) :=
  M.map (Int.castRingHom (ZMod 3))

private def lift3 {n : ℕ} (x : Fin n → ZMod 3) : Fin n → ℤ := fun i => (x i).val

private lemma red_lift {n : ℕ} (x : Fin n → ZMod 3) :
    (fun i => ((lift3 x i : ℤ) : ZMod 3)) = x := by
  funext i; simp [lift3]

private lemma red_mulVec {n : ℕ} (M : Matrix (Fin n) (Fin n) ℤ) (x : Fin n → ℤ) :
    (fun i => ((M *ᵥ x) i : ZMod 3)) = mod3 M *ᵥ (fun i => (x i : ZMod 3)) := by
  funext i; exact RingHom.map_mulVec (Int.castRingHom (ZMod 3)) M x i

private lemma red_pair {n : ℕ} (G : Matrix (Fin n) (Fin n) ℤ) (x y : Fin n → ℤ) :
    ((x ⬝ᵥ (G *ᵥ y) : ℤ) : ZMod 3) =
      (fun i => (x i : ZMod 3)) ⬝ᵥ (mod3 G *ᵥ fun i => (y i : ZMod 3)) := by
  change (Int.castRingHom (ZMod 3)) (x ⬝ᵥ (G *ᵥ y)) = _
  rw [RingHom.map_dotProduct]
  change (fun i => (x i : ZMod 3)) ⬝ᵥ (fun i => ((G *ᵥ y) i : ZMod 3)) = _
  rw [red_mulVec]

private lemma det_swap21 {F I : Type} [CommRing F] [Fintype I] [DecidableEq I] :
    (Matrix.fromBlocks (0 : Matrix I I F) (1 : Matrix I I F) 1 0).det =
      (-1 : F) ^ Fintype.card I := by
  let L : Matrix (I ⊕ I) (I ⊕ I) F := Matrix.fromBlocks 1 0 1 1
  let U : Matrix (I ⊕ I) (I ⊕ I) F := Matrix.fromBlocks 1 (-1) 0 1
  let D : Matrix (I ⊕ I) (I ⊕ I) F := Matrix.fromBlocks 1 0 0 (-1)
  have hprod : L * U * L * D = Matrix.fromBlocks 0 1 1 0 := by
    simp [L, U, D, Matrix.fromBlocks_multiply]
  have hL : L.det = 1 := by simp [L]
  have hU : U.det = 1 := by simp [U]
  have hD : D.det = (-1 : F) ^ Fintype.card I := by simp [D, Matrix.det_neg]
  rw [← hprod, Matrix.det_mul, Matrix.det_mul, Matrix.det_mul, hL, hU, hD]
  simp

private lemma isotropic_dim_le_20 {I : Type} [Fintype I] [DecidableEq I]
    (hcard : Fintype.card I = 42)
    (G : Matrix I I (ZMod 3))
    (hsym : Gᵀ = G) (hdet : G.det = 1) (U : Submodule (ZMod 3) (I → ZMod 3))
    (hiso : ∀ x ∈ U, ∀ y ∈ U, x ⬝ᵥ (G *ᵥ y) = 0) :
    Module.finrank (ZMod 3) U ≤ 20 := by
  classical
  by_contra! hgt
  have hamb : Module.finrank (ZMod 3) (I → ZMod 3) = 42 := by simp [hcard]
  let bU := Module.finBasis (ZMod 3) U
  let vecs : Fin 21 → (I → ZMod 3) := fun i => bU (Fin.castLE hgt i)
  have hind : LinearIndependent (ZMod 3) vecs :=
    (bU.linearIndependent.comp (Fin.castLE hgt) (Fin.castLE_injective hgt)).map'
      U.subtype (by simp)
  let W := Submodule.span (ZMod 3) (Set.range vecs)
  have hWle : W ≤ U := Submodule.span_le.mpr (by rintro _ ⟨i, rfl⟩; exact (bU _).property)
  have hWdim : Module.finrank (ZMod 3) W = 21 := by
    simpa only [Fintype.card_fin] using finrank_span_eq_card hind
  obtain ⟨C, hC⟩ := Submodule.exists_isCompl W
  have hCdim : Module.finrank (ZMod 3) C = 21 := by
    have hadd := Submodule.finrank_add_eq_of_isCompl hC
    rw [hWdim, hamb] at hadd
    omega
  let e := (Module.finBasisOfFinrankEq (ZMod 3) W hWdim).prod
    (Module.finBasisOfFinrankEq (ZMod 3) C hCdim)
  let bas := e.map (W.prodEquivOfIsCompl C hC)
  have hleft (i : Fin 21) : bas (Sum.inl i) ∈ U := hWle (by
    simp [bas, e, Submodule.coe_prodEquivOfIsCompl'])
  let eqv : (Fin 21 ⊕ Fin 21) ≃ I := Fintype.equivOfCardEq (by simp [hcard])
  let idxBas := bas.reindex eqv
  let std := Pi.basisFun (ZMod 3) I
  let P := std.toMatrix idxBas
  have hP (i j : I) : P i j = idxBas j i := by
    simp [P, std, Module.Basis.toMatrix_apply, Pi.basisFun_repr]
  have hPdet : P.det ≠ 0 := by
    have hmul : P * idxBas.toMatrix std = 1 := std.toMatrix_mul_toMatrix_flip idxBas
    have hd := congrArg Matrix.det hmul
    rw [Matrix.det_mul, Matrix.det_one] at hd
    intro h0; simp [h0] at hd
  let Q := Pᵀ * G * P
  have hQsym : Qᵀ = Q := by simp [Q, Matrix.transpose_mul, hsym, Matrix.mul_assoc]
  let Qb := Matrix.reindex eqv.symm eqv.symm Q
  have hQbsym : Qbᵀ = Qb := by
    ext i j; change Qᵀ (eqv i) (eqv j) = Q (eqv i) (eqv j); rw [hQsym]
  have hQzero (i j : Fin 21) : Qb (Sum.inl i) (Sum.inl j) = 0 := by
    change (Pᵀ * G * P) (eqv (Sum.inl i)) (eqv (Sum.inl j)) = 0
    rw [Matrix.mul_assoc, Matrix.mul_apply]
    simp only [Matrix.transpose_apply, hP, Matrix.mul_apply, idxBas,
      Module.Basis.reindex_apply, Equiv.symm_apply_apply]
    exact hiso _ (hleft i) _ (hleft j)
  let Cmat : Matrix (Fin 21) (Fin 21) (ZMod 3) := Matrix.of fun i j => Qb (Sum.inl i) (Sum.inr j)
  let Dmat : Matrix (Fin 21) (Fin 21) (ZMod 3) := Matrix.of fun i j => Qb (Sum.inr i) (Sum.inr j)
  have hQbform : Qb = Matrix.fromBlocks 0 Cmat Cmatᵀ Dmat := by
    ext (i | i) (j | j)
    · exact hQzero _ _
    · rfl
    · exact congrFun (congrFun hQbsym (Sum.inl j)) (Sum.inr i)
    · rfl
  have hswap : Matrix.fromBlocks 0 1 1 0 * Qb = Matrix.fromBlocks Cmatᵀ Dmat 0 Cmat := by
    rw [hQbform, Matrix.fromBlocks_multiply]; simp
  have hdetEq := congrArg Matrix.det hswap
  rw [Matrix.det_mul, det_swap21, Fintype.card_fin, Matrix.det_fromBlocks_zero₂₁,
    Matrix.det_transpose, show (-1 : ZMod 3) ^ 21 = -1 by decide, neg_one_mul] at hdetEq
  have hQbdet : Qb.det = -(Cmat.det ^ 2) := by rw [sq, ← hdetEq, neg_neg]
  rw [show Qb.det = Q.det from Matrix.det_reindex_self _ _] at hQbdet
  have hsq : P.det ^ 2 = -(Cmat.det ^ 2) := by
    simpa [Q, Matrix.det_mul, Matrix.det_transpose, hdet, sq] using hQbdet
  have hno : ∀ a d : ZMod 3, a ^ 2 = -(d ^ 2) → a = 0 := by decide
  exact hPdet (hno _ _ hsq)

private lemma mod3_gram_props :
    let G : Matrix (Fin 42) (Fin 42) (ZMod 3) := mod3 (1 + onesMat)
    Gᵀ = G ∧ G.det = 1 := by
  have hcast : mod3 (1 + onesMat : Matrix (Fin 42) (Fin 42) ℤ) =
      (1 + onesMat : Matrix (Fin 42) (Fin 42) (ZMod 3)) := by
    ext i j
    change (((1 : Matrix (Fin 42) (Fin 42) ℤ) i j + 1 : ℤ) : ZMod 3) =
      (1 : Matrix (Fin 42) (Fin 42) (ZMod 3)) i j + 1
    by_cases h : i = j
    · simp [Matrix.one_apply, h]; decide
    · simp [h]
  dsimp only
  rw [hcast]
  constructor
  · ext i j
    change (1 : Matrix (Fin 42) (Fin 42) (ZMod 3)) j i + 1 =
      (1 : Matrix (Fin 42) (Fin 42) (ZMod 3)) i j + 1
    simp [Matrix.one_apply, eq_comm]
  · let ones : Fin 42 → ZMod 3 := fun _ => 1
    have hall : (onesMat : Matrix (Fin 42) (Fin 42) (ZMod 3)) =
        Matrix.replicateCol Unit ones * Matrix.replicateRow Unit ones := by
      ext i j; simp [onesMat, Matrix.mul_apply, ones]
    rw [hall, Matrix.det_one_add_replicateCol_mul_replicateRow (ι := Unit) ones ones]
    have hdot : ones ⬝ᵥ ones = (42 : ZMod 3) := by simp [ones, dotProduct]
    rw [hdot]; decide

private lemma no_order_six_inc (inc : Fin 43 → Fin 43 → Bool)
    (hrow : ∀ i, (Finset.univ.filter fun j => inc i j = true).card = 7)
    (hpair : ∀ i j, i ≠ j → ∃! k, inc i k = true ∧ inc j k = true) : False := by
  classical
  let B : Matrix (Fin 42) (Fin 42) ℤ := restrictMat (incMat inc)ᵀ
  let G : Matrix (Fin 42) (Fin 42) ℤ := 1 + onesMat
  have hscale : ∀ x y, (B *ᵥ x) ⬝ᵥ (G *ᵥ (B *ᵥ y)) = 6 * (x ⬝ᵥ (G *ᵥ y)) :=
    pairing_six inc hrow hpair
  let T : (Fin 42 → ZMod 3) →ₗ[ZMod 3] (Fin 42 → ZMod 3) := (mod3 B).mulVecLin
  have hdim := LinearMap.finrank_range_add_finrank_ker T
  have h42 : Module.finrank (ZMod 3) (Fin 42 → ZMod 3) = 42 := by simp
  rw [h42] at hdim
  have him : ∀ x ∈ LinearMap.range T, ∀ y ∈ LinearMap.range T, x ⬝ᵥ (mod3 G *ᵥ y) = 0 := by
    intro x hx y hy
    obtain ⟨u, rfl⟩ := LinearMap.mem_range.mp hx
    obtain ⟨v, rfl⟩ := LinearMap.mem_range.mp hy
    have hred := congrArg (Int.castRingHom (ZMod 3)) (hscale (lift3 u) (lift3 v))
    change (((B *ᵥ lift3 u) ⬝ᵥ (G *ᵥ (B *ᵥ lift3 v)) : ℤ) : ZMod 3) = _ at hred
    rw [red_pair, red_mulVec, red_mulVec, red_lift, red_lift] at hred
    simpa [T, show (6 : ZMod 3) = 0 by decide] using hred
  have hker : ∀ x ∈ LinearMap.ker T, ∀ y ∈ LinearMap.ker T, x ⬝ᵥ (mod3 G *ᵥ y) = 0 := by
    intro x hx y hy
    rw [LinearMap.mem_ker] at hx hy
    have hlift (z : Fin 42 → ZMod 3) (hz : mod3 B *ᵥ z = 0) :
        ∃ w : Fin 42 → ℤ, B *ᵥ lift3 z = (3 : ℤ) • w := by
      have hdvd (i : Fin 42) : (3 : ℤ) ∣ (B *ᵥ lift3 z) i := by
        apply (ZMod.intCast_zmod_eq_zero_iff_dvd _ 3).mp
        have hr := congrFun (red_mulVec B (lift3 z)) i
        rw [red_lift, hz] at hr
        exact hr
      choose w hw using hdvd
      exact ⟨w, funext hw⟩
    obtain ⟨u, hu⟩ := hlift x hx
    obtain ⟨v, hv⟩ := hlift y hy
    have hsc := hscale (lift3 x) (lift3 y)
    rw [hu, hv, Matrix.mulVec_smul, smul_dotProduct, dotProduct_smul] at hsc
    change 3 * (3 * (u ⬝ᵥ (G *ᵥ v))) = 6 * (lift3 x ⬝ᵥ (G *ᵥ lift3 y)) at hsc
    have hdvd : (3 : ℤ) ∣ lift3 x ⬝ᵥ (G *ᵥ lift3 y) :=
      ⟨lift3 x ⬝ᵥ (G *ᵥ lift3 y) - u ⬝ᵥ (G *ᵥ v), by omega⟩
    have hred := (ZMod.intCast_zmod_eq_zero_iff_dvd _ 3).mpr hdvd
    rwa [red_pair, red_lift, red_lift] at hred
  have h1 := isotropic_dim_le_20 (by simp : Fintype.card (Fin 42) = 42)
    (mod3 G) mod3_gram_props.1 mod3_gram_props.2 _ hker
  have h2 := isotropic_dim_le_20 (by simp : Fintype.card (Fin 42) = 42)
    (mod3 G) mod3_gram_props.1 mod3_gram_props.2 _ him
  omega

end OMA_Erdos723_R2_H2

theorem OMA.solution : OMA.R_Erdos723_erdos_723_variants_leq_11_R2.H2 := by
  intro P L _ _ _ pp hord
  let : Configuration.ProjectivePlane P L := pp
  obtain ⟨inc, hrow, hpair⟩ := OMA_Erdos723_R2_H2.incidence_of_order_six hord
  exact OMA_Erdos723_R2_H2.no_order_six_inc inc hrow hpair
