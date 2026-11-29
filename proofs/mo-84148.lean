import OMAStatements.S_mo_84148

/-!
# Row-module membership for a polynomial matrix over a finite field

Proof of `OMA.S_mo_84148.main` via adjugate divisibility, base change to the
algebraic closure, and column factorization at each root of the determinant.
-/

namespace OMA.S_mo_84148
open Polynomial

private lemma dvd_of_extendPoly_dvd {K : Type*} [Field K] {p q : K[X]}
    (h : extendPoly p ∣ extendPoly q) : p ∣ q := by
  by_cases hp : p = 0
  · subst hp
    have h0 : extendPoly q = 0 := zero_dvd_iff.mp (by simpa [extendPoly] using h)
    have hq : q = 0 := by
      have hinj : Function.Injective (Polynomial.mapRingHom (algebraMap K (AlgebraicClosure K))) :=
        Polynomial.map_injective _ (algebraMap K (AlgebraicClosure K)).injective
      exact hinj (by simpa [extendPoly] using h0)
    simp [hq]
  · let r := q % p
    have hdiv : q = p * (q / p) + r := (EuclideanDomain.div_add_mod q p).symm
    have hr_dvd : extendPoly p ∣ extendPoly r := by
      have hmap : extendPoly q = extendPoly p * extendPoly (q / p) + extendPoly r := by
        simpa [extendPoly, Polynomial.map_add, Polynomial.map_mul] using
          congrArg extendPoly hdiv
      have hsub : extendPoly r = extendPoly q - extendPoly p * extendPoly (q / p) := by
        rw [hmap, add_sub_cancel_left]
      rw [hsub]
      exact dvd_sub h (dvd_mul_right _ _)
    have hr0 : r = 0 := by
      by_contra hne
      have hinj := (algebraMap K (AlgebraicClosure K)).injective
      have hne' : extendPoly r ≠ 0 := by
        intro h0
        exact hne (Polynomial.map_injective _ hinj (by simpa [extendPoly] using h0))
      have hle : (extendPoly p).degree ≤ (extendPoly r).degree :=
        Polynomial.degree_le_of_dvd hr_dvd hne'
      have hlt : r.degree < p.degree := Polynomial.degree_mod_lt q hp
      rw [extendPoly, extendPoly, Polynomial.degree_map_eq_of_injective hinj,
        Polynomial.degree_map_eq_of_injective hinj] at hle
      exact not_lt_of_ge hle hlt
    rw [hr0, add_zero] at hdiv
    exact ⟨q / p, hdiv⟩

private lemma isCoprime_X_sub_C_of_ne {L : Type*} [Field L] {a b : L} (hab : a ≠ b) :
    IsCoprime (X - C a) (X - C b) := by
  refine ⟨-C (a - b)⁻¹, C (a - b)⁻¹, ?_⟩
  have hsub : a - b ≠ 0 := sub_ne_zero.mpr hab
  calc
    -C (a - b)⁻¹ * (X - C a) + C (a - b)⁻¹ * (X - C b)
        = C (a - b)⁻¹ * ((X - C b) - (X - C a)) := by ring
    _ = C (a - b)⁻¹ * C (a - b) := by rw [sub_sub_sub_cancel_left, ← map_sub]
    _ = C ((a - b)⁻¹ * (a - b)) := by rw [← map_mul]
    _ = 1 := by rw [inv_mul_cancel₀ hsub, map_one]

private lemma dvd_of_rootMultiplicity_dvd {L : Type*} [Field L] [IsAlgClosed L]
    {P Q : L[X]} (hP : P ≠ 0)
    (h : ∀ z : L, P.IsRoot z → (X - C z) ^ P.rootMultiplicity z ∣ Q) : P ∣ Q := by
  classical
  have hsplit : P.Splits := IsAlgClosed.splits P
  have hcard : P.roots.card = P.natDegree := (Polynomial.Splits.natDegree_eq_card_roots hsplit).symm
  have hprod : C P.leadingCoeff * (P.roots.map fun a => X - C a).prod = P :=
    Polynomial.C_leadingCoeff_mul_prod_multiset_X_sub_C hcard
  have hfin : (P.roots.map fun a => X - C a).prod =
      ∏ z ∈ P.roots.toFinset, (X - C z) ^ P.rootMultiplicity z := by
    rw [Finset.prod_multiset_map_count]
    refine Finset.prod_congr rfl fun z _ => ?_
    rw [Polynomial.count_roots]
  have hdvd_prod : (∏ z ∈ P.roots.toFinset, (X - C z) ^ P.rootMultiplicity z) ∣ Q := by
    refine Finset.prod_dvd_of_coprime ?_ ?_
    · intro a _ b _ hab
      exact (isCoprime_X_sub_C_of_ne hab).pow
    · intro z hz
      have hroot : P.IsRoot z := (Polynomial.mem_roots hP).mp (Multiset.mem_toFinset.mp hz)
      exact h z hroot
  have hunit : IsUnit (C P.leadingCoeff) :=
    Polynomial.isUnit_C.mpr (Polynomial.leadingCoeff_ne_zero.mpr hP).isUnit
  rw [← hprod, hfin]
  exact hunit.mul_left_dvd.mpr hdvd_prod

private lemma exists_ker_basis_matrix {L : Type*} [Field L] {n k : ℕ}
    (W : Submodule L (Fin n → L)) (hk : k = Module.finrank L W) :
    ∃ P : Matrix (Fin n) (Fin n) L, P.det ≠ 0 ∧
      ∀ j : Fin n, j.val < k → (fun i => P i j) ∈ W := by
  classical
  have hkn : k ≤ n := by
    calc
      k = Module.finrank L W := hk
      _ ≤ Module.finrank L (Fin n → L) := Submodule.finrank_le W
      _ = n := Module.finrank_fin_fun L
  obtain ⟨U, hWU⟩ := Submodule.exists_isCompl W
  have hsum : Module.finrank L W + Module.finrank L U = n := by
    rw [Submodule.finrank_add_eq_of_isCompl hWU, Module.finrank_fin_fun L]
  have hU : Module.finrank L U = n - k := by omega
  let bW : Module.Basis (Fin k) L W := Module.finBasisOfFinrankEq L W hk.symm
  let bU : Module.Basis (Fin (n - k)) L U := Module.finBasisOfFinrankEq L U hU
  let e1 : (W × U) ≃ₗ[L] (Fin n → L) := Submodule.prodEquivOfIsCompl W U hWU
  let bProd : Module.Basis (Fin k ⊕ Fin (n - k)) L (Fin n → L) :=
    (bW.prod bU).map e1
  let eIdx : Fin k ⊕ Fin (n - k) ≃ Fin n :=
    finSumFinEquiv.trans (finCongr (Nat.add_sub_of_le hkn))
  let B : Module.Basis (Fin n) L (Fin n → L) := bProd.reindex eIdx
  let P : Matrix (Fin n) (Fin n) L := (Pi.basisFun L (Fin n)).toMatrix B
  refine ⟨P, ?_, ?_⟩
  · have hmul : P * B.toMatrix (Pi.basisFun L (Fin n)) = 1 :=
      Module.Basis.toMatrix_mul_toMatrix_flip (Pi.basisFun L (Fin n)) B
    have hdet : P.det * (B.toMatrix (Pi.basisFun L (Fin n))).det = 1 := by
      rw [← Matrix.det_mul, hmul, Matrix.det_one]
    exact left_ne_zero_of_mul_eq_one hdet
  · intro j hj
    have hcol : (fun i => P i j) = B j := by
      funext i
      simp [P, Module.Basis.toMatrix_apply, Pi.basisFun_repr]
    rw [hcol]
    have hpre : eIdx.symm j = Sum.inl ⟨j.val, hj⟩ := by
      apply eIdx.injective
      rw [Equiv.apply_symm_apply]
      ext
      simp [eIdx, finSumFinEquiv_apply_left]
    simp [B, bProd, hpre, e1]

private lemma det_diagonal_linear_factors {L : Type*} [Field L] {n k : ℕ} (hkn : k ≤ n) (z : L) :
    (Matrix.diagonal fun j : Fin n => if j.val < k then X - C z else (1 : L[X])).det =
      (X - C z) ^ k := by
  classical
  rw [Matrix.det_diagonal]
  let d : Fin n → L[X] := fun j => if j.val < k then X - C z else 1
  have hprod : (∏ j : Fin n, d j) =
      ∏ j ∈ Finset.univ.filter (fun j : Fin n => j.val < k), (X - C z) := by
    rw [← Finset.prod_filter_mul_prod_filter_not Finset.univ (fun j : Fin n => j.val < k) d]
    have h1 : (∏ j ∈ Finset.univ.filter (fun j : Fin n => j.val < k), d j) =
        ∏ j ∈ Finset.univ.filter (fun j : Fin n => j.val < k), (X - C z) := by
      refine Finset.prod_congr rfl fun j hj => ?_
      have hj' : j.val < k := (Finset.mem_filter.mp hj).2
      simp [d, hj']
    have h2 : (∏ j ∈ Finset.univ.filter (fun j : Fin n => ¬j.val < k), d j) = 1 := by
      refine Finset.prod_eq_one fun j hj => ?_
      have hj' : ¬j.val < k := (Finset.mem_filter.mp hj).2
      simp [d, hj']
    rw [h1, h2, mul_one]
  change (∏ j : Fin n, d j) = (X - C z) ^ k
  rw [hprod, Finset.prod_const]
  congr 1
  let f : Fin k ↪ Fin n := ⟨Fin.castLE hkn, Fin.castLE_injective hkn⟩
  have hset : Finset.univ.filter (fun j : Fin n => j.val < k) = Finset.univ.map f := by
    ext j
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_map, f]
    constructor
    · intro hj
      exact ⟨⟨j.val, hj⟩, rfl⟩
    · rintro ⟨a, rfl⟩
      exact a.isLt
  rw [hset, Finset.card_map, Finset.card_fin]

private lemma local_adjugate_dvd {K : Type*} [Field K] {n : ℕ}
    (G : Matrix (Fin n) (Fin n) K[X]) (r : Fin n → K[X])
    (z : AlgebraicClosure K)
    (hk : (extendPoly G.det).rootMultiplicity z =
      Module.finrank (AlgebraicClosure K) (LinearMap.ker (specialized G z).mulVecLin))
    (hortho : ∀ v : Fin n → AlgebraicClosure K, (specialized G z).mulVec v = 0 →
      dotProduct (fun i => (extendPoly (r i)).eval z) v = 0) :
    ∀ j : Fin n,
      (X - C z) ^ (extendPoly G.det).rootMultiplicity z ∣
        extendPoly ((Matrix.vecMul r G.adjugate) j) := by
  classical
  let L := AlgebraicClosure K
  let ι : K →+* L := algebraMap K L
  let ιP : K[X] →+* L[X] := Polynomial.mapRingHom ι
  let k := (extendPoly G.det).rootMultiplicity z
  obtain ⟨P, hPdet, hPker⟩ := exists_ker_basis_matrix (LinearMap.ker (specialized G z).mulVecLin) hk
  let G_L : Matrix (Fin n) (Fin n) L[X] := G.map ιP
  let r_L : Fin n → L[X] := fun i => ιP (r i)
  let P_C : Matrix (Fin n) (Fin n) L[X] := P.map Polynomial.C
  let d : Fin n → L[X] := fun j => if j.val < k then X - C z else 1
  let D : Matrix (Fin n) (Fin n) L[X] := Matrix.diagonal d
  have hGP_dvd : ∀ i j : Fin n, d j ∣ (G_L * P_C) i j := by
    intro i j
    by_cases hj : j.val < k
    · simp only [d, hj, ↓reduceIte]
      rw [Polynomial.dvd_iff_isRoot, Polynomial.IsRoot.def]
      have hker : (specialized G z).mulVec (fun m => P m j) = 0 := by
        simpa [LinearMap.mem_ker] using hPker j hj
      have heval : ((G_L * P_C) i j).eval z = ((specialized G z).mulVec (fun m => P m j)) i := by
        simp [Matrix.mul_apply, Matrix.mulVec, dotProduct, G_L, P_C, ιP, ι, L, specialized,
          extendPoly, Polynomial.eval_finsetSum, Polynomial.eval_mul, Polynomial.eval_C]
      rw [heval, hker]
      rfl
    · simp [d, hj]
  have hrP_dvd : ∀ j : Fin n, d j ∣ (Matrix.vecMul r_L P_C) j := by
    intro j
    by_cases hj : j.val < k
    · simp only [d, hj, ↓reduceIte]
      rw [Polynomial.dvd_iff_isRoot, Polynomial.IsRoot.def]
      have hker : (specialized G z).mulVec (fun m => P m j) = 0 := by
        simpa [LinearMap.mem_ker] using hPker j hj
      have heval : ((Matrix.vecMul r_L P_C) j).eval z =
          dotProduct (fun m => (extendPoly (r m)).eval z) (fun m => P m j) := by
        simp [Matrix.vecMul, dotProduct, r_L, P_C, ιP, ι, L, extendPoly,
          Polynomial.eval_finsetSum, Polynomial.eval_mul, Polynomial.eval_C]
      rw [heval]
      exact hortho _ hker
    · simp [d, hj]
  have hH : ∃ H : Matrix (Fin n) (Fin n) L[X], G_L * P_C = H * D := by
    choose H hH using hGP_dvd
    refine ⟨Matrix.of fun i j => H i j, Matrix.ext fun i j => ?_⟩
    rw [Matrix.mul_diagonal]
    simpa [D, mul_comm] using hH i j
  obtain ⟨H, hHD⟩ := hH
  have hs : ∃ s : Fin n → L[X], Matrix.vecMul r_L P_C = Matrix.vecMul s D := by
    choose s hs using hrP_dvd
    refine ⟨s, funext fun j => ?_⟩
    simp [D, Matrix.vecMul_diagonal, mul_comm, hs j]
  obtain ⟨s, hsD⟩ := hs
  have hDdet : D.det = (X - C z) ^ k := by
    have hkn : k ≤ n := by
      calc
        k = Module.finrank L (LinearMap.ker (specialized G z).mulVecLin) := hk
        _ ≤ Module.finrank L (Fin n → L) := Submodule.finrank_le _
        _ = n := Module.finrank_fin_fun L
    exact det_diagonal_linear_factors hkn z
  have hP_C_det : P_C.det = C P.det := by
    simpa [P_C] using (Polynomial.C.map_det P).symm
  have hmain : C P.det • Matrix.vecMul r_L G_L.adjugate =
      (X - C z) ^ k • Matrix.vecMul s H.adjugate := by
    calc
      C P.det • Matrix.vecMul r_L G_L.adjugate
          = P_C.det • Matrix.vecMul r_L G_L.adjugate := by rw [hP_C_det]
      _ = Matrix.vecMul r_L (P_C.det • G_L.adjugate) := by rw [Matrix.vecMul_smul]
      _ = Matrix.vecMul r_L ((P_C * P_C.adjugate) * G_L.adjugate) := by
        rw [Matrix.mul_adjugate, Algebra.smul_mul_assoc, one_mul]
      _ = Matrix.vecMul (Matrix.vecMul r_L P_C) (P_C.adjugate * G_L.adjugate) := by
        rw [Matrix.mul_assoc, Matrix.vecMul_vecMul]
      _ = Matrix.vecMul (Matrix.vecMul r_L P_C) (G_L * P_C).adjugate := by
        rw [Matrix.adjugate_mul_distrib]
      _ = Matrix.vecMul (Matrix.vecMul s D) (H * D).adjugate := by rw [hsD, hHD]
      _ = Matrix.vecMul (Matrix.vecMul s D) (D.adjugate * H.adjugate) := by
        rw [Matrix.adjugate_mul_distrib]
      _ = Matrix.vecMul s ((D * D.adjugate) * H.adjugate) := by
        rw [Matrix.vecMul_vecMul, ← Matrix.mul_assoc]
      _ = Matrix.vecMul s (D.det • H.adjugate) := by
        rw [Matrix.mul_adjugate, Algebra.smul_mul_assoc, one_mul]
      _ = D.det • Matrix.vecMul s H.adjugate := by rw [← Matrix.vecMul_smul]
      _ = (X - C z) ^ k • Matrix.vecMul s H.adjugate := by rw [hDdet]
  have hvec : ∀ j : Fin n, extendPoly ((Matrix.vecMul r G.adjugate) j) =
      (Matrix.vecMul r_L G_L.adjugate) j := by
    intro j
    have hadj : G_L.adjugate = G.adjugate.map ιP := by
      simpa [G_L] using (ιP.map_adjugate G).symm
    rw [hadj]
    simp [Matrix.vecMul, dotProduct, r_L, extendPoly, ιP, ι, L, Polynomial.map_sum,
      Polynomial.map_mul]
  intro j
  rw [hvec j]
  have hj := congr_fun hmain j
  simp only [Pi.smul_apply, smul_eq_mul] at hj
  refine ⟨C P.det⁻¹ * (Matrix.vecMul s H.adjugate) j, ?_⟩
  calc
    (Matrix.vecMul r_L G_L.adjugate) j
        = C P.det⁻¹ * (C P.det * (Matrix.vecMul r_L G_L.adjugate) j) := by
          rw [← mul_assoc, ← map_mul, inv_mul_cancel₀ hPdet, map_one, one_mul]
    _ = C P.det⁻¹ * ((X - C z) ^ k * (Matrix.vecMul s H.adjugate) j) := by rw [hj]
    _ = (X - C z) ^ k * (C P.det⁻¹ * (Matrix.vecMul s H.adjugate) j) := by ring

end OMA.S_mo_84148

theorem OMA.solution : type_of% @OMA.S_mo_84148.main := by
  intro K _ _ n G r hdet hmult hortho
  have hdetL : OMA.S_mo_84148.extendPoly G.det ≠ 0 := by
    intro h0
    have hinj := (algebraMap K (AlgebraicClosure K)).injective
    exact hdet (Polynomial.map_injective _ hinj (by simpa [OMA.S_mo_84148.extendPoly] using h0))
  have hdvd : ∀ j : Fin n, G.det ∣ (Matrix.vecMul r G.adjugate) j := by
    intro j
    apply OMA.S_mo_84148.dvd_of_extendPoly_dvd
    apply OMA.S_mo_84148.dvd_of_rootMultiplicity_dvd hdetL
    intro z hz
    exact OMA.S_mo_84148.local_adjugate_dvd G r z (hmult z hz) (hortho z hz) j
  choose b hb using hdvd
  refine ⟨b, ?_⟩
  have hvec : Matrix.vecMul r G.adjugate = G.det • b := by
    funext j
    simpa [Pi.smul_apply, smul_eq_mul] using hb j
  have hmul : G.det • Matrix.vecMul b G = G.det • r := by
    calc
      G.det • Matrix.vecMul b G
          = Matrix.vecMul (G.det • b) G := by rw [Matrix.smul_vecMul]
      _ = Matrix.vecMul (Matrix.vecMul r G.adjugate) G := by rw [← hvec]
      _ = Matrix.vecMul r (G.adjugate * G) := by rw [← Matrix.vecMul_vecMul]
      _ = Matrix.vecMul r (G.det • 1) := by rw [Matrix.adjugate_mul]
      _ = G.det • Matrix.vecMul r 1 := by rw [Matrix.vecMul_smul]
      _ = G.det • r := by rw [Matrix.vecMul_one]
  funext j
  exact mul_left_cancel₀ hdet (by simpa [Pi.smul_apply, smul_eq_mul] using congr_fun hmul j)
