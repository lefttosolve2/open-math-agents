import OMAStatements.S_mo_253109
import Mathlib.Tactic.Ring

/-!
# Proof of MathOverflow 253109: Lusztig's definition of quantum groups

We prove all five parts of `OMA.S_mo_253109.main`:
1. `IsPerfectPairing P ↔ P.det = 1 ∨ P.det = -1` via identification of `ℤ`-linear
   functionals on `ℤ^r` with `P.transpose.mulVec` and unimodularity over `ℤ`.
2. Construction of the simply connected (`Y = Λ_R^∨, X = Λ_W`) and adjoint
   (`Y = Λ_W^∨, X = Λ_R`) Lusztig root data for any Cartan matrix `A`, together
   with pairing intertwining.
3. Involution and mutual adjointness of Weyl simple reflections `s_i` and `s_i^∨`.
4. Exact determinant formula `det (cartanAn n) = n + 1` for all `n` by tridiagonal
   Laplace expansion, proving `¬ IsPerfectPairing (cartanAn n)` for all `n ≥ 1`.
5. Explicit Cartan determinant and perfectness dichotomy for `B₂`, `D₄`, `G₂`, `F₄`.
-/

namespace OMA.P_mo_253109

open OMA.S_mo_253109

private lemma matPairing_stdBasis_right {r : ℕ} (P : Matrix (Fin r) (Fin r) ℤ)
    (y : Fin r → ℤ) (j : Fin r) :
    matPairing P y (stdBasis j) = P.transpose.mulVec y j := by
  simp only [matPairing, stdBasis, Matrix.mulVec, dotProduct, Matrix.transpose_apply]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [Finset.sum_eq_single j]
  · simp [mul_comm]
  · intro k _ hkj
    simp [hkj]
  · intro hj
    exact False.elim (hj (Finset.mem_univ j))

private lemma vec_eq_sum_stdBasis {r : ℕ} (x : Fin r → ℤ) :
    x = ∑ j : Fin r, x j • stdBasis j := by
  ext k
  simp only [Finset.sum_apply, Pi.smul_apply, smul_eq_mul, stdBasis]
  rw [Finset.sum_eq_single k]
  · simp
  · intro j _ hjk
    simp [Ne.symm hjk]
  · intro hk
    exact False.elim (hk (Finset.mem_univ k))

private lemma matPairing_eq_dot_mulVec {r : ℕ} (P : Matrix (Fin r) (Fin r) ℤ)
    (y x : Fin r → ℤ) :
    matPairing P y x = ∑ j : Fin r, P.transpose.mulVec y j * x j := by
  simp only [matPairing, Matrix.mulVec, dotProduct, Matrix.transpose_apply]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun j _ => ?_
  rw [Finset.sum_mul]
  refine Finset.sum_congr rfl fun i _ => ?_
  ring

private lemma isPerfectPairing_iff_bijective_mulVec {r : ℕ} (P : Matrix (Fin r) (Fin r) ℤ) :
    IsPerfectPairing P ↔ Function.Bijective (P.transpose.mulVec) := by
  constructor
  · intro ⟨hinj, hsurj⟩
    constructor
    · intro y₁ y₂ heq
      apply hinj
      refine LinearMap.ext fun x => ?_
      change matPairing P y₁ x = matPairing P y₂ x
      rw [matPairing_eq_dot_mulVec, matPairing_eq_dot_mulVec, heq]
    · intro v
      let f : (Fin r → ℤ) →ₗ[ℤ] ℤ :=
        { toFun := fun x => ∑ j : Fin r, v j * x j
          map_add' := fun x₁ x₂ => by
            simp only [Pi.add_apply, mul_add, Finset.sum_add_distrib]
          map_smul' := fun c x => by
            simp only [Pi.smul_apply, smul_eq_mul, RingHom.id_apply, Finset.mul_sum]
            refine Finset.sum_congr rfl fun j _ => ?_
            ring }
      rcases hsurj f with ⟨y, hy⟩
      refine ⟨y, ?_⟩
      ext j
      have hj := LinearMap.congr_fun hy (stdBasis j)
      change matPairing P y (stdBasis j) = ∑ k : Fin r, v k * stdBasis j k at hj
      rw [matPairing_stdBasis_right] at hj
      rw [hj, Finset.sum_eq_single j]
      · simp [stdBasis]
      · intro k _ hkj; simp [stdBasis, hkj]
      · intro hj'; exact False.elim (hj' (Finset.mem_univ j))
  · intro ⟨hinj, hsurj⟩
    constructor
    · intro y₁ y₂ heq
      apply hinj
      ext j
      have hj := LinearMap.congr_fun heq (stdBasis j)
      change matPairing P y₁ (stdBasis j) = matPairing P y₂ (stdBasis j) at hj
      simpa [matPairing_stdBasis_right] using hj
    · intro f
      rcases hsurj (fun j => f (stdBasis j)) with ⟨y, hy⟩
      refine ⟨y, LinearMap.ext fun x => ?_⟩
      change matPairing P y x = f x
      rw [matPairing_eq_dot_mulVec, hy]
      conv_rhs => rw [vec_eq_sum_stdBasis x]
      rw [map_sum]
      refine Finset.sum_congr rfl fun j _ => ?_
      rw [map_smul, smul_eq_mul, mul_comm]

private lemma isPerfectPairing_iff_det {r : ℕ} (P : Matrix (Fin r) (Fin r) ℤ) :
    IsPerfectPairing P ↔ P.det = 1 ∨ P.det = -1 := by
  rw [isPerfectPairing_iff_bijective_mulVec]
  constructor
  · intro ⟨_, hsurj⟩
    have hex : ∀ k : Fin r, ∃ q : Fin r → ℤ, P.transpose.mulVec q = stdBasis k :=
      fun k => hsurj (stdBasis k)
    choose q hq using hex
    let Q : Matrix (Fin r) (Fin r) ℤ := Matrix.of fun i k => q k i
    have hPQ : P.transpose * Q = 1 := by
      ext i k
      have hk := congrFun (hq k) i
      simpa [Matrix.mul_apply, Matrix.mulVec, dotProduct, Q, stdBasis, Matrix.one_apply] using hk
    have hdet : (P.transpose * Q).det = (1 : Matrix (Fin r) (Fin r) ℤ).det :=
      congrArg Matrix.det hPQ
    rw [Matrix.det_mul, Matrix.det_transpose, Matrix.det_one] at hdet
    exact (Int.mul_eq_one_iff_eq_one_or_neg_one.mp hdet).imp And.left And.left
  · intro hdet
    have hu : IsUnit P.transpose.det := by
      rw [Matrix.det_transpose]
      rcases hdet with h1 | hm1
      · rw [h1]; exact isUnit_one
      · rw [hm1]; exact isUnit_one.neg
    refine Function.bijective_iff_has_inverse.mpr ⟨(P.transpose)⁻¹.mulVec, ?_, ?_⟩
    · intro y
      rw [Matrix.mulVec_mulVec, Matrix.nonsing_inv_mul P.transpose hu, Matrix.one_mulVec]
    · intro v
      rw [Matrix.mulVec_mulVec, Matrix.mul_nonsing_inv P.transpose hu, Matrix.one_mulVec]

private lemma matPairing_one (r : ℕ) (y x : Fin r → ℤ) :
    matPairing (1 : Matrix (Fin r) (Fin r) ℤ) y x = ∑ i : Fin r, y i * x i := by
  simp only [matPairing, Matrix.one_apply]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [Finset.sum_eq_single i]
  · simp
  · intro j _ hji; simp [Ne.symm hji]
  · intro hi; exact False.elim (hi (Finset.mem_univ i))

private lemma exists_sc_and_ad (r : ℕ) (A : Matrix (Fin r) (Fin r) ℤ) :
    ∃ (Dsc Dad : LusztigRootDatum A),
      Dsc.pairing = 1 ∧ Dsc.coroot = stdBasis ∧
      Dad.pairing = 1 ∧ Dad.root = stdBasis ∧
      (∀ y x : Fin r → ℤ,
        matPairing Dad.pairing (A.transpose.mulVec y) x = matPairing A y x ∧
        matPairing Dsc.pairing y (A.mulVec x) = matPairing A y x) := by
  have hperf1 : IsPerfectPairing (1 : Matrix (Fin r) (Fin r) ℤ) := by
    rw [isPerfectPairing_iff_det, Matrix.det_one]
    exact Or.inl rfl
  let Dsc : LusztigRootDatum A :=
    { pairing := 1
      perfect := hperf1
      coroot := stdBasis
      root := fun j k => A k j
      cartan_eq := fun i j => by
        rw [matPairing_one, Finset.sum_eq_single i]
        · simp [stdBasis]
        · intro k _ hki; simp [stdBasis, hki]
        · intro hi; exact False.elim (hi (Finset.mem_univ i)) }
  let Dad : LusztigRootDatum A :=
    { pairing := 1
      perfect := hperf1
      coroot := fun i k => A i k
      root := stdBasis
      cartan_eq := fun i j => by
        rw [matPairing_one, Finset.sum_eq_single j]
        · simp [stdBasis]
        · intro k _ hkj; simp [stdBasis, hkj]
        · intro hj; exact False.elim (hj (Finset.mem_univ j)) }
  refine ⟨Dsc, Dad, rfl, rfl, rfl, rfl, ?_⟩
  intro y x
  constructor
  · change matPairing (1 : Matrix (Fin r) (Fin r) ℤ) (A.transpose.mulVec y) x = matPairing A y x
    rw [matPairing_one, matPairing_eq_dot_mulVec]
  · change matPairing (1 : Matrix (Fin r) (Fin r) ℤ) y (A.mulVec x) = matPairing A y x
    rw [matPairing_one]
    simp only [matPairing, Matrix.mulVec, dotProduct, Finset.mul_sum]
    refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => ?_
    ring

private lemma matPairing_sub_right {r : ℕ} (P : Matrix (Fin r) (Fin r) ℤ)
    (y x₁ x₂ : Fin r → ℤ) :
    matPairing P y (x₁ - x₂) = matPairing P y x₁ - matPairing P y x₂ := by
  simp only [matPairing, Pi.sub_apply, mul_sub, Finset.sum_sub_distrib]

private lemma matPairing_smul_right {r : ℕ} (P : Matrix (Fin r) (Fin r) ℤ)
    (c : ℤ) (y x : Fin r → ℤ) :
    matPairing P y (c • x) = c * matPairing P y x := by
  simp only [matPairing, Pi.smul_apply, smul_eq_mul, Finset.mul_sum]
  refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => ?_
  ring

private lemma matPairing_sub_left {r : ℕ} (P : Matrix (Fin r) (Fin r) ℤ)
    (y₁ y₂ x : Fin r → ℤ) :
    matPairing P (y₁ - y₂) x = matPairing P y₁ x - matPairing P y₂ x := by
  simp only [matPairing, Pi.sub_apply, sub_mul, Finset.sum_sub_distrib]

private lemma matPairing_smul_left {r : ℕ} (P : Matrix (Fin r) (Fin r) ℤ)
    (c : ℤ) (y x : Fin r → ℤ) :
    matPairing P (c • y) x = c * matPairing P y x := by
  simp only [matPairing, Pi.smul_apply, smul_eq_mul, Finset.mul_sum]
  refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => ?_
  ring

private lemma weyl_refl_props (r : ℕ) (A : Matrix (Fin r) (Fin r) ℤ)
    (hdiag : ∀ i : Fin r, A i i = 2)
    (D : LusztigRootDatum A) (i : Fin r) (y x : Fin r → ℤ) :
    simpleReflX D i (simpleReflX D i x) = x ∧
    simpleReflY D i (simpleReflY D i y) = y ∧
    matPairing D.pairing (simpleReflY D i y) x =
      matPairing D.pairing y (simpleReflX D i x) := by
  have hii : matPairing D.pairing (D.coroot i) (D.root i) = 2 := by
    rw [D.cartan_eq i i, hdiag i]
  refine ⟨?_, ?_, ?_⟩
  · ext k
    simp only [simpleReflX, matPairing_sub_right, matPairing_smul_right, hii,
      Pi.sub_apply, Pi.smul_apply, smul_eq_mul]
    ring
  · ext k
    simp only [simpleReflY, matPairing_sub_left, matPairing_smul_left, hii,
      Pi.sub_apply, Pi.smul_apply, smul_eq_mul]
    ring
  · simp only [simpleReflY, simpleReflX, matPairing_sub_left, matPairing_smul_left,
      matPairing_sub_right, matPairing_smul_right]
    ring

private lemma cartanAn_det_all : ∀ n : ℕ, (cartanAn n).det = (n + 1 : ℤ) := by
  intro n
  induction n using Nat.strong_induction_on with
  | h n ih =>
    match n with
    | 0 =>
      simp [Matrix.det_fin_zero]
    | 1 =>
      simp [cartanAn]
    | k + 2 =>
      rw [Matrix.det_succ_row_zero]
      rw [Fin.sum_univ_succ, Fin.sum_univ_succ]
      have hrest : ∀ j : Fin k,
          (-1 : ℤ) ^ (j.succ.succ : ℕ) * cartanAn (k + 2) 0 j.succ.succ *
            ((cartanAn (k + 2)).submatrix Fin.succ j.succ.succ.succAbove).det = 0 := by
        intro j
        have h0 : cartanAn (k + 2) 0 j.succ.succ = 0 := by
          simp [cartanAn]
        rw [h0, mul_zero, zero_mul]
      rw [Finset.sum_eq_zero (fun j _ => hrest j), add_zero]
      have h00 : cartanAn (k + 2) 0 0 = 2 := by simp [cartanAn]
      have h01 : cartanAn (k + 2) 0 (Fin.succ 0) = -1 := by simp [cartanAn]
      have hsub0 : (cartanAn (k + 2)).submatrix Fin.succ (0 : Fin (k + 2)).succAbove =
          cartanAn (k + 1) := by
        ext i j
        simp [cartanAn]
      have hM1 : ((cartanAn (k + 2)).submatrix Fin.succ (Fin.succ 0).succAbove).det =
          -(cartanAn k).det := by
        rw [Matrix.det_succ_column_zero]
        rw [Fin.sum_univ_succ]
        have hcol : ∀ i : Fin k,
            (-1 : ℤ) ^ (i.succ : ℕ) *
              ((cartanAn (k + 2)).submatrix Fin.succ (Fin.succ 0).succAbove) i.succ 0 *
              (((cartanAn (k + 2)).submatrix Fin.succ (Fin.succ 0).succAbove).submatrix
                i.succ.succAbove Fin.succ).det = 0 := by
          intro i
          have hzero : ((cartanAn (k + 2)).submatrix Fin.succ (Fin.succ 0).succAbove) i.succ 0 = 0 := by
            simp [cartanAn]
          rw [hzero, mul_zero, zero_mul]
        rw [Finset.sum_eq_zero (fun i _ => hcol i), add_zero]
        have hent : ((cartanAn (k + 2)).submatrix Fin.succ (Fin.succ 0).succAbove) 0 0 = -1 := by
          simp [cartanAn]
        have hsubk : (((cartanAn (k + 2)).submatrix Fin.succ (Fin.succ 0).succAbove).submatrix
            (0 : Fin (k + 1)).succAbove Fin.succ) = cartanAn k := by
          ext i j
          have hj : (Fin.succ (0 : Fin (k + 1))).succAbove j.succ = j.succ.succ := by
            rw [Fin.succAbove_of_le_castSucc]
            simp [Fin.le_def]
          simp only [Matrix.submatrix_apply, Fin.succAbove_zero, hj, cartanAn, Matrix.of_apply,
            Fin.val_succ]
          split_ifs <;> omega
        rw [hent, hsubk]
        simp
      rw [h00, h01, hsub0, hM1, ih (k + 1) (by omega), ih k (by omega)]
      simp only [Fin.val_zero, Fin.val_succ, pow_zero]
      push_cast
      ring

private lemma cartanAn_props (n : ℕ) (hn : 1 ≤ n) :
    (cartanAn n).det = (n + 1 : ℤ) ∧ ¬ IsPerfectPairing (cartanAn n) := by
  have hdet := cartanAn_det_all n
  refine ⟨hdet, ?_⟩
  rw [isPerfectPairing_iff_det, hdet]
  omega

private lemma concrete_cartan_props :
    cartanB2.det = 2 ∧ ¬ IsPerfectPairing cartanB2 ∧
    cartanD4.det = 4 ∧ ¬ IsPerfectPairing cartanD4 ∧
    cartanG2.det = 1 ∧ IsPerfectPairing cartanG2 ∧
    cartanF4.det = 1 ∧ IsPerfectPairing cartanF4 := by
  have hB2 : cartanB2.det = 2 := by
    rw [Matrix.det_fin_two]; decide
  have hG2 : cartanG2.det = 1 := by
    rw [Matrix.det_fin_two]; decide
  have hD4 : cartanD4.det = 4 := by
    simp [cartanD4, Matrix.det_succ_row_zero, Fin.sum_univ_four, Fin.sum_univ_three,
      Fin.sum_univ_two, Fin.succAbove]
  have hF4 : cartanF4.det = 1 := by
    simp [cartanF4, Matrix.det_succ_row_zero, Fin.sum_univ_four, Fin.sum_univ_three,
      Fin.sum_univ_two, Fin.succAbove]
  refine ⟨hB2, ?_, hD4, ?_, hG2, ?_, hF4, ?_⟩
  · rw [isPerfectPairing_iff_det, hB2]; decide
  · rw [isPerfectPairing_iff_det, hD4]; decide
  · rw [isPerfectPairing_iff_det, hG2]; exact Or.inl rfl
  · rw [isPerfectPairing_iff_det, hF4]; exact Or.inl rfl

end OMA.P_mo_253109

theorem OMA.solution : type_of% @OMA.S_mo_253109.main :=
  ⟨fun _ P => OMA.P_mo_253109.isPerfectPairing_iff_det P,
   OMA.P_mo_253109.exists_sc_and_ad,
   OMA.P_mo_253109.weyl_refl_props,
   OMA.P_mo_253109.cartanAn_props,
   OMA.P_mo_253109.concrete_cartan_props⟩
