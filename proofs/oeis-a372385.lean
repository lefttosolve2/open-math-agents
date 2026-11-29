import OMAStatements.S_oeis_a372385
import Mathlib.LinearAlgebra.Matrix.Determinant.Basic
import Mathlib.LinearAlgebra.Matrix.Block
import Mathlib.LinearAlgebra.Matrix.NonsingularInverse
import Mathlib.LinearAlgebra.Vandermonde
import Mathlib.NumberTheory.LegendreSymbol.JacobiSymbol
import Mathlib.NumberTheory.LegendreSymbol.QuadraticReciprocity
import Mathlib.RingTheory.RootsOfUnity.Complex
import Mathlib.Algebra.Polynomial.Derivative
import Mathlib.Algebra.Polynomial.Roots

/-!
# Proof of OEIS A372385

For a prime `p = 2 * n + 1` with `1 < n` and `p % 4 = 3`, we prove that the determinant of the
`(n - 1) × (n - 1)` matrix `M i j = jacobiSym (i - j) p` equals `1`.

## Strategy

1. Every real (or rational) skew-symmetric matrix has nonnegative determinant, proved by induction
   using the 2x2 Schur complement. Hence `0 ≤ M.det` and it suffices to show `(M.det : ℂ) ^ 2 = 1`.
2. Let `C` be the `(n + 1) × (n + 1)` Chapman matrix `C i j = jacobiSym (j - i) p`. By a 2x2
   block complementary-minor identity, `M.det = C.det * (C⁻¹ 0 last)^2`.
3. Over `ℂ`, using a primitive `p`-th root of unity `ζ = exp(2πi/p)` and the quadratic Gauss sum
   `g`, we establish Vsemirnov's factorization `g • C = V * D * U * D * V`, where `V` is a
   Vandermonde matrix in `ζ^(2r)`, `D` is diagonal, and `U` is diagonally congruent to the
   Schur matrix `S r s = (u r - u s) / (u r + u s)`.
4. Using a single Lagrange interpolation polynomial identity, we prove `S * diag(c) * S * diag(c) = 1`,
   which simultaneously gives `(det S)^2 = (∏ c r)^(-2)` and the explicit inverse `S⁻¹`, allowing
   us to evaluate `C⁻¹ 0 last = (2 / p) = ±1`.
5. Finally, an elementary Legendre-symbol count shows `‖det C‖ = 1`, completing the proof.
-/

namespace OMA.A372385Proof

open Matrix Finset Polynomial

section SkewSymmDet

/-- A skew-symmetric matrix over `ℚ` has nonnegative determinant. -/
lemma det_nonneg_of_skew_symm : ∀ (m : ℕ) (A : Matrix (Fin m) (Fin m) ℚ),
    Aᵀ = -A → 0 ≤ A.det := by
  intro m
  induction m using Nat.strong_induction_on with
  | h m ih =>
    intro A hA
    by_cases h0 : A = 0
    · subst h0
      cases m with
      | zero => simp
      | succ k => simp
    · have hne : ∃ i j : Fin m, A i j ≠ 0 := by
        by_contra hall
        push Not at hall
        exact h0 (Matrix.ext hall)
      obtain ⟨i₀, j₀, hij⟩ := hne
      have hdiag : ∀ k : Fin m, A k k = 0 := by
        intro k
        have hkk : A k k = -A k k := by
          have := congr_fun (congr_fun hA k) k
          simpa using this
        linarith
      have hij_ne : i₀ ≠ j₀ := by
        rintro rfl
        exact hij (hdiag i₀)
      have hm2 : 2 ≤ m := by
        have hne_val : i₀.1 ≠ j₀.1 := fun h => hij_ne (Fin.ext h)
        omega
      -- Build an equivalence e : Fin 2 ⊕ Fin (m - 2) ≃ Fin m mapping inl 0 ↦ i₀, inl 1 ↦ j₀
      let S : Finset (Fin m) := ({i₀, j₀} : Finset (Fin m))ᶜ
      have hScard : S.card = m - 2 := by
        rw [Finset.card_compl, Fintype.card_fin, Finset.card_pair hij_ne]
      let eS : Fin (m - 2) ≃ S := (Fintype.equivFinOfCardEq (by simp [hScard])).symm
      let e : Fin 2 ⊕ Fin (m - 2) ≃ Fin m :=
        { toFun := fun x => match x with
            | Sum.inl 0 => i₀
            | Sum.inl 1 => j₀
            | Sum.inr k => (eS k).1
          invFun := fun k =>
            if h1 : k = i₀ then Sum.inl 0
            else if h2 : k = j₀ then Sum.inl 1
            else Sum.inr (eS.symm ⟨k, by simp [S, h1, h2]⟩)
          left_inv := by
            rintro (x | k)
            · fin_cases x
              · simp
              · simp [hij_ne.symm]
            · have hk : (eS k).1 ∈ S := (eS k).2
              have h1 : (eS k).1 ≠ i₀ := by
                simp only [S, Finset.mem_compl, Finset.mem_insert, Finset.mem_singleton, not_or] at hk
                exact hk.1
              have h2 : (eS k).1 ≠ j₀ := by
                simp only [S, Finset.mem_compl, Finset.mem_insert, Finset.mem_singleton, not_or] at hk
                exact hk.2
              simp [h1, h2]
          right_inv := by
            intro k
            dsimp only
            by_cases h1 : k = i₀
            · rw [dif_pos h1]; exact h1.symm
            · rw [dif_neg h1]
              by_cases h2 : k = j₀
              · rw [dif_pos h2]; exact h2.symm
              · rw [dif_neg h2]; simp }
      let M := A.submatrix e e
      have hM_det : M.det = A.det := Matrix.det_submatrix_equiv_self e A
      have hM_skew : Mᵀ = -M := by
        ext x y
        change A (e y) (e x) = -A (e x) (e y)
        have := congr_fun (congr_fun hA (e x)) (e y)
        simpa using this
      -- Decompose M into blocks
      let J := toBlocks₁₁ M
      let B := toBlocks₁₂ M
      let C := toBlocks₂₁ M
      let D := toBlocks₂₂ M
      have hM_eq : M = fromBlocks J B C D := (fromBlocks_toBlocks M).symm
      have hC : C = -Bᵀ := by
        ext x y
        change M (Sum.inr x) (Sum.inl y) = -M (Sum.inl y) (Sum.inr x)
        have := congr_fun (congr_fun hM_skew (Sum.inl y)) (Sum.inr x)
        simpa using this
      have hJ_skew : Jᵀ = -J := by
        ext x y
        change M (Sum.inl y) (Sum.inl x) = -M (Sum.inl x) (Sum.inl y)
        have := congr_fun (congr_fun hM_skew (Sum.inl x)) (Sum.inl y)
        simpa using this
      have hD_skew : Dᵀ = -D := by
        ext x y
        change M (Sum.inr y) (Sum.inr x) = -M (Sum.inr x) (Sum.inr y)
        have := congr_fun (congr_fun hM_skew (Sum.inr x)) (Sum.inr y)
        simpa using this
      have hJ00 : J 0 0 = 0 := hdiag i₀
      have hJ11 : J 1 1 = 0 := hdiag j₀
      have hJ01 : J 0 1 = A i₀ j₀ := rfl
      have hJ10 : J 1 0 = -A i₀ j₀ := by
        have := congr_fun (congr_fun hJ_skew 0) 1
        simpa [hJ01] using this
      have hJdet : J.det = (A i₀ j₀) ^ 2 := by
        rw [Matrix.det_fin_two, hJ00, hJ11, hJ01, hJ10]
        ring
      have hJunit : IsUnit J.det := by
        rw [hJdet, isUnit_iff_ne_zero]
        exact pow_ne_zero 2 hij
      let : Invertible J := Matrix.invertibleOfIsUnitDet J hJunit
      have hdet_block : M.det = J.det * (D - C * J⁻¹ * B).det := by
        rw [hM_eq, Matrix.det_fromBlocks₁₁ J B C D, Matrix.invOf_eq_nonsing_inv]
      have hJinv_skew : (J⁻¹)ᵀ = -J⁻¹ := by
        have h1 : J⁻¹ * J = 1 := Matrix.nonsing_inv_mul J hJunit
        have h2 : J * J⁻¹ = 1 := Matrix.mul_nonsing_inv J hJunit
        have h3 : (J⁻¹)ᵀ * (-J) = 1 := by
          rw [← hJ_skew, ← Matrix.transpose_mul, h2, Matrix.transpose_one]
        calc (J⁻¹)ᵀ = (J⁻¹)ᵀ * 1 := (Matrix.mul_one _).symm
          _ = (J⁻¹)ᵀ * (J * J⁻¹) := by rw [h2]
          _ = -(((J⁻¹)ᵀ * (-J)) * J⁻¹) := by simp [Matrix.mul_assoc]
          _ = -J⁻¹ := by rw [h3, Matrix.one_mul]
      have hS_skew : (D - C * J⁻¹ * B)ᵀ = -(D - C * J⁻¹ * B) := by
        rw [Matrix.transpose_sub, hD_skew, hC]
        simp only [Matrix.transpose_mul, Matrix.transpose_neg, Matrix.transpose_transpose,
          hJinv_skew, Matrix.neg_mul, Matrix.mul_neg, neg_neg, Matrix.mul_assoc]
        abel
      have hS_nonneg : 0 ≤ (D - C * J⁻¹ * B).det := ih (m - 2) (by omega) _ hS_skew
      rw [← hM_det, hdet_block, hJdet]
      exact mul_nonneg (sq_nonneg _) hS_nonneg

end SkewSymmDet

section ComplementaryMinor

/-- For an invertible skew-symmetric matrix `C` of size `n + 1` (with `n ≥ 2` odd), the
    determinant of the `(n - 1) × (n - 1)` principal submatrix obtained by deleting indices `0`
    and `n` equals `C.det * (C⁻¹ 0 ⟨n, _⟩)^2`. -/
lemma det_minor_eq_det_mul_inv_sq {n : ℕ} (hn : 1 < n) (hn_odd : n % 2 = 1)
    (C : Matrix (Fin (n + 1)) (Fin (n + 1)) ℂ) (hC_skew : Cᵀ = -C) (hC_unit : IsUnit C.det) :
    (C.submatrix (fun i : Fin (n - 1) => ⟨i.1 + 1, by omega⟩)
                 (fun j : Fin (n - 1) => ⟨j.1 + 1, by omega⟩)).det =
      C.det * (C⁻¹ ⟨0, by omega⟩ ⟨n, by omega⟩) ^ 2 := by
  let e : Fin 2 ⊕ Fin (n - 1) ≃ Fin (n + 1) :=
    { toFun := fun x => match x with
        | Sum.inl 0 => ⟨0, by omega⟩
        | Sum.inl 1 => ⟨n, by omega⟩
        | Sum.inr k => ⟨k.1 + 1, by omega⟩
      invFun := fun k =>
        if h0 : k.1 = 0 then Sum.inl 0
        else if hn' : k.1 = n then Sum.inl 1
        else Sum.inr ⟨k.1 - 1, by omega⟩
      left_inv := by
        rintro (x | k)
        · fin_cases x
          · simp
          · have : n ≠ 0 := by omega
            simp [this]
        · have h1 : k.1 + 1 ≠ 0 := by omega
          have h2 : k.1 + 1 ≠ n := by omega
          dsimp only
          rw [dif_neg h1, dif_neg h2]
          simp
      right_inv := by
        intro k
        dsimp only
        by_cases h0 : k.1 = 0
        · rw [dif_pos h0]; ext; exact h0.symm
        · rw [dif_neg h0]
          by_cases hn' : k.1 = n
          · rw [dif_pos hn']; ext; exact hn'.symm
          · rw [dif_neg hn']; ext; dsimp; omega }
  let C' := C.submatrix e e
  have hC'_det : C'.det = C.det := Matrix.det_submatrix_equiv_self e C
  have hC'_unit : IsUnit C'.det := by rwa [hC'_det]
  have hC'_inv : C'⁻¹ = C⁻¹.submatrix e e := by
    apply Matrix.inv_eq_right_inv
    rw [Matrix.submatrix_mul_equiv, Matrix.mul_nonsing_inv C hC_unit, Matrix.submatrix_one_equiv]
  have hCinv_skew : (C⁻¹)ᵀ = -C⁻¹ := by
    have h2 : C * C⁻¹ = 1 := Matrix.mul_nonsing_inv C hC_unit
    have h3 : (C⁻¹)ᵀ * (-C) = 1 := by
      rw [← hC_skew, ← Matrix.transpose_mul, h2, Matrix.transpose_one]
    calc (C⁻¹)ᵀ = (C⁻¹)ᵀ * 1 := (Matrix.mul_one _).symm
      _ = (C⁻¹)ᵀ * (C * C⁻¹) := by rw [h2]
      _ = -(((C⁻¹)ᵀ * (-C)) * C⁻¹) := by simp [Matrix.mul_assoc]
      _ = -C⁻¹ := by rw [h3, Matrix.one_mul]
  let A := toBlocks₁₁ C'
  let B := toBlocks₁₂ C'
  let E := toBlocks₂₁ C'
  let F := toBlocks₂₂ C'
  let P := toBlocks₁₁ (C'⁻¹)
  let Q := toBlocks₁₂ (C'⁻¹)
  let R := toBlocks₂₁ (C'⁻¹)
  let S := toBlocks₂₂ (C'⁻¹)
  have hmul : C' * fromBlocks P 0 R 1 = fromBlocks 1 B 0 F := by
    have h1 : fromBlocks A B E F * fromBlocks P Q R S = fromBlocks 1 0 0 1 := by
      rw [fromBlocks_toBlocks, fromBlocks_toBlocks, fromBlocks_one]
      exact Matrix.mul_nonsing_inv C' hC'_unit
    rw [fromBlocks_multiply] at h1
    have h11 : A * P + B * R = 1 := by
      ext i j
      simpa [Matrix.fromBlocks] using congr_fun (congr_fun h1 (Sum.inl i)) (Sum.inl j)
    have h21 : E * P + F * R = 0 := by
      ext i j
      simpa [Matrix.fromBlocks] using congr_fun (congr_fun h1 (Sum.inr i)) (Sum.inl j)
    rw [← fromBlocks_toBlocks C', fromBlocks_multiply]
    simp [A, B, E, F, h11, h21]
  have hdet := congr_arg Matrix.det hmul
  simp only [Matrix.det_mul, Matrix.det_fromBlocks_zero₁₂, Matrix.det_fromBlocks_zero₂₁,
    Matrix.det_one, one_mul, mul_one, hC'_det] at hdet
  have hP00 : P 0 0 = 0 := by
    have h : (C⁻¹) ⟨0, by omega⟩ ⟨0, by omega⟩ = -(C⁻¹) ⟨0, by omega⟩ ⟨0, by omega⟩ := by
      simpa using congr_fun (congr_fun hCinv_skew ⟨0, by omega⟩) ⟨0, by omega⟩
    have h0 : (C⁻¹) ⟨0, by omega⟩ ⟨0, by omega⟩ = 0 := by
      have : (2 : ℂ) * C⁻¹ ⟨0, by omega⟩ ⟨0, by omega⟩ = 0 := by linear_combination h
      exact (mul_eq_zero.mp this).resolve_left two_ne_zero
    change C'⁻¹ (Sum.inl 0) (Sum.inl 0) = 0
    rw [hC'_inv]
    exact h0
  have hP11 : P 1 1 = 0 := by
    have h : (C⁻¹) ⟨n, by omega⟩ ⟨n, by omega⟩ = -(C⁻¹) ⟨n, by omega⟩ ⟨n, by omega⟩ := by
      simpa using congr_fun (congr_fun hCinv_skew ⟨n, by omega⟩) ⟨n, by omega⟩
    have h0 : (C⁻¹) ⟨n, by omega⟩ ⟨n, by omega⟩ = 0 := by
      have : (2 : ℂ) * C⁻¹ ⟨n, by omega⟩ ⟨n, by omega⟩ = 0 := by linear_combination h
      exact (mul_eq_zero.mp this).resolve_left two_ne_zero
    change C'⁻¹ (Sum.inl 1) (Sum.inl 1) = 0
    rw [hC'_inv]
    exact h0
  have hP01 : P 0 1 = C⁻¹ ⟨0, by omega⟩ ⟨n, by omega⟩ := by
    change C'⁻¹ (Sum.inl 0) (Sum.inl 1) = C⁻¹ ⟨0, by omega⟩ ⟨n, by omega⟩
    rw [hC'_inv]; rfl
  have hP10 : P 1 0 = -C⁻¹ ⟨0, by omega⟩ ⟨n, by omega⟩ := by
    have h : C⁻¹ ⟨n, by omega⟩ ⟨0, by omega⟩ = -C⁻¹ ⟨0, by omega⟩ ⟨n, by omega⟩ := by
      simpa using congr_fun (congr_fun hCinv_skew ⟨0, by omega⟩) ⟨n, by omega⟩
    change C'⁻¹ (Sum.inl 1) (Sum.inl 0) = -C⁻¹ ⟨0, by omega⟩ ⟨n, by omega⟩
    rw [hC'_inv]
    exact h
  have hPdet : P.det = (C⁻¹ ⟨0, by omega⟩ ⟨n, by omega⟩) ^ 2 := by
    rw [Matrix.det_fin_two, hP00, hP11, hP01, hP10]
    ring
  have hF : F = C.submatrix (fun i : Fin (n - 1) => ⟨i.1 + 1, by omega⟩)
                            (fun j : Fin (n - 1) => ⟨j.1 + 1, by omega⟩) := by
    ext i j; rfl
  rw [← hF, ← hdet, hPdet]

end ComplementaryMinor

section SchurIdentities

/-- Auxiliary diagonal entries `c_r = ∏_{k ≠ r} (u_r + u_k) / (u_r - u_k)`. -/
noncomputable def schurC {n : ℕ} (u : Fin (n + 1) → ℂ) (r : Fin (n + 1)) : ℂ :=
  ∏ k ∈ univ.erase r, (u r + u k) / (u r - u k)

/-- The Schur matrix `S_{r, s} = (u_r - u_s) / (u_r + u_s)` for `r ≠ s`, `0` on the diagonal. -/
noncomputable def schurS {n : ℕ} (u : Fin (n + 1) → ℂ) : Matrix (Fin (n + 1)) (Fin (n + 1)) ℂ :=
  Matrix.of fun r s => if r = s then 0 else (u r - u s) / (u r + u s)

/-- The Möbius-transformed parameters `t_r = (1 - u_r) / (1 + u_r)`. -/
noncomputable def schurT {n : ℕ} (u : Fin (n + 1) → ℂ) (r : Fin (n + 1)) : ℂ :=
  (1 - u r) / (1 + u r)

lemma schurC_zero {n : ℕ} (hn_odd : n % 2 = 1) (u : Fin (n + 1) → ℂ)
    (hu0 : u 0 = 0) (hu_inj : Function.Injective u) :
    schurC u 0 = -1 := by
  unfold schurC
  have hterm : ∀ k ∈ univ.erase (0 : Fin (n + 1)), (u 0 + u k) / (u 0 - u k) = -1 := by
    intro k hk
    have hk0 : k ≠ 0 := (Finset.mem_erase.mp hk).1
    have huk : u k ≠ 0 := by rw [← hu0]; exact fun h => hk0 (hu_inj h)
    rw [hu0, zero_add, zero_sub]
    field_simp [huk]
  rw [Finset.prod_congr rfl hterm, Finset.prod_const, Finset.card_erase_of_mem (mem_univ _),
    Finset.card_univ, Fintype.card_fin, Nat.add_sub_cancel]
  exact (Nat.odd_iff.mpr hn_odd).neg_one_pow

/-- Key polynomial identity:
    `2 * ∑ r, C (c r) * ∏_{k ≠ r} (X - C (u k)) = ∏_{k ≠ 0} (X + C (u k)) - ∏_{k ≠ 0} (X - C (u k))`. -/
lemma schur_poly_identity {n : ℕ} (hn_odd : n % 2 = 1) (u : Fin (n + 1) → ℂ)
    (hu0 : u 0 = 0) (hu_inj : Function.Injective u) :
    (2 : Polynomial ℂ) * ∑ r : Fin (n + 1),
        C (schurC u r) * ∏ k ∈ univ.erase r, (X - C (u k)) =
      (∏ k ∈ univ.erase (0 : Fin (n + 1)), (X + C (u k))) -
      (∏ k ∈ univ.erase (0 : Fin (n + 1)), (X - C (u k))) := by
  set L : Polynomial ℂ := 2 * ∑ r : Fin (n + 1), C (schurC u r) * ∏ k ∈ univ.erase r, (X - C (u k))
  set R : Polynomial ℂ := ∏ k ∈ univ.erase (0 : Fin (n + 1)), (X + C (u k))
  set Q : Polynomial ℂ := ∏ k ∈ univ.erase (0 : Fin (n + 1)), (X - C (u k))
  have hcard : (univ.erase (0 : Fin (n + 1))).card = n := by
    rw [Finset.card_erase_of_mem (mem_univ _), Finset.card_univ, Fintype.card_fin, Nat.add_sub_cancel]
  have hR_deg : R.natDegree ≤ n := by
    calc R.natDegree ≤ ∑ k ∈ univ.erase (0 : Fin (n + 1)), (X + C (u k)).natDegree :=
          Polynomial.natDegree_prod_le _ _
      _ = n := by simp [hcard]
  have hQ_deg : Q.natDegree ≤ n := by
    calc Q.natDegree ≤ ∑ k ∈ univ.erase (0 : Fin (n + 1)), (X - C (u k)).natDegree :=
          Polynomial.natDegree_prod_le _ _
      _ = n := by simp [hcard]
  have hL_deg : L.natDegree ≤ n := by
    have hsum : (∑ r : Fin (n + 1), C (schurC u r) * ∏ k ∈ univ.erase r, (X - C (u k))).natDegree ≤ n := by
      refine Polynomial.natDegree_sum_le_of_forall_le _ _ fun r _ => ?_
      calc (C (schurC u r) * ∏ k ∈ univ.erase r, (X - C (u k))).natDegree
          ≤ (C (schurC u r)).natDegree + (∏ k ∈ univ.erase r, (X - C (u k))).natDegree :=
            Polynomial.natDegree_mul_le
        _ ≤ 0 + ∑ k ∈ univ.erase r, (X - C (u k)).natDegree := by
            rw [Polynomial.natDegree_C]
            exact Nat.add_le_add_left (Polynomial.natDegree_prod_le _ _) 0
        _ = n := by
            simp [Finset.card_erase_of_mem (mem_univ r)]
    have h2 : (2 : Polynomial ℂ) = C (2 : ℂ) := (map_ofNat C 2).symm
    calc L.natDegree ≤ (C (2 : ℂ)).natDegree +
          (∑ r : Fin (n + 1), C (schurC u r) * ∏ k ∈ univ.erase r, (X - C (u k))).natDegree := by
          dsimp only [L]; rw [h2]; exact Polynomial.natDegree_mul_le
      _ ≤ 0 + n := by
          rw [Polynomial.natDegree_C]
          exact Nat.add_le_add_left hsum 0
      _ = n := zero_add n
  have hD_deg : (L - (R - Q)).natDegree ≤ n := by
    have := Polynomial.natDegree_sub_le_of_le hL_deg (Polynomial.natDegree_sub_le_of_le hR_deg hQ_deg)
    simpa using this
  have heval : ∀ s : Fin (n + 1), (L - (R - Q)).eval (u s) = 0 := by
    intro s
    simp only [Polynomial.eval_sub, sub_eq_zero]
    have hL_eval : L.eval (u s) = 2 * schurC u s * ∏ k ∈ univ.erase s, (u s - u k) := by
      simp only [L, Polynomial.eval_mul, Polynomial.eval_ofNat, Polynomial.eval_finsetSum,
        Polynomial.eval_C, Polynomial.eval_prod, Polynomial.eval_sub, Polynomial.eval_X]
      rw [Finset.sum_eq_single s]
      · ring
      · intro r _ hrs
        have hs_mem : s ∈ univ.erase r := Finset.mem_erase.mpr ⟨hrs.symm, mem_univ s⟩
        rw [Finset.prod_eq_zero hs_mem (sub_self (u s)), mul_zero]
      · intro hs; exact absurd (mem_univ s) hs
    rw [hL_eval]
    by_cases hs0 : s = 0
    · subst hs0
      rw [schurC_zero hn_odd u hu0 hu_inj, hu0]
      simp only [R, Q, Polynomial.eval_prod, Polynomial.eval_add, Polynomial.eval_sub,
        Polynomial.eval_X, Polynomial.eval_C, zero_add, zero_sub]
      have hprod_neg : (∏ k ∈ univ.erase (0 : Fin (n + 1)), -u k) =
          (-1 : ℂ) ^ n * ∏ k ∈ univ.erase (0 : Fin (n + 1)), u k := by
        rw [Finset.prod_neg, hcard]
      have hodd : (-1 : ℂ) ^ n = -1 := (Nat.odd_iff.mpr hn_odd).neg_one_pow
      rw [hprod_neg, hodd]
      ring
    · have hQ_eval : Q.eval (u s) = 0 := by
        simp only [Q, Polynomial.eval_prod, Polynomial.eval_sub, Polynomial.eval_X, Polynomial.eval_C]
        exact Finset.prod_eq_zero (Finset.mem_erase.mpr ⟨hs0, mem_univ s⟩) (sub_self (u s))
      rw [hQ_eval, sub_zero]
      have hprod_cancel : schurC u s * ∏ k ∈ univ.erase s, (u s - u k) =
          ∏ k ∈ univ.erase s, (u s + u k) := by
        unfold schurC
        rw [← Finset.prod_mul_distrib]
        refine Finset.prod_congr rfl fun k hk => ?_
        have hks : k ≠ s := (Finset.mem_erase.mp hk).1
        have hne : u s - u k ≠ 0 := sub_ne_zero.mpr fun h => hks (hu_inj h.symm)
        exact div_mul_cancel₀ _ hne
      rw [mul_assoc, hprod_cancel]
      have h0_mem : (0 : Fin (n + 1)) ∈ univ.erase s :=
        Finset.mem_erase.mpr ⟨Ne.symm hs0, mem_univ 0⟩
      rw [← Finset.mul_prod_erase _ _ h0_mem, hu0, add_zero]
      have hs_mem : s ∈ univ.erase (0 : Fin (n + 1)) :=
        Finset.mem_erase.mpr ⟨hs0, mem_univ s⟩
      simp only [R, Polynomial.eval_prod, Polynomial.eval_add, Polynomial.eval_X, Polynomial.eval_C]
      rw [← Finset.mul_prod_erase _ _ hs_mem]
      have hset : (univ.erase s).erase 0 = (univ.erase 0).erase s := Finset.erase_right_comm
      rw [hset]
      ring
  by_contra hne
  have hsub : L - (R - Q) ≠ 0 := sub_ne_zero.mpr hne
  have hroots : (Finset.univ.image u).val ⊆ (L - (R - Q)).roots := by
    intro a ha
    rw [Finset.mem_val, Finset.mem_image] at ha
    obtain ⟨s, _, rfl⟩ := ha
    exact (Polynomial.mem_roots hsub).mpr (heval s)
  have hcard_le : (Finset.univ.image u).card ≤ (L - (R - Q)).roots.card := by
    have hnd : (Finset.univ.image u).val.Nodup := (Finset.univ.image u).nodup
    exact Multiset.card_le_card ((Multiset.le_iff_subset hnd).mpr hroots)
  have hcard_img : (Finset.univ.image u).card = n + 1 := by
    rw [Finset.card_image_of_injective _ hu_inj, Finset.card_univ, Fintype.card_fin]
  have hroots_le : (L - (R - Q)).roots.card ≤ (L - (R - Q)).natDegree :=
    Polynomial.card_roots' _
  omega

/-- `∑ r, c r = 0`. -/
lemma schur_sum_c_eq_zero {n : ℕ} (hn_odd : n % 2 = 1) (u : Fin (n + 1) → ℂ)
    (hu0 : u 0 = 0) (hu_inj : Function.Injective u) :
    ∑ r : Fin (n + 1), schurC u r = 0 := by
  have hpoly := schur_poly_identity hn_odd u hu0 hu_inj
  have hcoeff := congr_arg (fun p : Polynomial ℂ => p.coeff n) hpoly
  have hcard : ∀ r : Fin (n + 1), (univ.erase r).card = n := fun r => by
    rw [Finset.card_erase_of_mem (mem_univ r), Finset.card_univ, Fintype.card_fin, Nat.add_sub_cancel]
  have hprod_monic_sub : ∀ r : Fin (n + 1),
      (∏ k ∈ univ.erase r, (X - C (u k))).coeff n = 1 := by
    intro r
    have hm : (∏ k ∈ univ.erase r, (X - C (u k))).Monic :=
      Polynomial.monic_prod_of_monic _ _ fun k _ => Polynomial.monic_X_sub_C (u k)
    have hd : (∏ k ∈ univ.erase r, (X - C (u k))).natDegree = n := by
      rw [Polynomial.natDegree_prod_of_monic _ _ fun k _ => Polynomial.monic_X_sub_C (u k)]
      simp [hcard r]
    have hlc := hm.leadingCoeff
    rw [Polynomial.leadingCoeff, hd] at hlc
    exact hlc
  have hprod_monic_add : (∏ k ∈ univ.erase (0 : Fin (n + 1)), (X + C (u k))).coeff n = 1 := by
    have hm : (∏ k ∈ univ.erase (0 : Fin (n + 1)), (X + C (u k))).Monic :=
      Polynomial.monic_prod_of_monic _ _ fun k _ => Polynomial.monic_X_add_C (u k)
    have hd : (∏ k ∈ univ.erase (0 : Fin (n + 1)), (X + C (u k))).natDegree = n := by
      rw [Polynomial.natDegree_prod_of_monic _ _ fun k _ => Polynomial.monic_X_add_C (u k)]
      simp [hcard 0]
    have hlc := hm.leadingCoeff
    rw [Polynomial.leadingCoeff, hd] at hlc
    exact hlc
  have h2 : (2 : Polynomial ℂ) = C (2 : ℂ) := (map_ofNat C 2).symm
  rw [h2, Polynomial.coeff_C_mul, Polynomial.finsetSum_coeff, Polynomial.coeff_sub,
    hprod_monic_add, hprod_monic_sub 0, sub_self] at hcoeff
  simp only [Polynomial.coeff_C_mul, hprod_monic_sub, mul_one] at hcoeff
  exact (mul_eq_zero.mp hcoeff).resolve_left two_ne_zero

/-- Partial fraction identity: for any `z ∉ range u`,
    `∑ r, c r / (z - u r) = (R(z) - Q(z)) / (2 * z * Q(z))`. -/
lemma schur_partial_frac {n : ℕ} (hn_odd : n % 2 = 1) (u : Fin (n + 1) → ℂ)
    (hu0 : u 0 = 0) (hu_inj : Function.Injective u)
    (z : ℂ) (hz : ∀ r : Fin (n + 1), z ≠ u r) :
    ∑ r : Fin (n + 1), schurC u r / (z - u r) =
      ((∏ k ∈ univ.erase (0 : Fin (n + 1)), (z + u k)) -
       (∏ k ∈ univ.erase (0 : Fin (n + 1)), (z - u k))) /
      (2 * z * ∏ k ∈ univ.erase (0 : Fin (n + 1)), (z - u k)) := by
  have hz0 : z ≠ 0 := by rw [← hu0]; exact hz 0
  have hQne : (∏ k ∈ univ.erase (0 : Fin (n + 1)), (z - u k)) ≠ 0 :=
    Finset.prod_ne_zero_iff.mpr fun k _ => sub_ne_zero.mpr (hz k)
  have hP : ∏ k : Fin (n + 1), (z - u k) = z * ∏ k ∈ univ.erase (0 : Fin (n + 1)), (z - u k) := by
    rw [← Finset.mul_prod_erase _ _ (mem_univ (0 : Fin (n + 1))), hu0, sub_zero]
  have hev := congr_arg (Polynomial.eval z) (schur_poly_identity hn_odd u hu0 hu_inj)
  simp only [Polynomial.eval_mul, Polynomial.eval_ofNat, Polynomial.eval_finsetSum,
    Polynomial.eval_C, Polynomial.eval_prod, Polynomial.eval_sub, Polynomial.eval_add,
    Polynomial.eval_X] at hev
  have hsum : (∑ r : Fin (n + 1), schurC u r / (z - u r)) *
      (2 * z * ∏ k ∈ univ.erase (0 : Fin (n + 1)), (z - u k)) =
      2 * ∑ r : Fin (n + 1), schurC u r * ∏ k ∈ univ.erase r, (z - u k) := by
    rw [mul_comm, show 2 * z * ∏ k ∈ univ.erase (0 : Fin (n + 1)), (z - u k) =
      2 * ∏ k : Fin (n + 1), (z - u k) by rw [hP]; ring, mul_assoc, Finset.mul_sum]
    congr 1
    refine Finset.sum_congr rfl fun r _ => ?_
    rw [← Finset.mul_prod_erase _ _ (mem_univ r)]
    have hzr : z - u r ≠ 0 := sub_ne_zero.mpr (hz r)
    field_simp [hzr]
  rw [eq_div_iff (mul_ne_zero (mul_ne_zero two_ne_zero hz0) hQne), hsum, hev]

/-- Derivative of a finite product of linear polynomials `(X - C (a k))` evaluated at `z`. -/
lemma eval_derivative_prod_sub {ι : Type*} [DecidableEq ι] (s : Finset ι) (a : ι → ℂ) (z : ℂ) :
    (Polynomial.derivative (∏ k ∈ s, (X - C (a k)))).eval z =
      ∑ k ∈ s, ∏ j ∈ s.erase k, (z - a j) := by
  induction s using Finset.induction_on with
  | empty => simp
  | insert b s hb ih =>
    rw [Finset.prod_insert hb, Polynomial.derivative_mul, Polynomial.derivative_sub,
      Polynomial.derivative_X, Polynomial.derivative_C, sub_zero, one_mul,
      Polynomial.eval_add, Polynomial.eval_mul, Polynomial.eval_sub, Polynomial.eval_X,
      Polynomial.eval_C, Polynomial.eval_prod, ih, Finset.sum_insert hb,
      Finset.erase_insert hb, Finset.mul_sum]
    congr 1
    · simp [Polynomial.eval_sub, Polynomial.eval_X, Polynomial.eval_C]
    · refine Finset.sum_congr rfl fun k hk => ?_
      have hkb : k ≠ b := fun h => hb (h ▸ hk)
      rw [Finset.erase_insert_of_ne hkb.symm, Finset.prod_insert (fun h => hb (Finset.mem_of_mem_erase h))]

/-- Derivative of a finite product of linear polynomials `(X + C (a k))` evaluated at `z`. -/
lemma eval_derivative_prod_add {ι : Type*} [DecidableEq ι] (s : Finset ι) (a : ι → ℂ) (z : ℂ) :
    (Polynomial.derivative (∏ k ∈ s, (X + C (a k)))).eval z =
      ∑ k ∈ s, ∏ j ∈ s.erase k, (z + a j) := by
  have h1 : (∏ k ∈ s, (X + C (a k))) = ∏ k ∈ s, (X - C (-a k)) := by
    refine Finset.prod_congr rfl fun k _ => ?_
    simp [sub_neg_eq_add]
  rw [h1, eval_derivative_prod_sub]
  refine Finset.sum_congr rfl fun k _ => Finset.prod_congr rfl fun j _ => ?_
  ring

/-- Derivative of the partial-fraction identity: for `z ∉ range u`,
    `2 * P(z)^2 * ∑ r, c r / (z - u r)^2 = P'(z) * (R(z) - Q(z)) - P(z) * (R'(z) - Q'(z))`. -/
lemma schur_partial_frac_deriv {n : ℕ} (hn_odd : n % 2 = 1) (u : Fin (n + 1) → ℂ)
    (hu0 : u 0 = 0) (hu_inj : Function.Injective u)
    (z : ℂ) (hz : ∀ r : Fin (n + 1), z ≠ u r) :
    let P : Polynomial ℂ := ∏ k : Fin (n + 1), (X - C (u k))
    let Q : Polynomial ℂ := ∏ k ∈ univ.erase (0 : Fin (n + 1)), (X - C (u k))
    let R : Polynomial ℂ := ∏ k ∈ univ.erase (0 : Fin (n + 1)), (X + C (u k))
    2 * (P.eval z) ^ 2 * ∑ r : Fin (n + 1), schurC u r / (z - u r) ^ 2 =
      P.derivative.eval z * (R.eval z - Q.eval z) -
      P.eval z * (R.derivative.eval z - Q.derivative.eval z) := by
  intro P Q R
  have hP_eval : P.eval z = ∏ k : Fin (n + 1), (z - u k) := by
    simp [P, Polynomial.eval_prod]
  have hP_ne : P.eval z ≠ 0 := by
    rw [hP_eval]
    exact Finset.prod_ne_zero_iff.mpr fun k _ => sub_ne_zero.mpr (hz k)
  have hP_deriv : P.derivative.eval z = ∑ k : Fin (n + 1), ∏ j ∈ univ.erase k, (z - u j) :=
    eval_derivative_prod_sub univ u z
  have hPr_deriv : ∀ r : Fin (n + 1),
      (Polynomial.derivative (∏ k ∈ univ.erase r, (X - C (u k)))).eval z =
        P.derivative.eval z / (z - u r) - P.eval z / (z - u r) ^ 2 := by
    intro r
    have hzr : z - u r ≠ 0 := sub_ne_zero.mpr (hz r)
    rw [eval_derivative_prod_sub, hP_deriv, hP_eval]
    have h1 : (∑ k : Fin (n + 1), ∏ j ∈ univ.erase k, (z - u j)) =
        (∏ j ∈ univ.erase r, (z - u j)) + ∑ k ∈ univ.erase r, ∏ j ∈ univ.erase k, (z - u j) :=
      (Finset.add_sum_erase _ _ (mem_univ r)).symm
    rw [h1]
    have h2 : (∏ j ∈ univ.erase r, (z - u j)) = (∏ k : Fin (n + 1), (z - u k)) / (z - u r) := by
      rw [← Finset.mul_prod_erase _ _ (mem_univ r)]
      field_simp [hzr]
    have h3 : ∀ k ∈ univ.erase r,
        (∏ j ∈ (univ.erase r).erase k, (z - u j)) = (∏ j ∈ univ.erase k, (z - u j)) / (z - u r) := by
      intro k hk
      have hkr : r ∈ univ.erase k := Finset.mem_erase.mpr ⟨(Finset.mem_erase.mp hk).1.symm, mem_univ r⟩
      rw [Finset.erase_right_comm, ← Finset.mul_prod_erase (univ.erase k) _ hkr]
      field_simp [hzr]
    rw [Finset.sum_congr rfl h3, ← Finset.sum_div]
    field_simp [hzr]
    rw [h2]
    field_simp [hzr]
    ring
  have hd := congr_arg (fun p : Polynomial ℂ => p.derivative.eval z)
    (schur_poly_identity hn_odd u hu0 hu_inj)
  have h2 : (2 : Polynomial ℂ) = C (2 : ℂ) := (map_ofNat C 2).symm
  rw [h2, Polynomial.derivative_C_mul, Polynomial.derivative_sum, Polynomial.derivative_sub,
    Polynomial.eval_mul, Polynomial.eval_C, Polynomial.eval_finsetSum, Polynomial.eval_sub] at hd
  have hd' : 2 * ∑ r : Fin (n + 1), schurC u r *
      (P.derivative.eval z / (z - u r) - P.eval z / (z - u r) ^ 2) =
      R.derivative.eval z - Q.derivative.eval z := by
    rw [← hd]
    congr 1
    refine Finset.sum_congr rfl fun r _ => ?_
    rw [Polynomial.derivative_C_mul, Polynomial.eval_mul, Polynomial.eval_C, hPr_deriv r]
  have hpf := schur_partial_frac hn_odd u hu0 hu_inj z hz
  have hPQ : P.eval z = z * Q.eval z := by
    rw [hP_eval, ← Finset.mul_prod_erase _ _ (mem_univ (0 : Fin (n + 1))), hu0, sub_zero]
    simp [Q, Polynomial.eval_prod]
  have hpf' : 2 * P.eval z * ∑ r : Fin (n + 1), schurC u r / (z - u r) = R.eval z - Q.eval z := by
    rw [hpf, hPQ]
    have hQne : Q.eval z ≠ 0 := by
      intro hQ0; apply hP_ne; rw [hPQ, hQ0, mul_zero]
    have hz0 : z ≠ 0 := by rw [← hu0]; exact hz 0
    simp only [R, Q, Polynomial.eval_prod, Polynomial.eval_add, Polynomial.eval_sub,
      Polynomial.eval_X, Polynomial.eval_C] at hQne ⊢
    field_simp [hz0, hQne]
  have hhd : R.derivative.eval z - Q.derivative.eval z =
      P.derivative.eval z * (2 * ∑ r : Fin (n + 1), schurC u r / (z - u r)) -
      2 * P.eval z * ∑ r : Fin (n + 1), schurC u r / (z - u r) ^ 2 := by
    rw [← hd']
    simp only [mul_sub, Finset.sum_sub_distrib, Finset.mul_sum]
    congr 1 <;> refine Finset.sum_congr rfl fun r _ => by ring
  linear_combination P.derivative.eval z * hpf' + P.eval z * hhd

/-- `∑ r, c r / (u i + u r) = -1 / (2 * u i)` for `i ≠ 0`. -/
lemma schur_sum_c_div_add {n : ℕ} (hn_odd : n % 2 = 1) (u : Fin (n + 1) → ℂ)
    (hu0 : u 0 = 0) (hu_inj : Function.Injective u)
    (hu_add : ∀ r s : Fin (n + 1), r ≠ s → u r + u s ≠ 0)
    (i : Fin (n + 1)) (hi : i ≠ 0) :
    ∑ r : Fin (n + 1), schurC u r / (u i + u r) = -1 / (2 * u i) := by
  have hui : u i ≠ 0 := by rw [← hu0]; exact fun h => hi (hu_inj h)
  have hz : ∀ r : Fin (n + 1), -u i ≠ u r := by
    intro r hr
    by_cases hri : r = i
    · subst hri
      have : (2 : ℂ) * u r = 0 := by linear_combination -hr
      exact hui ((mul_eq_zero.mp this).resolve_left two_ne_zero)
    · exact hu_add i r (Ne.symm hri) (by linear_combination -hr)
  have hpf := schur_partial_frac hn_odd u hu0 hu_inj (-u i) hz
  have hR0 : (∏ k ∈ univ.erase (0 : Fin (n + 1)), (-u i + u k)) = 0 :=
    Finset.prod_eq_zero (Finset.mem_erase.mpr ⟨hi, mem_univ i⟩) (neg_add_cancel (u i))
  have hQne : (∏ k ∈ univ.erase (0 : Fin (n + 1)), (-u i - u k)) ≠ 0 :=
    Finset.prod_ne_zero_iff.mpr fun k _ => sub_ne_zero.mpr (hz k)
  rw [hR0, zero_sub] at hpf
  have hlhs : ∑ r : Fin (n + 1), schurC u r / (-u i - u r) =
      -(∑ r : Fin (n + 1), schurC u r / (u i + u r)) := by
    rw [← Finset.sum_neg_distrib]
    refine Finset.sum_congr rfl fun r _ => ?_
    have hne : u i + u r ≠ 0 := by
      intro h; exact hz r (by linear_combination -h)
    have hne' : -u i - u r ≠ 0 := by
      intro h; exact hne (by linear_combination -h)
    field_simp [hne, hne']
    ring
  rw [hlhs] at hpf
  have hval : -(∑ r : Fin (n + 1), schurC u r / (u i + u r)) = 1 / (2 * u i) := by
    rw [hpf]
    field_simp [hui, hQne]
  linear_combination -hval

/-- `∑ r, c r / (u i + u r)^2 = -1 / (2 * u i^2) - 1 / (4 * u i^2 * c i)` for `i ≠ 0`. -/
lemma schur_sum_c_div_add_sq {n : ℕ} (hn_odd : n % 2 = 1) (u : Fin (n + 1) → ℂ)
    (hu0 : u 0 = 0) (hu_inj : Function.Injective u)
    (hu_add : ∀ r s : Fin (n + 1), r ≠ s → u r + u s ≠ 0)
    (i : Fin (n + 1)) (hi : i ≠ 0) :
    ∑ r : Fin (n + 1), schurC u r / (u i + u r) ^ 2 =
      -1 / (2 * u i ^ 2) - 1 / (4 * u i ^ 2 * schurC u i) := by
  have hui : u i ≠ 0 := by rw [← hu0]; exact fun h => hi (hu_inj h)
  have hz : ∀ r : Fin (n + 1), -u i ≠ u r := by
    intro r hr
    by_cases hri : r = i
    · subst hri
      have : (2 : ℂ) * u r = 0 := by linear_combination -hr
      exact hui ((mul_eq_zero.mp this).resolve_left two_ne_zero)
    · exact hu_add i r (Ne.symm hri) (by linear_combination -hr)
  have hci : schurC u i ≠ 0 := by
    unfold schurC
    refine Finset.prod_ne_zero_iff.mpr fun k hk => ?_
    have hki : k ≠ i := (Finset.mem_erase.mp hk).1
    exact div_ne_zero (hu_add i k hki.symm) (sub_ne_zero.mpr fun h => hki (hu_inj h.symm))
  have hderiv := schur_partial_frac_deriv hn_odd u hu0 hu_inj (-u i) hz
  dsimp only at hderiv
  set Q : Polynomial ℂ := ∏ k ∈ univ.erase (0 : Fin (n + 1)), (X - C (u k))
  set R : Polynomial ℂ := ∏ k ∈ univ.erase (0 : Fin (n + 1)), (X + C (u k))
  set P : Polynomial ℂ := ∏ k : Fin (n + 1), (X - C (u k))
  have hP_eq : P = X * Q := by
    simp only [P, Q]
    rw [← Finset.mul_prod_erase _ _ (mem_univ (0 : Fin (n + 1))), hu0, map_zero, sub_zero]
  have hP_eval : P.eval (-u i) = (-u i) * Q.eval (-u i) := by
    rw [hP_eq, Polynomial.eval_mul, Polynomial.eval_X]
  have hP_deriv : P.derivative.eval (-u i) = Q.eval (-u i) + (-u i) * Q.derivative.eval (-u i) := by
    rw [hP_eq, Polynomial.derivative_mul, Polynomial.derivative_X, one_mul,
      Polynomial.eval_add, Polynomial.eval_mul, Polynomial.eval_X]
  have hR_eval : R.eval (-u i) = 0 := by
    simp only [R, Polynomial.eval_prod, Polynomial.eval_add, Polynomial.eval_X, Polynomial.eval_C]
    exact Finset.prod_eq_zero (Finset.mem_erase.mpr ⟨hi, mem_univ i⟩) (neg_add_cancel (u i))
  have hQ_ne : Q.eval (-u i) ≠ 0 := by
    simp only [Q, Polynomial.eval_prod, Polynomial.eval_sub, Polynomial.eval_X, Polynomial.eval_C]
    exact Finset.prod_ne_zero_iff.mpr fun k _ => sub_ne_zero.mpr (hz k)
  have hR_deriv : R.derivative.eval (-u i) =
      ∏ j ∈ (univ.erase (0 : Fin (n + 1))).erase i, (-u i + u j) := by
    dsimp only [R]
    rw [eval_derivative_prod_add, Finset.sum_eq_single i]
    · intro k hk hki
      have hi_mem : i ∈ (univ.erase (0 : Fin (n + 1))).erase k :=
        Finset.mem_erase.mpr ⟨hki.symm, Finset.mem_erase.mpr ⟨hi, mem_univ i⟩⟩
      exact Finset.prod_eq_zero hi_mem (neg_add_cancel (u i))
    · intro hi'; exact absurd (Finset.mem_erase.mpr ⟨hi, mem_univ i⟩) hi'
  have hR_over_Q : R.derivative.eval (-u i) / Q.eval (-u i) = -1 / (2 * u i * schurC u i) := by
    have hQ_split : Q.eval (-u i) = (-2 * u i) * ∏ j ∈ (univ.erase (0 : Fin (n + 1))).erase i, (-u i - u j) := by
      simp only [Q, Polynomial.eval_prod, Polynomial.eval_sub, Polynomial.eval_X, Polynomial.eval_C]
      rw [← Finset.mul_prod_erase _ _ (Finset.mem_erase.mpr ⟨hi, mem_univ i⟩)]
      ring
    have hci_split : schurC u i = ∏ j ∈ (univ.erase (0 : Fin (n + 1))).erase i, (u i + u j) / (u i - u j) := by
      unfold schurC
      have h0_mem : (0 : Fin (n + 1)) ∈ univ.erase i := Finset.mem_erase.mpr ⟨hi.symm, mem_univ 0⟩
      rw [← Finset.mul_prod_erase _ _ h0_mem, hu0, add_zero, sub_zero, div_self hui, one_mul,
        Finset.erase_right_comm]
    have hprod_eq : (∏ j ∈ (univ.erase (0 : Fin (n + 1))).erase i, (-u i + u j)) =
        (∏ j ∈ (univ.erase (0 : Fin (n + 1))).erase i, (-u i - u j)) / schurC u i := by
      rw [hci_split, eq_div_iff (by rwa [← hci_split]), ← Finset.prod_mul_distrib]
      refine Finset.prod_congr rfl fun j hj => ?_
      have hji : j ≠ i := (Finset.mem_erase.mp hj).1
      have hne : u i - u j ≠ 0 := sub_ne_zero.mpr fun h => hji (hu_inj h.symm)
      field_simp [hne]
      ring
    rw [hR_deriv, hQ_split, hprod_eq]
    have hprod_ne : (∏ j ∈ (univ.erase (0 : Fin (n + 1))).erase i, (-u i - u j)) ≠ 0 := by
      intro h0; apply hQ_ne; rw [hQ_split, h0, mul_zero]
    field_simp [hui, hci, hprod_ne]
  have hsum_eq : ∑ r : Fin (n + 1), schurC u r / (-u i - u r) ^ 2 =
      ∑ r : Fin (n + 1), schurC u r / (u i + u r) ^ 2 := by
    refine Finset.sum_congr rfl fun r _ => ?_
    congr 1; ring
  rw [hsum_eq, hP_eval, hP_deriv, hR_eval] at hderiv
  have hstep : 2 * (u i) ^ 2 * (Q.eval (-u i)) ^ 2 * ∑ r : Fin (n + 1), schurC u r / (u i + u r) ^ 2 =
      -(Q.eval (-u i)) ^ 2 + u i * Q.eval (-u i) * R.derivative.eval (-u i) := by
    linear_combination hderiv
  have hR_val : R.derivative.eval (-u i) = (-1 / (2 * u i * schurC u i)) * Q.eval (-u i) :=
    (div_eq_iff hQ_ne).mp hR_over_Q
  rw [hR_val] at hstep
  have hne : 2 * u i ^ 2 * (Q.eval (-u i)) ^ 2 ≠ 0 :=
    mul_ne_zero (mul_ne_zero two_ne_zero (pow_ne_zero 2 hui)) (pow_ne_zero 2 hQ_ne)
  apply mul_left_cancel₀ hne
  rw [hstep]
  field_simp [hui, hci, hQ_ne]
  ring

/-- Core matrix inverse identity: `S * diag(c) * S * diag(c) = 1`. -/
lemma schur_S_inv_identity {n : ℕ} (hn_odd : n % 2 = 1) (u : Fin (n + 1) → ℂ)
    (hu0 : u 0 = 0) (hu_inj : Function.Injective u)
    (hu_add : ∀ r s : Fin (n + 1), r ≠ s → u r + u s ≠ 0) :
    schurS u * diagonal (schurC u) * schurS u * diagonal (schurC u) = 1 := by
  have hsum_c : ∑ r : Fin (n + 1), schurC u r = 0 := schur_sum_c_eq_zero hn_odd u hu0 hu_inj
  have hc0 : schurC u 0 = -1 := schurC_zero hn_odd u hu0 hu_inj
  have hS_eq : ∀ i r : Fin (n + 1), i ≠ 0 →
      schurS u i r = -1 + 2 * u i / (u i + u r) := by
    intro i r hi
    have hui : u i ≠ 0 := by rw [← hu0]; exact fun h => hi (hu_inj h)
    by_cases hir : i = r
    · subst hir
      simp only [schurS, Matrix.of_apply, ↓reduceIte]
      field_simp [hui]; ring
    · simp only [schurS, Matrix.of_apply, hir, ↓reduceIte]
      have hne : u i + u r ≠ 0 := hu_add i r hir
      field_simp [hne]; ring
  have hS_eq_right : ∀ r j : Fin (n + 1), j ≠ 0 →
      schurS u r j = 1 - 2 * u j / (u j + u r) := by
    intro r j hj
    have huj : u j ≠ 0 := by rw [← hu0]; exact fun h => hj (hu_inj h)
    by_cases hrj : r = j
    · subst hrj
      simp only [schurS, Matrix.of_apply, ↓reduceIte]
      field_simp [huj]; ring
    · simp only [schurS, Matrix.of_apply, hrj, ↓reduceIte]
      have hne : u r + u j ≠ 0 := hu_add r j hrj
      have hne' : u j + u r ≠ 0 := by rwa [add_comm]
      field_simp [hne, hne']; ring
  have hS0r : ∀ r : Fin (n + 1), r ≠ 0 → schurS u 0 r = -1 := by
    intro r hr
    have hur : u r ≠ 0 := by rw [← hu0]; exact fun h => hr (hu_inj h)
    simp only [schurS, Matrix.of_apply, hr.symm, ↓reduceIte, hu0, zero_sub, zero_add]
    field_simp [hur]
  have hSr0 : ∀ r : Fin (n + 1), r ≠ 0 → schurS u r 0 = 1 := by
    intro r hr
    have hur : u r ≠ 0 := by rw [← hu0]; exact fun h => hr (hu_inj h)
    simp only [schurS, Matrix.of_apply, hr, ↓reduceIte, hu0, sub_zero, add_zero]
    exact div_self hur
  ext i j
  simp only [Matrix.mul_apply, Matrix.diagonal_apply, mul_ite, mul_zero, Finset.sum_ite_eq',
    mem_univ, ↓reduceIte, Matrix.one_apply]
  by_cases hi0 : i = 0
  · subst hi0
    by_cases hj0 : j = 0
    · subst hj0
      have hterm : ∑ r : Fin (n + 1), schurS u 0 r * schurC u r * schurS u r 0 =
          -(∑ r ∈ univ.erase (0 : Fin (n + 1)), schurC u r) := by
        rw [← Finset.add_sum_erase _ _ (mem_univ (0 : Fin (n + 1)))]
        simp only [schurS, Matrix.of_apply, ↓reduceIte, zero_mul, zero_add, ← Finset.sum_neg_distrib]
        refine Finset.sum_congr rfl fun r hr => ?_
        have hr0 : r ≠ 0 := (Finset.mem_erase.mp hr).1
        have h1 := hS0r r hr0
        have h2 := hSr0 r hr0
        simp only [schurS, Matrix.of_apply] at h1 h2
        rw [h1, h2]; ring
      have hsum_er : ∑ r ∈ univ.erase (0 : Fin (n + 1)), schurC u r = 1 := by
        have h := Finset.add_sum_erase univ (schurC u) (mem_univ (0 : Fin (n + 1)))
        rw [hc0, hsum_c] at h
        linear_combination h
      rw [hterm, hsum_er, hc0]
      simp
    · -- i = 0, j ≠ 0
      have huj : u j ≠ 0 := by rw [← hu0]; exact fun h => hj0 (hu_inj h)
      have hsum_j := schur_sum_c_div_add hn_odd u hu0 hu_inj hu_add j hj0
      have h1 : ∑ r : Fin (n + 1), schurS u 0 r * schurC u r * schurS u r j = 0 := by
        rw [← Finset.add_sum_erase _ _ (mem_univ (0 : Fin (n + 1)))]
        simp only [schurS, Matrix.of_apply, ↓reduceIte, zero_mul, zero_add]
        have hterm : ∀ r ∈ univ.erase (0 : Fin (n + 1)),
            (if (0 : Fin (n + 1)) = r then 0 else (u 0 - u r) / (u 0 + u r)) *
              schurC u r * (if r = j then 0 else (u r - u j) / (u r + u j)) =
            -schurC u r + 2 * u j * (schurC u r / (u j + u r)) := by
          intro r hr
          have hr0 : r ≠ 0 := (Finset.mem_erase.mp hr).1
          have ha := hS0r r hr0
          have hb := hS_eq_right r j hj0
          simp only [schurS, Matrix.of_apply] at ha hb
          rw [ha, hb]; ring
        rw [Finset.sum_congr rfl hterm, Finset.sum_add_distrib, Finset.sum_neg_distrib,
          ← Finset.mul_sum]
        have hsum_er1 : ∑ r ∈ univ.erase (0 : Fin (n + 1)), schurC u r = 1 := by
          have h := Finset.add_sum_erase univ (schurC u) (mem_univ (0 : Fin (n + 1)))
          rw [hc0, hsum_c] at h
          linear_combination h
        have hsum_er2 : ∑ r ∈ univ.erase (0 : Fin (n + 1)), schurC u r / (u j + u r) = 1 / (2 * u j) := by
          have h := Finset.add_sum_erase univ (fun r => schurC u r / (u j + u r)) (mem_univ (0 : Fin (n + 1)))
          rw [hc0, hu0, add_zero, hsum_j] at h
          linear_combination h
        rw [hsum_er1, hsum_er2]
        field_simp [huj]; ring
      rw [h1, zero_mul, if_neg (Ne.symm hj0)]
  · -- i ≠ 0
    have hui : u i ≠ 0 := by rw [← hu0]; exact fun h => hi0 (hu_inj h)
    have hsum_i := schur_sum_c_div_add hn_odd u hu0 hu_inj hu_add i hi0
    by_cases hj0 : j = 0
    · subst hj0
      have h1 : ∑ r : Fin (n + 1), schurS u i r * schurC u r * schurS u r 0 = 0 := by
        rw [← Finset.add_sum_erase _ _ (mem_univ (0 : Fin (n + 1)))]
        simp only [schurS, Matrix.of_apply, ↓reduceIte, mul_zero, zero_add]
        have hterm : ∀ r ∈ univ.erase (0 : Fin (n + 1)),
            (if i = r then 0 else (u i - u r) / (u i + u r)) *
              schurC u r * (if r = 0 then 0 else (u r - u 0) / (u r + u 0)) =
            -schurC u r + 2 * u i * (schurC u r / (u i + u r)) := by
          intro r hr
          have hr0 : r ≠ 0 := (Finset.mem_erase.mp hr).1
          have ha := hS_eq i r hi0
          have hb := hSr0 r hr0
          simp only [schurS, Matrix.of_apply] at ha hb
          rw [ha, hb]; ring
        rw [Finset.sum_congr rfl hterm, Finset.sum_add_distrib, Finset.sum_neg_distrib,
          ← Finset.mul_sum]
        have hsum_er1 : ∑ r ∈ univ.erase (0 : Fin (n + 1)), schurC u r = 1 := by
          have h := Finset.add_sum_erase univ (schurC u) (mem_univ (0 : Fin (n + 1)))
          rw [hc0, hsum_c] at h
          linear_combination h
        have hsum_er2 : ∑ r ∈ univ.erase (0 : Fin (n + 1)), schurC u r / (u i + u r) = 1 / (2 * u i) := by
          have h := Finset.add_sum_erase univ (fun r => schurC u r / (u i + u r)) (mem_univ (0 : Fin (n + 1)))
          rw [hc0, hu0, add_zero, hsum_i] at h
          linear_combination h
        rw [hsum_er1, hsum_er2]
        field_simp [hui]; ring
      rw [h1, zero_mul, if_neg hi0]
    · -- i ≠ 0, j ≠ 0
      have huj : u j ≠ 0 := by rw [← hu0]; exact fun h => hj0 (hu_inj h)
      have hsum_j := schur_sum_c_div_add hn_odd u hu0 hu_inj hu_add j hj0
      by_cases hij : i = j
      · subst hij
        have hsum_sq := schur_sum_c_div_add_sq hn_odd u hu0 hu_inj hu_add i hi0
        have hci : schurC u i ≠ 0 := by
          unfold schurC
          refine Finset.prod_ne_zero_iff.mpr fun k hk => ?_
          have hki : k ≠ i := (Finset.mem_erase.mp hk).1
          exact div_ne_zero (hu_add i k hki.symm) (sub_ne_zero.mpr fun h => hki (hu_inj h.symm))
        have h1 : ∑ r : Fin (n + 1), schurS u i r * schurC u r * schurS u r i = (schurC u i)⁻¹ := by
          have hterm : ∀ r : Fin (n + 1),
              schurS u i r * schurC u r * schurS u r i =
              -schurC u r + 4 * u i * (schurC u r / (u i + u r)) -
                4 * u i ^ 2 * (schurC u r / (u i + u r) ^ 2) := by
            intro r
            rw [hS_eq i r hi0, hS_eq_right r i hi0]
            have hne : u i + u r ≠ 0 := by
              by_cases hir : i = r
              · subst hir; exact mul_ne_zero two_ne_zero hui |> fun h => by simpa [two_mul] using h
              · exact hu_add i r hir
            field_simp [hne]
            ring
          rw [Finset.sum_congr rfl fun r _ => hterm r, Finset.sum_sub_distrib,
            Finset.sum_add_distrib, Finset.sum_neg_distrib, ← Finset.mul_sum, ← Finset.mul_sum,
            hsum_c, hsum_i, hsum_sq]
          field_simp [hui, hci]
          ring
        rw [h1, inv_mul_cancel₀ hci, if_pos rfl]
      · -- i ≠ j, both nonzero
        have hdiff : u j - u i ≠ 0 := sub_ne_zero.mpr fun h => hij (hu_inj h.symm)
        have h1 : ∑ r : Fin (n + 1), schurS u i r * schurC u r * schurS u r j = 0 := by
          have hterm : ∀ r : Fin (n + 1),
              schurS u i r * schurC u r * schurS u r j =
              -schurC u r + 2 * u i * (schurC u r / (u i + u r)) +
                2 * u j * (schurC u r / (u j + u r)) -
                4 * u i * u j / (u j - u i) * (schurC u r / (u i + u r) - schurC u r / (u j + u r)) := by
            intro r
            rw [hS_eq i r hi0, hS_eq_right r j hj0]
            have hne1 : u i + u r ≠ 0 := by
              by_cases hir : i = r
              · subst hir; exact mul_ne_zero two_ne_zero hui |> fun h => by simpa [two_mul] using h
              · exact hu_add i r hir
            have hne2 : u j + u r ≠ 0 := by
              by_cases hjr : j = r
              · subst hjr; exact mul_ne_zero two_ne_zero huj |> fun h => by simpa [two_mul] using h
              · exact hu_add j r hjr
            field_simp [hne1, hne2, hdiff]
            ring
          rw [Finset.sum_congr rfl fun r _ => hterm r, Finset.sum_sub_distrib,
            Finset.sum_add_distrib, Finset.sum_add_distrib, Finset.sum_neg_distrib,
            ← Finset.mul_sum, ← Finset.mul_sum, ← Finset.mul_sum, Finset.sum_sub_distrib,
            hsum_c, hsum_i, hsum_j]
          field_simp [hui, huj, hdiff]
          ring
        rw [h1, zero_mul, if_neg hij]

/-- Second Schur identity: `∑ s, S r s * c s * t s = -(∏ k, t k) * (t r)⁻¹`. -/
lemma schur_S_mul_c_mul_t {n : ℕ} (hn_odd : n % 2 = 1) (u : Fin (n + 1) → ℂ)
    (hu0 : u 0 = 0) (hu_inj : Function.Injective u)
    (hu_add : ∀ r s : Fin (n + 1), r ≠ s → u r + u s ≠ 0)
    (hu_ne_one : ∀ r : Fin (n + 1), u r ≠ 1)
    (hu_ne_neg_one : ∀ r : Fin (n + 1), u r ≠ -1)
    (r : Fin (n + 1)) :
    ∑ s : Fin (n + 1), schurS u r s * schurC u s * schurT u s =
      -(∏ k : Fin (n + 1), schurT u k) * (schurT u r)⁻¹ := by
  have hsum_c : ∑ s : Fin (n + 1), schurC u s = 0 := schur_sum_c_eq_zero hn_odd u hu0 hu_inj
  have hc0 : schurC u 0 = -1 := schurC_zero hn_odd u hu0 hu_inj
  have hprod_t : ∏ k : Fin (n + 1), schurT u k =
      (∏ k ∈ univ.erase (0 : Fin (n + 1)), (-1 + u k)) /
      (∏ k ∈ univ.erase (0 : Fin (n + 1)), (-1 - u k)) := by
    rw [← Finset.mul_prod_erase _ _ (mem_univ (0 : Fin (n + 1)))]
    simp only [schurT, hu0, sub_zero, add_zero, div_one, one_mul, ← Finset.prod_div_distrib]
    refine Finset.prod_congr rfl fun k _ => ?_
    have h1 : 1 + u k ≠ 0 := by intro h; exact hu_ne_neg_one k (by linear_combination h)
    have h2 : -1 - u k ≠ 0 := by intro h; exact h1 (by linear_combination -h)
    field_simp [h1, h2]; ring
  have hsum_neg1 : ∑ s : Fin (n + 1), schurC u s / (1 + u s) =
      ((∏ k : Fin (n + 1), schurT u k) - 1) / 2 := by
    have hz : ∀ s : Fin (n + 1), (-1 : ℂ) ≠ u s := fun s h => hu_ne_neg_one s h.symm
    have hpf := schur_partial_frac hn_odd u hu0 hu_inj (-1) hz
    have hQne : (∏ k ∈ univ.erase (0 : Fin (n + 1)), (-1 - u k)) ≠ 0 :=
      Finset.prod_ne_zero_iff.mpr fun k _ => sub_ne_zero.mpr (hz k)
    have hlhs : ∑ s : Fin (n + 1), schurC u s / (-1 - u s) =
        -(∑ s : Fin (n + 1), schurC u s / (1 + u s)) := by
      rw [← Finset.sum_neg_distrib]
      refine Finset.sum_congr rfl fun s _ => ?_
      have h1 : 1 + u s ≠ 0 := by intro h; exact hu_ne_neg_one s (by linear_combination h)
      have h2 : -1 - u s ≠ 0 := by intro h; exact h1 (by linear_combination -h)
      field_simp [h1, h2]; ring
    rw [hlhs] at hpf
    rw [hprod_t]
    have hstep : -(∑ s : Fin (n + 1), schurC u s / (1 + u s)) =
        -((∏ k ∈ univ.erase (0 : Fin (n + 1)), (-1 + u k)) /
          (∏ k ∈ univ.erase (0 : Fin (n + 1)), (-1 - u k)) - 1) / 2 := by
      rw [hpf]; field_simp [hQne]
    linear_combination -hstep
  have ht_eq : ∀ s : Fin (n + 1), schurT u s = -1 + 2 / (1 + u s) := by
    intro s
    have h1 : 1 + u s ≠ 0 := by intro h; exact hu_ne_neg_one s (by linear_combination h)
    unfold schurT; field_simp [h1]; ring
  by_cases hr0 : r = 0
  · subst hr0
    have ht0 : schurT u 0 = 1 := by simp [schurT, hu0]
    rw [ht0, inv_one, mul_one]
    rw [← Finset.add_sum_erase _ _ (mem_univ (0 : Fin (n + 1)))]
    simp only [schurS, Matrix.of_apply, ↓reduceIte, zero_mul, zero_add]
    have hterm : ∀ s ∈ univ.erase (0 : Fin (n + 1)),
        (if (0 : Fin (n + 1)) = s then 0 else (u 0 - u s) / (u 0 + u s)) *
          schurC u s * schurT u s =
        schurC u s - 2 * (schurC u s / (1 + u s)) := by
      intro s hs
      have hs0 : s ≠ 0 := (Finset.mem_erase.mp hs).1
      have hus : u s ≠ 0 := by rw [← hu0]; exact fun h => hs0 (hu_inj h)
      rw [if_neg hs0.symm, hu0, zero_sub, zero_add, ht_eq s]
      field_simp [hus]; ring
    rw [Finset.sum_congr rfl hterm, Finset.sum_sub_distrib, ← Finset.mul_sum]
    have hsum_er1 : ∑ s ∈ univ.erase (0 : Fin (n + 1)), schurC u s = 1 := by
      have h := Finset.add_sum_erase univ (schurC u) (mem_univ (0 : Fin (n + 1)))
      rw [hc0, hsum_c] at h; linear_combination h
    have hsum_er2 : ∑ s ∈ univ.erase (0 : Fin (n + 1)), schurC u s / (1 + u s) =
        ((∏ k : Fin (n + 1), schurT u k) + 1) / 2 := by
      have h := Finset.add_sum_erase univ (fun s => schurC u s / (1 + u s)) (mem_univ (0 : Fin (n + 1)))
      rw [hc0, hu0, add_zero, div_one, hsum_neg1] at h; linear_combination h
    rw [hsum_er1, hsum_er2]; ring
  · have hur : u r ≠ 0 := by rw [← hu0]; exact fun h => hr0 (hu_inj h)
    have h1mr : 1 - u r ≠ 0 := sub_ne_zero.mpr (hu_ne_one r).symm
    have h1pr : 1 + u r ≠ 0 := by intro h; exact hu_ne_neg_one r (by linear_combination h)
    have hsum_r := schur_sum_c_div_add hn_odd u hu0 hu_inj hu_add r hr0
    have hterm : ∀ s : Fin (n + 1),
        schurS u r s * schurC u s * schurT u s =
        schurC u s - 2 * (schurC u s / (1 + u s)) - 2 * u r * (schurC u s / (u r + u s)) +
          4 * u r / (1 - u r) * (schurC u s / (u r + u s) - schurC u s / (1 + u s)) := by
      intro s
      have hSrs : schurS u r s = -1 + 2 * u r / (u r + u s) := by
        by_cases hrs : r = s
        · subst hrs; simp only [schurS, Matrix.of_apply, ↓reduceIte]; field_simp [hur]; ring
        · simp only [schurS, Matrix.of_apply, hrs, ↓reduceIte]
          have hne := hu_add r s hrs
          field_simp [hne]; ring
      rw [hSrs, ht_eq s]
      have hne1 : u r + u s ≠ 0 := by
        by_cases hrs : r = s
        · subst hrs; exact mul_ne_zero two_ne_zero hur |> fun h => by simpa [two_mul] using h
        · exact hu_add r s hrs
      have hne2 : 1 + u s ≠ 0 := by intro h; exact hu_ne_neg_one s (by linear_combination h)
      field_simp [hne1, hne2, h1mr]; ring
    rw [Finset.sum_congr rfl fun s _ => hterm s, Finset.sum_add_distrib, Finset.sum_sub_distrib,
      Finset.sum_sub_distrib, ← Finset.mul_sum, ← Finset.mul_sum, ← Finset.mul_sum,
      Finset.sum_sub_distrib, hsum_c, hsum_neg1, hsum_r]
    unfold schurT
    field_simp [hur, h1mr, h1pr]
    ring

/-- Third Schur identity:
    `(∏ k, t k) * ∑ r, c r * (t r)⁻¹ ^ 2 = ∑ k, ((t k)⁻¹ - t k)`. -/
lemma schur_sum_c_inv_t_sq {n : ℕ} (hn_odd : n % 2 = 1) (u : Fin (n + 1) → ℂ)
    (hu0 : u 0 = 0) (hu_inj : Function.Injective u)
    (hu_ne_one : ∀ r : Fin (n + 1), u r ≠ 1)
    (hu_ne_neg_one : ∀ r : Fin (n + 1), u r ≠ -1) :
    (∏ k : Fin (n + 1), schurT u k) * ∑ r : Fin (n + 1), schurC u r * (schurT u r)⁻¹ ^ 2 =
      ∑ k : Fin (n + 1), ((schurT u k)⁻¹ - schurT u k) := by
  have hz : ∀ r : Fin (n + 1), (1 : ℂ) ≠ u r := fun r h => hu_ne_one r h.symm
  have hsum_c : ∑ r : Fin (n + 1), schurC u r = 0 := schur_sum_c_eq_zero hn_odd u hu0 hu_inj
  have hpf := schur_partial_frac hn_odd u hu0 hu_inj 1 hz
  have hderiv := schur_partial_frac_deriv hn_odd u hu0 hu_inj 1 hz
  dsimp only at hderiv
  set Q : Polynomial ℂ := ∏ k ∈ univ.erase (0 : Fin (n + 1)), (X - C (u k))
  set R : Polynomial ℂ := ∏ k ∈ univ.erase (0 : Fin (n + 1)), (X + C (u k))
  set P : Polynomial ℂ := ∏ k : Fin (n + 1), (X - C (u k))
  have hP_eq : P = X * Q := by
    simp only [P, Q]
    rw [← Finset.mul_prod_erase _ _ (mem_univ (0 : Fin (n + 1))), hu0, map_zero, sub_zero]
  have hP_eval : P.eval 1 = Q.eval 1 := by
    rw [hP_eq, Polynomial.eval_mul, Polynomial.eval_X, one_mul]
  have hP_deriv : P.derivative.eval 1 = Q.eval 1 + Q.derivative.eval 1 := by
    rw [hP_eq, Polynomial.derivative_mul, Polynomial.derivative_X, one_mul,
      Polynomial.eval_add, Polynomial.eval_mul, Polynomial.eval_X, one_mul]
  have hQ_eval : Q.eval 1 = ∏ k ∈ univ.erase (0 : Fin (n + 1)), (1 - u k) := by
    simp [Q, Polynomial.eval_prod]
  have hR_eval : R.eval 1 = ∏ k ∈ univ.erase (0 : Fin (n + 1)), (1 + u k) := by
    simp [R, Polynomial.eval_prod]
  have hQ_ne : Q.eval 1 ≠ 0 := by
    rw [hQ_eval]
    exact Finset.prod_ne_zero_iff.mpr fun k _ => sub_ne_zero.mpr (hz k)
  have hR_ne : R.eval 1 ≠ 0 := by
    rw [hR_eval]
    refine Finset.prod_ne_zero_iff.mpr fun k _ => ?_
    intro h; exact hu_ne_neg_one k (by linear_combination h)
  have hprod_t : ∏ k : Fin (n + 1), schurT u k = Q.eval 1 / R.eval 1 := by
    rw [← Finset.mul_prod_erase _ _ (mem_univ (0 : Fin (n + 1)))]
    simp only [schurT, hu0, sub_zero, add_zero, div_one, one_mul, hQ_eval, hR_eval,
      Finset.prod_div_distrib]
  have hdiff : 2 * (Q.eval 1) ^ 2 *
      (∑ r : Fin (n + 1), schurC u r / (1 - u r) ^ 2 - ∑ r : Fin (n + 1), schurC u r / (1 - u r)) =
      Q.derivative.eval 1 * R.eval 1 - Q.eval 1 * R.derivative.eval 1 := by
    rw [hP_eval, hP_deriv] at hderiv
    have hpf' : 2 * (Q.eval 1) ^ 2 * ∑ r : Fin (n + 1), schurC u r / (1 - u r) =
        Q.eval 1 * (R.eval 1 - Q.eval 1) := by
      rw [hpf, ← hQ_eval, ← hR_eval]
      field_simp [hQ_ne]
    linear_combination hderiv - hpf'
  have hlog : Q.derivative.eval 1 / Q.eval 1 - R.derivative.eval 1 / R.eval 1 =
      ∑ k ∈ univ.erase (0 : Fin (n + 1)), (1 / (1 - u k) - 1 / (1 + u k)) := by
    have hQd : Q.derivative.eval 1 / Q.eval 1 = ∑ k ∈ univ.erase (0 : Fin (n + 1)), 1 / (1 - u k) := by
      dsimp only [Q]
      rw [eval_derivative_prod_sub, hQ_eval, Finset.sum_div]
      refine Finset.sum_congr rfl fun k hk => ?_
      have hne : 1 - u k ≠ 0 := sub_ne_zero.mpr (hz k)
      rw [← Finset.mul_prod_erase _ _ hk]
      have hprod_ne : (∏ j ∈ (univ.erase (0 : Fin (n + 1))).erase k, (1 - u j)) ≠ 0 :=
        Finset.prod_ne_zero_iff.mpr fun j _ => sub_ne_zero.mpr (hz j)
      field_simp [hne, hprod_ne]
    have hRd : R.derivative.eval 1 / R.eval 1 = ∑ k ∈ univ.erase (0 : Fin (n + 1)), 1 / (1 + u k) := by
      dsimp only [R]
      rw [eval_derivative_prod_add, hR_eval, Finset.sum_div]
      refine Finset.sum_congr rfl fun k hk => ?_
      have hne : 1 + u k ≠ 0 := by intro h; exact hu_ne_neg_one k (by linear_combination h)
      rw [← Finset.mul_prod_erase _ _ hk]
      have hprod_ne : (∏ j ∈ (univ.erase (0 : Fin (n + 1))).erase k, (1 + u j)) ≠ 0 := by
        refine Finset.prod_ne_zero_iff.mpr fun j _ => ?_
        intro h; exact hu_ne_neg_one j (by linear_combination h)
      field_simp [hne, hprod_ne]
    rw [hQd, hRd, Finset.sum_sub_distrib]
  have hlhs : ∑ r : Fin (n + 1), schurC u r * (schurT u r)⁻¹ ^ 2 =
      4 * (∑ r : Fin (n + 1), schurC u r / (1 - u r) ^ 2 - ∑ r : Fin (n + 1), schurC u r / (1 - u r)) := by
    have hterm : ∀ r : Fin (n + 1),
        schurC u r * (schurT u r)⁻¹ ^ 2 =
        schurC u r + 4 * (schurC u r / (1 - u r) ^ 2) - 4 * (schurC u r / (1 - u r)) := by
      intro r
      have h1 : 1 - u r ≠ 0 := sub_ne_zero.mpr (hz r)
      have h2 : 1 + u r ≠ 0 := by intro h; exact hu_ne_neg_one r (by linear_combination h)
      unfold schurT
      field_simp [h1, h2]; ring
    rw [Finset.sum_congr rfl fun r _ => hterm r, Finset.sum_sub_distrib, Finset.sum_add_distrib,
      hsum_c, zero_add, ← Finset.mul_sum, ← Finset.mul_sum, ← mul_sub]
  have hrhs : ∑ k : Fin (n + 1), ((schurT u k)⁻¹ - schurT u k) =
      2 * ∑ k ∈ univ.erase (0 : Fin (n + 1)), (1 / (1 - u k) - 1 / (1 + u k)) := by
    rw [← Finset.add_sum_erase _ _ (mem_univ (0 : Fin (n + 1)))]
    have ht0 : schurT u 0 = 1 := by simp [schurT, hu0]
    rw [ht0, inv_one, sub_self, zero_add, Finset.mul_sum]
    refine Finset.sum_congr rfl fun k _ => ?_
    have h1 : 1 - u k ≠ 0 := sub_ne_zero.mpr (hz k)
    have h2 : 1 + u k ≠ 0 := by intro h; exact hu_ne_neg_one k (by linear_combination h)
    unfold schurT
    field_simp [h1, h2]; ring
  rw [hlhs, hprod_t, hrhs, ← hlog]
  apply mul_left_cancel₀ (mul_ne_zero hQ_ne hR_ne)
  have h1 : Q.eval 1 * R.eval 1 * (Q.eval 1 / R.eval 1 *
      (4 * (∑ r : Fin (n + 1), schurC u r / (1 - u r) ^ 2 - ∑ r : Fin (n + 1), schurC u r / (1 - u r)))) =
      2 * (2 * (Q.eval 1) ^ 2 *
        (∑ r : Fin (n + 1), schurC u r / (1 - u r) ^ 2 - ∑ r : Fin (n + 1), schurC u r / (1 - u r))) := by
    field_simp [hR_ne]; ring
  rw [h1, hdiff]
  field_simp [hQ_ne, hR_ne]

end SchurIdentities

section GaussAndVsemirnov

/-- Primitive `p`-th root of unity `ζ = exp(2πi / p)` raised to `a : ZMod p`. -/
noncomputable def zpowZ {p : ℕ} (ζ : ℂ) (a : ZMod p) : ℂ := ζ ^ a.val

lemma zpowZ_natCast {p : ℕ} [NeZero p] {ζ : ℂ} (hζ : ζ ^ p = 1) (k : ℕ) :
    zpowZ ζ (k : ZMod p) = ζ ^ k := by
  unfold zpowZ
  rw [ZMod.val_natCast]
  have hdiv := Nat.div_add_mod k p
  conv_rhs => rw [← hdiv, pow_add, pow_mul, hζ, one_pow, one_mul]

lemma zpowZ_zero {p : ℕ} (ζ : ℂ) : zpowZ ζ (0 : ZMod p) = 1 := by
  simp [zpowZ]

lemma zpowZ_add {p : ℕ} [NeZero p] {ζ : ℂ} (hζ : ζ ^ p = 1) (a b : ZMod p) :
    zpowZ ζ (a + b) = zpowZ ζ a * zpowZ ζ b := by
  have ha : (a.val : ZMod p) = a := ZMod.natCast_zmod_val a
  have hb : (b.val : ZMod p) = b := ZMod.natCast_zmod_val b
  rw [← ha, ← hb, ← Nat.cast_add, zpowZ_natCast hζ, zpowZ_natCast hζ, zpowZ_natCast hζ, pow_add]

lemma zpowZ_neg {p : ℕ} [NeZero p] {ζ : ℂ} (hζ : ζ ^ p = 1) (a : ZMod p) :
    zpowZ ζ (-a) = (zpowZ ζ a)⁻¹ := by
  apply eq_inv_of_mul_eq_one_left
  rw [← zpowZ_add hζ, neg_add_cancel, zpowZ_zero]

lemma zpowZ_sub {p : ℕ} [NeZero p] {ζ : ℂ} (hζ : ζ ^ p = 1) (a b : ZMod p) :
    zpowZ ζ (a - b) = zpowZ ζ a * (zpowZ ζ b)⁻¹ := by
  rw [sub_eq_add_neg, zpowZ_add hζ, zpowZ_neg hζ]

lemma zpowZ_ne_zero {p : ℕ} {ζ : ℂ} (hζ : IsPrimitiveRoot ζ p) (hp : p ≠ 0) (a : ZMod p) :
    zpowZ ζ a ≠ 0 :=
  pow_ne_zero _ (hζ.ne_zero hp)

lemma zpowZ_eq_one_iff {p : ℕ} [NeZero p] {ζ : ℂ} (hζ : IsPrimitiveRoot ζ p) (a : ZMod p) :
    zpowZ ζ a = 1 ↔ a = 0 := by
  unfold zpowZ
  rw [hζ.pow_eq_one_iff_dvd]
  constructor
  · intro hdvd
    have hlt : a.val < p := a.val_lt
    have h0 : a.val = 0 := Nat.eq_zero_of_dvd_of_lt hdvd hlt
    exact (ZMod.val_eq_zero a).mp h0
  · rintro rfl; simp

lemma zpowZ_inj {p : ℕ} [NeZero p] {ζ : ℂ} (hζ : IsPrimitiveRoot ζ p) :
    Function.Injective (zpowZ (p := p) ζ) := by
  intro a b hab
  have h1 : zpowZ ζ (a - b) = 1 := by
    rw [zpowZ_sub hζ.pow_eq_one, hab, mul_inv_cancel₀ (zpowZ_ne_zero hζ (NeZero.ne p) b)]
  exact sub_eq_zero.mp ((zpowZ_eq_one_iff hζ _).mp h1)

lemma sum_zpowZ {p : ℕ} [NeZero p] {ζ : ℂ} (hζ : IsPrimitiveRoot ζ p) (a : ZMod p) :
    ∑ k : ZMod p, zpowZ ζ (a * k) = if a = 0 then (p : ℂ) else 0 := by
  by_cases ha : a = 0
  · subst ha
    simp [zpowZ_zero, ZMod.card]
  · rw [if_neg ha]
    have hne : zpowZ ζ a ≠ 1 := fun h => ha ((zpowZ_eq_one_iff hζ a).mp h)
    have hshift : zpowZ ζ a * ∑ k : ZMod p, zpowZ ζ (a * k) = ∑ k : ZMod p, zpowZ ζ (a * k) := by
      rw [Finset.mul_sum]
      refine Fintype.sum_equiv (Equiv.addRight (1 : ZMod p)) _ _ fun k => ?_
      change zpowZ ζ a * zpowZ ζ (a * k) = zpowZ ζ (a * (k + 1))
      rw [mul_add, mul_one, zpowZ_add hζ.pow_eq_one, mul_comm]
    have h0 : (zpowZ ζ a - 1) * ∑ k : ZMod p, zpowZ ζ (a * k) = 0 := by
      linear_combination hshift
    exact (mul_eq_zero.mp h0).resolve_left (sub_ne_zero.mpr hne)

/-- `∏_{k ≠ 0} (1 - ζ^k) = p`. -/
lemma prod_one_sub_zpowZ {p : ℕ} [NeZero p] {ζ : ℂ} (hζ : IsPrimitiveRoot ζ p) :
    ∏ k ∈ univ.erase (0 : ZMod p), (1 - zpowZ ζ k) = (p : ℂ) := by
  have hp : p ≠ 0 := NeZero.ne p
  have hpoly : (X : Polynomial ℂ) ^ p - 1 = ∏ k : ZMod p, (X - C (zpowZ ζ k)) := by
    set L : Polynomial ℂ := X ^ p - 1
    set R : Polynomial ℂ := ∏ k : ZMod p, (X - C (zpowZ ζ k))
    have hL_monic : L.Monic := Polynomial.monic_X_pow_sub_C 1 hp
    have hL_deg : L.natDegree = p := Polynomial.natDegree_X_pow_sub_C
    have hR_monic : R.Monic := Polynomial.monic_prod_of_monic _ _ fun k _ => Polynomial.monic_X_sub_C _
    have hR_deg : R.natDegree = p := by
      rw [Polynomial.natDegree_prod_of_monic _ _ fun k _ => Polynomial.monic_X_sub_C _]
      simp [ZMod.card]
    have hsub_deg : (L - R).natDegree < p := by
      by_cases h0 : L - R = 0
      · rw [h0, Polynomial.natDegree_zero]; exact Nat.pos_of_ne_zero hp
      · have hle : (L - R).natDegree ≤ p := by
          have := Polynomial.natDegree_sub_le_of_le (le_of_eq hL_deg) (le_of_eq hR_deg)
          simpa using this
        have hne_p : (L - R).natDegree ≠ p := by
          intro heq
          have hcoeff : (L - R).coeff p = 0 := by
            rw [Polynomial.coeff_sub]
            have h1 := hL_monic.leadingCoeff
            have h2 := hR_monic.leadingCoeff
            rw [Polynomial.leadingCoeff, hL_deg] at h1
            rw [Polynomial.leadingCoeff, hR_deg] at h2
            rw [h1, h2, sub_self]
          have hlc : (L - R).leadingCoeff ≠ 0 := Polynomial.leadingCoeff_ne_zero.mpr h0
          rw [Polynomial.leadingCoeff, heq] at hlc
          exact hlc hcoeff
        omega
    have heval : ∀ k : ZMod p, (L - R).eval (zpowZ ζ k) = 0 := by
      intro k
      simp only [L, R, Polynomial.eval_sub, Polynomial.eval_pow, Polynomial.eval_X,
        Polynomial.eval_one, Polynomial.eval_prod, Polynomial.eval_C]
      have h1 : (zpowZ ζ k) ^ p = 1 := by
        unfold zpowZ; rw [← pow_mul, mul_comm, pow_mul, hζ.pow_eq_one, one_pow]
      have h2 : (∏ j : ZMod p, (zpowZ ζ k - zpowZ ζ j)) = 0 :=
        Finset.prod_eq_zero (mem_univ k) (sub_self _)
      rw [h1, sub_self, h2, sub_zero]
    by_contra hne
    have hsub : L - R ≠ 0 := sub_ne_zero.mpr hne
    have hroots : (Finset.univ.image (zpowZ (p := p) ζ)).val ⊆ (L - R).roots := by
      intro a ha
      rw [Finset.mem_val, Finset.mem_image] at ha
      obtain ⟨k, _, rfl⟩ := ha
      exact (Polynomial.mem_roots hsub).mpr (heval k)
    have hcard_le : (Finset.univ.image (zpowZ (p := p) ζ)).card ≤ (L - R).roots.card :=
      Multiset.card_le_card ((Multiset.le_iff_subset (Finset.univ.image _).nodup).mpr hroots)
    have hcard_img : (Finset.univ.image (zpowZ (p := p) ζ)).card = p := by
      rw [Finset.card_image_of_injective _ (zpowZ_inj hζ), Finset.card_univ, ZMod.card]
    have hroots_le : (L - R).roots.card ≤ (L - R).natDegree := Polynomial.card_roots' _
    omega
  have hd := congr_arg (fun q : Polynomial ℂ => q.derivative.eval 1) hpoly
  rw [Polynomial.derivative_sub, Polynomial.derivative_X_pow, Polynomial.derivative_one, sub_zero,
    Polynomial.eval_mul, Polynomial.eval_C, Polynomial.eval_pow, Polynomial.eval_X,
    one_pow, mul_one, eval_derivative_prod_sub] at hd
  rw [Finset.sum_eq_single (0 : ZMod p)] at hd
  · simpa [zpowZ_zero] using hd.symm
  · intro k _ hk0
    exact Finset.prod_eq_zero (Finset.mem_erase.mpr ⟨hk0.symm, mem_univ 0⟩) (by simp [zpowZ_zero])
  · intro h; exact absurd (mem_univ 0) h

/-- Quadratic Gauss sum `∑_{k : ZMod p} (k / p) * ζ^k`. -/
noncomputable def gaussSum (p : ℕ) [Fact p.Prime] (ζ : ℂ) : ℂ :=
  ∑ k : ZMod p, (legendreSym p (k.val : ℤ) : ℂ) * zpowZ ζ k

lemma legendreSym_eq_of_zmod_eq {p : ℕ} [Fact p.Prime] {a b : ℤ}
    (h : (a : ZMod p) = (b : ZMod p)) : legendreSym p a = legendreSym p b := by
  unfold legendreSym
  rw [h]

lemma sum_legendreSym_eq_zero {p : ℕ} [Fact p.Prime] (hp : p ≠ 2) :
    ∑ k : ZMod p, (legendreSym p (k.val : ℤ) : ℂ) = 0 := by
  have hrc : ringChar (ZMod p) ≠ 2 := by rw [ZMod.ringChar_zmod_n]; exact hp
  have hq : ∑ k : ZMod p, (quadraticChar (ZMod p) k : ℂ) = 0 := by
    exact_mod_cast quadraticChar_sum_zero (F := ZMod p) hrc
  refine Eq.trans ?_ hq
  refine Finset.sum_congr rfl fun k _ => ?_
  unfold legendreSym
  simp

lemma gaussSum_mul_legendre {p : ℕ} [Fact p.Prime] (hp : p ≠ 2)
    {ζ : ℂ} (_hζ : IsPrimitiveRoot ζ p) (a : ZMod p) :
    gaussSum p ζ * (quadraticChar (ZMod p) a : ℂ) =
      ∑ k : ZMod p, (quadraticChar (ZMod p) k : ℂ) * zpowZ ζ (a * k) := by
  have hgauss : gaussSum p ζ = ∑ k : ZMod p, (quadraticChar (ZMod p) k : ℂ) * zpowZ ζ k := by
    unfold gaussSum legendreSym
    refine Finset.sum_congr rfl fun k _ => by simp
  rw [hgauss]
  by_cases ha : a = 0
  · subst ha
    have hq0 : quadraticChar (ZMod p) 0 = 0 := by simp
    simp only [hq0, Int.cast_zero, mul_zero, zero_mul, zpowZ_zero, mul_one]
    have hrc : ringChar (ZMod p) ≠ 2 := by rw [ZMod.ringChar_zmod_n]; exact hp
    have h1 : ∑ k : ZMod p, (quadraticChar (ZMod p) k : ℂ) = 0 := by
      exact_mod_cast quadraticChar_sum_zero (F := ZMod p) hrc
    exact h1.symm
  · have hsq : (quadraticChar (ZMod p) a : ℂ) * (quadraticChar (ZMod p) a : ℂ) = 1 := by
      have h1 : quadraticChar (ZMod p) a * quadraticChar (ZMod p) a = 1 := by
        rw [← sq]; exact quadraticChar_sq_one ha
      exact_mod_cast h1
    rw [Finset.sum_mul]
    let e : ZMod p ≃ ZMod p := Equiv.mulLeft₀ a ha
    have hreidx : ∑ k : ZMod p, (quadraticChar (ZMod p) k : ℂ) * zpowZ ζ k * (quadraticChar (ZMod p) a : ℂ) =
        ∑ k : ZMod p, (quadraticChar (ZMod p) (a * k) : ℂ) * zpowZ ζ (a * k) * (quadraticChar (ZMod p) a : ℂ) :=
      (Fintype.sum_equiv e _ _ fun _ => rfl).symm
    rw [hreidx]
    refine Finset.sum_congr rfl fun k _ => ?_
    rw [map_mul, Int.cast_mul]
    calc (quadraticChar (ZMod p) a : ℂ) * (quadraticChar (ZMod p) k : ℂ) * zpowZ ζ (a * k) *
          (quadraticChar (ZMod p) a : ℂ)
        = (quadraticChar (ZMod p) k : ℂ) * zpowZ ζ (a * k) *
          ((quadraticChar (ZMod p) a : ℂ) * (quadraticChar (ZMod p) a : ℂ)) := by ring
      _ = (quadraticChar (ZMod p) k : ℂ) * zpowZ ζ (a * k) := by rw [hsq, mul_one]

lemma gaussSum_sq {p : ℕ} [Fact p.Prime] (hp4 : p % 4 = 3)
    {ζ : ℂ} (hζ : IsPrimitiveRoot ζ p) :
    gaussSum p ζ ^ 2 = -(p : ℂ) := by
  have hp_ne2 : p ≠ 2 := by omega
  have hneg1 : quadraticChar (ZMod p) (-1) = -1 := by
    have h1 := legendreSym.at_neg_one (p := p) hp_ne2
    unfold legendreSym at h1
    simp only [Int.cast_neg, Int.cast_one] at h1
    rw [h1]
    have hmod4 : (p : ZMod 4) = 3 := by
      have : (p : ZMod 4) = ((p % 4 : ℕ) : ZMod 4) := (ZMod.natCast_mod p 4).symm
      rw [this, hp4]; rfl
    rw [hmod4]; decide
  have hgauss : gaussSum p ζ = ∑ a : ZMod p, (quadraticChar (ZMod p) a : ℂ) * zpowZ ζ a := by
    unfold gaussSum legendreSym
    refine Finset.sum_congr rfl fun k _ => by simp
  calc gaussSum p ζ ^ 2
      = ∑ a : ZMod p, (gaussSum p ζ * (quadraticChar (ZMod p) a : ℂ)) * zpowZ ζ a := by
        rw [sq]
        conv_lhs => rhs; rw [hgauss]
        rw [Finset.mul_sum]
        refine Finset.sum_congr rfl fun a _ => by ring
    _ = ∑ a : ZMod p, (∑ k : ZMod p, (quadraticChar (ZMod p) k : ℂ) * zpowZ ζ (a * k)) * zpowZ ζ a := by
        refine Finset.sum_congr rfl fun a _ => by rw [gaussSum_mul_legendre hp_ne2 hζ a]
    _ = ∑ k : ZMod p, (quadraticChar (ZMod p) k : ℂ) * ∑ a : ZMod p, zpowZ ζ ((k + 1) * a) := by
        simp_rw [Finset.sum_mul]
        rw [Finset.sum_comm]
        refine Finset.sum_congr rfl fun k _ => ?_
        rw [Finset.mul_sum]
        refine Finset.sum_congr rfl fun a _ => ?_
        rw [mul_assoc, ← zpowZ_add hζ.pow_eq_one]
        congr 2; ring
    _ = ∑ k : ZMod p, (quadraticChar (ZMod p) k : ℂ) * (if k + 1 = 0 then (p : ℂ) else 0) := by
        refine Finset.sum_congr rfl fun k _ => by rw [sum_zpowZ hζ (k + 1)]
    _ = (quadraticChar (ZMod p) (-1) : ℂ) * (p : ℂ) := by
        rw [Finset.sum_eq_single (-1 : ZMod p)]
        · simp
        · intro k _ hk
          have hne : k + 1 ≠ 0 := fun h => hk (eq_neg_of_add_eq_zero_left h)
          simp [hne]
        · intro h; exact absurd (mem_univ _) h
    _ = -(p : ℂ) := by rw [hneg1]; norm_num

/-- Key polynomial product identity for `f(X) = ∏_{k=0}^n (X - ζ^(2k))`:
    for `1 ≤ s ≤ n`, `f(ζ^(-2s)) * ∏_{k ≠ s} (ζ^(2s) - ζ^(2k)) = p * ζ^(n*(n+1)) * (ζ^(-s) - ζ^(-3s))`. -/
lemma vsemirnov_poly_prod {n : ℕ} (hn : 1 < n) (hp : (2 * n + 1).Prime) (hp4 : (2 * n + 1) % 4 = 3)
    {ζ : ℂ} (hζ : IsPrimitiveRoot ζ (2 * n + 1))
    (s : Fin (n + 1)) (_hs : s ≠ 0) :
    let p := 2 * n + 1
    letI : NeZero p := ⟨hp.ne_zero⟩
    let x : Fin (n + 1) → ℂ := fun k => zpowZ (p := p) ζ (2 * (k.1 : ZMod p))
    (∏ k : Fin (n + 1), (zpowZ (p := p) ζ (-2 * (s.1 : ZMod p)) - x k)) *
      (∏ k ∈ univ.erase s, (x s - x k)) =
      (p : ℂ) * zpowZ (p := p) ζ ((n * (n + 1) : ℕ) : ZMod p) *
        (zpowZ (p := p) ζ (-(s.1 : ZMod p)) - zpowZ (p := p) ζ (-3 * (s.1 : ZMod p))) := by
  intro p x
  have : NeZero p := ⟨hp.ne_zero⟩
  have : Fact p.Prime := ⟨hp⟩
  have hn_odd : n % 2 = 1 := by omega
  have h2_ne : (2 : ZMod p) ≠ 0 := by
    intro h
    have hdvd : p ∣ 2 := (ZMod.natCast_eq_zero_iff 2 p).mp (by simpa using h)
    have : p ≤ 2 := Nat.le_of_dvd (by omega) hdvd
    omega
  -- Partition ZMod p into S = {2k : 0 ≤ k ≤ n} and Sc = {-2k : 1 ≤ k ≤ n}
  let ePos : Fin (n + 1) → ZMod p := fun k => 2 * (k.1 : ZMod p)
  let eNeg : Fin n → ZMod p := fun k => -2 * ((k.1 + 1 : ℕ) : ZMod p)
  have hePos_inj : Function.Injective ePos := by
    intro a b hab
    have h1 : (a.1 : ZMod p) = (b.1 : ZMod p) := mul_left_cancel₀ h2_ne hab
    have ha : a.1 < p := by omega
    have hb : b.1 < p := by omega
    have hval := congr_arg ZMod.val h1
    rw [ZMod.val_natCast_of_lt ha, ZMod.val_natCast_of_lt hb] at hval
    exact Fin.ext hval
  have heNeg_inj : Function.Injective eNeg := by
    intro a b hab
    have hne : (-2 : ZMod p) ≠ 0 := neg_ne_zero.mpr h2_ne
    have h1 : ((a.1 + 1 : ℕ) : ZMod p) = ((b.1 + 1 : ℕ) : ZMod p) := mul_left_cancel₀ hne hab
    have ha : a.1 + 1 < p := by omega
    have hb : b.1 + 1 < p := by omega
    have hval := congr_arg ZMod.val h1
    rw [ZMod.val_natCast_of_lt ha, ZMod.val_natCast_of_lt hb] at hval
    exact Fin.ext (by omega)
  have hdisj : ∀ (a : Fin (n + 1)) (b : Fin n), ePos a ≠ eNeg b := by
    intro a b hab
    have h1 : 2 * (((a.1 + (b.1 + 1) : ℕ) : ZMod p)) = 0 := by
      dsimp only [ePos, eNeg] at hab
      push_cast at hab ⊢
      linear_combination hab
    have h2 : ((a.1 + (b.1 + 1) : ℕ) : ZMod p) = 0 := (mul_eq_zero.mp h1).resolve_left h2_ne
    have hlt : a.1 + (b.1 + 1) < p := by omega
    have hval := congr_arg ZMod.val h2
    rw [ZMod.val_natCast_of_lt hlt, ZMod.val_zero] at hval
    omega
  -- Equivalence Fin (n + 1) ⊕ Fin n ≃ ZMod p
  let fSum : Fin (n + 1) ⊕ Fin n → ZMod p := Sum.elim ePos eNeg
  have hfSum_inj : Function.Injective fSum := by
    rintro (a | a) (b | b) hab
    · exact congr_arg Sum.inl (hePos_inj hab)
    · exact absurd hab (hdisj a b)
    · exact absurd hab.symm (hdisj b a)
    · exact congr_arg Sum.inr (heNeg_inj hab)
  have hfSum_bij : Function.Bijective fSum :=
    (Fintype.bijective_iff_injective_and_card fSum).mpr ⟨hfSum_inj, by simp [ZMod.card]; omega⟩
  let eAll : Fin (n + 1) ⊕ Fin n ≃ ZMod p := Equiv.ofBijective fSum hfSum_bij
  -- Product of (x s - zpowZ ζ a) over a ≠ 2s equals p * zpowZ ζ (-2s)
  have hprod_all : (∏ a ∈ univ.erase (ePos s), (x s - zpowZ (p := p) ζ a)) =
      (p : ℂ) * zpowZ (p := p) ζ (-2 * (s.1 : ZMod p)) := by
    have h1 : ∏ a ∈ univ.erase (ePos s), (x s - zpowZ (p := p) ζ a) =
        ∏ a ∈ univ.erase (ePos s), (x s * (1 - zpowZ (p := p) ζ (a - ePos s))) := by
      refine Finset.prod_congr rfl fun a _ => ?_
      have hxs : x s ≠ 0 := zpowZ_ne_zero hζ hp.ne_zero _
      rw [mul_sub, mul_one, ← zpowZ_add hζ.pow_eq_one]
      congr 2; ring
    rw [h1, Finset.prod_mul_distrib, Finset.prod_const,
      Finset.card_erase_of_mem (mem_univ _), Finset.card_univ, ZMod.card]
    have hpow : x s ^ (p - 1) = zpowZ (p := p) ζ (-2 * (s.1 : ZMod p)) := by
      have hx_ne : x s ≠ 0 := zpowZ_ne_zero hζ hp.ne_zero _
      have hxp : x s ^ p = 1 := by
        unfold x zpowZ; rw [← pow_mul, mul_comm, pow_mul, hζ.pow_eq_one, one_pow]
      have hp1 : p - 1 + 1 = p := Nat.sub_add_cancel hp.pos
      have hmul : x s ^ (p - 1) * x s = 1 := by rw [← pow_succ, hp1, hxp]
      have hneg : zpowZ (p := p) ζ (-2 * (s.1 : ZMod p)) * x s = 1 := by
        rw [← zpowZ_add hζ.pow_eq_one, show -2 * (s.1 : ZMod p) + 2 * (s.1 : ZMod p) = 0 by ring,
          zpowZ_zero]
      exact mul_right_cancel₀ hx_ne (hmul.trans hneg.symm)
    rw [hpow]
    have hreidx : ∏ a ∈ univ.erase (ePos s), (1 - zpowZ (p := p) ζ (a - ePos s)) =
        ∏ b ∈ univ.erase (0 : ZMod p), (1 - zpowZ (p := p) ζ b) := by
      refine Finset.prod_bij (fun a _ => a - ePos s) ?_ ?_ ?_ ?_
      · intro a ha
        exact Finset.mem_erase.mpr ⟨sub_ne_zero.mpr (Finset.mem_erase.mp ha).1, mem_univ _⟩
      · intro a₁ _ a₂ _ h; exact sub_left_inj.mp h
      · intro b hb
        refine ⟨b + ePos s, Finset.mem_erase.mpr ⟨?_, mem_univ _⟩, add_sub_cancel_right b _⟩
        intro h; exact (Finset.mem_erase.mp hb).1 (add_right_cancel (h.trans (zero_add _).symm))
      · intro _ _; rfl
    rw [hreidx, prod_one_sub_zpowZ hζ, mul_comm]
  -- Split hprod_all into S \ {2s} and Sc
  have hsplit : (∏ a ∈ univ.erase (ePos s), (x s - zpowZ (p := p) ζ a)) =
      (∏ k ∈ univ.erase s, (x s - x k)) *
      (∏ k : Fin n, (x s - zpowZ (p := p) ζ (eNeg k))) := by
    have h1 : (∏ a ∈ univ.erase (ePos s), (x s - zpowZ (p := p) ζ a)) =
        ∏ y ∈ univ.erase (Sum.inl s : Fin (n + 1) ⊕ Fin n), (x s - zpowZ (p := p) ζ (eAll y)) := by
      refine (Finset.prod_bij (fun y _ => eAll y) ?_ ?_ ?_ ?_).symm
      · intro y hy
        exact Finset.mem_erase.mpr ⟨fun h => (Finset.mem_erase.mp hy).1 (eAll.injective h), mem_univ _⟩
      · intro y₁ _ y₂ _ h; exact eAll.injective h
      · intro a ha
        refine ⟨eAll.symm a, Finset.mem_erase.mpr ⟨?_, mem_univ _⟩, eAll.apply_symm_apply a⟩
        intro h; apply (Finset.mem_erase.mp ha).1
        have := congr_arg eAll h; simpa [eAll, fSum] using this
      · intro _ _; rfl
    rw [h1]
    have h2 : (univ.erase (Sum.inl s : Fin (n + 1) ⊕ Fin n)) =
        (univ.erase s).map ⟨Sum.inl, Sum.inl_injective⟩ ∪
        univ.map ⟨Sum.inr, Sum.inr_injective⟩ := by
      ext (a | b) <;> simp
    rw [h2, Finset.prod_union (by simp [Finset.disjoint_left]), Finset.prod_map, Finset.prod_map]
    rfl
  -- Now relate ∏_{k=0}^n (ζ^(-2s) - ζ^(2k)) to ∏_{k=1}^n (ζ^(2s) - ζ^(-2k))
  have hrelate : (∏ k : Fin (n + 1), (zpowZ (p := p) ζ (-2 * (s.1 : ZMod p)) - x k)) =
      zpowZ (p := p) ζ ((n * (n + 1) : ℕ) : ZMod p) *
      (zpowZ (p := p) ζ ((s.1 : ZMod p)) - zpowZ (p := p) ζ (-(s.1 : ZMod p))) *
      (∏ k : Fin n, (x s - zpowZ (p := p) ζ (eNeg k))) := by
    rw [← Finset.mul_prod_erase _ _ (mem_univ (0 : Fin (n + 1)))]
    have hx0 : x 0 = 1 := by simp [x, zpowZ_zero]
    rw [hx0]
    have hprod_pos : (∏ k ∈ univ.erase (0 : Fin (n + 1)), (zpowZ (p := p) ζ (-2 * (s.1 : ZMod p)) - x k)) =
        ∏ k : Fin n, (zpowZ (p := p) ζ (-2 * (s.1 : ZMod p)) - zpowZ (p := p) ζ (2 * ((k.1 + 1 : ℕ) : ZMod p))) := by
      refine (Finset.prod_bij (fun (k : Fin n) _ => (⟨k.1 + 1, by omega⟩ : Fin (n + 1))) ?_ ?_ ?_ ?_).symm
      · intro k _; exact Finset.mem_erase.mpr ⟨by intro h; have := congr_arg Fin.val h; simp at this, mem_univ _⟩
      · intro a _ b _ h; exact Fin.ext (by have := congr_arg Fin.val h; simp at this; omega)
      · intro k hk
        have hk0 : k.1 ≠ 0 := fun h => (Finset.mem_erase.mp hk).1 (Fin.ext h)
        exact ⟨⟨k.1 - 1, by omega⟩, mem_univ _, Fin.ext (by dsimp; omega)⟩
      · intro _ _; rfl
    rw [hprod_pos]
    have hfactor : ∀ k : Fin n,
        zpowZ (p := p) ζ (-2 * (s.1 : ZMod p)) - zpowZ (p := p) ζ (2 * ((k.1 + 1 : ℕ) : ZMod p)) =
        (-zpowZ (p := p) ζ (-2 * (s.1 : ZMod p) + 2 * ((k.1 + 1 : ℕ) : ZMod p))) *
          (x s - zpowZ (p := p) ζ (eNeg k)) := by
      intro k
      dsimp only [x]
      have hsub : (-zpowZ (p := p) ζ (-2 * (s.1 : ZMod p) + 2 * ((k.1 + 1 : ℕ) : ZMod p))) *
          (zpowZ (p := p) ζ (2 * (s.1 : ZMod p)) - zpowZ (p := p) ζ (eNeg k)) =
          -(zpowZ (p := p) ζ (-2 * (s.1 : ZMod p) + 2 * ((k.1 + 1 : ℕ) : ZMod p)) *
              zpowZ (p := p) ζ (2 * (s.1 : ZMod p))) +
          zpowZ (p := p) ζ (-2 * (s.1 : ZMod p) + 2 * ((k.1 + 1 : ℕ) : ZMod p)) *
              zpowZ (p := p) ζ (eNeg k) := by ring
      rw [hsub, ← zpowZ_add hζ.pow_eq_one, ← zpowZ_add hζ.pow_eq_one]
      have h1 : -2 * (s.1 : ZMod p) + 2 * ((k.1 + 1 : ℕ) : ZMod p) + 2 * (s.1 : ZMod p) =
          2 * ((k.1 + 1 : ℕ) : ZMod p) := by ring
      have h2 : -2 * (s.1 : ZMod p) + 2 * ((k.1 + 1 : ℕ) : ZMod p) + eNeg k =
          -2 * (s.1 : ZMod p) := by unfold eNeg; ring
      rw [h1, h2]; ring
    rw [Finset.prod_congr rfl fun k _ => hfactor k, Finset.prod_mul_distrib, Finset.prod_neg,
      Finset.card_univ, Fintype.card_fin]
    have hodd : (-1 : ℂ) ^ n = -1 := (Nat.odd_iff.mpr hn_odd).neg_one_pow
    rw [hodd]
    have hprod_z : ∏ k : Fin n, zpowZ (p := p) ζ (-2 * (s.1 : ZMod p) + 2 * ((k.1 + 1 : ℕ) : ZMod p)) =
        zpowZ (p := p) ζ ((s.1 : ZMod p) + ((n * (n + 1) : ℕ) : ZMod p)) := by
      have hsum_exp : ∀ (S : Finset (Fin n)) (g : Fin n → ZMod p),
          ∏ k ∈ S, zpowZ (p := p) ζ (g k) = zpowZ (p := p) ζ (∑ k ∈ S, g k) := by
        intro S g
        induction S using Finset.induction_on with
        | empty => simp [zpowZ_zero]
        | insert a S ha ih => rw [Finset.prod_insert ha, Finset.sum_insert ha, zpowZ_add hζ.pow_eq_one, ih]
      rw [hsum_exp]
      congr 1
      rw [Finset.sum_add_distrib, Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
      have h2n : (n : ZMod p) * (-2 * (s.1 : ZMod p)) = (s.1 : ZMod p) := by
        have hp0 : ((2 * n + 1 : ℕ) : ZMod p) = 0 := ZMod.natCast_self p
        push_cast at hp0
        linear_combination -(s.1 : ZMod p) * hp0
      have hsum_k : ∑ k : Fin n, 2 * ((k.1 + 1 : ℕ) : ZMod p) = ((n * (n + 1) : ℕ) : ZMod p) := by
        have hnat : ∀ m : ℕ, ∑ k : Fin m, 2 * (k.1 + 1) = m * (m + 1) := by
          intro m
          induction m with
          | zero => simp
          | succ m ih =>
            rw [Fin.sum_univ_castSucc]
            dsimp
            rw [ih]
            ring
        have hcast := congr_arg (Nat.cast (R := ZMod p)) (hnat n)
        simpa [Nat.cast_sum] using hcast
      rw [h2n, hsum_k]
    rw [hprod_z, zpowZ_add hζ.pow_eq_one]
    have hfront : (zpowZ (p := p) ζ (-2 * (s.1 : ZMod p)) - 1) * (-zpowZ (p := p) ζ (s.1 : ZMod p)) =
        zpowZ (p := p) ζ (s.1 : ZMod p) - zpowZ (p := p) ζ (-(s.1 : ZMod p)) := by
      rw [sub_mul, mul_neg, ← zpowZ_add hζ.pow_eq_one,
        show -2 * (s.1 : ZMod p) + (s.1 : ZMod p) = -(s.1 : ZMod p) by ring]
      ring
    calc (zpowZ (p := p) ζ (-2 * (s.1 : ZMod p)) - 1) *
          (-1 * (zpowZ (p := p) ζ (s.1 : ZMod p) * zpowZ (p := p) ζ ((n * (n + 1) : ℕ) : ZMod p)) *
            ∏ k : Fin n, (x s - zpowZ (p := p) ζ (eNeg k)))
        = zpowZ (p := p) ζ ((n * (n + 1) : ℕ) : ZMod p) *
          ((zpowZ (p := p) ζ (-2 * (s.1 : ZMod p)) - 1) * (-zpowZ (p := p) ζ (s.1 : ZMod p))) *
          ∏ k : Fin n, (x s - zpowZ (p := p) ζ (eNeg k)) := by ring
      _ = _ := by rw [hfront]
  -- Combine hrelate, hsplit, and hprod_all!
  have hneg_ne : (∏ k : Fin n, (x s - zpowZ (p := p) ζ (eNeg k))) ≠ 0 := by
    refine Finset.prod_ne_zero_iff.mpr fun k _ => sub_ne_zero.mpr fun h => ?_
    exact hdisj s k (zpowZ_inj hζ h)
  have hcomb : (∏ k : Fin (n + 1), (zpowZ (p := p) ζ (-2 * (s.1 : ZMod p)) - x k)) *
      (∏ k ∈ univ.erase s, (x s - x k)) =
      zpowZ (p := p) ζ ((n * (n + 1) : ℕ) : ZMod p) *
      (zpowZ (p := p) ζ (s.1 : ZMod p) - zpowZ (p := p) ζ (-(s.1 : ZMod p))) *
      ((∏ k ∈ univ.erase s, (x s - x k)) * ∏ k : Fin n, (x s - zpowZ (p := p) ζ (eNeg k))) := by
    rw [hrelate]; ring
  rw [hcomb, ← hsplit, hprod_all]
  have hdiff : (zpowZ (p := p) ζ (s.1 : ZMod p) - zpowZ (p := p) ζ (-(s.1 : ZMod p))) *
      zpowZ (p := p) ζ (-2 * (s.1 : ZMod p)) =
      zpowZ (p := p) ζ (-(s.1 : ZMod p)) - zpowZ (p := p) ζ (-3 * (s.1 : ZMod p)) := by
    rw [sub_mul, ← zpowZ_add hζ.pow_eq_one, ← zpowZ_add hζ.pow_eq_one]
    congr 2 <;> ring
  calc zpowZ (p := p) ζ ((n * (n + 1) : ℕ) : ZMod p) *
        (zpowZ (p := p) ζ (s.1 : ZMod p) - zpowZ (p := p) ζ (-(s.1 : ZMod p))) *
        ((p : ℂ) * zpowZ (p := p) ζ (-2 * (s.1 : ZMod p)))
      = (p : ℂ) * zpowZ (p := p) ζ ((n * (n + 1) : ℕ) : ZMod p) *
        ((zpowZ (p := p) ζ (s.1 : ZMod p) - zpowZ (p := p) ζ (-(s.1 : ZMod p))) *
          zpowZ (p := p) ζ (-2 * (s.1 : ZMod p))) := by ring
    _ = _ := by rw [hdiff]

/-- For `p = 2n + 1` prime and `ζ` a primitive `p`-th root of unity with `‖ζ‖ = 1`,
    `∏_{s=1}^n ‖1 - ζ^(2s)‖^2 = p`. -/
lemma prod_norm_one_sub_even {n : ℕ} (hp : (2 * n + 1).Prime)
    {ζ : ℂ} (hζ : IsPrimitiveRoot ζ (2 * n + 1)) (hζ_norm : ‖ζ‖ = 1) :
    let p := 2 * n + 1
    let : NeZero p := ⟨hp.ne_zero⟩
    ∏ s ∈ univ.erase (0 : Fin (n + 1)), ‖1 - zpowZ (p := p) ζ (2 * (s.1 : ZMod p))‖ ^ 2 = (p : ℝ) := by
  intro p
  have : NeZero p := ⟨hp.ne_zero⟩
  have : Fact p.Prime := ⟨hp⟩
  have hn_pos : 0 < n := by have := hp.two_le; omega
  have hzpow_norm : ∀ a : ZMod p, ‖zpowZ (p := p) ζ a‖ = 1 := fun a => by
    simp [zpowZ, norm_pow, hζ_norm]
  have h2_ne : (2 : ZMod p) ≠ 0 := by
    intro h
    have hdvd : p ∣ 2 := (ZMod.natCast_eq_zero_iff 2 p).mp (by simpa using h)
    have : p ≤ 2 := Nat.le_of_dvd (by omega) hdvd
    have hp2 : 2 < p := by
      have := hp.two_le
      omega
    omega
  let fE : Fin n ⊕ Fin n → ZMod p
    | Sum.inl k => 2 * ((k.1 + 1 : ℕ) : ZMod p)
    | Sum.inr k => -2 * ((k.1 + 1 : ℕ) : ZMod p)
  have hfE_inj : Function.Injective fE := by
    rintro (a | a) (b | b) h
    · have h1 := mul_left_cancel₀ h2_ne h
      have hval := congr_arg ZMod.val h1
      rw [ZMod.val_natCast_of_lt (by omega), ZMod.val_natCast_of_lt (by omega)] at hval
      exact congr_arg Sum.inl (Fin.ext (by omega))
    · have h1 : 2 * (((a.1 + 1 + (b.1 + 1) : ℕ) : ZMod p)) = 0 := by
        dsimp only [fE] at h; push_cast at h ⊢; linear_combination h
      have h2 := (mul_eq_zero.mp h1).resolve_left h2_ne
      have hval := congr_arg ZMod.val h2
      rw [ZMod.val_natCast_of_lt (by omega), ZMod.val_zero] at hval; omega
    · have h1 : 2 * (((b.1 + 1 + (a.1 + 1) : ℕ) : ZMod p)) = 0 := by
        dsimp only [fE] at h; push_cast at h ⊢; linear_combination -h
      have h2 := (mul_eq_zero.mp h1).resolve_left h2_ne
      have hval := congr_arg ZMod.val h2
      rw [ZMod.val_natCast_of_lt (by omega), ZMod.val_zero] at hval; omega
    · have h1 := mul_left_cancel₀ (neg_ne_zero.mpr h2_ne) h
      have hval := congr_arg ZMod.val h1
      rw [ZMod.val_natCast_of_lt (by omega), ZMod.val_natCast_of_lt (by omega)] at hval
      exact congr_arg Sum.inr (Fin.ext (by omega))
  have hmem : ∀ y : Fin n ⊕ Fin n, fE y ∈ univ.erase (0 : ZMod p) := by
    rintro (k | k)
    · refine Finset.mem_erase.mpr ⟨fun h => ?_, mem_univ _⟩
      have h1 := (mul_eq_zero.mp h).resolve_left h2_ne
      have hval := congr_arg ZMod.val h1
      rw [ZMod.val_natCast_of_lt (by omega), ZMod.val_zero] at hval; omega
    · refine Finset.mem_erase.mpr ⟨fun h => ?_, mem_univ _⟩
      have h1 := (mul_eq_zero.mp h).resolve_left (neg_ne_zero.mpr h2_ne)
      have hval := congr_arg ZMod.val h1
      rw [ZMod.val_natCast_of_lt (by omega), ZMod.val_zero] at hval; omega
  have hsurj : ∀ a ∈ univ.erase (0 : ZMod p), ∃ y : Fin n ⊕ Fin n, fE y = a := by
    intro a ha
    have ha0 : a ≠ 0 := (Finset.mem_erase.mp ha).1
    let y : ZMod p := (2 : ZMod p)⁻¹ * a
    have hy0 : y ≠ 0 := mul_ne_zero (inv_ne_zero h2_ne) ha0
    have hy_pos : 0 < y.val := Nat.pos_of_ne_zero (fun h => hy0 ((ZMod.val_eq_zero y).mp h))
    by_cases hy : y.val ≤ n
    · refine ⟨Sum.inl ⟨y.val - 1, by omega⟩, ?_⟩
      dsimp only [fE]
      rw [show y.val - 1 + 1 = y.val by omega, ZMod.natCast_zmod_val, mul_inv_cancel_left₀ h2_ne]
    · have hny_pos : 0 < (-y).val := Nat.pos_of_ne_zero (fun h => neg_ne_zero.mpr hy0 ((ZMod.val_eq_zero (-y)).mp h))
      have hny_val : (-y).val = p - y.val := by
        have hsum0 : ((y.val + (-y).val : ℕ) : ZMod p) = 0 := by push_cast; simp
        obtain ⟨q, hq⟩ := (ZMod.natCast_eq_zero_iff _ p).mp hsum0
        have hylt : y.val < p := y.val_lt
        have hnylt : (-y).val < p := (-y).val_lt
        have hq1 : q = 1 := by nlinarith
        rw [hq1, mul_one] at hq
        omega
      refine ⟨Sum.inr ⟨(-y).val - 1, by omega⟩, ?_⟩
      dsimp only [fE]
      rw [show (-y).val - 1 + 1 = (-y).val by omega, ZMod.natCast_zmod_val]
      dsimp only [y]; rw [neg_mul, mul_neg, neg_neg, mul_inv_cancel_left₀ h2_ne]
  have h2 : ∏ s ∈ univ.erase (0 : Fin (n + 1)), ‖1 - zpowZ (p := p) ζ (2 * (s.1 : ZMod p))‖ ^ 2 =
      ∏ a ∈ univ.erase (0 : ZMod p), ‖1 - zpowZ (p := p) ζ a‖ := by
    have hbij : ∏ a ∈ univ.erase (0 : ZMod p), ‖1 - zpowZ (p := p) ζ a‖ =
        ∏ y : Fin n ⊕ Fin n, ‖1 - zpowZ (p := p) ζ (fE y)‖ :=
      (Finset.prod_bij (fun y _ => fE y) (fun y _ => hmem y)
        (fun _ _ _ _ h => hfE_inj h) (fun a ha => let ⟨y, hy⟩ := hsurj a ha; ⟨y, mem_univ y, hy⟩)
        (fun _ _ => rfl)).symm
    rw [hbij, Fintype.prod_sum_type]
    have hneg_eq : ∏ k : Fin n, ‖1 - zpowZ (p := p) ζ (fE (Sum.inr k))‖ =
        ∏ k : Fin n, ‖1 - zpowZ (p := p) ζ (fE (Sum.inl k))‖ := by
      refine Finset.prod_congr rfl fun k _ => ?_
      dsimp only [fE]
      have h1 : 1 - zpowZ (p := p) ζ (-2 * ((k.1 + 1 : ℕ) : ZMod p)) =
          -zpowZ (p := p) ζ (-2 * ((k.1 + 1 : ℕ) : ZMod p)) *
            (1 - zpowZ (p := p) ζ (2 * ((k.1 + 1 : ℕ) : ZMod p))) := by
        have hsub : -zpowZ (p := p) ζ (-2 * ((k.1 + 1 : ℕ) : ZMod p)) *
            (1 - zpowZ (p := p) ζ (2 * ((k.1 + 1 : ℕ) : ZMod p))) =
            -zpowZ (p := p) ζ (-2 * ((k.1 + 1 : ℕ) : ZMod p)) +
            zpowZ (p := p) ζ (-2 * ((k.1 + 1 : ℕ) : ZMod p)) *
              zpowZ (p := p) ζ (2 * ((k.1 + 1 : ℕ) : ZMod p)) := by ring
        rw [hsub, ← zpowZ_add hζ.pow_eq_one,
          show -2 * ((k.1 + 1 : ℕ) : ZMod p) + 2 * ((k.1 + 1 : ℕ) : ZMod p) = 0 by ring,
          zpowZ_zero]; ring
      rw [h1, norm_mul, norm_neg, hzpow_norm, one_mul]
    rw [hneg_eq, ← sq, ← Finset.prod_pow]
    refine (Finset.prod_bij (fun (k : Fin n) _ => (⟨k.1 + 1, by omega⟩ : Fin (n + 1))) ?_ ?_ ?_ ?_).symm
    · intro k _; exact Finset.mem_erase.mpr ⟨by intro h; have := congr_arg Fin.val h; simp at this, mem_univ _⟩
    · intro a _ b _ h; exact Fin.ext (by have := congr_arg Fin.val h; simp at this; omega)
    · intro k hk
      have hk0 : k.1 ≠ 0 := fun h => (Finset.mem_erase.mp hk).1 (Fin.ext h)
      have hklt : k.1 < n + 1 := k.2
      exact ⟨⟨k.1 - 1, by omega⟩, mem_univ _, Fin.ext (by dsimp; omega)⟩
    · intro _ _; rfl
  rw [h2, ← norm_prod, prod_one_sub_zpowZ hζ, Complex.norm_natCast]

/-- Vsemirnov's factorization and its consequences: for `p = 2n + 1` prime with `n > 1` and
    `p % 4 = 3`, let `C` be the `(n + 1) × (n + 1)` Chapman matrix `C i j = ((j - i) / p)`.
    Then `C.det ≠ 0`, `C⁻¹ 0 n = (2 / p)`, and
    `‖C.det‖^2 * ∏_{r ≠ s ∈ 1..n} (‖t_s + t_r‖^2 * ‖1 - t_r * t_s‖^2) = p^(n - 1)`. -/
lemma vsemirnov_main {n : ℕ} (hn : 1 < n) (hp : (2 * n + 1).Prime) (hp4 : (2 * n + 1) % 4 = 3) :
    let p := 2 * n + 1
    let : Fact p.Prime := ⟨hp⟩
    let ζ : ℂ := Complex.exp (2 * Real.pi * Complex.I / p)
    let C_mat : Matrix (Fin (n + 1)) (Fin (n + 1)) ℂ :=
      Matrix.of fun i j => (legendreSym p ((j.1 : ℤ) - (i.1 : ℤ)) : ℂ)
    let t : Fin (n + 1) → ℂ := fun r =>
      if r = 0 then 1 else (legendreSym p (r.1 : ℤ) : ℂ) * zpowZ (p := p) ζ (r.1 : ZMod p)
    IsUnit C_mat.det ∧
    C_mat⁻¹ ⟨0, by omega⟩ ⟨n, by omega⟩ = (legendreSym p 2 : ℂ) ∧
    ‖C_mat.det‖ ^ 2 *
      (∏ r ∈ univ.erase (0 : Fin (n + 1)),
        ∏ s ∈ (univ.erase (0 : Fin (n + 1))).erase r,
          ‖t s + t r‖ ^ 2 * ‖1 - t r * t s‖ ^ 2) = (p : ℝ) ^ (n - 1) := by
  intro p _ ζ C_mat t
  have : NeZero p := ⟨hp.ne_zero⟩
  have hn_odd : n % 2 = 1 := by omega
  have hp_ne2 : p ≠ 2 := by omega
  have hζ : IsPrimitiveRoot ζ p := Complex.isPrimitiveRoot_exp p hp.ne_zero
  have hζ_norm : ‖ζ‖ = 1 := by
    have h1 : (2 * Real.pi * Complex.I / (p : ℂ)) = ((2 * Real.pi / p : ℝ) : ℂ) * Complex.I := by
      push_cast; ring
    rw [show ζ = Complex.exp (2 * Real.pi * Complex.I / p) from rfl, h1]
    exact Complex.norm_exp_ofReal_mul_I _
  have hzpow_norm : ∀ a : ZMod p, ‖zpowZ (p := p) ζ a‖ = 1 := by
    intro a; simp [zpowZ, norm_pow, hζ_norm]
  have h2_ne : (2 : ZMod p) ≠ 0 := by
    intro h
    have hdvd : p ∣ 2 := (ZMod.natCast_eq_zero_iff 2 p).mp (by simpa using h)
    have : p ≤ 2 := Nat.le_of_dvd (by omega) hdvd
    omega
  have hneg1_char : quadraticChar (ZMod p) (-1) = -1 := by
    have h1 := legendreSym.at_neg_one (p := p) hp_ne2
    unfold legendreSym at h1
    simp only [Int.cast_neg, Int.cast_one] at h1
    rw [h1]
    have hmod4 : (p : ZMod 4) = 3 := by
      have : (p : ZMod 4) = ((p % 4 : ℕ) : ZMod 4) := (ZMod.natCast_mod p 4).symm
      rw [this, hp4]; rfl
    rw [hmod4]; decide
  -- Define x, u, P_r, W, V, d, c0, lam, U
  let x : Fin (n + 1) → ℂ := fun r => zpowZ (p := p) ζ (2 * (r.1 : ZMod p))
  have hx_inj : Function.Injective x := by
    intro a b hab
    have h1 := zpowZ_inj hζ hab
    have h2 : (a.1 : ZMod p) = (b.1 : ZMod p) := mul_left_cancel₀ h2_ne h1
    have hval := congr_arg ZMod.val h2
    rw [ZMod.val_natCast_of_lt (by omega), ZMod.val_natCast_of_lt (by omega)] at hval
    exact Fin.ext hval
  have ht_sq : ∀ r : Fin (n + 1), t r ^ 2 = x r := by
    intro r
    by_cases hr0 : r = 0
    · subst hr0; simp [t, x, zpowZ_zero]
    · simp only [t, hr0, ↓reduceIte, mul_pow]
      have hr_ne : (r.1 : ZMod p) ≠ 0 := by
        intro h
        have hval := congr_arg ZMod.val h
        rw [ZMod.val_natCast_of_lt (by omega), ZMod.val_zero] at hval
        exact hr0 (Fin.ext hval)
      have hleg_sq : (legendreSym p (r.1 : ℤ) : ℂ) ^ 2 = 1 := by
        have h1 : quadraticChar (ZMod p) (r.1 : ZMod p) ^ 2 = 1 := quadraticChar_sq_one hr_ne
        unfold legendreSym
        exact_mod_cast (by simpa using h1 : quadraticChar (ZMod p) ((r.1 : ℤ) : ZMod p) ^ 2 = 1)
      rw [hleg_sq, one_mul, sq, ← zpowZ_add hζ.pow_eq_one, ← two_mul]
  have ht_norm : ∀ r : Fin (n + 1), ‖t r‖ = 1 := by
    intro r
    have h1 : ‖t r‖ ^ 2 = 1 := by
      rw [← norm_pow, ht_sq r, hzpow_norm]
    nlinarith [norm_nonneg (t r)]
  have ht_ne_zero : ∀ r : Fin (n + 1), t r ≠ 0 := fun r h => by
    have := ht_norm r; rw [h, norm_zero] at this; norm_num at this
  have ht_ne_neg_one : ∀ r : Fin (n + 1), t r ≠ -1 := by
    intro r h
    have hsq : x r = 1 := by rw [← ht_sq r, h]; norm_num
    have h0 : r = 0 := hx_inj (hsq.trans (by simp [x, zpowZ_zero]))
    subst h0; simp [t] at h; norm_num at h
  have ht_ne_one : ∀ r : Fin (n + 1), r ≠ 0 → t r ≠ 1 := by
    intro r hr h
    have hsq : x r = 1 := by rw [← ht_sq r, h]; norm_num
    exact hr (hx_inj (hsq.trans (by simp [x, zpowZ_zero])))
  have ht_mul_ne_one : ∀ r s : Fin (n + 1), r ≠ s → r ≠ 0 → s ≠ 0 → t r * t s ≠ 1 := by
    intro r s hrs hr hs h
    have hsq : x r * x s = 1 := by rw [← ht_sq r, ← ht_sq s, ← mul_pow, h, one_pow]
    rw [← zpowZ_add hζ.pow_eq_one] at hsq
    have h0 := (zpowZ_eq_one_iff hζ _).mp hsq
    have h2 : 2 * (((r.1 + s.1 : ℕ) : ZMod p)) = 0 := by push_cast; linear_combination h0
    have h3 : ((r.1 + s.1 : ℕ) : ZMod p) = 0 := (mul_eq_zero.mp h2).resolve_left h2_ne
    have hr0 : r.1 ≠ 0 := fun h => hr (Fin.ext h)
    have hs0 : s.1 ≠ 0 := fun h => hs (Fin.ext h)
    have hrs' : r.1 ≠ s.1 := fun h => hrs (Fin.ext h)
    have hlt : r.1 + s.1 < p := by omega
    have hval := congr_arg ZMod.val h3
    rw [ZMod.val_natCast_of_lt hlt, ZMod.val_zero] at hval
    omega
  -- Define u r = (1 - t r) / (1 + t r) and verify hypotheses of SchurIdentities
  let u : Fin (n + 1) → ℂ := fun r => (1 - t r) / (1 + t r)
  have h1pt : ∀ r : Fin (n + 1), 1 + t r ≠ 0 := fun r h => ht_ne_neg_one r (by linear_combination h)
  have hu0 : u 0 = 0 := by simp [u, t]
  have hu_ne_one : ∀ r : Fin (n + 1), u r ≠ 1 := by
    intro r h
    have h1 := (div_eq_iff (h1pt r)).mp h
    have h2 : (2 : ℂ) * t r = 0 := by linear_combination -h1
    exact ht_ne_zero r ((mul_eq_zero.mp h2).resolve_left two_ne_zero)
  have hu_ne_neg_one : ∀ r : Fin (n + 1), u r ≠ -1 := by
    intro r h
    have h1 := (div_eq_iff (h1pt r)).mp h
    have h2 : (2 : ℂ) = 0 := by linear_combination h1
    exact two_ne_zero h2
  have hschurT : ∀ r : Fin (n + 1), schurT u r = t r := by
    intro r
    unfold schurT
    dsimp only [u]
    have h1 := h1pt r
    field_simp [h1]; ring
  have hu_inj : Function.Injective u := by
    intro r s hrs
    have htr : t r = t s := by
      rw [← hschurT r, ← hschurT s]
      unfold schurT
      rw [hrs]
    exact hx_inj (by rw [← ht_sq r, ← ht_sq s, htr])
  have hu_add : ∀ r s : Fin (n + 1), r ≠ s → u r + u s ≠ 0 := by
    intro r s hrs h
    by_cases hr0 : r = 0
    · subst hr0
      rw [hu0, zero_add] at h
      have h1 : 1 - t s = 0 := (div_eq_zero_iff.mp h).resolve_right (h1pt s)
      exact ht_ne_one s hrs.symm (by linear_combination -h1)
    · by_cases hs0 : s = 0
      · subst hs0
        rw [hu0, add_zero] at h
        have h1 : 1 - t r = 0 := (div_eq_zero_iff.mp h).resolve_right (h1pt r)
        exact ht_ne_one r hr0 (by linear_combination -h1)
      · have h1 : (1 - t r) / (1 + t r) + (1 - t s) / (1 + t s) =
            2 * (1 - t r * t s) / ((1 + t r) * (1 + t s)) := by
          field_simp [h1pt r, h1pt s]; ring
        rw [show u r + u s = (1 - t r) / (1 + t r) + (1 - t s) / (1 + t s) from rfl, h1] at h
        have hnum := (div_eq_zero_iff.mp h).resolve_right (mul_ne_zero (h1pt r) (h1pt s))
        have hts := (mul_eq_zero.mp hnum).resolve_left two_ne_zero
        exact ht_mul_ne_one r s hrs hr0 hs0 (by linear_combination -hts)
  -- Define P_r, W, V, d, c0, lam, U
  let P_poly : Fin (n + 1) → Polynomial ℂ := fun r => ∏ k ∈ univ.erase r, (X - C (x k))
  let W : Matrix (Fin (n + 1)) (Fin (n + 1)) ℂ := Matrix.of fun r i => (P_poly r).coeff i.1
  let V : Matrix (Fin (n + 1)) (Fin (n + 1)) ℂ := Matrix.of fun i r => x r ^ i.1
  let d : Fin (n + 1) → ℂ := fun r => (∏ k ∈ univ.erase r, (x r - x k))⁻¹
  let c0 : ℂ := zpowZ (p := p) ζ ((n * (n + 1) : ℕ) : ZMod p)
  let lam : ℂ := (legendreSym p 2 : ℂ) * (p : ℂ) * c0
  let T_inv : Matrix (Fin (n + 1)) (Fin (n + 1)) ℂ := diagonal (fun r => (t r)⁻¹)
  let U : Matrix (Fin (n + 1)) (Fin (n + 1)) ℂ := lam • (T_inv * schurS u * T_inv)
  -- Helper: (∑ i : Fin (n + 1), (P_poly r).coeff i.1 * y ^ i.1) = (P_poly r).eval y
  have hP_deg : ∀ r : Fin (n + 1), (P_poly r).natDegree = n := by
    intro r
    rw [Polynomial.natDegree_prod_of_monic _ _ fun k _ => Polynomial.monic_X_sub_C _]
    simp [Finset.card_erase_of_mem (mem_univ r)]
  have hP_eval : ∀ (r : Fin (n + 1)) (y : ℂ),
      ∑ i : Fin (n + 1), (P_poly r).coeff i.1 * y ^ i.1 = (P_poly r).eval y := by
    intro r y
    rw [Polynomial.eval_eq_sum_range' (lt_of_eq_of_lt (hP_deg r) (Nat.lt_succ_self n))]
    exact (Fin.sum_univ_eq_sum_range (fun i => (P_poly r).coeff i * y ^ i) (n + 1))
  -- Step A: (diagonal d * W) * V = 1
  have hWV : W * V = diagonal (fun r => (d r)⁻¹) := by
    ext r s
    simp only [Matrix.mul_apply, W, V, Matrix.of_apply, hP_eval, Matrix.diagonal_apply]
    simp only [P_poly, Polynomial.eval_prod, Polynomial.eval_sub, Polynomial.eval_X, Polynomial.eval_C]
    by_cases hrs : r = s
    · subst hrs; simp [d]
    · rw [if_neg hrs]
      exact Finset.prod_eq_zero (Finset.mem_erase.mpr ⟨Ne.symm hrs, mem_univ s⟩) (sub_self _)
  have hd_ne : ∀ r : Fin (n + 1), d r ≠ 0 := fun r =>
    inv_ne_zero (Finset.prod_ne_zero_iff.mpr fun k hk =>
      sub_ne_zero.mpr fun h => (Finset.mem_erase.mp hk).1 (hx_inj h.symm))
  have hDW_V : (diagonal d * W) * V = 1 := by
    rw [Matrix.mul_assoc, hWV, Matrix.diagonal_mul_diagonal]
    ext r s
    simp only [Matrix.diagonal_apply, Matrix.one_apply]
    by_cases hrs : r = s
    · subst hrs; simp [mul_inv_cancel₀ (hd_ne r)]
    · simp [hrs]
  have hV_DW : V * (diagonal d * W) = 1 := mul_eq_one_comm.mp hDW_V
  -- Step B: W * (g • C_mat) * Wᵀ = U
  have hW_C_WT : W * (gaussSum p ζ • C_mat) * Wᵀ = U := by
    ext r s
    -- Expand LHS as ∑_{c : ZMod p} χ(c) * P_r(ζ^{-c}) * P_s(ζ^c)
    have hlhs_expand : (W * (gaussSum p ζ • C_mat) * Wᵀ) r s =
        ∑ c : ZMod p, (quadraticChar (ZMod p) c : ℂ) *
          (P_poly r).eval (zpowZ (p := p) ζ (-c)) * (P_poly s).eval (zpowZ (p := p) ζ c) := by
      simp only [Matrix.mul_apply, Matrix.smul_apply, Matrix.transpose_apply, smul_eq_mul,
        W, C_mat, Matrix.of_apply]
      have hterm : ∀ i j : Fin (n + 1),
          gaussSum p ζ * (legendreSym p ((j.1 : ℤ) - (i.1 : ℤ)) : ℂ) =
          ∑ c : ZMod p, (quadraticChar (ZMod p) c : ℂ) *
            zpowZ (p := p) ζ (-c) ^ i.1 * zpowZ (p := p) ζ c ^ j.1 := by
        intro i j
        have hleg : (legendreSym p ((j.1 : ℤ) - (i.1 : ℤ)) : ℂ) =
            (quadraticChar (ZMod p) ((j.1 : ZMod p) - (i.1 : ZMod p)) : ℂ) := by
          unfold legendreSym; push_cast; rfl
        rw [hleg, gaussSum_mul_legendre hp_ne2 hζ]
        refine Finset.sum_congr rfl fun c _ => ?_
        have hpow_i : zpowZ (p := p) ζ (-c) ^ i.1 = zpowZ (p := p) ζ (-(i.1 : ZMod p) * c) := by
          induction i.1 with
          | zero => simp [zpowZ_zero]
          | succ m ih =>
            rw [pow_succ, ih, ← zpowZ_add hζ.pow_eq_one]
            congr 1; push_cast; ring
        have hpow_j : zpowZ (p := p) ζ c ^ j.1 = zpowZ (p := p) ζ ((j.1 : ZMod p) * c) := by
          induction j.1 with
          | zero => simp [zpowZ_zero]
          | succ m ih =>
            rw [pow_succ, ih, ← zpowZ_add hζ.pow_eq_one]
            congr 1; push_cast; ring
        rw [hpow_i, hpow_j, mul_assoc, ← zpowZ_add hζ.pow_eq_one]
        congr 2; ring
      simp_rw [hterm]
      calc ∑ x_1 : Fin (n + 1),
            (∑ x_2 : Fin (n + 1), (P_poly r).coeff x_2.1 *
              ∑ c : ZMod p, (quadraticChar (ZMod p) c : ℂ) *
                zpowZ (p := p) ζ (-c) ^ x_2.1 * zpowZ (p := p) ζ c ^ x_1.1) *
            (P_poly s).coeff x_1.1
          = ∑ x_1 : Fin (n + 1), ∑ x_2 : Fin (n + 1), ∑ c : ZMod p,
              (quadraticChar (ZMod p) c : ℂ) *
              ((P_poly r).coeff x_2.1 * zpowZ (p := p) ζ (-c) ^ x_2.1) *
              ((P_poly s).coeff x_1.1 * zpowZ (p := p) ζ c ^ x_1.1) := by
            refine Finset.sum_congr rfl fun x_1 _ => ?_
            rw [Finset.sum_mul]
            refine Finset.sum_congr rfl fun x_2 _ => ?_
            rw [Finset.mul_sum, Finset.sum_mul]
            refine Finset.sum_congr rfl fun c _ => by ring
        _ = ∑ c : ZMod p, (quadraticChar (ZMod p) c : ℂ) *
              (∑ x_2 : Fin (n + 1), (P_poly r).coeff x_2.1 * zpowZ (p := p) ζ (-c) ^ x_2.1) *
              (∑ x_1 : Fin (n + 1), (P_poly s).coeff x_1.1 * zpowZ (p := p) ζ c ^ x_1.1) := by
            rw [Finset.sum_comm]
            conv_lhs => arg 2; ext x_2; rw [Finset.sum_comm]
            rw [Finset.sum_comm]
            refine Finset.sum_congr rfl fun c _ => ?_
            rw [Finset.sum_comm, Finset.mul_sum]
            refine Finset.sum_congr rfl fun x_1 _ => ?_
            rw [Finset.mul_sum, Finset.sum_mul]
        _ = _ := by
            refine Finset.sum_congr rfl fun c _ => by rw [hP_eval, hP_eval]
    rw [hlhs_expand]
    -- Now evaluate the sum over c : ZMod p: only c = 2s and c = -2r can be nonzero!
    have hzero_other : ∀ c : ZMod p, c ≠ 2 * (s.1 : ZMod p) → c ≠ -2 * (r.1 : ZMod p) →
        (quadraticChar (ZMod p) c : ℂ) *
          (P_poly r).eval (zpowZ (p := p) ζ (-c)) * (P_poly s).eval (zpowZ (p := p) ζ c) = 0 := by
      intro c hcs hcr
      by_cases hc0 : c = 0
      · subst hc0; simp
      · -- Either c = 2k (for some k ∈ 1..n, k ≠ s) or -c = 2k (for some k ∈ 1..n, k ≠ r)!
        have hc_mem : (∃ k : Fin (n + 1), c = 2 * (k.1 : ZMod p)) ∨
                      (∃ k : Fin (n + 1), -c = 2 * (k.1 : ZMod p)) := by
          let y : ZMod p := (2 : ZMod p)⁻¹ * c
          by_cases hy : y.val ≤ n
          · left
            refine ⟨⟨y.val, by omega⟩, ?_⟩
            rw [ZMod.natCast_zmod_val, mul_inv_cancel_left₀ h2_ne]
          · right
            have hny_lt : (-y).val ≤ n := by
              have hy0 : y ≠ 0 := mul_ne_zero (inv_ne_zero h2_ne) hc0
              have hy_val : 0 < y.val := Nat.pos_of_ne_zero (fun h => hy0 ((ZMod.val_eq_zero y).mp h))
              have hny_pos : 0 < (-y).val := Nat.pos_of_ne_zero (fun h => neg_ne_zero.mpr hy0 ((ZMod.val_eq_zero (-y)).mp h))
              have hsum0 : ((y.val + (-y).val : ℕ) : ZMod p) = 0 := by
                push_cast; simp
              have hdvd : p ∣ (y.val + (-y).val) := (ZMod.natCast_eq_zero_iff _ p).mp hsum0
              obtain ⟨q, hq⟩ := hdvd
              have hylt : y.val < p := y.val_lt
              have hnylt : (-y).val < p := (-y).val_lt
              have hq1 : q = 1 := by nlinarith
              rw [hq1, mul_one] at hq
              omega
            refine ⟨⟨(-y).val, by omega⟩, ?_⟩
            rw [ZMod.natCast_zmod_val]
            dsimp only [y]
            rw [mul_neg, mul_inv_cancel_left₀ h2_ne]
        rcases hc_mem with ⟨k, hk⟩ | ⟨k, hk⟩
        · have hks : k ≠ s := fun h => hcs (h ▸ hk)
          have hPs0 : (P_poly s).eval (zpowZ (p := p) ζ c) = 0 := by
            simp only [P_poly, Polynomial.eval_prod, Polynomial.eval_sub, Polynomial.eval_X, Polynomial.eval_C]
            exact Finset.prod_eq_zero (Finset.mem_erase.mpr ⟨hks, mem_univ k⟩) (by simp [x, hk])
          rw [hPs0, mul_zero]
        · have hkr : k ≠ r := fun h => hcr (by
            have hc_eq : c = -2 * (k.1 : ZMod p) := by linear_combination -hk
            rw [hc_eq, h])
          have hPr0 : (P_poly r).eval (zpowZ (p := p) ζ (-c)) = 0 := by
            simp only [P_poly, Polynomial.eval_prod, Polynomial.eval_sub, Polynomial.eval_X, Polynomial.eval_C]
            exact Finset.prod_eq_zero (Finset.mem_erase.mpr ⟨hkr, mem_univ k⟩) (by simp [x, hk])
          rw [hPr0, mul_zero, zero_mul]
    -- Helper for the two surviving terms
    have hterm_val : ∀ (a b : Fin (n + 1)), b ≠ 0 →
        (quadraticChar (ZMod p) (2 * (b.1 : ZMod p)) : ℂ) *
          (P_poly a).eval (zpowZ (p := p) ζ (-2 * (b.1 : ZMod p))) *
          (P_poly b).eval (zpowZ (p := p) ζ (2 * (b.1 : ZMod p))) =
        lam * (legendreSym p (b.1 : ℤ) : ℂ) *
          (zpowZ (p := p) ζ (b.1 : ZMod p) - zpowZ (p := p) ζ (-(b.1 : ZMod p))) /
          (1 - zpowZ (p := p) ζ (2 * (a.1 : ZMod p) + 2 * (b.1 : ZMod p))) := by
      intro a b hb0
      have hdenom_ne : zpowZ (p := p) ζ (-2 * (b.1 : ZMod p)) - x a ≠ 0 := by
        intro h
        have h1 := zpowZ_inj hζ (sub_eq_zero.mp h)
        have h2 : 2 * (((a.1 + b.1 : ℕ) : ZMod p)) = 0 := by push_cast; linear_combination -h1
        have h3 : ((a.1 + b.1 : ℕ) : ZMod p) = 0 := (mul_eq_zero.mp h2).resolve_left h2_ne
        have hb0' : b.1 ≠ 0 := fun h' => hb0 (Fin.ext h')
        have hlt : a.1 + b.1 < p := by omega
        have hval := congr_arg ZMod.val h3
        rw [ZMod.val_natCast_of_lt hlt, ZMod.val_zero] at hval
        omega
      have hPa : (P_poly a).eval (zpowZ (p := p) ζ (-2 * (b.1 : ZMod p))) =
          (∏ k : Fin (n + 1), (zpowZ (p := p) ζ (-2 * (b.1 : ZMod p)) - x k)) /
            (zpowZ (p := p) ζ (-2 * (b.1 : ZMod p)) - x a) := by
        simp only [P_poly, Polynomial.eval_prod, Polynomial.eval_sub, Polynomial.eval_X, Polynomial.eval_C]
        rw [eq_div_iff hdenom_ne, mul_comm]
        exact Finset.mul_prod_erase univ (fun k => zpowZ (p := p) ζ (-2 * (b.1 : ZMod p)) - x k) (mem_univ a)
      have hPb : (P_poly b).eval (zpowZ (p := p) ζ (2 * (b.1 : ZMod p))) =
          ∏ k ∈ univ.erase b, (x b - x k) := by
        simp [P_poly, Polynomial.eval_prod, x]
      have hprod := vsemirnov_poly_prod hn hp hp4 hζ b hb0
      dsimp only at hprod
      have hchi : (quadraticChar (ZMod p) (2 * (b.1 : ZMod p)) : ℂ) =
          (legendreSym p 2 : ℂ) * (legendreSym p (b.1 : ℤ) : ℂ) := by
        unfold legendreSym; rw [map_mul]; push_cast; rfl
      rw [hPa, hPb, hchi, mul_div_assoc', div_mul_eq_mul_div, mul_assoc, hprod]
      have h1sub_ne : 1 - zpowZ (p := p) ζ (2 * (a.1 : ZMod p) + 2 * (b.1 : ZMod p)) ≠ 0 := by
        intro h
        have h1 : zpowZ (p := p) ζ (-2 * (b.1 : ZMod p)) - x a =
            zpowZ (p := p) ζ (-2 * (b.1 : ZMod p)) *
              (1 - zpowZ (p := p) ζ (2 * (a.1 : ZMod p) + 2 * (b.1 : ZMod p))) := by
          dsimp only [x]
          rw [mul_sub, mul_one, ← zpowZ_add hζ.pow_eq_one]
          congr 2; ring
        rw [h, mul_zero] at h1
        exact hdenom_ne h1
      have hratio : (zpowZ (p := p) ζ (-(b.1 : ZMod p)) - zpowZ (p := p) ζ (-3 * (b.1 : ZMod p))) /
          (zpowZ (p := p) ζ (-2 * (b.1 : ZMod p)) - x a) =
          (zpowZ (p := p) ζ (b.1 : ZMod p) - zpowZ (p := p) ζ (-(b.1 : ZMod p))) /
          (1 - zpowZ (p := p) ζ (2 * (a.1 : ZMod p) + 2 * (b.1 : ZMod p))) := by
        rw [div_eq_div_iff hdenom_ne h1sub_ne]
        have hmul1 : (zpowZ (p := p) ζ (-(b.1 : ZMod p)) - zpowZ (p := p) ζ (-3 * (b.1 : ZMod p))) =
            zpowZ (p := p) ζ (-2 * (b.1 : ZMod p)) *
              (zpowZ (p := p) ζ (b.1 : ZMod p) - zpowZ (p := p) ζ (-(b.1 : ZMod p))) := by
          rw [mul_sub, ← zpowZ_add hζ.pow_eq_one, ← zpowZ_add hζ.pow_eq_one]
          congr 2 <;> ring
        have hmul2 : (zpowZ (p := p) ζ (-2 * (b.1 : ZMod p)) - x a) =
            zpowZ (p := p) ζ (-2 * (b.1 : ZMod p)) *
              (1 - zpowZ (p := p) ζ (2 * (a.1 : ZMod p) + 2 * (b.1 : ZMod p))) := by
          dsimp only [x]
          rw [mul_sub, mul_one, ← zpowZ_add hζ.pow_eq_one]
          congr 2; ring
        rw [hmul1, hmul2]; ring
      dsimp only [lam, c0]
      calc (legendreSym p 2 : ℂ) * (legendreSym p (b.1 : ℤ) : ℂ) *
            ((p : ℂ) * zpowZ (p := p) ζ ((n * (n + 1) : ℕ) : ZMod p) *
              (zpowZ (p := p) ζ (-(b.1 : ZMod p)) - zpowZ (p := p) ζ (-3 * (b.1 : ZMod p)))) /
            (zpowZ (p := p) ζ (-2 * (b.1 : ZMod p)) - x a)
          = (legendreSym p 2 : ℂ) * (p : ℂ) * zpowZ (p := p) ζ ((n * (n + 1) : ℕ) : ZMod p) *
            (legendreSym p (b.1 : ℤ) : ℂ) *
            ((zpowZ (p := p) ζ (-(b.1 : ZMod p)) - zpowZ (p := p) ζ (-3 * (b.1 : ZMod p))) /
              (zpowZ (p := p) ζ (-2 * (b.1 : ZMod p)) - x a)) := by ring
        _ = _ := by rw [hratio]; ring
    -- Evaluate U r s and match the 4 cases on (r = 0, s = 0)
    have hU_entry : U r s = lam * (t r)⁻¹ * schurS u r s * (t s)⁻¹ := by
      simp [U, T_inv, Matrix.mul_apply, Matrix.diagonal_apply, mul_assoc]
    rw [hU_entry]
    by_cases hr0 : r = 0 <;> by_cases hs0 : s = 0
    · subst hr0; subst hs0
      have hsum0 : ∑ c : ZMod p, (quadraticChar (ZMod p) c : ℂ) *
          (P_poly 0).eval (zpowZ (p := p) ζ (-c)) * (P_poly 0).eval (zpowZ (p := p) ζ c) = 0 := by
        refine Finset.sum_eq_zero fun c _ => ?_
        by_cases hc0 : c = 0
        · subst hc0; simp
        · exact hzero_other c (by simpa using hc0) (by simpa using hc0)
      rw [hsum0]; simp [schurS]
    · subst hr0
      have h2s_ne : 2 * (s.1 : ZMod p) ≠ 0 := by
        intro h
        have hs' := (mul_eq_zero.mp h).resolve_left h2_ne
        have hval := congr_arg ZMod.val hs'
        rw [ZMod.val_natCast_of_lt (by omega), ZMod.val_zero] at hval
        exact hs0 (Fin.ext hval)
      rw [Finset.sum_eq_single (2 * (s.1 : ZMod p))]
      · rw [show -(2 * (s.1 : ZMod p)) = -2 * (s.1 : ZMod p) by ring, hterm_val 0 s hs0]
        have hS0s : schurS u 0 s = -1 := by
          simp only [schurS, Matrix.of_apply, Ne.symm hs0, ↓reduceIte, hu0, zero_sub, zero_add]
          have hus : u s ≠ 0 := by rw [← hu0]; exact fun h => hs0 (hu_inj h)
          field_simp [hus]
        rw [hS0s, show t 0 = 1 from by simp [t], inv_one, mul_one, mul_neg_one]
        have hts : t s = (legendreSym p (s.1 : ℤ) : ℂ) * zpowZ (p := p) ζ (s.1 : ZMod p) := by
          simp [t, hs0]
        have hts_inv : (t s)⁻¹ = (legendreSym p (s.1 : ℤ) : ℂ) * zpowZ (p := p) ζ (-(s.1 : ZMod p)) := by
          symm; apply eq_inv_of_mul_eq_one_left
          rw [hts]
          have hleg_sq : (legendreSym p (s.1 : ℤ) : ℂ) ^ 2 = 1 := by
            have hs_ne : (s.1 : ZMod p) ≠ 0 := fun h => h2s_ne (by rw [h, mul_zero])
            unfold legendreSym
            exact_mod_cast (by simpa using quadraticChar_sq_one hs_ne :
              quadraticChar (ZMod p) ((s.1 : ℤ) : ZMod p) ^ 2 = 1)
          calc (legendreSym p (s.1 : ℤ) : ℂ) * zpowZ (p := p) ζ (-(s.1 : ZMod p)) *
                ((legendreSym p (s.1 : ℤ) : ℂ) * zpowZ (p := p) ζ (s.1 : ZMod p))
              = (legendreSym p (s.1 : ℤ) : ℂ) ^ 2 *
                (zpowZ (p := p) ζ (-(s.1 : ZMod p)) * zpowZ (p := p) ζ (s.1 : ZMod p)) := by ring
            _ = 1 := by rw [hleg_sq, ← zpowZ_add hζ.pow_eq_one, neg_add_cancel, zpowZ_zero, mul_one]
        have h1sub : 1 - zpowZ (p := p) ζ (2 * ((0 : Fin (n + 1)).1 : ZMod p) + 2 * (s.1 : ZMod p)) =
            1 - t s ^ 2 := by
          rw [ht_sq s]; simp [x]
        rw [h1sub]
        have h1ts_ne : 1 - t s ^ 2 ≠ 0 := by
          intro h; apply ht_ne_one s hs0
          have hsq : t s ^ 2 = 1 := by linear_combination -h
          have hx1 : x s = 1 := by rw [← ht_sq s, hsq]
          exact absurd (hx_inj (hx1.trans (by simp [x, zpowZ_zero]))) hs0
        have hnum : (legendreSym p (s.1 : ℤ) : ℂ) *
            (zpowZ (p := p) ζ (s.1 : ZMod p) - zpowZ (p := p) ζ (-(s.1 : ZMod p))) =
            t s - (t s)⁻¹ := by
          rw [mul_sub, ← hts, ← hts_inv]
        rw [mul_assoc lam, hnum]
        have hts0 := ht_ne_zero s
        field_simp [h1ts_ne, hts0]; ring
      · intro c _ hcs
        by_cases hc0 : c = 0
        · subst hc0; simp
        · exact hzero_other c hcs (by simpa using hc0)
      · intro h; exact absurd (mem_univ _) h
    · subst hs0
      have h2r_ne : -2 * (r.1 : ZMod p) ≠ 0 := by
        intro h
        have hr' : (r.1 : ZMod p) = 0 := (mul_eq_zero.mp h).resolve_left (neg_ne_zero.mpr h2_ne)
        have hval := congr_arg ZMod.val hr'
        rw [ZMod.val_natCast_of_lt (by omega), ZMod.val_zero] at hval
        exact hr0 (Fin.ext hval)
      rw [Finset.sum_eq_single (-2 * (r.1 : ZMod p))]
      · have hchi_neg : (quadraticChar (ZMod p) (-2 * (r.1 : ZMod p)) : ℂ) =
            -(quadraticChar (ZMod p) (2 * (r.1 : ZMod p)) : ℂ) := by
          rw [show -2 * (r.1 : ZMod p) = (-1) * (2 * (r.1 : ZMod p)) by ring, map_mul, hneg1_char]
          push_cast; ring
        rw [hchi_neg, show -(-2 * (r.1 : ZMod p)) = 2 * (r.1 : ZMod p) by ring]
        have hswap : -(quadraticChar (ZMod p) (2 * (r.1 : ZMod p)) : ℂ) *
            (P_poly r).eval (zpowZ (p := p) ζ (2 * (r.1 : ZMod p))) *
            (P_poly 0).eval (zpowZ (p := p) ζ (-2 * (r.1 : ZMod p))) =
            -((quadraticChar (ZMod p) (2 * (r.1 : ZMod p)) : ℂ) *
              (P_poly 0).eval (zpowZ (p := p) ζ (-2 * (r.1 : ZMod p))) *
              (P_poly r).eval (zpowZ (p := p) ζ (2 * (r.1 : ZMod p)))) := by ring
        rw [hswap, hterm_val 0 r hr0]
        have hSr0 : schurS u r 0 = 1 := by
          simp only [schurS, Matrix.of_apply, hr0, ↓reduceIte, hu0, sub_zero, add_zero]
          exact div_self (by rw [← hu0]; exact fun h => hr0 (hu_inj h))
        rw [hSr0, show t 0 = 1 from by simp [t], inv_one, mul_one, mul_one]
        have htr : t r = (legendreSym p (r.1 : ℤ) : ℂ) * zpowZ (p := p) ζ (r.1 : ZMod p) := by
          simp [t, hr0]
        have htr_inv : (t r)⁻¹ = (legendreSym p (r.1 : ℤ) : ℂ) * zpowZ (p := p) ζ (-(r.1 : ZMod p)) := by
          symm; apply eq_inv_of_mul_eq_one_left
          rw [htr]
          have hleg_sq : (legendreSym p (r.1 : ℤ) : ℂ) ^ 2 = 1 := by
            have hr_ne : (r.1 : ZMod p) ≠ 0 := fun h => h2r_ne (by rw [h, mul_zero])
            unfold legendreSym
            exact_mod_cast (by simpa using quadraticChar_sq_one hr_ne :
              quadraticChar (ZMod p) ((r.1 : ℤ) : ZMod p) ^ 2 = 1)
          calc (legendreSym p (r.1 : ℤ) : ℂ) * zpowZ (p := p) ζ (-(r.1 : ZMod p)) *
                ((legendreSym p (r.1 : ℤ) : ℂ) * zpowZ (p := p) ζ (r.1 : ZMod p))
              = (legendreSym p (r.1 : ℤ) : ℂ) ^ 2 *
                (zpowZ (p := p) ζ (-(r.1 : ZMod p)) * zpowZ (p := p) ζ (r.1 : ZMod p)) := by ring
            _ = 1 := by rw [hleg_sq, ← zpowZ_add hζ.pow_eq_one, neg_add_cancel, zpowZ_zero, mul_one]
        have h1sub : 1 - zpowZ (p := p) ζ (2 * ((0 : Fin (n + 1)).1 : ZMod p) + 2 * (r.1 : ZMod p)) =
            1 - t r ^ 2 := by
          rw [ht_sq r]; simp [x]
        rw [h1sub]
        have h1tr_ne : 1 - t r ^ 2 ≠ 0 := by
          intro h
          have hx1 : x r = 1 := by rw [← ht_sq r]; linear_combination -h
          exact hr0 (hx_inj (hx1.trans (by simp [x, zpowZ_zero])))
        have hnum : (legendreSym p (r.1 : ℤ) : ℂ) *
            (zpowZ (p := p) ζ (r.1 : ZMod p) - zpowZ (p := p) ζ (-(r.1 : ZMod p))) =
            t r - (t r)⁻¹ := by
          rw [mul_sub, ← htr, ← htr_inv]
        rw [mul_assoc lam, hnum]
        have htr0 := ht_ne_zero r
        field_simp [h1tr_ne, htr0]; ring
      · intro c _ hcr
        by_cases hc0 : c = 0
        · subst hc0; simp
        · exact hzero_other c (by simpa using hc0) hcr
      · intro h; exact absurd (mem_univ _) h
    · -- Both r ≠ 0 and s ≠ 0: two distinct terms c = 2s and c = -2r!
      have hne_2 : (2 * (s.1 : ZMod p)) ≠ (-2 * (r.1 : ZMod p)) := by
        intro h
        have h2 : 2 * (((r.1 + s.1 : ℕ) : ZMod p)) = 0 := by push_cast; linear_combination h
        have h3 : ((r.1 + s.1 : ℕ) : ZMod p) = 0 := (mul_eq_zero.mp h2).resolve_left h2_ne
        have hr0' : r.1 ≠ 0 := fun h' => hr0 (Fin.ext h')
        have hs0' : s.1 ≠ 0 := fun h' => hs0 (Fin.ext h')
        have hlt : r.1 + s.1 < p := by omega
        have hval := congr_arg ZMod.val h3
        rw [ZMod.val_natCast_of_lt hlt, ZMod.val_zero] at hval
        omega
      have hsum2 : ∑ c : ZMod p, (quadraticChar (ZMod p) c : ℂ) *
            (P_poly r).eval (zpowZ (p := p) ζ (-c)) * (P_poly s).eval (zpowZ (p := p) ζ c) =
          ((quadraticChar (ZMod p) (2 * (s.1 : ZMod p)) : ℂ) *
            (P_poly r).eval (zpowZ (p := p) ζ (-(2 * (s.1 : ZMod p)))) *
            (P_poly s).eval (zpowZ (p := p) ζ (2 * (s.1 : ZMod p)))) +
          ((quadraticChar (ZMod p) (-2 * (r.1 : ZMod p)) : ℂ) *
            (P_poly r).eval (zpowZ (p := p) ζ (-(-2 * (r.1 : ZMod p)))) *
            (P_poly s).eval (zpowZ (p := p) ζ (-2 * (r.1 : ZMod p)))) := by
        rw [← Finset.add_sum_erase _ _ (mem_univ (2 * (s.1 : ZMod p))),
          ← Finset.add_sum_erase _ _ (Finset.mem_erase.mpr ⟨hne_2.symm, mem_univ _⟩)]
        have hrest : ∑ c ∈ (univ.erase (2 * (s.1 : ZMod p))).erase (-2 * (r.1 : ZMod p)),
            (quadraticChar (ZMod p) c : ℂ) *
              (P_poly r).eval (zpowZ (p := p) ζ (-c)) * (P_poly s).eval (zpowZ (p := p) ζ c) = 0 := by
          refine Finset.sum_eq_zero fun c hc => ?_
          have hc1 : c ≠ -2 * (r.1 : ZMod p) := (Finset.mem_erase.mp hc).1
          have hc2 : c ≠ 2 * (s.1 : ZMod p) := (Finset.mem_erase.mp (Finset.mem_erase.mp hc).2).1
          exact hzero_other c hc2 hc1
        rw [hrest, add_zero]
      rw [hsum2, show -(2 * (s.1 : ZMod p)) = -2 * (s.1 : ZMod p) by ring, hterm_val r s hs0]
      have hchi_neg : (quadraticChar (ZMod p) (-2 * (r.1 : ZMod p)) : ℂ) =
          -(quadraticChar (ZMod p) (2 * (r.1 : ZMod p)) : ℂ) := by
        rw [show -2 * (r.1 : ZMod p) = (-1) * (2 * (r.1 : ZMod p)) by ring, map_mul, hneg1_char]
        push_cast; ring
      rw [hchi_neg, show -(-2 * (r.1 : ZMod p)) = 2 * (r.1 : ZMod p) by ring]
      have hswap : -(quadraticChar (ZMod p) (2 * (r.1 : ZMod p)) : ℂ) *
          (P_poly r).eval (zpowZ (p := p) ζ (2 * (r.1 : ZMod p))) *
          (P_poly s).eval (zpowZ (p := p) ζ (-2 * (r.1 : ZMod p))) =
          -((quadraticChar (ZMod p) (2 * (r.1 : ZMod p)) : ℂ) *
            (P_poly s).eval (zpowZ (p := p) ζ (-2 * (r.1 : ZMod p))) *
            (P_poly r).eval (zpowZ (p := p) ζ (2 * (r.1 : ZMod p)))) := by ring
      rw [hswap, hterm_val s r hr0, add_comm (2 * (s.1 : ZMod p)) (2 * (r.1 : ZMod p))]
      -- Rewrite in terms of t r and t s
      have htr : t r = (legendreSym p (r.1 : ℤ) : ℂ) * zpowZ (p := p) ζ (r.1 : ZMod p) := by simp [t, hr0]
      have hts : t s = (legendreSym p (s.1 : ℤ) : ℂ) * zpowZ (p := p) ζ (s.1 : ZMod p) := by simp [t, hs0]
      have htr_inv : (t r)⁻¹ = (legendreSym p (r.1 : ℤ) : ℂ) * zpowZ (p := p) ζ (-(r.1 : ZMod p)) := by
        symm; apply eq_inv_of_mul_eq_one_left; rw [htr]
        have hr_ne : (r.1 : ZMod p) ≠ 0 := fun h => hr0 (Fin.ext (by
          have := congr_arg ZMod.val h; rwa [ZMod.val_natCast_of_lt (by omega), ZMod.val_zero] at this))
        have hleg_sq : (legendreSym p (r.1 : ℤ) : ℂ) ^ 2 = 1 := by
          unfold legendreSym; exact_mod_cast (by simpa using quadraticChar_sq_one hr_ne :
            quadraticChar (ZMod p) ((r.1 : ℤ) : ZMod p) ^ 2 = 1)
        calc (legendreSym p (r.1 : ℤ) : ℂ) * zpowZ (p := p) ζ (-(r.1 : ZMod p)) *
              ((legendreSym p (r.1 : ℤ) : ℂ) * zpowZ (p := p) ζ (r.1 : ZMod p))
            = (legendreSym p (r.1 : ℤ) : ℂ) ^ 2 *
              (zpowZ (p := p) ζ (-(r.1 : ZMod p)) * zpowZ (p := p) ζ (r.1 : ZMod p)) := by ring
          _ = 1 := by rw [hleg_sq, ← zpowZ_add hζ.pow_eq_one, neg_add_cancel, zpowZ_zero, mul_one]
      have hts_inv : (t s)⁻¹ = (legendreSym p (s.1 : ℤ) : ℂ) * zpowZ (p := p) ζ (-(s.1 : ZMod p)) := by
        symm; apply eq_inv_of_mul_eq_one_left; rw [hts]
        have hs_ne : (s.1 : ZMod p) ≠ 0 := fun h => hs0 (Fin.ext (by
          have := congr_arg ZMod.val h; rwa [ZMod.val_natCast_of_lt (by omega), ZMod.val_zero] at this))
        have hleg_sq : (legendreSym p (s.1 : ℤ) : ℂ) ^ 2 = 1 := by
          unfold legendreSym; exact_mod_cast (by simpa using quadraticChar_sq_one hs_ne :
            quadraticChar (ZMod p) ((s.1 : ℤ) : ZMod p) ^ 2 = 1)
        calc (legendreSym p (s.1 : ℤ) : ℂ) * zpowZ (p := p) ζ (-(s.1 : ZMod p)) *
              ((legendreSym p (s.1 : ℤ) : ℂ) * zpowZ (p := p) ζ (s.1 : ZMod p))
            = (legendreSym p (s.1 : ℤ) : ℂ) ^ 2 *
              (zpowZ (p := p) ζ (-(s.1 : ZMod p)) * zpowZ (p := p) ζ (s.1 : ZMod p)) := by ring
          _ = 1 := by rw [hleg_sq, ← zpowZ_add hζ.pow_eq_one, neg_add_cancel, zpowZ_zero, mul_one]
      have hnum_r : (legendreSym p (r.1 : ℤ) : ℂ) *
          (zpowZ (p := p) ζ (r.1 : ZMod p) - zpowZ (p := p) ζ (-(r.1 : ZMod p))) = t r - (t r)⁻¹ := by
        rw [mul_sub, ← htr, ← htr_inv]
      have hnum_s : (legendreSym p (s.1 : ℤ) : ℂ) *
          (zpowZ (p := p) ζ (s.1 : ZMod p) - zpowZ (p := p) ζ (-(s.1 : ZMod p))) = t s - (t s)⁻¹ := by
        rw [mul_sub, ← hts, ← hts_inv]
      have hden : 1 - zpowZ (p := p) ζ (2 * (r.1 : ZMod p) + 2 * (s.1 : ZMod p)) =
          1 - t r ^ 2 * t s ^ 2 := by
        rw [zpowZ_add hζ.pow_eq_one, ht_sq r, ht_sq s]
      rw [mul_assoc lam, mul_assoc lam, hnum_s, hnum_r, hden]
      by_cases hrs : r = s
      · subst hrs; simp [schurS]
      · have hSrs : schurS u r s = (t s - t r) / (1 - t r * t s) := by
          simp only [schurS, Matrix.of_apply, hrs, ↓reduceIte]
          have h1 := h1pt r; have h2 := h1pt s
          have h3 : 1 - t r * t s ≠ 0 := sub_ne_zero.mpr (ht_mul_ne_one r s hrs hr0 hs0).symm
          rw [div_eq_div_iff (hu_add r s hrs) h3]
          dsimp only [u]
          field_simp [h1, h2]; ring
        rw [hSrs]
        have h3 : 1 - t r * t s ≠ 0 := sub_ne_zero.mpr (ht_mul_ne_one r s hrs hr0 hs0).symm
        have h4 : 1 - t r ^ 2 * t s ^ 2 ≠ 0 := by
          intro h
          have h1 : zpowZ (p := p) ζ (2 * (r.1 : ZMod p) + 2 * (s.1 : ZMod p)) = 1 := by
            rw [← hden] at h; linear_combination -h
          have h2 := (zpowZ_eq_one_iff hζ _).mp h1
          have h5 : 2 * (((r.1 + s.1 : ℕ) : ZMod p)) = 0 := by push_cast; linear_combination h2
          have h6 : ((r.1 + s.1 : ℕ) : ZMod p) = 0 := (mul_eq_zero.mp h5).resolve_left h2_ne
          have hr0' : r.1 ≠ 0 := fun h' => hr0 (Fin.ext h')
          have hs0' : s.1 ≠ 0 := fun h' => hs0 (Fin.ext h')
          have hlt : r.1 + s.1 < p := by omega
          have hval := congr_arg ZMod.val h6
          rw [ZMod.val_natCast_of_lt hlt, ZMod.val_zero] at hval
          omega
        have h3' : 1 - t s * t r ≠ 0 := by rwa [mul_comm (t s)]
        have h4' : 1 - t s ^ 2 * t r ^ 2 ≠ 0 := by rwa [mul_comm (t s ^ 2)]
        field_simp [h3, h3', h4, h4', ht_ne_zero r, ht_ne_zero s]; ring
  -- Step C: Deduce C_mat = g⁻¹ • (V * D * U * D * V), invertibility, C_mat⁻¹ 0 n, and norm of det
  have hg_sq : gaussSum p ζ ^ 2 = -(p : ℂ) := gaussSum_sq hp4 hζ
  have hg_ne : gaussSum p ζ ≠ 0 := by
    intro h; rw [h, zero_pow two_ne_zero] at hg_sq
    exact (Nat.cast_ne_zero.mpr hp.ne_zero) (neg_eq_zero.mp hg_sq.symm)
  have hleg2_sq : (legendreSym p 2 : ℂ) ^ 2 = 1 := by
    unfold legendreSym
    exact_mod_cast (by simpa using quadraticChar_sq_one h2_ne :
      quadraticChar (ZMod p) ((2 : ℤ) : ZMod p) ^ 2 = 1)
  have hleg2_ne : (legendreSym p 2 : ℂ) ≠ 0 := fun h => by rw [h] at hleg2_sq; norm_num at hleg2_sq
  have hlam_ne : lam ≠ 0 :=
    mul_ne_zero (mul_ne_zero hleg2_ne (Nat.cast_ne_zero.mpr hp.ne_zero)) (zpowZ_ne_zero hζ hp.ne_zero _)
  have hV_symm : Vᵀ = V := by
    ext i j
    simp only [Matrix.transpose_apply, V, Matrix.of_apply, x]
    have hpow : ∀ (a : ZMod p) (m : ℕ), zpowZ (p := p) ζ a ^ m = zpowZ (p := p) ζ ((m : ZMod p) * a) := by
      intro a m
      induction m with
      | zero => simp [zpowZ_zero]
      | succ m ih => rw [pow_succ, ih, ← zpowZ_add hζ.pow_eq_one]; congr 1; push_cast; ring
    rw [hpow, hpow]; congr 1; ring
  have hWT_DV : Wᵀ * (diagonal d * V) = 1 := by
    have h1 := congr_arg Matrix.transpose hV_DW
    rw [Matrix.transpose_mul, Matrix.transpose_mul, Matrix.transpose_one, hV_symm,
      Matrix.diagonal_transpose] at h1
    simpa [Matrix.mul_assoc] using h1
  have hC_fact : gaussSum p ζ • C_mat = V * diagonal d * U * diagonal d * V := by
    calc gaussSum p ζ • C_mat
        = (V * (diagonal d * W)) * (gaussSum p ζ • C_mat) * (Wᵀ * (diagonal d * V)) := by
          rw [hV_DW, hWT_DV, Matrix.one_mul, Matrix.mul_one]
      _ = V * diagonal d * (W * (gaussSum p ζ • C_mat) * Wᵀ) * diagonal d * V := by
          simp only [Matrix.mul_assoc]
      _ = V * diagonal d * U * diagonal d * V := by rw [hW_C_WT]
  -- Invertibility of S, U, V, D, and C_mat
  have hS_inv_id : schurS u * diagonal (schurC u) * schurS u * diagonal (schurC u) = 1 :=
    schur_S_inv_identity hn_odd u hu0 hu_inj hu_add
  have hS_det_sq : (schurS u).det ^ 2 * (∏ r : Fin (n + 1), schurC u r) ^ 2 = 1 := by
    have h := congr_arg Matrix.det hS_inv_id
    simp only [Matrix.det_mul, Matrix.det_diagonal, Matrix.det_one] at h
    linear_combination h
  have hS_unit : IsUnit (schurS u).det := by
    rw [isUnit_iff_ne_zero]; intro h0; rw [h0] at hS_det_sq; norm_num at hS_det_sq
  have hU_inv : U * (lam⁻¹ • (diagonal t * (diagonal (schurC u) * schurS u * diagonal (schurC u)) * diagonal t)) = 1 := by
    dsimp only [U, T_inv]
    rw [Matrix.smul_mul, Matrix.mul_smul, smul_smul, mul_inv_cancel₀ hlam_ne, one_smul]
    have hT_canc : diagonal (fun r => (t r)⁻¹) * diagonal t = 1 := by
      rw [Matrix.diagonal_mul_diagonal]
      ext r s
      by_cases hrs : r = s
      · subst hrs; simp [inv_mul_cancel₀ (ht_ne_zero r)]
      · simp [hrs]
    calc diagonal (fun r => (t r)⁻¹) * schurS u * diagonal (fun r => (t r)⁻¹) *
          (diagonal t * (diagonal (schurC u) * schurS u * diagonal (schurC u)) * diagonal t)
        = diagonal (fun r => (t r)⁻¹) * (schurS u * ((diagonal (fun r => (t r)⁻¹) * diagonal t) *
            (diagonal (schurC u) * schurS u * diagonal (schurC u)))) * diagonal t := by
          simp only [Matrix.mul_assoc]
      _ = diagonal (fun r => (t r)⁻¹) * (schurS u * diagonal (schurC u) * schurS u * diagonal (schurC u)) *
            diagonal t := by rw [hT_canc, Matrix.one_mul]; simp only [Matrix.mul_assoc]
      _ = 1 := by rw [hS_inv_id, Matrix.mul_one, hT_canc]
  set U_inv_mat := lam⁻¹ • (diagonal t * (diagonal (schurC u) * schurS u * diagonal (schurC u)) * diagonal t)
  have hC_inv_eq : C_mat * (gaussSum p ζ • (Wᵀ * U_inv_mat * W)) = 1 := by
    have h1 : (gaussSum p ζ • C_mat) * (Wᵀ * U_inv_mat * W) = 1 := by
      rw [hC_fact]
      have hDW_V' : diagonal d * (V * Wᵀ) = 1 := by
        have h2 := mul_eq_one_comm.mp hWT_DV
        simpa [Matrix.mul_assoc] using h2
      calc V * diagonal d * U * diagonal d * V * (Wᵀ * U_inv_mat * W)
          = V * diagonal d * (U * ((diagonal d * (V * Wᵀ)) * U_inv_mat)) * W := by
            simp only [Matrix.mul_assoc]
        _ = V * (diagonal d * W) := by
            rw [hDW_V', Matrix.one_mul, hU_inv, Matrix.mul_one, Matrix.mul_assoc]
        _ = 1 := hV_DW
    simpa [Matrix.smul_mul, Matrix.mul_smul] using h1
  have hC_unit : IsUnit C_mat.det := by
    have h := congr_arg Matrix.det hC_inv_eq
    rw [Matrix.det_mul, Matrix.det_one] at h
    exact isUnit_iff_ne_zero.mpr fun h0 => by rw [h0, zero_mul] at h; exact zero_ne_one h
  have hC_inv : C_mat⁻¹ = gaussSum p ζ • (Wᵀ * U_inv_mat * W) :=
    Matrix.inv_eq_right_inv hC_inv_eq
  -- Step D: Evaluate C_mat⁻¹ 0 n = (2 / p)!
  have hC_inv_0n : C_mat⁻¹ ⟨0, by omega⟩ ⟨n, by omega⟩ = (legendreSym p 2 : ℂ) := by
    rw [hC_inv]
    simp only [Matrix.smul_apply, smul_eq_mul, U_inv_mat, Matrix.mul_smul, Matrix.smul_mul]
    -- Compute (Wᵀ 0 r) = (P_poly r).coeff 0 = -c0 * (x r)⁻¹ and (W s n) = (P_poly s).coeff n = 1
    have hW_n : ∀ s : Fin (n + 1), W s ⟨n, by omega⟩ = 1 := by
      intro s
      simp only [W, Matrix.of_apply]
      have hm : (P_poly s).Monic :=
        Polynomial.monic_prod_of_monic _ _ fun k _ => Polynomial.monic_X_sub_C _
      have hlc := hm.leadingCoeff
      rw [Polynomial.leadingCoeff, hP_deg s] at hlc
      exact hlc
    have hW_0 : ∀ r : Fin (n + 1), W r ⟨0, by omega⟩ = -c0 * (x r)⁻¹ := by
      intro r
      simp only [W, Matrix.of_apply, Polynomial.coeff_zero_eq_eval_zero, P_poly, Polynomial.eval_prod,
        Polynomial.eval_sub, Polynomial.eval_X, Polynomial.eval_C, zero_sub]
      rw [Finset.prod_neg, Finset.card_erase_of_mem (mem_univ r), Finset.card_univ, Fintype.card_fin,
        Nat.add_sub_cancel, (Nat.odd_iff.mpr hn_odd).neg_one_pow]
      have hprod_all : ∏ k : Fin (n + 1), x k = c0 := by
        have hsum_exp : ∀ (S : Finset (Fin (n + 1))) (f : Fin (n + 1) → ZMod p),
            ∏ k ∈ S, zpowZ (p := p) ζ (f k) = zpowZ (p := p) ζ (∑ k ∈ S, f k) := by
          intro S f
          induction S using Finset.induction_on with
          | empty => simp [zpowZ_zero]
          | insert a S ha ih => rw [Finset.prod_insert ha, Finset.sum_insert ha, zpowZ_add hζ.pow_eq_one, ih]
        rw [hsum_exp]
        dsimp only [c0]; congr 1
        have hnat : ∀ m : ℕ, ∑ k : Fin (m + 1), 2 * k.1 = m * (m + 1) := by
          intro m
          induction m with
          | zero => simp
          | succ m ih => rw [Fin.sum_univ_castSucc]; dsimp; rw [ih]; ring
        have hcast := congr_arg (Nat.cast (R := ZMod p)) (hnat n)
        simpa [Nat.cast_sum] using hcast
      have hx_ne : x r ≠ 0 := zpowZ_ne_zero hζ hp.ne_zero _
      have hsplit : x r * ∏ k ∈ univ.erase r, x k = c0 := by
        rw [Finset.mul_prod_erase _ _ (mem_univ r), hprod_all]
      have hprod_er : ∏ k ∈ univ.erase r, x k = c0 * (x r)⁻¹ := by
        apply mul_left_cancel₀ hx_ne
        rw [hsplit]; field_simp [hx_ne]
      rw [hprod_er]; ring
    -- Expand (Wᵀ * (diagonal t * (diagonal c * S * diagonal c) * diagonal t) * W) 0 n
    have hmat_entry : (Wᵀ * (diagonal t * (diagonal (schurC u) * schurS u * diagonal (schurC u)) *
        diagonal t) * W) ⟨0, by omega⟩ ⟨n, by omega⟩ =
        ∑ r : Fin (n + 1), (-c0 * (t r)⁻¹) * schurC u r *
          (∑ s : Fin (n + 1), schurS u r s * schurC u s * t s) := by
      simp only [Matrix.mul_apply, Matrix.transpose_apply, Matrix.diagonal_apply, mul_ite, mul_zero,
        ite_mul, zero_mul, Finset.sum_ite_eq', Finset.sum_ite_eq, mem_univ, ↓reduceIte, hW_0, hW_n,
        mul_one]
      rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun r _ => ?_
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun s _ => ?_
      have hxt : (x r)⁻¹ * t r = (t r)⁻¹ := by
        rw [← ht_sq r]; field_simp [ht_ne_zero r]
      calc -c0 * (x r)⁻¹ * (t r * (schurC u r * schurS u r s * schurC u s) * t s)
          = -c0 * ((x r)⁻¹ * t r) * schurC u r * (schurS u r s * schurC u s * t s) := by ring
        _ = -c0 * (t r)⁻¹ * schurC u r * (schurS u r s * schurC u s * t s) := by rw [hxt]
    rw [hmat_entry]
    -- Apply schur_S_mul_c_mul_t and schur_sum_c_inv_t_sq!
    have hinner : ∀ r : Fin (n + 1),
        ∑ s : Fin (n + 1), schurS u r s * schurC u s * t s =
        -(∏ k : Fin (n + 1), t k) * (t r)⁻¹ := by
      intro r
      have h := schur_S_mul_c_mul_t hn_odd u hu0 hu_inj hu_add hu_ne_one hu_ne_neg_one r
      simpa [hschurT] using h
    simp_rw [hinner]
    have houter : ∑ r : Fin (n + 1), -c0 * (t r)⁻¹ * schurC u r * (-(∏ k : Fin (n + 1), t k) * (t r)⁻¹) =
        c0 * ((∏ k : Fin (n + 1), t k) * ∑ r : Fin (n + 1), schurC u r * (t r)⁻¹ ^ 2) := by
      rw [Finset.mul_sum, Finset.mul_sum]
      refine Finset.sum_congr rfl fun r _ => by ring
    rw [houter]
    have hsum3 : (∏ k : Fin (n + 1), t k) * ∑ r : Fin (n + 1), schurC u r * (t r)⁻¹ ^ 2 =
        ∑ k : Fin (n + 1), ((t k)⁻¹ - t k) := by
      have h := schur_sum_c_inv_t_sq hn_odd u hu0 hu_inj hu_ne_one hu_ne_neg_one
      simpa [hschurT] using h
    rw [hsum3]
    -- Show ∑ k, ((t k)⁻¹ - t k) = -gaussSum p ζ!
    have hsum_gauss : ∑ k : Fin (n + 1), ((t k)⁻¹ - t k) = -gaussSum p ζ := by
      rw [← Finset.add_sum_erase _ _ (mem_univ (0 : Fin (n + 1)))]
      have ht0 : t 0 = 1 := by simp [t]
      rw [ht0, inv_one, sub_self, zero_add]
      have hgauss_eq : gaussSum p ζ = ∑ a : ZMod p, (quadraticChar (ZMod p) a : ℂ) * zpowZ (p := p) ζ a := by
        unfold gaussSum legendreSym; refine Finset.sum_congr rfl fun k _ => by simp
      rw [hgauss_eq]
      -- Partition ZMod p \ {0} into {k : 1..n} and {-k : 1..n}
      let e1 : Fin n → ZMod p := fun k => ((k.1 + 1 : ℕ) : ZMod p)
      let e2 : Fin n → ZMod p := fun k => -((k.1 + 1 : ℕ) : ZMod p)
      have he1_inj : Function.Injective e1 := fun a b h => Fin.ext (by
        have hval := congr_arg ZMod.val h
        rw [ZMod.val_natCast_of_lt (by omega), ZMod.val_natCast_of_lt (by omega)] at hval; omega)
      have he2_inj : Function.Injective e2 := fun a b h => he1_inj (neg_inj.mp h)
      have hdisj12 : ∀ a b : Fin n, e1 a ≠ e2 b := by
        intro a b h
        have h1 : ((a.1 + 1 + (b.1 + 1) : ℕ) : ZMod p) = 0 := by
          dsimp only [e1, e2] at h; push_cast at h ⊢; linear_combination h
        have hval := congr_arg ZMod.val h1
        rw [ZMod.val_natCast_of_lt (by omega), ZMod.val_zero] at hval; omega
      have hne0_1 : ∀ a : Fin n, e1 a ≠ 0 := fun a h => by
        have hval := congr_arg ZMod.val h
        rw [ZMod.val_natCast_of_lt (by omega), ZMod.val_zero] at hval; omega
      have hne0_2 : ∀ a : Fin n, e2 a ≠ 0 := fun a h => hne0_1 a (neg_eq_zero.mp h)
      let fP : Unit ⊕ Fin n ⊕ Fin n → ZMod p
        | Sum.inl () => 0
        | Sum.inr (Sum.inl a) => e1 a
        | Sum.inr (Sum.inr b) => e2 b
      have hfP_inj : Function.Injective fP := by
        rintro (⟨⟩ | a | a) (⟨⟩ | b | b) h
        · rfl
        · exact absurd h.symm (hne0_1 b)
        · exact absurd h.symm (hne0_2 b)
        · exact absurd h (hne0_1 a)
        · exact congr_arg (Sum.inr ∘ Sum.inl) (he1_inj h)
        · exact absurd h (hdisj12 a b)
        · exact absurd h (hne0_2 a)
        · exact absurd h.symm (hdisj12 b a)
        · exact congr_arg (Sum.inr ∘ Sum.inr) (he2_inj h)
      have hfP_bij : Function.Bijective fP :=
        (Fintype.bijective_iff_injective_and_card fP).mpr ⟨hfP_inj, by simp [ZMod.card]; omega⟩
      rw [← Fintype.sum_equiv (Equiv.ofBijective fP hfP_bij) _ _ (fun _ => rfl)]
      have hq0 : quadraticChar (ZMod p) 0 = 0 := by simp
      simp only [Fintype.sum_sum_type, Fintype.sum_unique, Equiv.ofBijective_apply, fP, hq0,
        Int.cast_zero, zero_mul, zero_add]
      rw [← Finset.sum_add_distrib, ← Finset.sum_neg_distrib]
      refine (Finset.sum_bij (fun (k : Fin n) _ => (⟨k.1 + 1, by omega⟩ : Fin (n + 1))) ?_ ?_ ?_ ?_).symm
      · intro k _; exact Finset.mem_erase.mpr ⟨by intro h; have := congr_arg Fin.val h; simp at this, mem_univ _⟩
      · intro a _ b _ h; exact Fin.ext (by have := congr_arg Fin.val h; simp at this; omega)
      · intro k hk
        have hk0 : k.1 ≠ 0 := fun h => (Finset.mem_erase.mp hk).1 (Fin.ext h)
        exact ⟨⟨k.1 - 1, by omega⟩, mem_univ _, Fin.ext (by dsimp; omega)⟩
      · intro k _
        set m : Fin (n + 1) := ⟨k.1 + 1, by omega⟩
        have hm0 : m ≠ 0 := by intro h; have := congr_arg Fin.val h; simp [m] at this
        have htm : t m = (quadraticChar (ZMod p) (e1 k) : ℂ) * zpowZ (p := p) ζ (e1 k) := by
          simp [t, hm0, m, e1, legendreSym]
        have htm_inv : (t m)⁻¹ = (quadraticChar (ZMod p) (e1 k) : ℂ) * zpowZ (p := p) ζ (e2 k) := by
          symm; apply eq_inv_of_mul_eq_one_left; rw [htm]
          have hsq : (quadraticChar (ZMod p) (e1 k) : ℂ) ^ 2 = 1 := by
            exact_mod_cast quadraticChar_sq_one (hne0_1 k)
          calc (quadraticChar (ZMod p) (e1 k) : ℂ) * zpowZ (p := p) ζ (e2 k) *
                ((quadraticChar (ZMod p) (e1 k) : ℂ) * zpowZ (p := p) ζ (e1 k))
              = (quadraticChar (ZMod p) (e1 k) : ℂ) ^ 2 *
                (zpowZ (p := p) ζ (e2 k) * zpowZ (p := p) ζ (e1 k)) := by ring
            _ = 1 := by rw [hsq, ← zpowZ_add hζ.pow_eq_one, show e2 k + e1 k = 0 by simp [e1, e2],
                          zpowZ_zero, mul_one]
        have hchi2 : (quadraticChar (ZMod p) (e2 k) : ℂ) = -(quadraticChar (ZMod p) (e1 k) : ℂ) := by
          rw [show e2 k = (-1) * e1 k by simp [e1, e2], map_mul, hneg1_char]; push_cast; ring
        rw [htm_inv, htm, hchi2]; ring
    rw [hsum_gauss]
    dsimp only [lam, c0]
    have hc0_ne : zpowZ (p := p) ζ ((n * (n + 1) : ℕ) : ZMod p) ≠ 0 := zpowZ_ne_zero hζ hp.ne_zero _
    have hp_ne : (p : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr hp.ne_zero
    calc gaussSum p ζ * (((legendreSym p 2 : ℂ) * (p : ℂ) *
            zpowZ (p := p) ζ ((n * (n + 1) : ℕ) : ZMod p))⁻¹ *
            (zpowZ (p := p) ζ ((n * (n + 1) : ℕ) : ZMod p) * -gaussSum p ζ))
        = (-(gaussSum p ζ ^ 2)) *
          ((legendreSym p 2 : ℂ) * (p : ℂ) * zpowZ (p := p) ζ ((n * (n + 1) : ℕ) : ZMod p))⁻¹ *
          zpowZ (p := p) ζ ((n * (n + 1) : ℕ) : ZMod p) := by ring
      _ = (p : ℂ) *
          ((legendreSym p 2 : ℂ) * (p : ℂ) * zpowZ (p := p) ζ ((n * (n + 1) : ℕ) : ZMod p))⁻¹ *
          zpowZ (p := p) ζ ((n * (n + 1) : ℕ) : ZMod p) := by rw [hg_sq, neg_neg]
      _ = (legendreSym p 2 : ℂ) := by
          field_simp [hleg2_ne, hp_ne, hc0_ne]
          exact hleg2_sq.symm
  -- Step E: Compute ‖C_mat.det‖^2 * ∏_{r ≠ s ∈ 1..n} (‖t s + t r‖^2 * ‖1 - t r * t s‖^2) = p^(n - 1)
  have hnorm_det : ‖C_mat.det‖ ^ 2 *
      (∏ r ∈ univ.erase (0 : Fin (n + 1)),
        ∏ s ∈ (univ.erase (0 : Fin (n + 1))).erase r,
          ‖t s + t r‖ ^ 2 * ‖1 - t r * t s‖ ^ 2) = (p : ℝ) ^ (n - 1) := by
    -- Take det of hC_fact: g^(n+1) * C_mat.det = V.det^2 * (∏ d)^2 * U.det
    have hdet_eq := congr_arg Matrix.det hC_fact
    simp only [Matrix.det_smul, Fintype.card_fin, Matrix.det_mul, Matrix.det_diagonal] at hdet_eq
    have hU_det : U.det = lam ^ (n + 1) * (∏ r : Fin (n + 1), (t r)⁻¹) ^ 2 * (schurS u).det := by
      simp only [U, T_inv, Matrix.det_smul, Fintype.card_fin, Matrix.det_mul, Matrix.det_diagonal]
      ring
    rw [hU_det] at hdet_eq
    -- Square and take norm
    have hsq := congr_arg (fun z : ℂ => ‖z ^ 2‖) hdet_eq
    have hg_norm : ‖gaussSum p ζ‖ ^ 2 = (p : ℝ) := by
      rw [← norm_pow, hg_sq, norm_neg, Complex.norm_natCast]
    have hlam_norm : ‖lam‖ = (p : ℝ) := by
      dsimp only [lam, c0]
      have hleg2_norm : ‖(legendreSym p 2 : ℂ)‖ = 1 := by
        have h1 : ‖(legendreSym p 2 : ℂ)‖ ^ 2 = 1 := by rw [← norm_pow, hleg2_sq, norm_one]
        nlinarith [norm_nonneg (legendreSym p 2 : ℂ)]
      rw [norm_mul, norm_mul, hleg2_norm, Complex.norm_natCast, hzpow_norm, one_mul, mul_one]
    have hT_norm : ‖∏ r : Fin (n + 1), (t r)⁻¹‖ = 1 := by
      rw [norm_prod]
      exact Finset.prod_eq_one fun r _ => by rw [norm_inv, ht_norm r, inv_one]
    have hS_norm : ‖(schurS u).det‖ ^ 2 * (∏ r : Fin (n + 1), ‖schurC u r‖) ^ 2 = 1 := by
      have h := congr_arg norm hS_det_sq
      simpa [norm_mul, norm_pow, norm_prod] using h
    -- Relate ‖V.det‖ * ‖∏ d‖ = ‖V.det‖⁻¹ (since ‖∏ d‖ = ‖V.det‖^(-2))
    have hV_det_norm : ‖V.det‖ ^ 2 = ∏ r : Fin (n + 1), ∏ s ∈ univ.erase r, ‖x s - x r‖ := by
      have hV_van : V.det = (Matrix.vandermonde x).det := by
        rw [show V = (Matrix.vandermonde x)ᵀ by ext i j; simp [V, Matrix.vandermonde],
          Matrix.det_transpose]
      rw [hV_van, Matrix.det_vandermonde]
      simp_rw [norm_prod]
      have h1 : (∏ i : Fin (n + 1), ∏ j ∈ Finset.Ioi i, ‖x j - x i‖) ^ 2 =
          (∏ i : Fin (n + 1), ∏ j ∈ Finset.Ioi i, ‖x j - x i‖) *
          (∏ i : Fin (n + 1), ∏ j ∈ Finset.Ioi i, ‖x i - x j‖) := by
        rw [sq]; congr 1
        refine Finset.prod_congr rfl fun i _ => Finset.prod_congr rfl fun j _ => norm_sub_rev _ _
      rw [h1]
      -- Combine i < j and j < i into i ≠ j
      have hswap : (∏ i : Fin (n + 1), ∏ j ∈ Finset.Ioi i, ‖x i - x j‖) =
          ∏ j : Fin (n + 1), ∏ i ∈ Finset.Iio j, ‖x i - x j‖ := by
        rw [Finset.prod_sigma', Finset.prod_sigma']
        refine Finset.prod_bij (fun p _ => ⟨p.2, p.1⟩) ?_ ?_ ?_ ?_
        · intro ⟨i, j⟩ h; simp at h ⊢; exact h
        · intro ⟨i₁, j₁⟩ _ ⟨i₂, j₂⟩ _ h
          simp only [Sigma.mk.inj_iff] at h
          rcases h with ⟨h1, h2⟩
          subst h1
          have h2' : i₁ = i₂ := eq_of_heq h2
          subst h2'
          rfl
        · intro ⟨j, i⟩ h; simp at h; exact ⟨⟨i, j⟩, by simp [h], rfl⟩
        · intro _ _; rfl
      rw [hswap, ← Finset.prod_mul_distrib]
      refine Finset.prod_congr rfl fun i _ => ?_
      have hunion : univ.erase i = Finset.Ioi i ∪ Finset.Iio i := by
        ext j; simp only [Finset.mem_erase, mem_univ, and_true, Finset.mem_union,
          Finset.mem_Ioi, Finset.mem_Iio]; exact ne_iff_gt_or_lt
      rw [hunion, Finset.prod_union (Finset.disjoint_left.mpr fun j hj1 hj2 => by
        simp only [Finset.mem_Ioi, Finset.mem_Iio] at hj1 hj2; exact lt_asymm hj1 hj2)]
    have hD_norm : ‖∏ r : Fin (n + 1), d r‖ = (‖V.det‖ ^ 2)⁻¹ := by
      rw [norm_prod, hV_det_norm, ← Finset.prod_inv_distrib]
      refine Finset.prod_congr rfl fun r _ => ?_
      rw [show d r = (∏ k ∈ univ.erase r, (x r - x k))⁻¹ from rfl, norm_inv, norm_prod]
      congr 1
      refine Finset.prod_congr rfl fun s _ => norm_sub_rev _ _
    have hV_ne : ‖V.det‖ ≠ 0 := by
      intro h0
      have h1 : ‖V.det‖ ^ 2 = 0 := by rw [h0]; norm_num
      rw [hV_det_norm] at h1
      have hpos : 0 < ∏ r : Fin (n + 1), ∏ s ∈ univ.erase r, ‖x s - x r‖ :=
        Finset.prod_pos fun r _ => Finset.prod_pos fun s hs =>
          norm_pos_iff.mpr (sub_ne_zero.mpr fun h => (Finset.mem_erase.mp hs).1 (hx_inj h))
      linarith
    -- Simplify hsq using norms
    have hcore : ‖C_mat.det‖ ^ 2 * (‖V.det‖ ^ 2 * (∏ r : Fin (n + 1), ‖schurC u r‖)) ^ 2 = (p : ℝ) ^ (n + 1) := by
      simp only [norm_pow, norm_mul, mul_pow, hlam_norm, hT_norm, one_pow, mul_one, hD_norm] at hsq
      have hg_pow : (‖gaussSum p ζ‖ ^ (n + 1)) ^ 2 = (p : ℝ) ^ (n + 1) := by
        rw [← pow_mul, mul_comm, pow_mul, hg_norm]
      rw [hg_pow] at hsq
      have hS_eq : ‖(schurS u).det‖ ^ 2 = ((∏ r : Fin (n + 1), ‖schurC u r‖) ^ 2)⁻¹ :=
        eq_inv_of_mul_eq_one_left hS_norm
      have hc_ne : (∏ r : Fin (n + 1), ‖schurC u r‖) ≠ 0 := by
        intro h0; rw [h0] at hS_norm; norm_num at hS_norm
      have hp_pos : (p : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hp.ne_zero
      have hstep : (p : ℝ) ^ (n + 1) * (‖C_mat.det‖ ^ 2 *
          (‖V.det‖ ^ 2 * ∏ r : Fin (n + 1), ‖schurC u r‖) ^ 2) = (p : ℝ) ^ (n + 1) * (p : ℝ) ^ (n + 1) := by
        rw [← mul_assoc, hsq, hS_eq]
        field_simp [hV_ne, hc_ne]
      exact mul_left_cancel₀ (pow_ne_zero (n + 1) hp_pos) hstep
    -- Now compute (‖V.det‖^2 * ∏ r, ‖schurC u r‖)^2 = p^2 * ∏_{r ≠ s ∈ 1..n} (‖t s + t r‖^2 * ‖1 - t r * t s‖^2)
    have hVC_prod : (‖V.det‖ ^ 2 * ∏ r : Fin (n + 1), ‖schurC u r‖) ^ 2 =
        (p : ℝ) ^ 2 *
        ∏ r ∈ univ.erase (0 : Fin (n + 1)),
          ∏ s ∈ (univ.erase (0 : Fin (n + 1))).erase r,
            ‖t s + t r‖ ^ 2 * ‖1 - t r * t s‖ ^ 2 := by
      have hmerge : ‖V.det‖ ^ 2 * ∏ r : Fin (n + 1), ‖schurC u r‖ =
          ∏ r : Fin (n + 1), ∏ s ∈ univ.erase r, (‖x s - x r‖ * ‖(u r + u s) / (u r - u s)‖) := by
        rw [hV_det_norm, ← Finset.prod_mul_distrib]
        refine Finset.prod_congr rfl fun r _ => ?_
        rw [show ‖schurC u r‖ = ∏ s ∈ univ.erase r, ‖(u r + u s) / (u r - u s)‖ from norm_prod _ _,
          ← Finset.prod_mul_distrib]
      rw [hmerge, ← Finset.prod_pow]
      -- Split outer product at r = 0
      rw [← Finset.mul_prod_erase _ _ (mem_univ (0 : Fin (n + 1)))]
      -- r = 0 factor: ∏_{s ≠ 0} (‖x s - 1‖ * 1)^2 = p
      have h0_factor : (∏ s ∈ univ.erase (0 : Fin (n + 1)),
          (‖x s - x 0‖ * ‖(u 0 + u s) / (u 0 - u s)‖)) ^ 2 = (p : ℝ) := by
        have h1 : ∀ s ∈ univ.erase (0 : Fin (n + 1)),
            ‖x s - x 0‖ * ‖(u 0 + u s) / (u 0 - u s)‖ = ‖1 - x s‖ := by
          intro s hs
          have hs0 : s ≠ 0 := (Finset.mem_erase.mp hs).1
          have hus : u s ≠ 0 := by rw [← hu0]; exact fun h => hs0 (hu_inj h)
          rw [hu0, zero_add, zero_sub, div_neg, div_self hus, norm_neg, norm_one, mul_one,
            show x 0 = 1 from by simp [x, zpowZ_zero], norm_sub_rev]
        rw [Finset.prod_congr rfl h1, ← Finset.prod_pow]
        exact prod_norm_one_sub_even hp hζ hζ_norm
      rw [h0_factor]
      -- For each r ≠ 0, split inner product at s = 0
      have hinner_split : ∀ r ∈ univ.erase (0 : Fin (n + 1)),
          (∏ s ∈ univ.erase r, (‖x s - x r‖ * ‖(u r + u s) / (u r - u s)‖)) ^ 2 =
          ‖1 - x r‖ ^ 2 *
          ∏ s ∈ (univ.erase (0 : Fin (n + 1))).erase r,
            (‖t s + t r‖ ^ 2 * ‖1 - t r * t s‖ ^ 2) := by
        intro r hr
        have hr0 : r ≠ 0 := (Finset.mem_erase.mp hr).1
        have h0_mem : (0 : Fin (n + 1)) ∈ univ.erase r := Finset.mem_erase.mpr ⟨hr0.symm, mem_univ 0⟩
        rw [← Finset.mul_prod_erase _ _ h0_mem, mul_pow, Finset.erase_right_comm]
        congr 1
        · have hur : u r ≠ 0 := by rw [← hu0]; exact fun h => hr0 (hu_inj h)
          rw [hu0, add_zero, sub_zero, div_self hur, norm_one, mul_one,
            show x 0 = 1 from by simp [x, zpowZ_zero]]
        · rw [← Finset.prod_pow]
          refine Finset.prod_congr rfl fun s hs => ?_
          have hrs : s ≠ r := (Finset.mem_erase.mp hs).1
          have hts_ne : t s - t r ≠ 0 := sub_ne_zero.mpr fun h => hrs (hx_inj (by rw [← ht_sq s, ← ht_sq r, h]))
          have hur_eq : (u r + u s) / (u r - u s) = (1 - t r * t s) / (t s - t r) := by
            have hurs : u r - u s ≠ 0 := sub_ne_zero.mpr (fun h => hrs (hu_inj h.symm))
            rw [div_eq_div_iff hurs hts_ne]
            dsimp only [u]
            field_simp [h1pt r, h1pt s]; ring
          have hxs_eq : x s - x r = (t s - t r) * (t s + t r) := by
            rw [← ht_sq s, ← ht_sq r]; ring
          rw [hur_eq, hxs_eq, norm_mul, norm_div]
          have hts_norm : ‖t s - t r‖ ≠ 0 := norm_ne_zero_iff.mpr hts_ne
          field_simp [hts_norm]
      rw [Finset.prod_congr rfl hinner_split, Finset.prod_mul_distrib]
      have h0_factor' : ∏ r ∈ univ.erase (0 : Fin (n + 1)), ‖1 - x r‖ ^ 2 = (p : ℝ) := by
        rw [← h0_factor, ← Finset.prod_pow]
        refine Finset.prod_congr rfl fun s hs => ?_
        have hs0 : s ≠ 0 := (Finset.mem_erase.mp hs).1
        have hus : u s ≠ 0 := by rw [← hu0]; exact fun h => hs0 (hu_inj h)
        rw [hu0, zero_add, zero_sub, div_neg, div_self hus, norm_neg, norm_one, mul_one,
          show x 0 = 1 from by simp [x, zpowZ_zero], norm_sub_rev]
      rw [h0_factor']; ring
    rw [hVC_prod] at hcore
    have hp_sq_ne : (p : ℝ) ^ 2 ≠ 0 := pow_ne_zero 2 (Nat.cast_ne_zero.mpr hp.ne_zero)
    apply mul_left_cancel₀ hp_sq_ne
    have hpow : (p : ℝ) ^ 2 * (p : ℝ) ^ (n - 1) = (p : ℝ) ^ (n + 1) := by
      rw [← pow_add, show 2 + (n - 1) = n + 1 by omega]
    rw [hpow, ← hcore]; ring
  exact ⟨hC_unit, hC_inv_0n, hnorm_det⟩

end GaussAndVsemirnov

section NormProduct

/-- For any odd prime `p` and `a ≠ 0` in `ZMod p`, `∑ y : ZMod p, χ(y * (y + a)) = -1`. -/
lemma sum_quadraticChar_mul_add {p : ℕ} [Fact p.Prime] (hp : p ≠ 2) (a : ZMod p) (ha : a ≠ 0) :
    ∑ y : ZMod p, quadraticChar (ZMod p) (y * (y + a)) = -1 := by
  have hrc : ringChar (ZMod p) ≠ 2 := by rw [ZMod.ringChar_zmod_n]; exact hp
  rw [← Finset.add_sum_erase _ _ (mem_univ (0 : ZMod p))]
  have hq0 : quadraticChar (ZMod p) 0 = 0 := by simp
  rw [zero_mul, hq0, zero_add]
  have hterm : ∀ y ∈ univ.erase (0 : ZMod p),
      quadraticChar (ZMod p) (y * (y + a)) = quadraticChar (ZMod p) (1 + a * y⁻¹) := by
    intro y hy
    have hy0 : y ≠ 0 := (Finset.mem_erase.mp hy).1
    have h1 : y * (y + a) = (y * y) * (1 + a * y⁻¹) := by field_simp [hy0]
    rw [h1, map_mul, map_mul, ← sq, quadraticChar_sq_one hy0, one_mul]
  rw [Finset.sum_congr rfl hterm]
  have hbij : ∑ y ∈ univ.erase (0 : ZMod p), quadraticChar (ZMod p) (1 + a * y⁻¹) =
      ∑ t ∈ univ.erase (1 : ZMod p), quadraticChar (ZMod p) t := by
    refine Finset.sum_bij (fun y _ => 1 + a * y⁻¹) ?_ ?_ ?_ ?_
    · intro y hy
      have hy0 : y ≠ 0 := (Finset.mem_erase.mp hy).1
      refine Finset.mem_erase.mpr ⟨fun h => ?_, mem_univ _⟩
      have h0 : a * y⁻¹ = 0 := by linear_combination h
      exact (mul_ne_zero ha (inv_ne_zero hy0)) h0
    · intro y₁ _ y₂ _ h
      have h1 : a * y₁⁻¹ = a * y₂⁻¹ := by linear_combination h
      exact inv_injective (mul_left_cancel₀ ha h1)
    · intro t ht
      have ht1 : t - 1 ≠ 0 := sub_ne_zero.mpr (Finset.mem_erase.mp ht).1
      refine ⟨a * (t - 1)⁻¹, Finset.mem_erase.mpr ⟨mul_ne_zero ha (inv_ne_zero ht1), mem_univ _⟩, ?_⟩
      field_simp [ha, ht1]; ring
    · intro _ _; rfl
  rw [hbij]
  have hsum0 : ∑ t : ZMod p, quadraticChar (ZMod p) t = 0 := quadraticChar_sum_zero hrc
  have hsplit := Finset.add_sum_erase univ (fun t => quadraticChar (ZMod p) t) (mem_univ (1 : ZMod p))
  rw [map_one, hsum0] at hsplit
  linarith

/-- Evaluation of the product over `T = {(x, y) ∈ (ZMod p)^2 | x ≠ 0, y ≠ 0, x ≠ y, x ≠ -y}`. -/
lemma prod_T_eq_pow {n : ℕ} (hn : 1 < n) (hp : (2 * n + 1).Prime) (hp4 : (2 * n + 1) % 4 = 3)
    {ζ : ℂ} (hζ : IsPrimitiveRoot ζ (2 * n + 1)) :
    let p := 2 * n + 1
    let : Fact p.Prime := ⟨hp⟩
    let φ : ℤ → ZMod p → ℝ := fun ε a =>
      if ε = 1 then ‖1 - zpowZ (p := p) ζ a‖ else ‖1 + zpowZ (p := p) ζ a‖
    let T : Finset (ZMod p × ZMod p) :=
      univ.filter fun q => q.1 ≠ 0 ∧ q.2 ≠ 0 ∧ q.1 ≠ q.2 ∧ q.1 ≠ -q.2
    ∏ q ∈ T, φ (-quadraticChar (ZMod p) (q.1 * q.2)) (q.1 - q.2) = (p : ℝ) ^ (n - 1) := by
  intro p _ φ T
  have : NeZero p := ⟨hp.ne_zero⟩
  have hp_ne2 : p ≠ 2 := by omega
  have h2_ne : (2 : ZMod p) ≠ 0 := by
    intro h
    have hdvd : p ∣ 2 := (ZMod.natCast_eq_zero_iff 2 p).mp (by simpa using h)
    have : p ≤ 2 := Nat.le_of_dvd (by omega) hdvd
    omega
  have hneg1_char : quadraticChar (ZMod p) (-1) = -1 := by
    have h1 := legendreSym.at_neg_one (p := p) hp_ne2
    unfold legendreSym at h1
    simp only [Int.cast_neg, Int.cast_one] at h1
    rw [h1]
    have hmod4 : (p : ZMod 4) = 3 := by
      have : (p : ZMod 4) = ((p % 4 : ℕ) : ZMod 4) := (ZMod.natCast_mod p 4).symm
      rw [this, hp4]; rfl
    rw [hmod4]; decide
  have hq_pm : ∀ a : ZMod p, a ≠ 0 → quadraticChar (ZMod p) a = 1 ∨ quadraticChar (ZMod p) a = -1 :=
    fun a ha => sq_eq_one_iff.mp (quadraticChar_sq_one ha)
  let Sa : ZMod p → Finset (ZMod p) := fun a =>
    ((univ.erase (0 : ZMod p)).erase (-a)).erase (-(2 : ZMod p)⁻¹ * a)
  have hreidx_T : ∏ q ∈ T, φ (-quadraticChar (ZMod p) (q.1 * q.2)) (q.1 - q.2) =
      ∏ a ∈ univ.erase (0 : ZMod p), ∏ y ∈ Sa a, φ (-quadraticChar (ZMod p) (y * (y + a))) a := by
    have hsig : ∏ a ∈ univ.erase (0 : ZMod p), ∏ y ∈ Sa a, φ (-quadraticChar (ZMod p) (y * (y + a))) a =
        ∏ p_1 ∈ (univ.erase (0 : ZMod p)).sigma Sa,
          φ (-quadraticChar (ZMod p) (p_1.2 * (p_1.2 + p_1.1))) p_1.1 :=
      (Finset.prod_sigma (univ.erase (0 : ZMod p)) Sa
        (fun q => φ (-quadraticChar (ZMod p) (q.2 * (q.2 + q.1))) q.1)).symm
    rw [hsig]
    refine Finset.prod_bij (fun q _ => (⟨q.1 - q.2, q.2⟩ : Σ _ : ZMod p, ZMod p)) ?_ ?_ ?_ ?_
    · intro ⟨x, y⟩ hq
      simp only [T, Finset.mem_filter, mem_univ, true_and] at hq
      rcases hq with ⟨hx0, hy0, hxy, hxy_neg⟩
      simp only [Finset.mem_sigma, Finset.mem_erase, mem_univ, and_true, Sa]
      refine ⟨sub_ne_zero.mpr hxy, ?_, ?_, hy0⟩
      · intro h
        have h2 : 2 * y = -(x - y) := by
          have := congr_arg (fun z => 2 * z) h
          simpa [mul_assoc, mul_inv_cancel_left₀ h2_ne] using this
        exact hxy_neg (by linear_combination h2)
      · intro h; exact hx0 (by linear_combination h)
    · intro ⟨x1, y1⟩ _ ⟨x2, y2⟩ _ h
      simp only [Sigma.mk.inj_iff, heq_eq_eq] at h
      rcases h with ⟨h1, rfl⟩
      exact Prod.ext (by linear_combination h1) rfl
    · intro ⟨a, y⟩ hay
      simp only [Finset.mem_sigma, Finset.mem_erase, mem_univ, and_true, Sa] at hay
      rcases hay with ⟨ha0, hy_half, hy_neg, hy0⟩
      refine ⟨(y + a, y), ?_, by simp⟩
      simp only [T, Finset.mem_filter, mem_univ, true_and]
      refine ⟨fun h => hy_neg (by linear_combination h), hy0, fun h => ha0 (by linear_combination h), ?_⟩
      intro h
      apply hy_half
      have h2 : (2 : ZMod p) * y = -a := by linear_combination h
      calc y = (2 : ZMod p)⁻¹ * (2 * y) := by rw [inv_mul_cancel_left₀ h2_ne]
        _ = (2 : ZMod p)⁻¹ * (-a) := by rw [h2]
        _ = -(2 : ZMod p)⁻¹ * a := by ring
    · intro ⟨x, y⟩ _; congr 2; ring
  rw [hreidx_T]
  have hinner : ∀ a ∈ univ.erase (0 : ZMod p),
      ∏ y ∈ Sa a, φ (-quadraticChar (ZMod p) (y * (y + a))) a =
        ‖1 - zpowZ (p := p) ζ (2 * a)‖ ^ (n - 1) := by
    intro a ha
    have ha0 : a ≠ 0 := (Finset.mem_erase.mp ha).1
    have hneg_ne0 : -a ≠ 0 := neg_ne_zero.mpr ha0
    have hhalf_ne0 : -(2 : ZMod p)⁻¹ * a ≠ 0 := mul_ne_zero (neg_ne_zero.mpr (inv_ne_zero h2_ne)) ha0
    have hhalf_ne_neg : -(2 : ZMod p)⁻¹ * a ≠ -a := by
      intro h
      have h1 : (2 : ZMod p) * (-(2 : ZMod p)⁻¹ * a) = 2 * (-a) := congr_arg (2 * ·) h
      have h2 : (2 : ZMod p) * ((2 : ZMod p)⁻¹ * a) = a := mul_inv_cancel_left₀ h2_ne a
      have h3 : a = 0 := by linear_combination h1 + h2
      exact ha0 h3
    have hSa_card : (Sa a).card = 2 * (n - 1) := by
      dsimp only [Sa]
      rw [Finset.card_erase_of_mem (Finset.mem_erase.mpr ⟨hhalf_ne_neg, Finset.mem_erase.mpr ⟨hhalf_ne0, mem_univ _⟩⟩),
        Finset.card_erase_of_mem (Finset.mem_erase.mpr ⟨hneg_ne0, mem_univ _⟩),
        Finset.card_erase_of_mem (mem_univ _), Finset.card_univ, ZMod.card]
      omega
    have hsum_Sa : ∑ y ∈ Sa a, quadraticChar (ZMod p) (y * (y + a)) = 0 := by
      have hall := sum_quadraticChar_mul_add hp_ne2 a ha0
      have hsplit1 := Finset.add_sum_erase univ (fun y => quadraticChar (ZMod p) (y * (y + a))) (mem_univ (0 : ZMod p))
      have hsplit2 := Finset.add_sum_erase (univ.erase (0 : ZMod p))
        (fun y => quadraticChar (ZMod p) (y * (y + a))) (Finset.mem_erase.mpr ⟨hneg_ne0, mem_univ _⟩)
      have hsplit3 := Finset.add_sum_erase ((univ.erase (0 : ZMod p)).erase (-a))
        (fun y => quadraticChar (ZMod p) (y * (y + a)))
        (Finset.mem_erase.mpr ⟨hhalf_ne_neg, Finset.mem_erase.mpr ⟨hhalf_ne0, mem_univ _⟩⟩)
      have hv0 : quadraticChar (ZMod p) (0 * (0 + a)) = 0 := by simp
      have hv1 : quadraticChar (ZMod p) ((-a) * (-a + a)) = 0 := by simp
      have hv2 : quadraticChar (ZMod p) ((-(2 : ZMod p)⁻¹ * a) * (-(2 : ZMod p)⁻¹ * a + a)) = -1 := by
        have h2 : (2 : ZMod p) * ((2 : ZMod p)⁻¹ * a) = a := mul_inv_cancel_left₀ h2_ne a
        have h1 : (-(2 : ZMod p)⁻¹ * a) * (-(2 : ZMod p)⁻¹ * a + a) =
            (-1) * (((2 : ZMod p)⁻¹ * a) * ((2 : ZMod p)⁻¹ * a)) := by
          linear_combination -(-(2 : ZMod p)⁻¹ * a) * h2
        rw [h1, map_mul, hneg1_char, map_mul, ← sq,
          quadraticChar_sq_one (mul_ne_zero (inv_ne_zero h2_ne) ha0), mul_one]
      rw [hv0, zero_add] at hsplit1
      rw [hv1, zero_add] at hsplit2
      rw [hv2] at hsplit3
      dsimp only [Sa]; linarith
    let Spos := (Sa a).filter fun y => -quadraticChar (ZMod p) (y * (y + a)) = 1
    let Sneg := (Sa a).filter fun y => -quadraticChar (ZMod p) (y * (y + a)) ≠ 1
    have hdisj : Disjoint Spos Sneg := Finset.disjoint_filter.mpr fun _ _ h1 h2 => h2 h1
    have hunion : Spos ∪ Sneg = Sa a := Finset.filter_union_filter_not_eq _ _
    have hcard_sum : Spos.card + Sneg.card = 2 * (n - 1) := by
      rw [← Finset.card_union_of_disjoint hdisj, hunion, hSa_card]
    have hneg_val : ∀ y ∈ Sneg, quadraticChar (ZMod p) (y * (y + a)) = 1 := by
      intro y hy
      simp only [Sneg, Finset.mem_filter, Sa, Finset.mem_erase, mem_univ, and_true] at hy
      rcases hy with ⟨⟨_, hy_neg, hy0⟩, hne1⟩
      have hprod_ne : y * (y + a) ≠ 0 := mul_ne_zero hy0 (fun h => hy_neg (by linear_combination h))
      rcases hq_pm _ hprod_ne with h | h
      · exact h
      · exfalso; apply hne1; omega
    have hpos_val : ∀ y ∈ Spos, quadraticChar (ZMod p) (y * (y + a)) = -1 := by
      intro y hy
      simp only [Spos, Finset.mem_filter] at hy
      omega
    have hcard_diff : (Sneg.card : ℤ) - (Spos.card : ℤ) = 0 := by
      have h1 : ∑ y ∈ Spos ∪ Sneg, quadraticChar (ZMod p) (y * (y + a)) = 0 := by
        rw [hunion]; exact hsum_Sa
      rw [Finset.sum_union hdisj, Finset.sum_congr rfl hpos_val, Finset.sum_congr rfl hneg_val,
        Finset.sum_const, Finset.sum_const, nsmul_eq_mul, nsmul_eq_mul] at h1
      linarith
    have hcard_pos : Spos.card = n - 1 := by omega
    have hcard_neg : Sneg.card = n - 1 := by omega
    rw [← hunion, Finset.prod_union hdisj]
    have hp1 : ∏ y ∈ Spos, φ (-quadraticChar (ZMod p) (y * (y + a))) a =
        ‖1 - zpowZ (p := p) ζ a‖ ^ (n - 1) := by
      have hc : ∀ y ∈ Spos, φ (-quadraticChar (ZMod p) (y * (y + a))) a = ‖1 - zpowZ (p := p) ζ a‖ := by
        intro y hy; dsimp only [φ]; rw [if_pos (Finset.mem_filter.mp hy).2]
      rw [Finset.prod_congr rfl hc, Finset.prod_const, hcard_pos]
    have hp2 : ∏ y ∈ Sneg, φ (-quadraticChar (ZMod p) (y * (y + a))) a =
        ‖1 + zpowZ (p := p) ζ a‖ ^ (n - 1) := by
      have hc : ∀ y ∈ Sneg, φ (-quadraticChar (ZMod p) (y * (y + a))) a = ‖1 + zpowZ (p := p) ζ a‖ := by
        intro y hy; dsimp only [φ]; rw [if_neg (Finset.mem_filter.mp hy).2]
      rw [Finset.prod_congr rfl hc, Finset.prod_const, hcard_neg]
    rw [hp1, hp2, ← mul_pow, ← norm_mul]
    congr 1
    have hsq : (1 - zpowZ (p := p) ζ a) * (1 + zpowZ (p := p) ζ a) = 1 - zpowZ (p := p) ζ (2 * a) := by
      rw [show 2 * a = a + a by ring, zpowZ_add hζ.pow_eq_one]; ring
    rw [hsq]
  rw [Finset.prod_congr rfl hinner, Finset.prod_pow]
  have hreidx2 : ∏ a ∈ univ.erase (0 : ZMod p), ‖1 - zpowZ (p := p) ζ (2 * a)‖ =
      ∏ b ∈ univ.erase (0 : ZMod p), ‖1 - zpowZ (p := p) ζ b‖ := by
    refine Finset.prod_bij (fun a _ => 2 * a) ?_ ?_ ?_ ?_
    · intro a ha; exact Finset.mem_erase.mpr ⟨mul_ne_zero h2_ne (Finset.mem_erase.mp ha).1, mem_univ _⟩
    · intro a₁ _ a₂ _ h; exact mul_left_cancel₀ h2_ne h
    · intro b hb
      exact ⟨(2 : ZMod p)⁻¹ * b,
        Finset.mem_erase.mpr ⟨mul_ne_zero (inv_ne_zero h2_ne) (Finset.mem_erase.mp hb).1, mem_univ _⟩,
        mul_inv_cancel_left₀ h2_ne b⟩
    · intro _ _; rfl
  rw [hreidx2, ← norm_prod, prod_one_sub_zpowZ hζ, Complex.norm_natCast]

/-- Evaluation of the norm product:
    `∏_{r ≠ s ∈ 1..n} (‖t s + t r‖^2 * ‖1 - t r * t s‖^2) = p^(n - 1)`. -/
lemma norm_product_eq_pow {n : ℕ} (hn : 1 < n) (hp : (2 * n + 1).Prime) (hp4 : (2 * n + 1) % 4 = 3) :
    let p := 2 * n + 1
    let : Fact p.Prime := ⟨hp⟩
    let ζ : ℂ := Complex.exp (2 * Real.pi * Complex.I / p)
    let t : Fin (n + 1) → ℂ := fun r =>
      if r = 0 then 1 else (legendreSym p (r.1 : ℤ) : ℂ) * zpowZ (p := p) ζ (r.1 : ZMod p)
    ∏ r ∈ univ.erase (0 : Fin (n + 1)),
      ∏ s ∈ (univ.erase (0 : Fin (n + 1))).erase r,
        ‖t s + t r‖ ^ 2 * ‖1 - t r * t s‖ ^ 2 = (p : ℝ) ^ (n - 1) := by
  intro p _ ζ t
  have : NeZero p := ⟨hp.ne_zero⟩
  have hp_ne2 : p ≠ 2 := by omega
  have hζ : IsPrimitiveRoot ζ p := Complex.isPrimitiveRoot_exp p hp.ne_zero
  have hζ_norm : ‖ζ‖ = 1 := by
    have h1 : (2 * Real.pi * Complex.I / (p : ℂ)) = ((2 * Real.pi / p : ℝ) : ℂ) * Complex.I := by
      push_cast; ring
    rw [show ζ = Complex.exp (2 * Real.pi * Complex.I / p) from rfl, h1]
    exact Complex.norm_exp_ofReal_mul_I _
  have hzpow_norm : ∀ a : ZMod p, ‖zpowZ (p := p) ζ a‖ = 1 := fun a => by
    simp [zpowZ, norm_pow, hζ_norm]
  have h2_ne : (2 : ZMod p) ≠ 0 := by
    intro h
    have hdvd : p ∣ 2 := (ZMod.natCast_eq_zero_iff 2 p).mp (by simpa using h)
    have : p ≤ 2 := Nat.le_of_dvd (by omega) hdvd
    omega
  have hneg1_char : quadraticChar (ZMod p) (-1) = -1 := by
    have h1 := legendreSym.at_neg_one (p := p) hp_ne2
    unfold legendreSym at h1
    simp only [Int.cast_neg, Int.cast_one] at h1
    rw [h1]
    have hmod4 : (p : ZMod 4) = 3 := by
      have : (p : ZMod 4) = ((p % 4 : ℕ) : ZMod 4) := (ZMod.natCast_mod p 4).symm
      rw [this, hp4]; rfl
    rw [hmod4]; decide
  have hq_pm : ∀ a : ZMod p, a ≠ 0 → quadraticChar (ZMod p) a = 1 ∨ quadraticChar (ZMod p) a = -1 :=
    fun a ha => sq_eq_one_iff.mp (quadraticChar_sq_one ha)
  -- Define φ ε a = if ε = 1 then ‖1 - ζ^a‖ else ‖1 + ζ^a‖
  let φ : ℤ → ZMod p → ℝ := fun ε a =>
    if ε = 1 then ‖1 - zpowZ (p := p) ζ a‖ else ‖1 + zpowZ (p := p) ζ a‖
  have hφ_neg : ∀ ε a, φ ε (-a) = φ ε a := by
    intro ε a
    dsimp only [φ]
    split_ifs
    · have h1 : 1 - zpowZ (p := p) ζ (-a) = -zpowZ (p := p) ζ (-a) * (1 - zpowZ (p := p) ζ a) := by
        have hsub : -zpowZ (p := p) ζ (-a) * (1 - zpowZ (p := p) ζ a) =
            -zpowZ (p := p) ζ (-a) + zpowZ (p := p) ζ (-a) * zpowZ (p := p) ζ a := by ring
        rw [hsub, ← zpowZ_add hζ.pow_eq_one, neg_add_cancel, zpowZ_zero]; ring
      rw [h1, norm_mul, norm_neg, hzpow_norm, one_mul]
    · have h1 : 1 + zpowZ (p := p) ζ (-a) = zpowZ (p := p) ζ (-a) * (1 + zpowZ (p := p) ζ a) := by
        rw [mul_add, mul_one, ← zpowZ_add hζ.pow_eq_one, neg_add_cancel, zpowZ_zero, add_comm]
      rw [h1, norm_mul, hzpow_norm, one_mul]
  have hφ_pm : ∀ (ε : ℤ) (a : ZMod p), (ε = 1 ∨ ε = -1) →
      ‖1 - (ε : ℂ) * zpowZ (p := p) ζ a‖ = φ ε a := by
    intro ε a hε
    rcases hε with rfl | rfl <;> simp [φ]
  -- Relate ‖t s + t r‖^2 * ‖1 - t r * t s‖^2 to the 4 signed pairs (±r, ±s)
  have hpair : ∀ (r s : Fin (n + 1)), r ≠ 0 → s ≠ 0 → r ≠ s →
      let xr : ZMod p := (r.1 : ZMod p)
      let xs : ZMod p := (s.1 : ZMod p)
      ‖t s + t r‖ ^ 2 * ‖1 - t r * t s‖ ^ 2 =
        φ (-quadraticChar (ZMod p) (xr * xs)) (xr - xs) *
        φ (-quadraticChar (ZMod p) ((-xr) * (-xs))) ((-xr) - (-xs)) *
        φ (-quadraticChar (ZMod p) (xr * (-xs))) (xr - (-xs)) *
        φ (-quadraticChar (ZMod p) ((-xr) * xs)) ((-xr) - xs) := by
    intro r s hr0 hs0 hrs xr xs
    have hxr_ne : xr ≠ 0 := fun h => hr0 (Fin.ext (by
      have := congr_arg ZMod.val h; rwa [ZMod.val_natCast_of_lt (by omega), ZMod.val_zero] at this))
    have hxs_ne : xs ≠ 0 := fun h => hs0 (Fin.ext (by
      have := congr_arg ZMod.val h; rwa [ZMod.val_natCast_of_lt (by omega), ZMod.val_zero] at this))
    have hpm : quadraticChar (ZMod p) (xr * xs) = 1 ∨ quadraticChar (ZMod p) (xr * xs) = -1 :=
      hq_pm _ (mul_ne_zero hxr_ne hxs_ne)
    have hpm_neg : -quadraticChar (ZMod p) (xr * xs) = 1 ∨ -quadraticChar (ZMod p) (xr * xs) = -1 := by
      rcases hpm with h | h <;> [right; left] <;> omega
    have htr : t r = (quadraticChar (ZMod p) xr : ℂ) * zpowZ (p := p) ζ xr := by
      simp [t, hr0, xr, legendreSym]
    have hts : t s = (quadraticChar (ZMod p) xs : ℂ) * zpowZ (p := p) ζ xs := by
      simp [t, hs0, xs, legendreSym]
    have hnorm_sum : ‖t s + t r‖ = φ (-quadraticChar (ZMod p) (xr * xs)) (xr - xs) := by
      rw [htr, hts]
      have hfactor : (quadraticChar (ZMod p) xs : ℂ) * zpowZ (p := p) ζ xs +
          (quadraticChar (ZMod p) xr : ℂ) * zpowZ (p := p) ζ xr =
          ((quadraticChar (ZMod p) xs : ℂ) * zpowZ (p := p) ζ xs) *
            (1 - ((-quadraticChar (ZMod p) (xr * xs) : ℤ) : ℂ) * zpowZ (p := p) ζ (xr - xs)) := by
        have hsq : (quadraticChar (ZMod p) xs : ℂ) ^ 2 = 1 := by
          exact_mod_cast quadraticChar_sq_one hxs_ne
        have h1 : zpowZ (p := p) ζ xs * zpowZ (p := p) ζ (xr - xs) = zpowZ (p := p) ζ xr := by
          rw [← zpowZ_add hζ.pow_eq_one, add_sub_cancel]
        rw [Int.cast_neg, map_mul, Int.cast_mul]
        calc (quadraticChar (ZMod p) xs : ℂ) * zpowZ (p := p) ζ xs +
              (quadraticChar (ZMod p) xr : ℂ) * zpowZ (p := p) ζ xr
            = (quadraticChar (ZMod p) xs : ℂ) * zpowZ (p := p) ζ xs +
              (quadraticChar (ZMod p) xs : ℂ) ^ 2 *
                ((quadraticChar (ZMod p) xr : ℂ) * (zpowZ (p := p) ζ xs * zpowZ (p := p) ζ (xr - xs))) := by
              rw [hsq, one_mul, h1]
          _ = (quadraticChar (ZMod p) xs : ℂ) * zpowZ (p := p) ζ xs *
              (1 - -((quadraticChar (ZMod p) xr : ℂ) * (quadraticChar (ZMod p) xs : ℂ)) *
                zpowZ (p := p) ζ (xr - xs)) := by ring
      rw [hfactor, norm_mul, norm_mul, hzpow_norm, mul_one]
      have hqnorm : ‖(quadraticChar (ZMod p) xs : ℂ)‖ = 1 := by
        rcases hq_pm xs hxs_ne with h | h <;> simp [h]
      rw [hqnorm, one_mul, hφ_pm _ _ hpm_neg]
    have hnorm_prod : ‖1 - t r * t s‖ = φ (quadraticChar (ZMod p) (xr * xs)) (xr + xs) := by
      rw [htr, hts]
      have h1 : 1 - (quadraticChar (ZMod p) xr : ℂ) * zpowZ (p := p) ζ xr *
          ((quadraticChar (ZMod p) xs : ℂ) * zpowZ (p := p) ζ xs) =
          1 - (quadraticChar (ZMod p) (xr * xs) : ℂ) * zpowZ (p := p) ζ (xr + xs) := by
        rw [map_mul, Int.cast_mul, zpowZ_add hζ.pow_eq_one]; ring
      rw [h1, hφ_pm _ _ hpm]
    have hchi_neg1 : -quadraticChar (ZMod p) ((-xr) * (-xs)) = -quadraticChar (ZMod p) (xr * xs) := by
      rw [neg_mul_neg]
    have hchi_neg2 : -quadraticChar (ZMod p) (xr * (-xs)) = quadraticChar (ZMod p) (xr * xs) := by
      rw [mul_neg, show -(xr * xs) = (-1) * (xr * xs) by ring, map_mul, hneg1_char]; ring
    have hchi_neg3 : -quadraticChar (ZMod p) ((-xr) * xs) = quadraticChar (ZMod p) (xr * xs) := by
      rw [neg_mul, show -(xr * xs) = (-1) * (xr * xs) by ring, map_mul, hneg1_char]; ring
    rw [hnorm_sum, hnorm_prod, hchi_neg1, hchi_neg2, hchi_neg3,
      show (-xr) - (-xs) = -(xr - xs) by ring, hφ_neg,
      show xr - (-xs) = xr + xs by ring,
      show (-xr) - xs = -(xr + xs) by ring, hφ_neg]
    ring
  -- Define the set of valid pairs in ZMod p × ZMod p: x ≠ 0, y ≠ 0, x ≠ y, x ≠ -y
  let T : Finset (ZMod p × ZMod p) :=
    univ.filter fun q => q.1 ≠ 0 ∧ q.2 ≠ 0 ∧ q.1 ≠ q.2 ∧ q.1 ≠ -q.2
  -- Bijection between ((r, s) ∈ (1..n)^2, r ≠ s) × (Bool × Bool) and T
  have hprod_T :
      (∏ r ∈ univ.erase (0 : Fin (n + 1)),
        ∏ s ∈ (univ.erase (0 : Fin (n + 1))).erase r,
          ‖t s + t r‖ ^ 2 * ‖1 - t r * t s‖ ^ 2) =
      ∏ q ∈ T, φ (-quadraticChar (ZMod p) (q.1 * q.2)) (q.1 - q.2) := by
    let Pset : Finset (Fin (n + 1) × Fin (n + 1)) :=
      ((univ.erase (0 : Fin (n + 1))) ×ˢ (univ.erase (0 : Fin (n + 1)))).filter fun q => q.1 ≠ q.2
    have hPset_prod : ∀ f : Fin (n + 1) → Fin (n + 1) → ℝ,
        ∏ r ∈ univ.erase (0 : Fin (n + 1)), ∏ s ∈ (univ.erase (0 : Fin (n + 1))).erase r, f r s =
        ∏ q ∈ Pset, f q.1 q.2 := by
      intro f
      rw [Finset.prod_filter]
      rw [Finset.prod_product]
      refine Finset.prod_congr rfl fun r _ => ?_
      rw [← Finset.prod_filter]
      congr 1
      ext s
      simp [Finset.mem_erase, ne_comm, and_comm]
    have hlhs : (∏ r ∈ univ.erase (0 : Fin (n + 1)),
        ∏ s ∈ (univ.erase (0 : Fin (n + 1))).erase r,
          ‖t s + t r‖ ^ 2 * ‖1 - t r * t s‖ ^ 2) =
        ∏ q ∈ Pset ×ˢ (univ : Finset (Bool × Bool)),
          let r := q.1.1; let s := q.1.2
          let x : ZMod p := if q.2.1 then (r.1 : ZMod p) else -(r.1 : ZMod p)
          let y : ZMod p := if q.2.2 then (s.1 : ZMod p) else -(s.1 : ZMod p)
          φ (-quadraticChar (ZMod p) (x * y)) (x - y) := by
      rw [Finset.prod_product, hPset_prod]
      refine Finset.prod_congr rfl fun ⟨r, s⟩ hq => ?_
      simp only [Pset, Finset.mem_filter, Finset.mem_product, Finset.mem_erase, mem_univ, and_true] at hq
      rcases hq with ⟨⟨hr0, hs0⟩, hrs⟩
      rw [hpair r s hr0 hs0 hrs]
      have hbool : ∀ (f : Bool × Bool → ℝ),
          ∏ b : Bool × Bool, f b = f (true, true) * f (false, false) * f (true, false) * f (false, true) := by
        intro f; simp [Fintype.prod_prod_type]; ring
      rw [hbool]; dsimp
    rw [hlhs]
    -- Bijection (Pset ×ˢ Bool × Bool) → T
    refine Finset.prod_bij
      (fun q _ =>
        ((if q.2.1 then (q.1.1.1 : ZMod p) else -(q.1.1.1 : ZMod p)),
         (if q.2.2 then (q.1.2.1 : ZMod p) else -(q.1.2.1 : ZMod p)))) ?_ ?_ ?_ ?_
    · intro ⟨⟨r, s⟩, ⟨b1, b2⟩⟩ hq
      simp only [Finset.mem_product, Pset, Finset.mem_filter, Finset.mem_erase, mem_univ, and_true] at hq
      rcases hq with ⟨⟨hr0, hs0⟩, hrs⟩
      have hne0 : ∀ k : Fin (n + 1), k ≠ 0 → (k.1 : ZMod p) ≠ 0 := fun k hk h => hk (Fin.ext (by
        have := congr_arg ZMod.val h; rwa [ZMod.val_natCast_of_lt (by omega), ZMod.val_zero] at this))
      have hr_ne : (r.1 : ZMod p) ≠ 0 := hne0 r hr0
      have hs_ne : (s.1 : ZMod p) ≠ 0 := hne0 s hs0
      have hrs_ne : (r.1 : ZMod p) ≠ (s.1 : ZMod p) := fun h => hrs (Fin.ext (by
        have := congr_arg ZMod.val h
        rwa [ZMod.val_natCast_of_lt (by omega), ZMod.val_natCast_of_lt (by omega)] at this))
      have hrs_neg : (r.1 : ZMod p) ≠ -(s.1 : ZMod p) := by
        intro h
        have h1 : ((r.1 + s.1 : ℕ) : ZMod p) = 0 := by push_cast; linear_combination h
        have hr0' : r.1 ≠ 0 := fun h' => hr0 (Fin.ext h')
        have hs0' : s.1 ≠ 0 := fun h' => hs0 (Fin.ext h')
        have hval := congr_arg ZMod.val h1
        rw [ZMod.val_natCast_of_lt (by omega), ZMod.val_zero] at hval; omega
      have hrs_neg' : -(r.1 : ZMod p) ≠ (s.1 : ZMod p) := fun h => hrs_neg (by linear_combination -h)
      simp only [T, Finset.mem_filter, mem_univ, true_and]
      cases b1 <;> cases b2 <;> simp [hr_ne, hs_ne, hrs_ne, hrs_neg, hrs_neg']
    · intro ⟨⟨r1, s1⟩, ⟨b1, c1⟩⟩ hq1 ⟨⟨r2, s2⟩, ⟨b2, c2⟩⟩ hq2 heq
      simp only [Finset.mem_product, Pset, Finset.mem_filter, Finset.mem_erase, mem_univ, and_true] at hq1 hq2
      rcases hq1 with ⟨⟨hr1, hs1⟩, _⟩
      rcases hq2 with ⟨⟨hr2, hs2⟩, _⟩
      simp only [Prod.mk.injEq] at heq
      have hinj1 : ∀ (a b : Fin (n + 1)) (ba bb : Bool), a ≠ 0 → b ≠ 0 →
          (if ba then (a.1 : ZMod p) else -(a.1 : ZMod p)) =
          (if bb then (b.1 : ZMod p) else -(b.1 : ZMod p)) → a = b ∧ ba = bb := by
        intro a b ba bb ha hb h
        cases ba <;> cases bb
        · simp only [Bool.false_eq_true, ↓reduceIte, neg_inj] at h
          have hval := congr_arg ZMod.val h
          rw [ZMod.val_natCast_of_lt (by omega), ZMod.val_natCast_of_lt (by omega)] at hval
          exact ⟨Fin.ext hval, rfl⟩
        · simp only [Bool.false_eq_true, ↓reduceIte] at h
          have h1 : ((a.1 + b.1 : ℕ) : ZMod p) = 0 := by push_cast; linear_combination -h
          have ha' : a.1 ≠ 0 := fun h' => ha (Fin.ext h')
          have hb' : b.1 ≠ 0 := fun h' => hb (Fin.ext h')
          have hval := congr_arg ZMod.val h1
          rw [ZMod.val_natCast_of_lt (by omega), ZMod.val_zero] at hval; omega
        · simp only [Bool.false_eq_true, ↓reduceIte] at h
          have h1 : ((a.1 + b.1 : ℕ) : ZMod p) = 0 := by push_cast; linear_combination h
          have ha' : a.1 ≠ 0 := fun h' => ha (Fin.ext h')
          have hb' : b.1 ≠ 0 := fun h' => hb (Fin.ext h')
          have hval := congr_arg ZMod.val h1
          rw [ZMod.val_natCast_of_lt (by omega), ZMod.val_zero] at hval; omega
        · simp only [↓reduceIte] at h
          have hval := congr_arg ZMod.val h
          rw [ZMod.val_natCast_of_lt (by omega), ZMod.val_natCast_of_lt (by omega)] at hval
          exact ⟨Fin.ext hval, rfl⟩
      obtain ⟨hr_eq, hb_eq⟩ := hinj1 r1 r2 b1 b2 hr1 hr2 heq.1
      obtain ⟨hs_eq, hc_eq⟩ := hinj1 s1 s2 c1 c2 hs1 hs2 heq.2
      subst hr_eq; subst hs_eq; subst hb_eq; subst hc_eq; rfl
    · intro ⟨x, y⟩ hxy
      simp only [T, Finset.mem_filter, mem_univ, true_and] at hxy
      rcases hxy with ⟨hx0, hy0, hxy_ne, hxy_neg⟩
      have hdecomp : ∀ z : ZMod p, z ≠ 0 →
          ∃ (k : Fin (n + 1)) (b : Bool), k ≠ 0 ∧ (if b then (k.1 : ZMod p) else -(k.1 : ZMod p)) = z := by
        intro z hz0
        have hz_pos : 0 < z.val := Nat.pos_of_ne_zero fun h => hz0 ((ZMod.val_eq_zero z).mp h)
        by_cases hz : z.val ≤ n
        · refine ⟨⟨z.val, by omega⟩, true, ?_, by simp⟩
          intro h; have := congr_arg Fin.val h; dsimp at this; omega
        · have hnz_pos : 0 < (-z).val := Nat.pos_of_ne_zero fun h => neg_ne_zero.mpr hz0 ((ZMod.val_eq_zero (-z)).mp h)
          have hnz_val : (-z).val = p - z.val := by
            have hsum0 : ((z.val + (-z).val : ℕ) : ZMod p) = 0 := by push_cast; simp
            obtain ⟨q, hq⟩ := (ZMod.natCast_eq_zero_iff _ p).mp hsum0
            have hzlt : z.val < p := z.val_lt
            have hnzlt : (-z).val < p := (-z).val_lt
            have hq1 : q = 1 := by nlinarith
            rw [hq1, mul_one] at hq; omega
          refine ⟨⟨(-z).val, by omega⟩, false, ?_, by simp⟩
          intro h; have := congr_arg Fin.val h; dsimp at this; omega
      obtain ⟨r, b1, hr0, hrx⟩ := hdecomp x hx0
      obtain ⟨s, b2, hs0, hsy⟩ := hdecomp y hy0
      have hrs : r ≠ s := by
        intro h; subst h
        cases b1 <;> cases b2
        · exact hxy_ne (by rw [← hrx, ← hsy])
        · exact hxy_neg (by rw [← hrx, ← hsy]; simp)
        · exact hxy_neg (by rw [← hrx, ← hsy]; simp)
        · exact hxy_ne (by rw [← hrx, ← hsy])
      refine ⟨⟨⟨r, s⟩, ⟨b1, b2⟩⟩, ?_, by simp [hrx, hsy]⟩
      simp only [Finset.mem_product, Pset, Finset.mem_filter, Finset.mem_erase, mem_univ, and_true]
      exact ⟨⟨hr0, hs0⟩, hrs⟩
    · intro _ _; rfl
  rw [hprod_T]
  exact prod_T_eq_pow hn hp hp4 hζ

end NormProduct

end OMA.A372385Proof

open OMA.A372385Proof Matrix Finset in
theorem OMA.solution : type_of% @OMA.S_oeis_a372385.main := by
  intro n hn hp hp4
  unfold OMA.S_oeis_a372385.a
  set p := 2 * n + 1
  have : Fact p.Prime := ⟨hp⟩
  have hp_ne2 : p ≠ 2 := by omega
  have hn_odd : n % 2 = 1 := by omega
  have hjac_leg : ∀ a : ℤ, jacobiSym a p = legendreSym p a := by
    intro a
    unfold jacobiSym
    simp [Nat.primeFactorsList_prime hp]
  have hneg1 : legendreSym p (-1) = -1 := by
    rw [legendreSym.at_neg_one hp_ne2]
    have hmod4 : (p : ZMod 4) = 3 := by
      have : (p : ZMod 4) = ((p % 4 : ℕ) : ZMod 4) := (ZMod.natCast_mod p 4).symm
      rw [this, hp4]; rfl
    rw [hmod4]; decide
  -- Define M over ℤ and C_mat over ℂ
  let M : Matrix (Fin (n - 1)) (Fin (n - 1)) ℤ :=
    Matrix.of fun i j => jacobiSym ((i : ℤ) - (j : ℤ)) p
  have hM_skew : Mᵀ = -M := by
    ext i j
    simp only [Matrix.transpose_apply, Matrix.neg_apply, M, Matrix.of_apply, hjac_leg]
    rw [show (j : ℤ) - (i : ℤ) = (-1) * ((i : ℤ) - (j : ℤ)) by ring,
      legendreSym.mul, hneg1, neg_one_mul]
  -- 1. Show 0 ≤ M.det using det_nonneg_of_skew_symm over ℚ
  have hM_nonneg : 0 ≤ M.det := by
    have hQ : (M.map (Int.cast : ℤ → ℚ))ᵀ = -(M.map (Int.cast : ℤ → ℚ)) := by
      ext i j
      have := congr_fun (congr_fun hM_skew i) j
      simpa using congr_arg (Int.cast (R := ℚ)) this
    have hdetQ : 0 ≤ (M.map (Int.cast : ℤ → ℚ)).det := det_nonneg_of_skew_symm (n - 1) _ hQ
    have hmap : (M.map (Int.cast : ℤ → ℚ)).det = (M.det : ℚ) :=
      ((Int.castRingHom ℚ).map_det M).symm
    rw [hmap] at hdetQ
    exact_mod_cast hdetQ
  -- 2. Show (M.det : ℂ) ^ 2 = 1 using vsemirnov_main, norm_product_eq_pow, and det_minor_eq_det_mul_inv_sq
  let C_mat : Matrix (Fin (n + 1)) (Fin (n + 1)) ℂ :=
    Matrix.of fun i j => (legendreSym p ((j.1 : ℤ) - (i.1 : ℤ)) : ℂ)
  have hC_skew : C_matᵀ = -C_mat := by
    ext i j
    simp only [Matrix.transpose_apply, Matrix.neg_apply, C_mat, Matrix.of_apply]
    rw [show (i.1 : ℤ) - (j.1 : ℤ) = (-1) * ((j.1 : ℤ) - (i.1 : ℤ)) by ring,
      legendreSym.mul, hneg1]
    push_cast; ring
  obtain ⟨hC_unit, hC_inv_0n, hC_norm_eq⟩ := vsemirnov_main hn hp hp4
  have hprod_eq := norm_product_eq_pow hn hp hp4
  dsimp only at hC_norm_eq hprod_eq
  rw [hprod_eq] at hC_norm_eq
  have hp_pow_ne : (p : ℝ) ^ (n - 1) ≠ 0 := pow_ne_zero (n - 1) (Nat.cast_ne_zero.mpr hp.ne_zero)
  have hC_norm_sq : ‖C_mat.det‖ ^ 2 = 1 :=
    mul_right_cancel₀ hp_pow_ne (by rw [one_mul]; exact hC_norm_eq)
  -- Since C_mat is an integer matrix, ‖C_mat.det‖^2 = 1 implies C_mat.det^2 = 1!
  have hC_int : ∃ d : ℤ, C_mat.det = (d : ℂ) := by
    let C_int : Matrix (Fin (n + 1)) (Fin (n + 1)) ℤ :=
      Matrix.of fun i j => legendreSym p ((j.1 : ℤ) - (i.1 : ℤ))
    refine ⟨C_int.det, ?_⟩
    exact ((Int.castRingHom ℂ).map_det C_int).symm
  obtain ⟨dC, hdC⟩ := hC_int
  have hdC_sq : C_mat.det ^ 2 = 1 := by
    rw [hdC] at hC_norm_sq ⊢
    have h1 : (dC : ℝ) ^ 2 = 1 := by
      simpa [Complex.norm_intCast, sq_abs] using hC_norm_sq
    have h2 : dC ^ 2 = 1 := by exact_mod_cast h1
    exact_mod_cast h2
  -- Relate M to the principal minor of C_mat
  have hminor := det_minor_eq_det_mul_inv_sq hn hn_odd C_mat hC_skew hC_unit
  have hsub_eq : C_mat.submatrix (fun i : Fin (n - 1) => ⟨i.1 + 1, by omega⟩)
                                 (fun j : Fin (n - 1) => ⟨j.1 + 1, by omega⟩) =
      -(M.map (Int.cast : ℤ → ℂ)) := by
    ext i j
    simp only [Matrix.submatrix_apply, Matrix.neg_apply, Matrix.map_apply, C_mat, M, Matrix.of_apply,
      hjac_leg]
    rw [show ((j.1 + 1 : ℕ) : ℤ) - ((i.1 + 1 : ℕ) : ℤ) = (-1) * ((i.1 : ℤ) - (j.1 : ℤ)) by push_cast; ring,
      legendreSym.mul, hneg1]
    push_cast; ring
  have hM_det_eq : (M.det : ℂ) = C_mat.det * (C_mat⁻¹ ⟨0, by omega⟩ ⟨n, by omega⟩) ^ 2 := by
    rw [← hminor, hsub_eq, Matrix.det_neg, Fintype.card_fin]
    have heven : Even (n - 1) := Nat.even_iff.mpr (by omega)
    rw [heven.neg_one_pow, one_mul]
    exact ((Int.castRingHom ℂ).map_det M)
  have hleg2_sq : (legendreSym p 2 : ℂ) ^ 2 = 1 := by
    have h2_ne : (2 : ZMod p) ≠ 0 := by
      intro h
      have hdvd : p ∣ 2 := (ZMod.natCast_eq_zero_iff 2 p).mp (by simpa using h)
      have : p ≤ 2 := Nat.le_of_dvd (by omega) hdvd
      omega
    unfold legendreSym
    exact_mod_cast (by simpa using quadraticChar_sq_one h2_ne :
      quadraticChar (ZMod p) ((2 : ℤ) : ZMod p) ^ 2 = 1)
  have hM_det_sq_C : (M.det : ℂ) ^ 2 = 1 := by
    rw [hM_det_eq, hC_inv_0n, hleg2_sq, mul_one, hdC_sq]
  have hM_det_sq : M.det ^ 2 = 1 := by exact_mod_cast hM_det_sq_C
  nlinarith
