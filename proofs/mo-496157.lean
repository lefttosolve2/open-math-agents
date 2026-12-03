import OMAStatements.S_mo_496157
import Mathlib

-- Disproof of pending statement mo-496157 (pull request 129041), faithful to MO 496157.
-- Counterexample: K = Q(cos(2*pi/7)) = AdjoinRoot (X^3 + X^2 - 2*X - 1 : Q[X]) (lifted to Type u).
-- 1. P(X) = X^3 + X^2 - 2*X - 1 is irreducible mod 3 (no roots in F_3), hence over Z and Q.
-- 2. K is a degree-3 Galois (cyclic cubic) number field: P splits in K with roots
--    alpha, alpha^2 - 2, -alpha^2 - alpha + 1.
-- 3. O_K = Z[alpha]: the trace matrix of 1, alpha, alpha^2 has determinant 49 and adjugate
--    divisible by 7, so 7*q_i in Z; reducing mod 7 and taking the norm shows 343 | N(r),
--    which forces r = (0, 0, 0).
-- 4. For every a, b in Z, cubic a b ![0, 1, -1] = 9 * (a^2 - a*b + b^2) * b is divisible by 3.
--    Yet N(x0 + x1*alpha + x2*alpha^2) = 0 (mod 3) iff 3 | x0, x1, x2.
--    For x = T.symm ![0, 1, -1], 3 divides all entries of x, hence 3 | (T x) 1 = 1, contradiction.

namespace Mo496157Disproof

open Polynomial
open scoped NumberField

noncomputable def Pℤ : ℤ[X] := X ^ 3 + X ^ 2 - C 2 * X - C 1
noncomputable def Pℚ : ℚ[X] := X ^ 3 + X ^ 2 - C 2 * X - C 1
noncomputable def P3 : (ZMod 3)[X] := X ^ 3 + X ^ 2 - C 2 * X - C 1

lemma Pℤ_eq : Pℤ = X ^ 3 + (X ^ 2 - C 2 * X - C 1) := by unfold Pℤ; ring
lemma Pℚ_eq : Pℚ = X ^ 3 + (X ^ 2 - C 2 * X - C 1) := by unfold Pℚ; ring
lemma P3_eq : P3 = X ^ 3 + (X ^ 2 - C 2 * X - C 1) := by unfold P3; ring

lemma deg_tail_lt {R : Type*} [CommRing R] [Nontrivial R] :
    (X ^ 2 - C (2 : R) * X - C (1 : R) : R[X]).degree < (3 : WithBot ℕ) := by
  have h1 : (X ^ 2 : R[X]).degree ≤ 2 := degree_X_pow_le 2
  have h2 : (C (2 : R) * X : R[X]).degree ≤ 1 := by
    calc (C (2 : R) * X : R[X]).degree ≤ (C (2 : R) : R[X]).degree + (X : R[X]).degree :=
          degree_mul_le _ _
      _ ≤ 0 + 1 := add_le_add degree_C_le (by simp)
      _ = 1 := by norm_num
  have h3 : (C (1 : R) : R[X]).degree ≤ 0 := degree_C_le
  have h12 : (X ^ 2 - C (2 : R) * X : R[X]).degree ≤ 2 := by
    calc (X ^ 2 - C (2 : R) * X : R[X]).degree
        ≤ max (X ^ 2 : R[X]).degree (C (2 : R) * X : R[X]).degree := degree_sub_le _ _
      _ ≤ max 2 1 := max_le_max h1 h2
      _ = 2 := by decide
  calc (X ^ 2 - C (2 : R) * X - C (1 : R) : R[X]).degree
      ≤ max (X ^ 2 - C (2 : R) * X : R[X]).degree (C (1 : R) : R[X]).degree := degree_sub_le _ _
    _ ≤ max 2 0 := max_le_max h12 h3
    _ < 3 := by decide

lemma Pℤ_monic : Pℤ.Monic := by
  rw [Pℤ_eq]
  have h : (X ^ 2 - C (2 : ℤ) * X - C (1 : ℤ) : ℤ[X]).degree < (X ^ 3 : ℤ[X]).degree := by
    simpa [degree_X_pow] using (deg_tail_lt (R := ℤ))
  exact (monic_X_pow 3).add_of_left h

lemma Pℚ_monic : Pℚ.Monic := by
  rw [Pℚ_eq]
  have h : (X ^ 2 - C (2 : ℚ) * X - C (1 : ℚ) : ℚ[X]).degree < (X ^ 3 : ℚ[X]).degree := by
    simpa [degree_X_pow] using (deg_tail_lt (R := ℚ))
  exact (monic_X_pow 3).add_of_left h

lemma P3_monic : P3.Monic := by
  rw [P3_eq]
  have h : (X ^ 2 - C (2 : ZMod 3) * X - C (1 : ZMod 3) : (ZMod 3)[X]).degree <
      (X ^ 3 : (ZMod 3)[X]).degree := by
    simpa [degree_X_pow] using (deg_tail_lt (R := ZMod 3))
  exact (monic_X_pow 3).add_of_left h

lemma Pℤ_natDegree : Pℤ.natDegree = 3 := by
  rw [Pℤ_eq, natDegree_add_eq_left_of_degree_lt]
  · simp
  · simpa [degree_X_pow] using (deg_tail_lt (R := ℤ))

lemma Pℚ_natDegree : Pℚ.natDegree = 3 := by
  rw [Pℚ_eq, natDegree_add_eq_left_of_degree_lt]
  · simp
  · simpa [degree_X_pow] using (deg_tail_lt (R := ℚ))

lemma P3_natDegree : P3.natDegree = 3 := by
  rw [P3_eq, natDegree_add_eq_left_of_degree_lt]
  · simp
  · simpa [degree_X_pow] using (deg_tail_lt (R := ZMod 3))

lemma Pℚ_ne_zero : Pℚ ≠ 0 := Pℚ_monic.ne_zero

lemma Pℤ_map_rat : Pℤ.map (Int.castRingHom ℚ) = Pℚ := by
  simp only [Pℤ, Pℚ, Polynomial.map_sub, Polynomial.map_add, Polynomial.map_mul,
    Polynomial.map_pow, Polynomial.map_X, Polynomial.map_C]
  simp

lemma Pℤ_map_zmod3 : Pℤ.map (Int.castRingHom (ZMod 3)) = P3 := by
  simp only [Pℤ, P3, Polynomial.map_sub, Polynomial.map_add, Polynomial.map_mul,
    Polynomial.map_pow, Polynomial.map_X, Polynomial.map_C]
  simp

lemma P3_eval_ne_zero (r : ZMod 3) : P3.eval r ≠ 0 := by
  have hev : P3.eval r = r ^ 3 + r ^ 2 - 2 * r - 1 := by
    simp [P3]
  rw [hev]
  clear hev
  revert r
  decide

lemma irreducible_P3 : Irreducible P3 := by
  haveI : Fact (Nat.Prime 3) := ⟨by decide⟩
  refine ⟨?_, ?_⟩
  · intro hu
    have hd := Polynomial.natDegree_eq_zero_of_isUnit hu
    rw [P3_natDegree] at hd
    omega
  · intro f g hfg
    by_contra hnu
    push Not at hnu
    rcases hnu with ⟨hnf, hng⟩
    have hf0 : f ≠ 0 := by
      intro h0; rw [h0, zero_mul] at hfg; exact P3_monic.ne_zero hfg
    have hg0 : g ≠ 0 := by
      intro h0; rw [h0, mul_zero] at hfg; exact P3_monic.ne_zero hfg
    have hfd : 1 ≤ f.natDegree := by
      by_contra h0
      have hd0 : f.natDegree = 0 := by omega
      have hfc : f = C (f.coeff 0) := Polynomial.eq_C_of_natDegree_eq_zero hd0
      have hc0 : f.coeff 0 ≠ 0 := by intro hc; apply hf0; rw [hfc, hc, map_zero]
      exact hnf (by rw [hfc]; exact isUnit_C.mpr (isUnit_iff_ne_zero.mpr hc0))
    have hgd : 1 ≤ g.natDegree := by
      by_contra h0
      have hd0 : g.natDegree = 0 := by omega
      have hgc : g = C (g.coeff 0) := Polynomial.eq_C_of_natDegree_eq_zero hd0
      have hc0 : g.coeff 0 ≠ 0 := by intro hc; apply hg0; rw [hgc, hc, map_zero]
      exact hng (by rw [hgc]; exact isUnit_C.mpr (isUnit_iff_ne_zero.mpr hc0))
    have hsum : f.natDegree + g.natDegree = 3 := by
      rw [← Polynomial.natDegree_mul hf0 hg0, ← hfg, P3_natDegree]
    have hno_deg1 : ∀ u v : (ZMod 3)[X], P3 = u * v → u.natDegree ≠ 1 := by
      intro u v huv hu1
      have hu0 : u ≠ 0 := by intro h0; rw [h0, zero_mul] at huv; exact P3_monic.ne_zero huv
      have hlu : u.leadingCoeff ≠ 0 := Polynomial.leadingCoeff_ne_zero.mpr hu0
      let r : ZMod 3 := -(u.coeff 0) / u.leadingCoeff
      have hur : u.eval r = 0 := by
        have hu_eq : u = C (u.coeff 1) * X + C (u.coeff 0) := by
          ext k
          simp only [Polynomial.coeff_add, Polynomial.coeff_C_mul, Polynomial.coeff_C,
            Polynomial.coeff_X]
          by_cases hk0 : k = 0
          · subst hk0; simp
          · by_cases hk1 : k = 1
            · subst hk1; simp
            · have hgt : u.natDegree < k := by omega
              rw [Polynomial.coeff_eq_zero_of_natDegree_lt hgt]
              simp [hk0, Ne.symm hk1]
        have hlc : u.leadingCoeff = u.coeff 1 := by
          rw [Polynomial.leadingCoeff, hu1]
        rw [hu_eq]
        simp only [eval_add, eval_mul, eval_C, eval_X, r, hlc]
        rw [hlc] at hlu
        field_simp [hlu]
        ring
      have hroot : P3.eval r = 0 := by rw [huv, eval_mul, hur, zero_mul]
      exact P3_eval_ne_zero r hroot
    have hf1 : f.natDegree ≠ 1 := hno_deg1 f g hfg
    have hg1 : g.natDegree ≠ 1 := hno_deg1 g f (by rw [mul_comm, hfg])
    omega

lemma irreducible_Pℤ : Irreducible Pℤ := by
  haveI : Fact (Nat.Prime 3) := ⟨by decide⟩
  refine ⟨?_, ?_⟩
  · intro hu
    have hd := Polynomial.natDegree_eq_zero_of_isUnit hu
    rw [Pℤ_natDegree] at hd
    omega
  · intro f g hfg
    have hlc : f.leadingCoeff * g.leadingCoeff = 1 := by
      have := congrArg Polynomial.leadingCoeff hfg
      rw [Polynomial.leadingCoeff_mul, Pℤ_monic.leadingCoeff] at this
      exact this.symm
    have hflc_u : IsUnit f.leadingCoeff := isUnit_iff_exists_inv.mpr ⟨g.leadingCoeff, hlc⟩
    have hglc_u : IsUnit g.leadingCoeff :=
      isUnit_iff_exists_inv.mpr ⟨f.leadingCoeff, by rw [mul_comm]; exact hlc⟩
    have hflc3 : (Int.castRingHom (ZMod 3)) f.leadingCoeff ≠ 0 := by
      intro h0
      have h3 := (ZMod.intCast_zmod_eq_zero_iff_dvd f.leadingCoeff 3).mp (by simpa using h0)
      rcases Int.isUnit_iff.mp hflc_u with h1 | hm1
      · rw [h1] at h3; norm_num at h3
      · rw [hm1] at h3; norm_num at h3
    have hglc3 : (Int.castRingHom (ZMod 3)) g.leadingCoeff ≠ 0 := by
      intro h0
      have h3 := (ZMod.intCast_zmod_eq_zero_iff_dvd g.leadingCoeff 3).mp (by simpa using h0)
      rcases Int.isUnit_iff.mp hglc_u with h1 | hm1
      · rw [h1] at h3; norm_num at h3
      · rw [hm1] at h3; norm_num at h3
    have hfdeg : (f.map (Int.castRingHom (ZMod 3))).natDegree = f.natDegree :=
      le_antisymm Polynomial.natDegree_map_le
        (Polynomial.le_natDegree_of_ne_zero (by rw [Polynomial.coeff_map]; exact hflc3))
    have hgdeg : (g.map (Int.castRingHom (ZMod 3))).natDegree = g.natDegree :=
      le_antisymm Polynomial.natDegree_map_le
        (Polynomial.le_natDegree_of_ne_zero (by rw [Polynomial.coeff_map]; exact hglc3))
    have hfac3 : P3 = f.map (Int.castRingHom (ZMod 3)) * g.map (Int.castRingHom (ZMod 3)) := by
      rw [← Pℤ_map_zmod3, hfg, Polynomial.map_mul]
    rcases irreducible_P3.isUnit_or_isUnit hfac3 with hu | hu
    · left
      have hd0 : f.natDegree = 0 := by
        rw [← hfdeg]; exact Polynomial.natDegree_eq_zero_of_isUnit hu
      have hfeq : f = C f.leadingCoeff := by
        rw [Polynomial.leadingCoeff, hd0]
        exact Polynomial.eq_C_of_natDegree_eq_zero hd0
      rw [hfeq]
      exact isUnit_C.mpr hflc_u
    · right
      have hd0 : g.natDegree = 0 := by
        rw [← hgdeg]; exact Polynomial.natDegree_eq_zero_of_isUnit hu
      have hgeq : g = C g.leadingCoeff := by
        rw [Polynomial.leadingCoeff, hd0]
        exact Polynomial.eq_C_of_natDegree_eq_zero hd0
      rw [hgeq]
      exact isUnit_C.mpr hglc_u

lemma irreducible_Pℚ : Irreducible Pℚ := by
  rw [← Pℤ_map_rat]
  exact (Polynomial.IsPrimitive.irreducible_iff_irreducible_map_fraction_map
    Pℤ_monic.isPrimitive).mp irreducible_Pℤ

-- Base field K0 = AdjoinRoot Pℚ
abbrev K0 := AdjoinRoot Pℚ

instance : Fact (Irreducible Pℚ) := ⟨irreducible_Pℚ⟩

noncomputable def α : K0 := AdjoinRoot.root Pℚ

lemma aeval_α_Pℚ : Polynomial.aeval α Pℚ = 0 := by
  rw [Polynomial.aeval_def]
  exact AdjoinRoot.eval₂_root Pℚ

lemma α_pow_three : α ^ 3 = -α ^ 2 + 2 * α + 1 := by
  have h : Polynomial.aeval α Pℚ = 0 := aeval_α_Pℚ
  simp only [Pℚ, map_sub, map_add, map_mul, map_pow, aeval_X, map_ofNat, map_one] at h
  linear_combination h

lemma α_pow_four : α ^ 4 = 3 * α ^ 2 - α - 1 := by
  have h3 := α_pow_three
  calc α ^ 4 = α * α ^ 3 := by ring
    _ = α * (-α ^ 2 + 2 * α + 1) := by rw [h3]
    _ = -α ^ 3 + 2 * α ^ 2 + α := by ring
    _ = -(-α ^ 2 + 2 * α + 1) + 2 * α ^ 2 + α := by rw [h3]
    _ = 3 * α ^ 2 - α - 1 := by ring

noncomputable def pb : PowerBasis ℚ K0 := AdjoinRoot.powerBasis Pℚ_ne_zero

lemma pb_dim : pb.dim = 3 := by
  change Pℚ.natDegree = 3
  exact Pℚ_natDegree

noncomputable def b3 : Module.Basis (Fin 3) ℚ K0 :=
  pb.basis.reindex (finCongr pb_dim)

lemma b3_apply (i : Fin 3) : b3 i = α ^ (i : ℕ) := by
  simp [b3, pb, α]
  rfl

instance : FiniteDimensional ℚ K0 := Module.Finite.of_basis pb.basis

instance : CharZero K0 := charZero_of_injective_algebraMap (algebraMap ℚ K0).injective

instance : NumberField K0 := ⟨⟩

lemma finrank_K0 : Module.finrank ℚ K0 = 3 := by
  rw [Module.finrank_eq_card_basis b3]
  simp

noncomputable def mkK (q0 q1 q2 : ℚ) : K0 :=
  algebraMap ℚ K0 q0 + algebraMap ℚ K0 q1 * α + algebraMap ℚ K0 q2 * α ^ 2

lemma mkK_eq_sum (q0 q1 q2 : ℚ) :
    mkK q0 q1 q2 = q0 • b3 0 + q1 • b3 1 + q2 • b3 2 := by
  simp [mkK, b3_apply, Algebra.smul_def]

lemma b3_repr_mkK (q0 q1 q2 : ℚ) :
    b3.repr (mkK q0 q1 q2) 0 = q0 ∧
    b3.repr (mkK q0 q1 q2) 1 = q1 ∧
    b3.repr (mkK q0 q1 q2) 2 = q2 := by
  rw [mkK_eq_sum]
  simp [map_add, map_smul, b3.repr_self, Finsupp.single_apply]

lemma mkK_injective {a0 a1 a2 b0 b1 b2 : ℚ}
    (h : mkK a0 a1 a2 = mkK b0 b1 b2) :
    a0 = b0 ∧ a1 = b1 ∧ a2 = b2 := by
  have ha := b3_repr_mkK a0 a1 a2
  have hb := b3_repr_mkK b0 b1 b2
  exact ⟨by rw [← ha.1, h, hb.1], by rw [← ha.2.1, h, hb.2.1], by rw [← ha.2.2, h, hb.2.2]⟩

lemma eq_mkK_repr (x : K0) :
    x = mkK (b3.repr x 0) (b3.repr x 1) (b3.repr x 2) := by
  have h := (b3.sum_repr x).symm
  rw [Fin.sum_univ_three] at h
  rw [mkK_eq_sum]
  exact h

-- Splitting field and Galois property for K0
lemma Pℚ_map_factor :
    Pℚ.map (algebraMap ℚ K0) =
      (X - C α) * (X - C (α ^ 2 - 2)) * (X - C (-α ^ 2 - α + 1)) := by
  have hP : Pℚ.map (algebraMap ℚ K0) = X ^ 3 + X ^ 2 - 2 * X - 1 := by
    simp [Pℚ, map_ofNat]
  rw [hP]
  have hsum : α + (α ^ 2 - 2) + (-α ^ 2 - α + 1) = -1 := by ring
  have hpair : α * (α ^ 2 - 2) + α * (-α ^ 2 - α + 1) + (α ^ 2 - 2) * (-α ^ 2 - α + 1) = -2 := by
    linear_combination -α_pow_four - α_pow_three
  have hprod : α * (α ^ 2 - 2) * (-α ^ 2 - α + 1) = 1 := by
    linear_combination (-α - 1) * α_pow_four
  have hexp : (X - C α) * (X - C (α ^ 2 - 2)) * (X - C (-α ^ 2 - α + 1)) =
      X ^ 3 - C (α + (α ^ 2 - 2) + (-α ^ 2 - α + 1)) * X ^ 2 +
      C (α * (α ^ 2 - 2) + α * (-α ^ 2 - α + 1) + (α ^ 2 - 2) * (-α ^ 2 - α + 1)) * X -
      C (α * (α ^ 2 - 2) * (-α ^ 2 - α + 1)) := by
    simp only [map_add, map_mul]
    ring
  rw [hexp, hsum, hpair, hprod]
  simp only [map_neg, map_one, map_ofNat]
  ring

instance : Polynomial.IsSplittingField ℚ K0 Pℚ := by
  refine Polynomial.IsSplittingField.mk ?_ ?_
  · rw [Pℚ_map_factor]
    exact ((Polynomial.Splits.X_sub_C α).mul (Polynomial.Splits.X_sub_C (α ^ 2 - 2))).mul
      (Polynomial.Splits.X_sub_C (-α ^ 2 - α + 1))
  · rw [eq_top_iff]
    intro x _
    have hα_mem : α ∈ Algebra.adjoin ℚ (Pℚ.rootSet K0) :=
      Algebra.subset_adjoin (Polynomial.mem_rootSet.mpr ⟨Pℚ_ne_zero, aeval_α_Pℚ⟩)
    rw [eq_mkK_repr x]
    unfold mkK
    exact add_mem (add_mem (Subalgebra.algebraMap_mem _ _)
      (mul_mem (Subalgebra.algebraMap_mem _ _) hα_mem))
      (mul_mem (Subalgebra.algebraMap_mem _ _) (pow_mem hα_mem 2))

instance : Normal ℚ K0 := Normal.of_isSplittingField Pℚ

instance : IsGalois ℚ K0 := IsGalois.mk

-- Multiplication matrix, trace, norm on K0
def lmulMat (q0 q1 q2 : ℚ) : Matrix (Fin 3) (Fin 3) ℚ :=
  ![![q0, q2, q1 - q2],
    ![q1, q0 + 2 * q2, 2 * q1 - q2],
    ![q2, q1 - q2, q0 - q1 + 3 * q2]]

lemma leftMulMatrix_mkK (q0 q1 q2 : ℚ) :
    Algebra.leftMulMatrix b3 (mkK q0 q1 q2) = lmulMat q0 q1 q2 := by
  ext i j
  rw [Algebra.leftMulMatrix_eq_repr_mul]
  have hb0 : b3 0 = 1 := by rw [b3_apply]; simp
  have hb1 : b3 1 = α := by rw [b3_apply]; simp
  have hb2 : b3 2 = α ^ 2 := by rw [b3_apply]; rfl
  have hα3 := α_pow_three
  have hα4 := α_pow_four
  fin_cases j
  · change b3.repr (mkK q0 q1 q2 * b3 0) i = lmulMat q0 q1 q2 i 0
    have hmul : mkK q0 q1 q2 * b3 0 = mkK q0 q1 q2 := by rw [hb0, mul_one]
    rw [hmul]
    have hr := b3_repr_mkK q0 q1 q2
    fin_cases i <;> simp [lmulMat, hr]
  · change b3.repr (mkK q0 q1 q2 * b3 1) i = lmulMat q0 q1 q2 i 1
    have hmul : mkK q0 q1 q2 * b3 1 = mkK q2 (q0 + 2 * q2) (q1 - q2) := by
      rw [hb1]; simp only [mkK, map_add, map_sub, map_mul, map_ofNat]
      linear_combination algebraMap ℚ K0 q2 * hα3
    rw [hmul]
    have hr := b3_repr_mkK q2 (q0 + 2 * q2) (q1 - q2)
    fin_cases i <;> simp [lmulMat, hr]
  · change b3.repr (mkK q0 q1 q2 * b3 2) i = lmulMat q0 q1 q2 i 2
    have hmul : mkK q0 q1 q2 * b3 2 = mkK (q1 - q2) (2 * q1 - q2) (q0 - q1 + 3 * q2) := by
      rw [hb2]; simp only [mkK, map_add, map_sub, map_mul, map_ofNat]
      linear_combination algebraMap ℚ K0 q1 * hα3 + algebraMap ℚ K0 q2 * hα4
    rw [hmul]
    have hr := b3_repr_mkK (q1 - q2) (2 * q1 - q2) (q0 - q1 + 3 * q2)
    fin_cases i <;> simp [lmulMat, hr]

lemma trace_mkK (q0 q1 q2 : ℚ) :
    Algebra.trace ℚ K0 (mkK q0 q1 q2) = 3 * q0 - q1 + 5 * q2 := by
  rw [Algebra.trace_eq_matrix_trace b3, leftMulMatrix_mkK]
  simp [Matrix.trace, Matrix.diag, Fin.sum_univ_three, lmulMat]
  ring

def normPolyZ (a b c : ℤ) : ℤ :=
  a ^ 3 - a ^ 2 * b + 5 * a ^ 2 * c - 2 * a * b ^ 2 - a * b * c +
  6 * a * c ^ 2 + b ^ 3 - b ^ 2 * c - 2 * b * c ^ 2 + c ^ 3

lemma norm_mkK (q0 q1 q2 : ℚ) :
    Algebra.norm ℚ (mkK q0 q1 q2) =
      q0 ^ 3 - q0 ^ 2 * q1 + 5 * q0 ^ 2 * q2 - 2 * q0 * q1 ^ 2 - q0 * q1 * q2 +
      6 * q0 * q2 ^ 2 + q1 ^ 3 - q1 ^ 2 * q2 - 2 * q1 * q2 ^ 2 + q2 ^ 3 := by
  rw [Algebra.norm_eq_matrix_det b3, leftMulMatrix_mkK, Matrix.det_fin_three]
  simp [lmulMat]
  ring

lemma isIntegral_α : IsIntegral ℤ α := by
  refine ⟨Pℤ, Pℤ_monic, ?_⟩
  have h3 := α_pow_three
  simp only [Pℤ, eval₂_sub, eval₂_add, eval₂_mul, eval₂_pow, eval₂_X, eval₂_C,
    eval₂_ofNat, eval₂_one, eq_intCast, Int.cast_ofNat, Int.cast_one]
  linear_combination h3

lemma isIntegral_mkK_int (a b c : ℤ) : IsIntegral ℤ (mkK a b c) := by
  unfold mkK
  have h0 : IsIntegral ℤ (algebraMap ℚ K0 (a : ℚ)) := by
    simpa using (isIntegral_algebraMap (x := a) (R := ℤ) (A := K0))
  have h1 : IsIntegral ℤ (algebraMap ℚ K0 (b : ℚ)) := by
    simpa using (isIntegral_algebraMap (x := b) (R := ℤ) (A := K0))
  have h2 : IsIntegral ℤ (algebraMap ℚ K0 (c : ℚ)) := by
    simpa using (isIntegral_algebraMap (x := c) (R := ℤ) (A := K0))
  exact (h0.add (h1.mul isIntegral_α)).add (h2.mul (isIntegral_α.pow 2))

lemma trace_mem_int {x : K0} (hx : IsIntegral ℤ x) :
    ∃ n : ℤ, (n : ℚ) = Algebra.trace ℚ K0 x :=
  IsIntegrallyClosed.isIntegral_iff.mp (Algebra.isIntegral_trace hx)

lemma norm_mem_int {x : K0} (hx : IsIntegral ℤ x) :
    ∃ n : ℤ, (n : ℚ) = Algebra.norm ℚ x :=
  IsIntegrallyClosed.isIntegral_iff.mp (Algebra.isIntegral_norm ℚ hx)

lemma normPolyZ_mod_343_fin7 :
    ∀ a b c : Fin 7, normPolyZ a.val b.val c.val % 343 = 0 →
      a.val = 0 ∧ b.val = 0 ∧ c.val = 0 := by
  decide

lemma exists_int_coords_of_isIntegral {x : K0} (hx : IsIntegral ℤ x) :
    ∃ a b c : ℤ, x = mkK a b c := by
  set q0 := b3.repr x 0
  set q1 := b3.repr x 1
  set q2 := b3.repr x 2
  have hx_eq : x = mkK q0 q1 q2 := eq_mkK_repr x
  have hα3 := α_pow_three
  have hα4 := α_pow_four
  obtain ⟨t0, ht0⟩ := trace_mem_int hx
  rw [hx_eq, trace_mkK] at ht0
  have hx1 : x * α = mkK q2 (q0 + 2 * q2) (q1 - q2) := by
    rw [hx_eq]; simp only [mkK, map_add, map_sub, map_mul, map_ofNat]
    linear_combination algebraMap ℚ K0 q2 * hα3
  obtain ⟨t1, ht1⟩ := trace_mem_int (hx.mul isIntegral_α)
  rw [hx1, trace_mkK] at ht1
  have hx2 : x * α ^ 2 = mkK (q1 - q2) (2 * q1 - q2) (q0 - q1 + 3 * q2) := by
    rw [hx_eq]; simp only [mkK, map_add, map_sub, map_mul, map_ofNat]
    linear_combination algebraMap ℚ K0 q1 * hα3 + algebraMap ℚ K0 q2 * hα4
  obtain ⟨t2, ht2⟩ := trace_mem_int (hx.mul (isIntegral_α.pow 2))
  rw [hx2, trace_mkK] at ht2
  let A : ℤ := 7 * t0 - t1 - 3 * t2
  let B : ℤ := -t0 + 2 * t1 + t2
  let C : ℤ := -3 * t0 + t1 + 2 * t2
  have hq0 : q0 = (A : ℚ) / 7 := by push_cast [A]; linarith
  have hq1 : q1 = (B : ℚ) / 7 := by push_cast [B]; linarith
  have hq2 : q2 = (C : ℚ) / 7 := by push_cast [C]; linarith
  let qA : ℤ := A / 7
  let qB : ℤ := B / 7
  let qC : ℤ := C / 7
  let rA : ℤ := A % 7
  let rB : ℤ := B % 7
  let rC : ℤ := C % 7
  have hA : A = 7 * qA + rA := by omega
  have hB : B = 7 * qB + rB := by omega
  have hC : C = 7 * qC + rC := by omega
  have hy_eq : x - mkK qA qB qC = mkK ((rA : ℚ) / 7) ((rB : ℚ) / 7) ((rC : ℚ) / 7) := by
    rw [hx_eq, hq0, hq1, hq2, hA, hB, hC]
    simp only [mkK, Int.cast_add, Int.cast_mul, Int.cast_ofNat]
    have h1 : ((7 : ℚ) * qA + rA) / 7 - qA = (rA : ℚ) / 7 := by ring
    have h2 : ((7 : ℚ) * qB + rB) / 7 - qB = (rB : ℚ) / 7 := by ring
    have h3 : ((7 : ℚ) * qC + rC) / 7 - qC = (rC : ℚ) / 7 := by ring
    have hm1 : algebraMap ℚ K0 (((7 : ℚ) * qA + rA) / 7) - algebraMap ℚ K0 qA =
        algebraMap ℚ K0 ((rA : ℚ) / 7) := by rw [← map_sub, h1]
    have hm2 : algebraMap ℚ K0 (((7 : ℚ) * qB + rB) / 7) - algebraMap ℚ K0 qB =
        algebraMap ℚ K0 ((rB : ℚ) / 7) := by rw [← map_sub, h2]
    have hm3 : algebraMap ℚ K0 (((7 : ℚ) * qC + rC) / 7) - algebraMap ℚ K0 qC =
        algebraMap ℚ K0 ((rC : ℚ) / 7) := by rw [← map_sub, h3]
    linear_combination hm1 + hm2 * α + hm3 * α ^ 2
  have hy_int : IsIntegral ℤ (mkK ((rA : ℚ) / 7) ((rB : ℚ) / 7) ((rC : ℚ) / 7)) := by
    rw [← hy_eq]
    exact hx.sub (isIntegral_mkK_int qA qB qC)
  obtain ⟨n, hn⟩ := norm_mem_int hy_int
  rw [norm_mkK] at hn
  have hdvd : (normPolyZ rA rB rC) % 343 = 0 := by
    have hq : ((normPolyZ rA rB rC : ℤ) : ℚ) = ((343 * n : ℤ) : ℚ) := by
      simp only [normPolyZ, Int.cast_add, Int.cast_sub, Int.cast_mul, Int.cast_pow,
        Int.cast_ofNat]
      linarith
    have hz : normPolyZ rA rB rC = 343 * n := Int.cast_injective hq
    omega
  have hrA0 : 0 ≤ rA := Int.emod_nonneg A (by norm_num)
  have hrA7 : rA < 7 := Int.emod_lt_of_pos A (by norm_num)
  have hrB0 : 0 ≤ rB := Int.emod_nonneg B (by norm_num)
  have hrB7 : rB < 7 := Int.emod_lt_of_pos B (by norm_num)
  have hrC0 : 0 ≤ rC := Int.emod_nonneg C (by norm_num)
  have hrC7 : rC < 7 := Int.emod_lt_of_pos C (by norm_num)
  let fA : Fin 7 := ⟨rA.toNat, by omega⟩
  let fB : Fin 7 := ⟨rB.toNat, by omega⟩
  let fC : Fin 7 := ⟨rC.toNat, by omega⟩
  have hfA : (fA.val : ℤ) = rA := by dsimp [fA]; omega
  have hfB : (fB.val : ℤ) = rB := by dsimp [fB]; omega
  have hfC : (fC.val : ℤ) = rC := by dsimp [fC]; omega
  rw [← hfA, ← hfB, ← hfC] at hdvd
  obtain ⟨h0A, h0B, h0C⟩ := normPolyZ_mod_343_fin7 fA fB fC hdvd
  have hrA : rA = 0 := by omega
  have hrB : rB = 0 := by omega
  have hrC : rC = 0 := by omega
  refine ⟨qA, qB, qC, ?_⟩
  have hy0 : mkK ((rA : ℚ) / 7) ((rB : ℚ) / 7) ((rC : ℚ) / 7) = 0 := by
    rw [hrA, hrB, hrC]; simp [mkK]
  rw [hy0] at hy_eq
  exact sub_eq_zero.mp hy_eq

-- Basis of O_{K0}
noncomputable def mkOK0 (v : Fin 3 → ℤ) : 𝓞 K0 :=
  ⟨mkK (v 0) (v 1) (v 2), isIntegral_mkK_int (v 0) (v 1) (v 2)⟩

noncomputable def eOK0 : (Fin 3 → ℤ) ≃ₗ[ℤ] 𝓞 K0 where
  toFun := mkOK0
  invFun y i := (b3.repr y.1 i).num
  left_inv u := by
    funext i
    have hr := b3_repr_mkK (u 0) (u 1) (u 2)
    fin_cases i
    · change (b3.repr (mkK (u 0) (u 1) (u 2)) 0).num = u 0
      rw [hr.1, Rat.num_intCast]
    · change (b3.repr (mkK (u 0) (u 1) (u 2)) 1).num = u 1
      rw [hr.2.1, Rat.num_intCast]
    · change (b3.repr (mkK (u 0) (u 1) (u 2)) 2).num = u 2
      rw [hr.2.2, Rat.num_intCast]
  right_inv y := by
    obtain ⟨a, b, c, h⟩ := exists_int_coords_of_isIntegral y.2
    apply Subtype.ext
    change mkK ((b3.repr y.1 0).num : ℚ) ((b3.repr y.1 1).num : ℚ) ((b3.repr y.1 2).num : ℚ) = y.1
    rw [h]
    have hr := b3_repr_mkK (a : ℚ) (b : ℚ) (c : ℚ)
    rw [hr.1, hr.2.1, hr.2.2, Rat.num_intCast, Rat.num_intCast, Rat.num_intCast]
  map_add' u v := by
    apply Subtype.ext
    change mkK ((u 0 + v 0 : ℤ) : ℚ) ((u 1 + v 1 : ℤ) : ℚ) ((u 2 + v 2 : ℤ) : ℚ) =
      mkK (u 0) (u 1) (u 2) + mkK (v 0) (v 1) (v 2)
    simp only [mkK, Int.cast_add, map_add]
    ring
  map_smul' r u := by
    apply Subtype.ext
    change mkK ((r * u 0 : ℤ) : ℚ) ((r * u 1 : ℤ) : ℚ) ((r * u 2 : ℤ) : ℚ) =
      r • mkK (u 0) (u 1) (u 2)
    rw [zsmul_eq_mul]
    have hr : (r : K0) = algebraMap ℚ K0 (r : ℚ) := by simp
    rw [hr]
    simp only [mkK, Int.cast_mul, map_mul]
    ring

noncomputable def basis0 : Module.Basis (Fin 3) ℤ (𝓞 K0) :=
  (Pi.basisFun ℤ (Fin 3)).map eOK0

lemma basis0_zero : basis0 0 = 1 := by
  have hpi : Pi.basisFun ℤ (Fin 3) 0 = ![1, 0, 0] := by
    funext i
    fin_cases i <;> simp
  rw [basis0, Module.Basis.map_apply, hpi]
  apply Subtype.ext
  change mkK ((1 : ℤ) : ℚ) ((0 : ℤ) : ℚ) ((0 : ℤ) : ℚ) = (1 : K0)
  simp [mkK]

lemma basis0_equivFun_symm (x : Fin 3 → ℤ) :
    ((basis0.equivFun.symm x : 𝓞 K0) : K0) = mkK (x 0) (x 1) (x 2) := by
  have h1 : basis0.equivFun.symm x = eOK0 x := by
    rw [Module.Basis.equivFun_symm_apply]
    simp only [basis0, Module.Basis.map_apply, ← map_smul, ← map_sum]
    congr 1
    exact (Pi.basisFun ℤ (Fin 3)).sum_equivFun x
  rw [h1]
  rfl

-- Lift K0 to an arbitrary universe u via ULift.{u}
abbrev KU.{u} : Type u := ULift.{u} K0

noncomputable def eU.{u} : K0 ≃ₐ[ℚ] KU.{u} where
  toFun := ULift.up
  invFun := ULift.down
  left_inv _ := rfl
  right_inv _ := rfl
  map_mul' _ _ := rfl
  map_add' _ _ := rfl
  commutes' _ := rfl

instance instFinDimKU.{u} : FiniteDimensional ℚ KU.{u} :=
  eU.{u}.toLinearEquiv.finiteDimensional

instance instCharZeroKU.{u} : CharZero KU.{u} :=
  charZero_of_injective_algebraMap (algebraMap ℚ KU.{u}).injective

instance instNumberFieldKU.{u} : NumberField KU.{u} := ⟨⟩

lemma finrank_KU.{u} : Module.finrank ℚ KU.{u} = 3 := by
  rw [← eU.{u}.toLinearEquiv.finrank_eq, finrank_K0]

instance instIsSplittingFieldKU.{u} : Polynomial.IsSplittingField ℚ KU.{u} Pℚ := by
  refine Polynomial.IsSplittingField.mk ?_ ?_
  · have hmap : Pℚ.map (algebraMap ℚ KU.{u}) =
        (Pℚ.map (algebraMap ℚ K0)).map (eU.{u} : K0 →+* KU.{u}) := by
      rw [Polynomial.map_map]
      congr 1
    rw [hmap, Pℚ_map_factor]
    simp only [Polynomial.map_mul, Polynomial.map_sub, Polynomial.map_X, Polynomial.map_C]
    exact ((Polynomial.Splits.X_sub_C _).mul (Polynomial.Splits.X_sub_C _)).mul
      (Polynomial.Splits.X_sub_C _)
  · rw [eq_top_iff]
    intro x _
    have hmem : x.down ∈ Algebra.adjoin ℚ (Pℚ.rootSet K0) := by
      rw [Polynomial.IsSplittingField.adjoin_rootSet (K := ℚ) (L := K0) (f := Pℚ)]
      trivial
    have himg : eU.{u} x.down ∈ (Algebra.adjoin ℚ (Pℚ.rootSet K0)).map eU.{u}.toAlgHom :=
      ⟨x.down, hmem, rfl⟩
    have hsub : (Algebra.adjoin ℚ (Pℚ.rootSet K0)).map eU.{u}.toAlgHom ≤
        Algebra.adjoin ℚ (Pℚ.rootSet KU.{u}) := by
      rw [AlgHom.map_adjoin]
      apply Algebra.adjoin_mono
      rintro y ⟨r, hr, rfl⟩
      rw [Polynomial.mem_rootSet] at hr ⊢
      refine ⟨hr.1, ?_⟩
      rw [Polynomial.aeval_algHom_apply, hr.2, map_zero]
    exact hsub himg

instance instNormalKU.{u} : Normal ℚ KU.{u} := Normal.of_isSplittingField Pℚ

instance instIsGaloisKU.{u} : IsGalois ℚ KU.{u} := IsGalois.mk

noncomputable def eOKU.{u} : 𝓞 K0 ≃ₗ[ℤ] 𝓞 KU.{u} where
  toFun y := ⟨eU.{u} y.1, y.2.map eU.{u}⟩
  invFun y := ⟨eU.{u}.symm y.1, y.2.map eU.{u}.symm⟩
  left_inv _ := Subtype.ext rfl
  right_inv _ := Subtype.ext rfl
  map_add' _ _ := Subtype.ext rfl
  map_smul' _ _ := Subtype.ext rfl

noncomputable def basisU.{u} : Module.Basis (Fin 3) ℤ (𝓞 KU.{u}) :=
  basis0.map eOKU.{u}

lemma basisU_zero.{u} : basisU.{u} 0 = 1 := by
  apply Subtype.ext
  change eU.{u} ((basis0 0 : 𝓞 K0) : K0) = 1
  rw [basis0_zero]
  exact map_one eU.{u}

lemma norm_eU.{u} (y : K0) : Algebra.norm ℚ (eU.{u} y) = Algebra.norm ℚ y := by
  rw [Algebra.norm_apply, Algebra.norm_apply]
  have hconj : Algebra.lmul ℚ KU.{u} (eU.{u} y) =
      (eU.{u}.toLinearEquiv : K0 →ₗ[ℚ] KU.{u}) ∘ₗ Algebra.lmul ℚ K0 y ∘ₗ
      (eU.{u}.toLinearEquiv.symm : KU.{u} →ₗ[ℚ] K0) := by
    ext x
    rfl
  rw [hconj, LinearMap.det_conj]

lemma normForm_basisU.{u} (x : Fin 3 → ℤ) :
    OMA.S_mo_496157.normForm basisU.{u} x = (normPolyZ (x 0) (x 1) (x 2) : ℚ) := by
  unfold OMA.S_mo_496157.normForm
  have h1 : basisU.{u}.equivFun.symm x = eOKU.{u} (basis0.equivFun.symm x) := by
    rw [Module.Basis.equivFun_symm_apply, Module.Basis.equivFun_symm_apply]
    simp only [basisU, Module.Basis.map_apply, map_sum, map_smul]
  rw [h1]
  change Algebra.norm ℚ (eU.{u} ((basis0.equivFun.symm x : 𝓞 K0) : K0)) = _
  rw [basis0_equivFun_symm, norm_eU, norm_mkK]
  simp [normPolyZ]

def normPolyZMod3 (a b c : ZMod 3) : ZMod 3 :=
  a ^ 3 - a ^ 2 * b + 5 * a ^ 2 * c - 2 * a * b ^ 2 - a * b * c +
  6 * a * c ^ 2 + b ^ 3 - b ^ 2 * c - 2 * b * c ^ 2 + c ^ 3

lemma normPolyZMod3_eq_zero_iff :
    ∀ a b c : ZMod 3, normPolyZMod3 a b c = 0 → a = 0 ∧ b = 0 ∧ c = 0 := by
  decide

lemma cubic_eval_test (a b : ℤ) :
    OMA.S_mo_496157.cubic a b ![0, 1, -1] = 9 * (a ^ 2 - a * b + b ^ 2) * b := by
  dsimp [OMA.S_mo_496157.cubic]
  ring

theorem disproof_main.{u} : ¬ (∀ (K : Type u) [Field K] [NumberField K] [IsGalois ℚ K],
    Module.finrank ℚ K = 3 → ∀ basis : Module.Basis (Fin 3) ℤ (𝓞 K),
    basis 0 = 1 → ∃ a b : ℤ, ∃ T : (Fin 3 → ℤ) ≃ₗ[ℤ] (Fin 3 → ℤ),
      ∀ x, OMA.S_mo_496157.normForm basis x = (OMA.S_mo_496157.cubic a b (T x) : ℚ)) := by
  intro hmain
  obtain ⟨a, b, T, hEq⟩ := hmain KU.{u} finrank_KU.{u} basisU.{u} basisU_zero.{u}
  let v : Fin 3 → ℤ := ![0, 1, -1]
  let x : Fin 3 → ℤ := T.symm v
  have hTx : T x = v := T.apply_symm_apply v
  have hx := hEq x
  rw [normForm_basisU, hTx, cubic_eval_test] at hx
  have hz : normPolyZ (x 0) (x 1) (x 2) = 9 * (a ^ 2 - a * b + b ^ 2) * b :=
    Int.cast_injective hx
  have hmod3 : normPolyZMod3 (x 0 : ZMod 3) (x 1 : ZMod 3) (x 2 : ZMod 3) = 0 := by
    have hcast : ((normPolyZ (x 0) (x 1) (x 2) : ℤ) : ZMod 3) =
        ((9 * (a ^ 2 - a * b + b ^ 2) * b : ℤ) : ZMod 3) := congrArg Int.cast hz
    simp only [normPolyZ, normPolyZMod3, Int.cast_add, Int.cast_sub, Int.cast_mul,
      Int.cast_pow, Int.cast_ofNat] at hcast ⊢
    rw [hcast]
    have h9 : (9 : ZMod 3) = 0 := by decide
    rw [h9, zero_mul, zero_mul]
  obtain ⟨h0, h1, h2⟩ := normPolyZMod3_eq_zero_iff (x 0) (x 1) (x 2) hmod3
  have hd0 : (3 : ℤ) ∣ x 0 := (ZMod.intCast_zmod_eq_zero_iff_dvd (x 0) 3).mp h0
  have hd1 : (3 : ℤ) ∣ x 1 := (ZMod.intCast_zmod_eq_zero_iff_dvd (x 1) 3).mp h1
  have hd2 : (3 : ℤ) ∣ x 2 := (ZMod.intCast_zmod_eq_zero_iff_dvd (x 2) 3).mp h2
  rcases hd0 with ⟨y0, hy0⟩
  rcases hd1 with ⟨y1, hy1⟩
  rcases hd2 with ⟨y2, hy2⟩
  let y : Fin 3 → ℤ := ![y0, y1, y2]
  have hxy : x = (3 : ℤ) • y := by
    funext i
    fin_cases i
    · simpa [y] using hy0
    · simpa [y] using hy1
    · simpa [y] using hy2
  have hv1 : v 1 = (T ((3 : ℤ) • y)) 1 := by rw [← hxy, hTx]
  rw [map_smul] at hv1
  change (1 : ℤ) = 3 * (T y 1) at hv1
  omega

end Mo496157Disproof

theorem OMA.disproof : ¬ (type_of% @OMA.S_mo_496157.main) :=
  Mo496157Disproof.disproof_main
