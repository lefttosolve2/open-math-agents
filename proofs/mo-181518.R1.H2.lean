-- Credit: @longvvy
import OMAReductions.R_mo_181518_R1

section
open MvPolynomial
namespace MO181518
abbrev Poly (b : ℕ) := MvPolynomial (Fin (b + 1)) ℂ

/-- The scaling algebra automorphism `σ(u_j) = 2 u_j` on `Poly b`. -/
noncomputable def scaleAlg (b : ℕ) : Poly b ≃ₐ[ℂ] Poly b :=
  AlgEquiv.ofAlgHom
    (aeval (fun j : Fin (b + 1) => C (2 : ℂ) * X j))
    (aeval (fun j : Fin (b + 1) => C ((2 : ℂ)⁻¹) * X j))
    (by
      apply MvPolynomial.algHom_ext; intro j
      simp only [AlgHom.coe_comp, Function.comp_apply, aeval_X, AlgHom.id_apply,
        map_mul, aeval_C, algebraMap_eq]
      rw [← mul_assoc, ← map_mul]
      norm_num)
    (by
      apply MvPolynomial.algHom_ext; intro j
      simp only [AlgHom.coe_comp, Function.comp_apply, aeval_X, AlgHom.id_apply,
        map_mul, aeval_C, algebraMap_eq]
      rw [← mul_assoc, ← map_mul]
      norm_num)

lemma scaleAlg_X (b : ℕ) (j : Fin (b + 1)) :
    scaleAlg b (X j) = C (2 : ℂ) * X j := by
  simp [scaleAlg]

lemma scaleAlg_monomial (b : ℕ) (s : Fin (b + 1) →₀ ℕ) (c : ℂ) :
    scaleAlg b (monomial s c) = ((2 : ℂ) ^ (s.sum fun _ k => k)) • monomial s c := by
  change aeval (fun j : Fin (b + 1) => C (2 : ℂ) * X j) (monomial s c) = _
  rw [aeval_monomial, algebraMap_eq]
  have hprod : (s.prod fun j k => (C (2 : ℂ) * X j) ^ k) =
      C ((2 : ℂ) ^ (s.sum fun _ k => k)) * s.prod (fun j k => X j ^ k) := by
    rw [Finsupp.prod, Finsupp.prod, Finsupp.sum]
    simp_rw [mul_pow, Finset.prod_mul_distrib, ← map_pow, ← map_prod, Finset.prod_pow_eq_pow_sum]
  rw [hprod, ← mul_assoc, mul_comm (C c), mul_assoc, ← monomial_eq, smul_eq_C_mul]

/-- Distinct integer powers of `2 : ℂ` are distinct. -/
lemma two_zpow_ne {j k : ℤ} (h : j ≠ k) : (2 : ℂ) ^ j ≠ (2 : ℂ) ^ k := by
  intro heq
  apply h
  have hreal : (((2 : ℝ) ^ j : ℝ) : ℂ) = (((2 : ℝ) ^ k : ℝ) : ℂ) := by
    push_cast; exact heq
  have hr : (2 : ℝ) ^ j = (2 : ℝ) ^ k := Complex.ofReal_injective hreal
  exact StrictMono.injective (zpow_right_strictMono₀ (by norm_num : (1 : ℝ) < 2)) hr

lemma isHomogeneous_iff_scaleAlg (b d : ℕ) (f : Poly b) :
    f.IsHomogeneous d ↔ scaleAlg b f = (2 : ℂ) ^ d • f := by
  constructor
  · intro hf
    conv_lhs => rw [f.as_sum]
    conv_rhs => rw [f.as_sum]
    rw [map_sum, Finset.smul_sum]
    refine Finset.sum_congr rfl fun s hs => ?_
    rw [scaleAlg_monomial]
    have hdeg : (s.sum fun _ k => k) = d := by
      simpa [Finsupp.weight_apply] using hf (mem_support_iff.1 hs)
    rw [hdeg]
  · intro hf s hs
    have hc := congr_arg (coeff s) hf
    have hls : coeff s (scaleAlg b f) = (2 : ℂ) ^ (s.sum fun _ k => k) * coeff s f := by
      conv_lhs => rw [f.as_sum, map_sum]
      rw [coeff_sum, Finset.sum_eq_single s]
      · rw [scaleAlg_monomial, coeff_smul, coeff_monomial, if_pos rfl, smul_eq_mul]
      · intro t _ ht
        rw [scaleAlg_monomial, coeff_smul, coeff_monomial, if_neg ht, smul_zero]
      · intro hni; exact (hni (mem_support_iff.2 hs)).elim
    rw [hls, coeff_smul, smul_eq_mul] at hc
    have hpow : (2 : ℂ) ^ (s.sum fun _ k => k) = (2 : ℂ) ^ d := mul_right_cancel₀ hs hc
    have hpowz : (2 : ℂ) ^ ((s.sum fun _ k => k : ℕ) : ℤ) = (2 : ℂ) ^ (d : ℤ) := by
      rw [zpow_natCast, zpow_natCast]; exact hpow
    have heqz : ((s.sum fun _ k => k : ℕ) : ℤ) = (d : ℤ) := by
      by_contra hne; exact two_zpow_ne hne hpowz
    have heq : (s.sum fun _ k => k) = d := Int.ofNat.inj heqz
    simpa [Finsupp.weight_apply] using heq

end MO181518
end

section

open MvPolynomial

namespace MO181518_Mod3

/-! ## Module 3: Binary Jacobian Sequence, Univariate Char-0 Lemma, Local Splitting & Prime Localization -/

/-! ### Part 1: Univariate Characteristic-0 Differential Lemma -/

lemma poly_coeff_deriv_mul_top {κ : Type*} [CommRing κ] (P Q : Polynomial κ)
    {m n : ℕ} (hm : P.natDegree ≤ m) (hn : Q.natDegree ≤ n) (hpos : 1 ≤ m + n) :
    (Polynomial.derivative P * Q).coeff (m + n - 1) =
      (m : κ) * P.coeff m * Q.coeff n := by
  rw [Polynomial.coeff_mul]
  by_cases hm0 : m = 0
  · subst hm0
    have hP0 : Polynomial.derivative P = 0 := by
      rw [Polynomial.eq_C_of_natDegree_le_zero hm, Polynomial.derivative_C]
    rw [hP0, Nat.cast_zero, zero_mul, zero_mul]
    exact Finset.sum_eq_zero fun x _ => by simp
  · rw [Finset.Nat.sum_antidiagonal_eq_sum_range_succ
        (fun i j => (Polynomial.derivative P).coeff i * Q.coeff j)]
    have hmem : m - 1 ∈ Finset.range (m + n - 1 + 1) := by
      rw [Finset.mem_range]; omega
    rw [Finset.sum_eq_single (m - 1)]
    · rw [Polynomial.coeff_derivative, show m - 1 + 1 = m by omega,
        show m + n - 1 - (m - 1) = n by omega]
      have hm1 : ((m - 1 : ℕ) : κ) + 1 = (m : κ) := by
        rw [← Nat.cast_succ, show (m - 1).succ = m by omega]
      linear_combination (P.coeff m * Q.coeff n) * hm1
    · intro i hi hne
      rw [Finset.mem_range] at hi
      by_cases hlt : m - 1 < i
      · have hzero : (Polynomial.derivative P).coeff i = 0 := by
          rw [Polynomial.coeff_derivative]
          have : P.coeff (i + 1) = 0 := Polynomial.coeff_eq_zero_of_natDegree_lt (by omega)
          rw [this, zero_mul]
        rw [hzero, zero_mul]
      · have hj : n < m + n - 1 - i := by omega
        rw [Polynomial.coeff_eq_zero_of_natDegree_lt (lt_of_le_of_lt hn hj), mul_zero]
    · intro hni; exact (hni hmem).elim

/-- Over any field of characteristic 0, if `P ≠ 0` and `H' * P = H * P'`, then `H = C c * P`. -/
lemma poly_deriv_mul_eq_imp_const_mul {κ : Type*} [Field κ] [CharZero κ]
    {P H : Polynomial κ} (hP : P ≠ 0)
    (heq : Polynomial.derivative H * P = H * Polynomial.derivative P) :
    ∃ c : κ, H = Polynomial.C c * P := by
  have hdeg_eq : ∀ Q : Polynomial κ, Q ≠ 0 →
      Polynomial.derivative Q * P = Q * Polynomial.derivative P →
      Q.natDegree = P.natDegree := by
    intro Q hQ hQeq
    by_contra hne
    have hpos : 1 ≤ Q.natDegree + P.natDegree := by omega
    have h1 := poly_coeff_deriv_mul_top Q P le_rfl le_rfl hpos
    have h2 := poly_coeff_deriv_mul_top P Q le_rfl le_rfl (by omega : 1 ≤ P.natDegree + Q.natDegree)
    have hcoeff := congr_arg (fun f : Polynomial κ => f.coeff (Q.natDegree + P.natDegree - 1)) hQeq
    rw [mul_comm Q (Polynomial.derivative P), h1] at hcoeff
    rw [show Q.natDegree + P.natDegree - 1 = P.natDegree + Q.natDegree - 1 by omega, h2] at hcoeff
    have hdiff : ((Q.natDegree : κ) - (P.natDegree : κ)) * Q.leadingCoeff * P.leadingCoeff = 0 := by
      change ((Q.natDegree : κ) - (P.natDegree : κ)) * Q.coeff Q.natDegree * P.coeff P.natDegree = 0
      linear_combination hcoeff
    have hQlc : Q.leadingCoeff ≠ 0 := Polynomial.leadingCoeff_ne_zero.2 hQ
    have hPlc : P.leadingCoeff ≠ 0 := Polynomial.leadingCoeff_ne_zero.2 hP
    have hcast : ((Q.natDegree : κ) - (P.natDegree : κ)) = 0 := by
      have := (mul_eq_zero.1 hdiff).resolve_right hPlc
      exact (mul_eq_zero.1 this).resolve_right hQlc
    exact hne (Nat.cast_injective (sub_eq_zero.1 hcast))
  let c : κ := H.coeff P.natDegree / P.leadingCoeff
  refine ⟨c, ?_⟩
  set R := H - Polynomial.C c * P
  suffices hR : R = 0 by exact sub_eq_zero.1 hR
  by_contra hRne
  have hReq : Polynomial.derivative R * P = R * Polynomial.derivative P := by
    simp only [R, map_sub, Polynomial.derivative_mul, Polynomial.derivative_C, zero_mul, zero_add,
      sub_mul, heq]
    ring
  have hRdeg : R.natDegree = P.natDegree := hdeg_eq R hRne hReq
  have hRlc : R.coeff P.natDegree ≠ 0 := by
    rw [← hRdeg]; exact Polynomial.leadingCoeff_ne_zero.2 hRne
  have hRcoeff : R.coeff P.natDegree = 0 := by
    simp only [R, Polynomial.coeff_sub, Polynomial.coeff_C_mul, c]
    have hPlc : P.leadingCoeff ≠ 0 := Polynomial.leadingCoeff_ne_zero.2 hP
    change H.coeff P.natDegree - H.coeff P.natDegree / P.leadingCoeff * P.leadingCoeff = 0
    rw [div_mul_cancel₀ _ hPlc, sub_self]
  exact hRlc hRcoeff

/-- Corollary: over a char-0 field, if `G ≠ 0`, `a ≥ 1`, and `a * F * G' = F' * G`,
then `F = C c * G ^ a`. -/
lemma poly_jacobian_eq_zero_imp {κ : Type*} [Field κ] [CharZero κ]
    {a : ℕ} (ha : 1 ≤ a) {G F : Polynomial κ} (hG : G ≠ 0)
    (heq : Polynomial.C (a : κ) * F * Polynomial.derivative G = Polynomial.derivative F * G) :
    ∃ c : κ, F = Polynomial.C c * G ^ a := by
  have hGa : G ^ a ≠ 0 := pow_ne_zero a hG
  apply poly_deriv_mul_eq_imp_const_mul hGa
  rw [Polynomial.derivative_pow]
  have hstep := congr_arg (fun q => q * G ^ (a - 1)) heq
  have hpow : G * G ^ (a - 1) = G ^ a := by
    conv_rhs => rw [show a = 1 + (a - 1) by omega, pow_add, pow_one]
  calc Polynomial.derivative F * G ^ a
      = Polynomial.derivative F * G * G ^ (a - 1) := by rw [mul_assoc, hpow]
    _ = Polynomial.C (a : κ) * F * Polynomial.derivative G * G ^ (a - 1) := hstep.symm
    _ = F * (Polynomial.C (a : κ) * G ^ (a - 1) * Polynomial.derivative G) := by ring

/-! ### Part 2: Binary Jacobian Maps over Any Commutative `ℂ`-Algebra `A` -/

section AnyAlg

variable {A : Type*} [CommRing A] [Algebra ℂ A]

/-- Univariate generating polynomial `G_u(T) = ∑ j, u_j T^j ∈ A[T]`. -/
noncomputable def genPolyA {b : ℕ} (u : Fin (b + 1) → A) : Polynomial A :=
  ∑ j : Fin (b + 1), Polynomial.C (u j) * Polynomial.X ^ j.val

omit [Algebra ℂ A] in
lemma genPolyA_natDegree_le {b : ℕ} (u : Fin (b + 1) → A) :
    (genPolyA u).natDegree ≤ b := by
  refine Polynomial.natDegree_sum_le_of_forall_le _ _ fun j _ => ?_
  calc (Polynomial.C (u j) * Polynomial.X ^ j.val).natDegree
      ≤ (Polynomial.C (u j)).natDegree + (Polynomial.X ^ j.val).natDegree :=
        Polynomial.natDegree_mul_le
    _ ≤ 0 + j.val := by
        rw [Polynomial.natDegree_C]
        exact Nat.add_le_add_left (Polynomial.natDegree_X_pow_le j.val) _
    _ ≤ b := by omega

omit [Algebra ℂ A] in
lemma genPolyA_coeff {b : ℕ} (u : Fin (b + 1) → A) (n : ℕ) :
    (genPolyA u).coeff n = if h : n < b + 1 then u ⟨n, h⟩ else 0 := by
  simp only [genPolyA, Polynomial.finsetSum_coeff, Polynomial.coeff_C_mul,
    Polynomial.coeff_X_pow, mul_ite, mul_one, mul_zero]
  split_ifs with h
  · rw [Finset.sum_eq_single ⟨n, h⟩]
    · simp
    · intro j _ hne; rw [if_neg]; intro heq; exact hne (Fin.ext heq.symm)
    · intro hni; exact (hni (Finset.mem_univ _)).elim
  · refine Finset.sum_eq_zero fun j _ => ?_
    rw [if_neg]; intro heq; exact h (heq ▸ j.isLt)

/-- Coefficients `fhCoeffA a u k = [T^k](G_u(T)^a)`. -/
noncomputable def fhCoeffA (a : ℕ) {b : ℕ} (u : Fin (b + 1) → A) (k : Fin (a * b + 1)) : A :=
  ((genPolyA u) ^ a).coeff k.val

omit [Algebra ℂ A] in
lemma genPolyA_pow_eq_sum (a : ℕ) {b : ℕ} (u : Fin (b + 1) → A) :
    (genPolyA u) ^ a = ∑ k : Fin (a * b + 1), Polynomial.C (fhCoeffA a u k) * Polynomial.X ^ k.val := by
  have hdeg : ((genPolyA u) ^ a).natDegree ≤ a * b :=
    le_trans Polynomial.natDegree_pow_le (Nat.mul_le_mul_left a (genPolyA_natDegree_le u))
  ext n
  simp only [Polynomial.finsetSum_coeff, Polynomial.coeff_C_mul, Polynomial.coeff_X_pow,
    mul_ite, mul_one, mul_zero]
  by_cases hn : n < a * b + 1
  · rw [Finset.sum_eq_single ⟨n, hn⟩]
    · simp [fhCoeffA]
    · intro k _ hne; rw [if_neg]; intro heq; exact hne (Fin.ext heq.symm)
    · intro hni; exact (hni (Finset.mem_univ _)).elim
  · rw [Polynomial.coeff_eq_zero_of_natDegree_lt (by omega)]
    symm
    refine Finset.sum_eq_zero fun k _ => ?_
    rw [if_neg]; intro heq; exact hn (heq ▸ k.isLt)

/-- Entry `(m, k)` of the binary Jacobian matrix `ω` (`m : Fin (a*b + b - 1)`, `k : Fin (a*b + 1)`). -/
noncomputable def jacEntryA (a : ℕ) {b : ℕ} (u : Fin (b + 1) → A)
    (m : Fin (a * b + b - 1)) (k : Fin (a * b + 1)) : A :=
  if h : k.val ≤ m.val + 1 ∧ m.val + 1 ≤ k.val + b then
    (((a * (m.val + 1 - k.val) : ℕ) : ℂ) - (k.val : ℂ)) • u ⟨m.val + 1 - k.val, by omega⟩
  else 0

/-- `θ_A : A^{a*b+1} →ₗ[A] A`, `v ↦ ∑ k, v k * fhCoeffA a u k`. -/
noncomputable def thetaA (a : ℕ) {b : ℕ} (u : Fin (b + 1) → A) :
    (Fin (a * b + 1) → A) →ₗ[A] A where
  toFun v := ∑ k : Fin (a * b + 1), v k * fhCoeffA a u k
  map_add' v w := by simp [add_mul, Finset.sum_add_distrib]
  map_smul' r v := by simp [mul_assoc, Finset.mul_sum]

/-- `ω_A : A^{a*b+1} →ₗ[A] A^{a*b+b-1}`, `f ↦ (m ↦ ∑ k, jacEntryA a u m k * f k)`. -/
noncomputable def omegaA (a : ℕ) {b : ℕ} (u : Fin (b + 1) → A) :
    (Fin (a * b + 1) → A) →ₗ[A] (Fin (a * b + b - 1) → A) where
  toFun f m := ∑ k : Fin (a * b + 1), jacEntryA a u m k * f k
  map_add' f g := by funext m; simp [mul_add, Finset.sum_add_distrib]
  map_smul' r f := by funext m; simp [Finset.mul_sum, mul_left_comm]

/-- `φ_A : A^{a*b+b-1} →ₗ[A] A^{a*b+1}` (transpose of `ω_A`). -/
noncomputable def phiA (a : ℕ) {b : ℕ} (u : Fin (b + 1) → A) :
    (Fin (a * b + b - 1) → A) →ₗ[A] (Fin (a * b + 1) → A) where
  toFun w k := ∑ m : Fin (a * b + b - 1), jacEntryA a u m k * w m
  map_add' w₁ w₂ := by funext k; simp [mul_add, Finset.sum_add_distrib]
  map_smul' r w := by funext k; simp [Finset.mul_sum, mul_left_comm]

/-- Master polynomial coefficient identity: for EVERY `n : ℕ` and `f : Fin (a*b + 1) → A`,
`[T^n](a * F * G' - F' * G)` equals `∑ k, ∑ j, (if k + j = n + 1 then ((a*j - k) • u_j) * f_k else 0)`. -/
lemma poly_jacobian_coeff_all (a : ℕ) {b : ℕ} (u : Fin (b + 1) → A)
    (f : Fin (a * b + 1) → A) (n : ℕ) :
    let F : Polynomial A := ∑ k : Fin (a * b + 1), Polynomial.C (f k) * Polynomial.X ^ k.val
    (Polynomial.C (a : A) * F * Polynomial.derivative (genPolyA u) -
      Polynomial.derivative F * genPolyA u).coeff n =
    ∑ k : Fin (a * b + 1), ∑ j : Fin (b + 1),
      if k.val + j.val = n + 1 then
        ((((a * j.val : ℕ) : ℂ) - (k.val : ℂ)) • u j) * f k
      else 0 := by
  intro F
  have hterm : ∀ (k : Fin (a * b + 1)) (j : Fin (b + 1)),
      (Polynomial.C (a : A) * (Polynomial.C (f k) * Polynomial.X ^ k.val) *
          Polynomial.derivative (Polynomial.C (u j) * Polynomial.X ^ j.val) -
        Polynomial.derivative (Polynomial.C (f k) * Polynomial.X ^ k.val) *
          (Polynomial.C (u j) * Polynomial.X ^ j.val)).coeff n =
      if k.val + j.val = n + 1 then
        ((((a * j.val : ℕ) : ℂ) - (k.val : ℂ)) • u j) * f k
      else 0 := by
    intro k j
    rw [Polynomial.derivative_C_mul_X_pow, Polynomial.derivative_C_mul_X_pow, Polynomial.coeff_sub]
    have h1 : (Polynomial.C (a : A) * (Polynomial.C (f k) * Polynomial.X ^ k.val) *
        (Polynomial.C (u j * (j.val : A)) * Polynomial.X ^ (j.val - 1))).coeff n =
        if j.val ≠ 0 ∧ k.val + (j.val - 1) = n then (a : A) * f k * (u j * (j.val : A)) else 0 := by
      by_cases hj0 : j.val = 0
      · simp [hj0]
      · have hrew : Polynomial.C (a : A) * (Polynomial.C (f k) * Polynomial.X ^ k.val) *
            (Polynomial.C (u j * (j.val : A)) * Polynomial.X ^ (j.val - 1)) =
            Polynomial.C ((a : A) * f k * (u j * (j.val : A))) * Polynomial.X ^ (k.val + (j.val - 1)) := by
          simp only [map_mul, pow_add]; ring
        rw [hrew, Polynomial.coeff_C_mul, Polynomial.coeff_X_pow, mul_ite, mul_one, mul_zero]
        simp [hj0, eq_comm]
    have h2 : ((Polynomial.C (f k * (k.val : A)) * Polynomial.X ^ (k.val - 1)) *
        (Polynomial.C (u j) * Polynomial.X ^ j.val)).coeff n =
        if k.val ≠ 0 ∧ (k.val - 1) + j.val = n then f k * (k.val : A) * u j else 0 := by
      by_cases hk0 : k.val = 0
      · simp [hk0]
      · have hrew : (Polynomial.C (f k * (k.val : A)) * Polynomial.X ^ (k.val - 1)) *
            (Polynomial.C (u j) * Polynomial.X ^ j.val) =
            Polynomial.C (f k * (k.val : A) * u j) * Polynomial.X ^ ((k.val - 1) + j.val) := by
          simp only [map_mul, pow_add]; ring
        rw [hrew, Polynomial.coeff_C_mul, Polynomial.coeff_X_pow, mul_ite, mul_one, mul_zero]
        simp [hk0, eq_comm]
    rw [h1, h2]
    have hsmul : ((((a * j.val : ℕ) : ℂ) - (k.val : ℂ)) • u j) * f k =
        (a : A) * f k * (u j * (j.val : A)) - f k * (k.val : A) * u j := by
      rw [sub_smul, Algebra.smul_def, Algebra.smul_def, map_natCast, map_natCast, Nat.cast_mul]
      ring
    by_cases hkj : k.val + j.val = n + 1
    · rw [if_pos hkj, hsmul]
      by_cases hj0 : j.val = 0
      · have hk0 : k.val ≠ 0 := by omega
        rw [if_neg (fun h => h.1 hj0), if_pos ⟨hk0, by omega⟩, hj0, Nat.cast_zero, mul_zero,
          mul_zero, zero_sub]
      · by_cases hk0 : k.val = 0
        · rw [if_pos ⟨hj0, by omega⟩, if_neg (fun h => h.1 hk0), hk0, Nat.cast_zero, mul_zero,
            zero_mul, sub_zero]
        · rw [if_pos ⟨hj0, by omega⟩, if_pos ⟨hk0, by omega⟩]
    · rw [if_neg hkj, if_neg (fun h => hkj (by omega)), if_neg (fun h => hkj (by omega)), sub_self]
  have hexp : Polynomial.C (a : A) * F * Polynomial.derivative (genPolyA u) -
      Polynomial.derivative F * genPolyA u =
      ∑ k : Fin (a * b + 1), ∑ j : Fin (b + 1),
        (Polynomial.C (a : A) * (Polynomial.C (f k) * Polynomial.X ^ k.val) *
            Polynomial.derivative (Polynomial.C (u j) * Polynomial.X ^ j.val) -
          Polynomial.derivative (Polynomial.C (f k) * Polynomial.X ^ k.val) *
            (Polynomial.C (u j) * Polynomial.X ^ j.val)) := by
    simp only [F, genPolyA, map_sum, Finset.mul_sum, Finset.sum_mul, Finset.sum_sub_distrib]
    congr 1 <;> rw [Finset.sum_comm]
  rw [hexp, Polynomial.finsetSum_coeff]
  refine Finset.sum_congr rfl fun k _ => ?_
  rw [Polynomial.finsetSum_coeff]
  exact Finset.sum_congr rfl fun j _ => hterm k j

/-- For `m : Fin (a*b + b - 1)`, `omegaA a u f m` equals `[T^m](a * F * G' - F' * G)`! -/
lemma omegaA_eq_poly_coeff (a : ℕ) {b : ℕ} (u : Fin (b + 1) → A)
    (f : Fin (a * b + 1) → A) (m : Fin (a * b + b - 1)) :
    let F : Polynomial A := ∑ k : Fin (a * b + 1), Polynomial.C (f k) * Polynomial.X ^ k.val
    omegaA a u f m =
      (Polynomial.C (a : A) * F * Polynomial.derivative (genPolyA u) -
        Polynomial.derivative F * genPolyA u).coeff m.val := by
  intro F
  rw [poly_jacobian_coeff_all]
  simp only [omegaA, LinearMap.coe_mk, AddHom.coe_mk, jacEntryA]
  refine Finset.sum_congr rfl fun k _ => ?_
  by_cases h : k.val ≤ m.val + 1 ∧ m.val + 1 ≤ k.val + b
  · rw [dif_pos h]
    let j0 : Fin (b + 1) := ⟨m.val + 1 - k.val, by omega⟩
    symm
    rw [Finset.sum_eq_single j0]
    · rw [if_pos (by simp [j0]; omega)]
    · intro j _ hne; rw [if_neg]; intro heq; apply hne; apply Fin.ext; simp [j0]; omega
    · intro hni; exact (hni (Finset.mem_univ j0)).elim
  · rw [dif_neg h, zero_mul]
    symm
    refine Finset.sum_eq_zero fun j _ => ?_
    rw [if_neg]; intro heq; exact h ⟨by omega, by omega⟩

/-- For `n ≥ a * b + b - 1` (with `1 ≤ a`, `1 ≤ b`), `[T^n](a * F * G' - F' * G) = 0`! -/
lemma poly_jacobian_coeff_hi {a b : ℕ} (_ha : 1 ≤ a) (hb : 1 ≤ b) (u : Fin (b + 1) → A)
    (f : Fin (a * b + 1) → A) {n : ℕ} (hn : a * b + b - 1 ≤ n) :
    let F : Polynomial A := ∑ k : Fin (a * b + 1), Polynomial.C (f k) * Polynomial.X ^ k.val
    (Polynomial.C (a : A) * F * Polynomial.derivative (genPolyA u) -
      Polynomial.derivative F * genPolyA u).coeff n = 0 := by
  intro F
  rw [poly_jacobian_coeff_all]
  refine Finset.sum_eq_zero fun k _ => Finset.sum_eq_zero fun j _ => ?_
  split_ifs with hkj
  · have hkab : k.val = a * b := by omega
    have hjb : j.val = b := by omega
    rw [hkab, hjb, sub_self, zero_smul, zero_mul]
  · rfl

/-- `omegaA a u (fhCoeffA a u) = 0` (for `1 ≤ a`)! -/
lemma omegaA_fhCoeffA {a b : ℕ} (ha : 1 ≤ a) (u : Fin (b + 1) → A) :
    omegaA a u (fhCoeffA a u) = 0 := by
  funext m
  rw [omegaA_eq_poly_coeff, ← genPolyA_pow_eq_sum a u, Polynomial.derivative_pow]
  have hpow : (genPolyA u) ^ (a - 1) * genPolyA u = (genPolyA u) ^ a := by
    rw [← pow_succ, show a - 1 + 1 = a by omega]
  have hzero : Polynomial.C (a : A) * (genPolyA u) ^ a * Polynomial.derivative (genPolyA u) -
      Polynomial.C (a : A) * (genPolyA u) ^ (a - 1) * Polynomial.derivative (genPolyA u) *
        genPolyA u = 0 := by
    calc Polynomial.C (a : A) * (genPolyA u) ^ a * Polynomial.derivative (genPolyA u) -
          Polynomial.C (a : A) * (genPolyA u) ^ (a - 1) * Polynomial.derivative (genPolyA u) *
            genPolyA u
        = Polynomial.C (a : A) * (genPolyA u) ^ a * Polynomial.derivative (genPolyA u) -
          Polynomial.C (a : A) * ((genPolyA u) ^ (a - 1) * genPolyA u) *
            Polynomial.derivative (genPolyA u) := by ring
      _ = 0 := by rw [hpow, sub_self]
  rw [hzero, Polynomial.coeff_zero]; rfl

/-- Exactness composition: `θ_A ∘ φ_A = 0`! -/
lemma thetaA_comp_phiA {a b : ℕ} (ha : 1 ≤ a) (u : Fin (b + 1) → A)
    (w : Fin (a * b + b - 1) → A) :
    thetaA a u (phiA a u w) = 0 := by
  simp only [thetaA, phiA, LinearMap.coe_mk, AddHom.coe_mk, Finset.sum_mul]
  rw [Finset.sum_comm]
  refine Finset.sum_eq_zero fun m _ => ?_
  have hm := congr_fun (omegaA_fhCoeffA ha u) m
  simp only [omegaA, LinearMap.coe_mk, AddHom.coe_mk, Pi.zero_apply] at hm
  calc ∑ k : Fin (a * b + 1), jacEntryA a u m k * w m * fhCoeffA a u k
      = w m * ∑ k : Fin (a * b + 1), jacEntryA a u m k * fhCoeffA a u k := by
        rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun k _ => by ring
    _ = 0 := by rw [hm, mul_zero]

/-! ### Base-Change Compatibility under `ℂ`-Algebra Homomorphisms -/

lemma map_genPolyA {B : Type*} [CommRing B] [Algebra ℂ B] (g : A →ₐ[ℂ] B)
    {b : ℕ} (u : Fin (b + 1) → A) :
    Polynomial.map g.toRingHom (genPolyA u) = genPolyA (g ∘ u) := by
  simp only [genPolyA, Polynomial.map_sum, Polynomial.map_mul, Polynomial.map_C,
    Polynomial.map_pow, Polynomial.map_X, AlgHom.toRingHom_eq_coe, RingHom.coe_coe,
    Function.comp_apply]

lemma map_fhCoeffA {B : Type*} [CommRing B] [Algebra ℂ B] (g : A →ₐ[ℂ] B)
    (a : ℕ) {b : ℕ} (u : Fin (b + 1) → A) (k : Fin (a * b + 1)) :
    g (fhCoeffA a u k) = fhCoeffA a (g ∘ u) k := by
  simp only [fhCoeffA, ← map_genPolyA g u, ← Polynomial.map_pow, Polynomial.coeff_map,
    AlgHom.toRingHom_eq_coe, RingHom.coe_coe]

lemma map_jacEntryA {B : Type*} [CommRing B] [Algebra ℂ B] (g : A →ₐ[ℂ] B)
    (a : ℕ) {b : ℕ} (u : Fin (b + 1) → A) (m : Fin (a * b + b - 1)) (k : Fin (a * b + 1)) :
    g (jacEntryA a u m k) = jacEntryA a (g ∘ u) m k := by
  simp only [jacEntryA]
  split_ifs with h
  · rw [map_smul]; rfl
  · exact map_zero g

lemma map_thetaA {B : Type*} [CommRing B] [Algebra ℂ B] (g : A →ₐ[ℂ] B)
    (a : ℕ) {b : ℕ} (u : Fin (b + 1) → A) (v : Fin (a * b + 1) → A) :
    g (thetaA a u v) = thetaA a (g ∘ u) (g ∘ v) := by
  simp only [thetaA, LinearMap.coe_mk, AddHom.coe_mk, map_sum, map_mul, map_fhCoeffA,
    Function.comp_apply]

lemma map_phiA {B : Type*} [CommRing B] [Algebra ℂ B] (g : A →ₐ[ℂ] B)
    (a : ℕ) {b : ℕ} (u : Fin (b + 1) → A) (w : Fin (a * b + b - 1) → A) (k : Fin (a * b + 1)) :
    g (phiA a u w k) = phiA a (g ∘ u) (g ∘ w) k := by
  simp only [phiA, LinearMap.coe_mk, AddHom.coe_mk, map_sum, map_mul, map_jacEntryA,
    Function.comp_apply]

end AnyAlg

/-! ### Part 3: Local Splitting Over Any Local `ℂ`-Algebra `B` Where Some `u_j` Is a Unit -/

/-- Over any field `κ` of characteristic 0, if some `u_j ≠ 0`, then `range (phiA a u) = ker (thetaA a u)`. -/
lemma field_range_phiA_eq_ker_thetaA {κ : Type*} [Field κ] [Algebra ℂ κ]
    {a b : ℕ} (ha : 1 ≤ a) (hb : 1 ≤ b) (u : Fin (b + 1) → κ)
    (hu : ∃ j : Fin (b + 1), u j ≠ 0) :
    LinearMap.range (phiA a u) = LinearMap.ker (thetaA a u) := by
  have : CharZero κ := charZero_of_injective_algebraMap (algebraMap ℂ κ).injective
  apply le_antisymm
  · rintro _ ⟨w, rfl⟩
    exact thetaA_comp_phiA ha u w
  · intro v hv
    by_contra hnot
    -- Construct a linear functional `L` vanishing on `range (phiA a u)` with `L v ≠ 0`!
    let U : Submodule κ (Fin (a * b + 1) → κ) := LinearMap.range (phiA a u)
    have hv_ne : Submodule.Quotient.mk (p := U) v ≠ 0 := by
      intro h0; exact hnot ((Submodule.Quotient.mk_eq_zero U).1 h0)
    let Bq := Module.Basis.ofVectorSpace κ ((Fin (a * b + 1) → κ) ⧸ U)
    have hrepr_ne : Bq.repr (Submodule.Quotient.mk (p := U) v) ≠ 0 := by
      intro h0; exact hv_ne (Bq.repr.injective (by rwa [map_zero]))
    have hex_i : ∃ i, Bq.coord i (Submodule.Quotient.mk (p := U) v) ≠ 0 := by
      by_contra hall; push Not at hall
      apply hrepr_ne; ext i; exact hall i
    obtain ⟨i₀, hi₀⟩ := hex_i
    let Lbar : ((Fin (a * b + 1) → κ) ⧸ U) →ₗ[κ] κ := Bq.coord i₀
    have hLbar : Lbar (Submodule.Quotient.mk (p := U) v) ≠ 0 := hi₀
    let L : (Fin (a * b + 1) → κ) →ₗ[κ] κ := Lbar.comp (Submodule.mkQ U)
    have hL_U : ∀ x ∈ U, L x = 0 := fun x hx => by
      simp only [L, LinearMap.comp_apply, Submodule.mkQ_apply,
        (Submodule.Quotient.mk_eq_zero U).2 hx, map_zero]
    have hLv : L v ≠ 0 := hLbar
    let f : Fin (a * b + 1) → κ := fun k => L (Pi.single k 1)
    have hL_eq : ∀ x : Fin (a * b + 1) → κ, L x = ∑ k : Fin (a * b + 1), x k * f k := by
      intro x
      have hx : x = ∑ k : Fin (a * b + 1), x k • Pi.single k (1 : κ) := by
        funext i; rw [Finset.sum_apply, Finset.sum_eq_single i]
        · simp
        · intro k _ hne; simp [Pi.single_eq_of_ne (Ne.symm hne)]
        · intro hni; exact (hni (Finset.mem_univ i)).elim
      conv_lhs => rw [hx]
      rw [map_sum]
      refine Finset.sum_congr rfl fun k _ => by rw [map_smul, smul_eq_mul]
    -- Show `omegaA a u f = 0`!
    have hω : omegaA a u f = 0 := by
      funext m
      have h0 : L (phiA a u (Pi.single m 1)) = 0 := hL_U _ ⟨Pi.single m 1, rfl⟩
      rw [hL_eq] at h0
      have hphi_m : ∀ k, phiA a u (Pi.single m 1) k = jacEntryA a u m k := by
        intro k
        simp only [phiA, LinearMap.coe_mk, AddHom.coe_mk]
        rw [Finset.sum_eq_single m]
        · simp
        · intro m' _ hne; rw [Pi.single_eq_of_ne hne, mul_zero]
        · intro hni; exact (hni (Finset.mem_univ m)).elim
      simpa only [omegaA, LinearMap.coe_mk, AddHom.coe_mk, Pi.zero_apply, hphi_m] using h0
    -- Deduce `F = C c * G^a`, hence `f k = c * fhCoeffA a u k`!
    let F : Polynomial κ := ∑ k : Fin (a * b + 1), Polynomial.C (f k) * Polynomial.X ^ k.val
    have hGne : genPolyA u ≠ 0 := by
      obtain ⟨j₀, hj₀⟩ := hu
      intro h0
      have := congr_arg (fun p : Polynomial κ => p.coeff j₀.val) h0
      rw [genPolyA_coeff, dif_pos j₀.isLt, Polynomial.coeff_zero] at this
      exact hj₀ this
    have hjac : Polynomial.C (a : κ) * F * Polynomial.derivative (genPolyA u) =
        Polynomial.derivative F * genPolyA u := by
      apply sub_eq_zero.1
      ext n
      rw [Polynomial.coeff_zero]
      by_cases hn : n < a * b + b - 1
      · have hm := congr_fun hω ⟨n, hn⟩
        rw [omegaA_eq_poly_coeff] at hm
        exact hm
      · exact poly_jacobian_coeff_hi ha hb u f (by omega)
    obtain ⟨c, hc⟩ := poly_jacobian_eq_zero_imp ha hGne hjac
    have hf_eq : ∀ k : Fin (a * b + 1), f k = c * fhCoeffA a u k := by
      intro k
      have hk := congr_arg (fun p : Polynomial κ => p.coeff k.val) hc
      rw [Polynomial.coeff_C_mul] at hk
      have hFk : F.coeff k.val = f k := by
        simp only [F, Polynomial.finsetSum_coeff, Polynomial.coeff_C_mul, Polynomial.coeff_X_pow,
          mul_ite, mul_one, mul_zero]
        rw [Finset.sum_eq_single k]
        · simp
        · intro k' _ hne; rw [if_neg]; intro heq; exact hne (Fin.ext heq.symm)
        · intro hni; exact (hni (Finset.mem_univ k)).elim
      rwa [hFk] at hk
    apply hLv
    rw [hL_eq]
    have hsum : ∑ k : Fin (a * b + 1), v k * f k = c * thetaA a u v := by
      simp only [hf_eq, thetaA, LinearMap.coe_mk, AddHom.coe_mk, Finset.mul_sum]
      refine Finset.sum_congr rfl fun k _ => by ring
    rw [hsum, LinearMap.mem_ker.1 hv, mul_zero]

/-- **Main Local Splitting Theorem**: Over any local `ℂ`-algebra `B` where at least one `u_j`
is a unit (`1 ≤ a`, `1 ≤ b`), the binary Jacobian sequence splits completely with explicit
free bases `B^{b-1}`, `B^{a*b}`, `B`! -/
theorem local_splitting_over_localRing {B : Type*} [CommRing B] [IsLocalRing B] [Algebra ℂ B]
    {a b : ℕ} (ha : 1 ≤ a) (hb : 1 ≤ b) (u : Fin (b + 1) → B)
    (hu : ∃ j : Fin (b + 1), IsUnit (u j)) :
    ∃ (e1 : ((Fin (b - 1) → B) × (Fin (a * b) → B)) ≃ₗ[B] (Fin (a * b + b - 1) → B))
      (e0 : ((Fin (a * b) → B) × B) ≃ₗ[B] (Fin (a * b + 1) → B)),
      (∀ x y, phiA a u (e1 (x, y)) = e0 (y, 0)) ∧
      (∀ y z, thetaA a u (e0 (y, z)) = z) := by
  let κ := IsLocalRing.ResidueField B
  let π : B →+* κ := IsLocalRing.residue B
  let _instAlg : Algebra ℂ κ := RingHom.toAlgebra (π.comp (algebraMap ℂ B))
  let πAlg : B →ₐ[ℂ] κ :=
    { toRingHom := π
      commutes' := fun _ => rfl }
  have hπ_surj : Function.Surjective π := IsLocalRing.residue_surjective
  let uκ : Fin (b + 1) → κ := πAlg ∘ u
  have huκ : ∃ j : Fin (b + 1), uκ j ≠ 0 := by
    obtain ⟨j₀, hj₀⟩ := hu
    refine ⟨j₀, ?_⟩
    exact (hj₀.map π).ne_zero
  -- Step 1: Some `fhCoeffA a u k₀` is a unit in `B`!
  have hGκ_ne : genPolyA uκ ≠ 0 := by
    obtain ⟨j₀, hj₀⟩ := huκ
    intro h0
    have := congr_arg (fun p : Polynomial κ => p.coeff j₀.val) h0
    rw [genPolyA_coeff, dif_pos j₀.isLt, Polynomial.coeff_zero] at this
    exact hj₀ this
  have hGa_ne : (genPolyA uκ) ^ a ≠ 0 := pow_ne_zero a hGκ_ne
  have hex_k0 : ∃ k₀ : Fin (a * b + 1), fhCoeffA a uκ k₀ ≠ 0 := by
    by_contra hall
    push Not at hall
    apply hGa_ne
    rw [genPolyA_pow_eq_sum a uκ]
    refine Finset.sum_eq_zero fun k _ => by rw [hall k, map_zero, zero_mul]
  obtain ⟨k₀, hk₀κ⟩ := hex_k0
  have hk₀_unit : IsUnit (fhCoeffA a u k₀) := by
    rw [← IsLocalRing.notMem_maximalIdeal]
    intro hmem
    apply hk₀κ
    rw [← map_fhCoeffA πAlg a u k₀]
    exact (IsLocalRing.residue_eq_zero_iff _).2 hmem
  obtain ⟨u₀, hu₀⟩ := hk₀_unit
  let c₀ : B := ↑u₀⁻¹
  have hc₀ : c₀ * fhCoeffA a u k₀ = 1 := by
    rw [← hu₀]; exact Units.inv_mul u₀
  -- Step 2: Build explicit `e0 : ((Fin (a*b) → B) × B) ≃ₗ[B] (Fin (a*b+1) → B)`!
  have hcard_ne : Fintype.card (Fin (a * b)) = Fintype.card {k : Fin (a * b + 1) // k ≠ k₀} := by
    rw [Fintype.card_fin, Fintype.card_subtype_compl, Fintype.card_fin, Fintype.card_unique]
    omega
  let idx : Fin (a * b) ≃ {k : Fin (a * b + 1) // k ≠ k₀} := Fintype.equivOfCardEq hcard_ne
  have hsum_split : ∀ (f : Fin (a * b + 1) → B),
      (∑ k : Fin (a * b + 1), f k) = f k₀ + ∑ i : Fin (a * b), f (idx i).1 := by
    intro f
    rw [← Finset.add_sum_erase _ _ (Finset.mem_univ k₀)]
    congr 1
    symm
    refine Finset.sum_bij (fun i _ => (idx i).1)
      (fun i _ => Finset.mem_erase.2 ⟨(idx i).2, Finset.mem_univ _⟩)
      (fun i₁ _ i₂ _ h => idx.injective (Subtype.ext h))
      (fun k hk => ⟨idx.symm ⟨k, (Finset.mem_erase.1 hk).1⟩, Finset.mem_univ _, by simp⟩)
      (fun _ _ => rfl)
  let e0_to : ((Fin (a * b) → B) × B) → (Fin (a * b + 1) → B) := fun p k =>
    if hk : k = k₀ then
      c₀ * (p.2 - ∑ i : Fin (a * b), p.1 i * fhCoeffA a u (idx i).1)
    else
      p.1 (idx.symm ⟨k, hk⟩)
  let e0_inv : (Fin (a * b + 1) → B) → ((Fin (a * b) → B) × B) := fun v =>
    (fun i => v (idx i).1, thetaA a u v)
  have he0_theta : ∀ p : (Fin (a * b) → B) × B, thetaA a u (e0_to p) = p.2 := by
    intro p
    simp only [thetaA, LinearMap.coe_mk, AddHom.coe_mk]
    rw [hsum_split]
    have hk0_term : e0_to p k₀ * fhCoeffA a u k₀ =
        p.2 - ∑ i : Fin (a * b), p.1 i * fhCoeffA a u (idx i).1 := by
      simp only [e0_to, ↓reduceDIte]
      calc c₀ * (p.2 - ∑ i, p.1 i * fhCoeffA a u (idx i).1) * fhCoeffA a u k₀
          = (c₀ * fhCoeffA a u k₀) * (p.2 - ∑ i, p.1 i * fhCoeffA a u (idx i).1) := by ring
        _ = p.2 - ∑ i, p.1 i * fhCoeffA a u (idx i).1 := by rw [hc₀, one_mul]
    have hrest : ∀ i : Fin (a * b), e0_to p (idx i).1 * fhCoeffA a u (idx i).1 =
        p.1 i * fhCoeffA a u (idx i).1 := by
      intro i
      simp only [e0_to, dif_neg (idx i).2, Subtype.coe_eta, Equiv.symm_apply_apply]
    rw [hk0_term, Finset.sum_congr rfl (fun i _ => hrest i), sub_add_cancel]
  let e0 : ((Fin (a * b) → B) × B) ≃ₗ[B] (Fin (a * b + 1) → B) :=
    { toFun := e0_to
      invFun := e0_inv
      map_add' := fun p q => by
        funext k; simp only [e0_to, Pi.add_apply, Prod.fst_add, Prod.snd_add]
        split_ifs with hk
        · simp only [add_mul, Finset.sum_add_distrib]; ring
        · rfl
      map_smul' := fun r p => by
        funext k; simp only [e0_to, Pi.smul_apply, Prod.smul_fst, Prod.smul_snd, RingHom.id_apply,
          smul_eq_mul]
        split_ifs with hk
        · simp only [mul_assoc, ← Finset.mul_sum]; ring
        · rfl
      left_inv := fun p => by
        apply Prod.ext
        · funext i
          simp only [e0_inv, e0_to, dif_neg (idx i).2, Subtype.coe_eta, Equiv.symm_apply_apply]
        · exact he0_theta p
      right_inv := fun v => by
        funext k
        simp only [e0_to, e0_inv]
        by_cases hk : k = k₀
        · rw [dif_pos hk, hk]
          have hth : thetaA a u v = v k₀ * fhCoeffA a u k₀ +
              ∑ i : Fin (a * b), v (idx i).1 * fhCoeffA a u (idx i).1 := by
            simp only [thetaA, LinearMap.coe_mk, AddHom.coe_mk]; exact hsum_split _
          rw [hth, add_sub_cancel_right]
          calc c₀ * (v k₀ * fhCoeffA a u k₀) = (c₀ * fhCoeffA a u k₀) * v k₀ := by ring
            _ = v k₀ := by rw [hc₀, one_mul]
        · rw [dif_neg hk]
          have : (idx (idx.symm ⟨k, hk⟩)).1 = k := by simp
          rw [this] }
  -- Step 3: Define `q : B^{a*b+b-1} →ₗ[B] B^{a*b}` via `q w i = phiA a u w (idx i).1`!
  let q : (Fin (a * b + b - 1) → B) →ₗ[B] (Fin (a * b) → B) :=
    { toFun := fun w i => phiA a u w (idx i).1
      map_add' := fun w₁ w₂ => by funext i; simp [map_add]
      map_smul' := fun r w => by funext i; simp [map_smul] }
  have hphi_eq_e0 : ∀ w, phiA a u w = e0 (q w, 0) := by
    intro w
    apply e0.symm.injective
    rw [LinearEquiv.symm_apply_apply]
    apply Prod.ext
    · rfl
    · exact thetaA_comp_phiA ha u w
  -- Also define `qκ` over the residue field `κ`!
  let qκ : (Fin (a * b + b - 1) → κ) →ₗ[κ] (Fin (a * b) → κ) :=
    { toFun := fun w i => phiA a uκ w (idx i).1
      map_add' := fun w₁ w₂ => by funext i; simp [map_add]
      map_smul' := fun r w => by funext i; simp [map_smul] }
  have hqκ_surj : Function.Surjective qκ := by
    intro y
    -- Build `v ∈ ker (thetaA a uκ)` with `v (idx i).1 = y i`!
    let c₀κ : κ := (fhCoeffA a uκ k₀)⁻¹
    let v : Fin (a * b + 1) → κ := fun k =>
      if hk : k = k₀ then -c₀κ * ∑ i : Fin (a * b), y i * fhCoeffA a uκ (idx i).1
      else y (idx.symm ⟨k, hk⟩)
    have hv_ker : v ∈ LinearMap.ker (thetaA a uκ) := by
      rw [LinearMap.mem_ker]
      simp only [thetaA, LinearMap.coe_mk, AddHom.coe_mk]
      have hsplitκ : ∀ (f : Fin (a * b + 1) → κ),
          (∑ k : Fin (a * b + 1), f k) = f k₀ + ∑ i : Fin (a * b), f (idx i).1 := by
        intro f
        rw [← Finset.add_sum_erase _ _ (Finset.mem_univ k₀)]
        congr 1; symm
        refine Finset.sum_bij (fun i _ => (idx i).1)
          (fun i _ => Finset.mem_erase.2 ⟨(idx i).2, Finset.mem_univ _⟩)
          (fun i₁ _ i₂ _ h => idx.injective (Subtype.ext h))
          (fun k hk => ⟨idx.symm ⟨k, (Finset.mem_erase.1 hk).1⟩, Finset.mem_univ _, by simp⟩)
          (fun _ _ => rfl)
      rw [hsplitκ]
      have h1 : v k₀ * fhCoeffA a uκ k₀ = -∑ i : Fin (a * b), y i * fhCoeffA a uκ (idx i).1 := by
        simp only [v, ↓reduceDIte, c₀κ]
        calc -(fhCoeffA a uκ k₀)⁻¹ * (∑ i, y i * fhCoeffA a uκ (idx i).1) * fhCoeffA a uκ k₀
            = -((fhCoeffA a uκ k₀)⁻¹ * fhCoeffA a uκ k₀) * ∑ i, y i * fhCoeffA a uκ (idx i).1 := by ring
          _ = -∑ i, y i * fhCoeffA a uκ (idx i).1 := by rw [inv_mul_cancel₀ hk₀κ, neg_one_mul]
      have h2 : ∀ i, v (idx i).1 * fhCoeffA a uκ (idx i).1 = y i * fhCoeffA a uκ (idx i).1 := by
        intro i; simp only [v, dif_neg (idx i).2, Subtype.coe_eta, Equiv.symm_apply_apply]
      rw [h1, Finset.sum_congr rfl (fun i _ => h2 i), neg_add_cancel]
    rw [← field_range_phiA_eq_ker_thetaA ha hb uκ huκ] at hv_ker
    obtain ⟨w, hw⟩ := hv_ker
    refine ⟨w, funext fun i => ?_⟩
    change phiA a uκ w (idx i).1 = y i
    rw [hw]
    simp only [v, dif_neg (idx i).2, Subtype.coe_eta, Equiv.symm_apply_apply]
  -- Step 4: Lift surjectivity of `qκ` to `q` via Nakayama's Lemma!
  have hq_surj : Function.Surjective q := by
    suffices hrange : LinearMap.range q = ⊤ by
      intro y
      have hy : y ∈ LinearMap.range q := hrange.symm ▸ Submodule.mem_top
      exact hy
    apply eq_top_iff.2
    apply Submodule.le_of_le_smul_of_le_jacobson_bot
      (I := IsLocalRing.maximalIdeal B) (N := LinearMap.range q) (N' := ⊤)
    · exact Module.Finite.fg_top
    · exact IsLocalRing.maximalIdeal_le_jacobson ⊥
    · intro y _
      obtain ⟨wκ, hwκ⟩ := hqκ_surj (πAlg ∘ y)
      have hlift : ∀ m : Fin (a * b + b - 1), ∃ r : B, π r = wκ m := fun m => hπ_surj (wκ m)
      choose w hw using hlift
      have hπw : (πAlg ∘ w) = wκ := funext hw
      have hdiff_mem : y - q w ∈ IsLocalRing.maximalIdeal B • (⊤ : Submodule B (Fin (a * b) → B)) := by
        have hdecomp : y - q w = ∑ i : Fin (a * b), ((y - q w) i) • Pi.single i (1 : B) := by
          funext j; rw [Finset.sum_apply, Finset.sum_eq_single j]
          · simp
          · intro i _ hne; simp [Pi.single_eq_of_ne (Ne.symm hne)]
          · intro hni; exact (hni (Finset.mem_univ j)).elim
        rw [hdecomp]
        refine Submodule.sum_mem _ fun i _ => ?_
        refine Submodule.smul_mem_smul ?_ Submodule.mem_top
        rw [← IsLocalRing.residue_eq_zero_iff]
        change πAlg (y i - phiA a u w (idx i).1) = 0
        rw [map_sub, map_phiA, hπw]
        have hi := congr_fun hwκ i
        simp only [qκ, LinearMap.coe_mk, AddHom.coe_mk, Function.comp_apply] at hi
        rw [hi, sub_self]
      have hy_eq : y = q w + (y - q w) := by abel
      rw [hy_eq]
      exact Submodule.add_mem_sup ⟨w, rfl⟩ hdiff_mem
  -- Step 5: Pick a `B`-linear section `s : B^{a*b} →ₗ[B] B^{a*b+b-1}` of `q`!
  have hs_ex : ∀ i : Fin (a * b), ∃ w : Fin (a * b + b - 1) → B, q w = Pi.single i 1 :=
    fun i => hq_surj (Pi.single i 1)
  choose s_vec hs_vec using hs_ex
  let s : (Fin (a * b) → B) →ₗ[B] (Fin (a * b + b - 1) → B) :=
    { toFun := fun y => ∑ i : Fin (a * b), y i • s_vec i
      map_add' := fun y₁ y₂ => by simp [add_smul, Finset.sum_add_distrib]
      map_smul' := fun r y => by simp [Finset.smul_sum, smul_smul] }
  have hq_s : ∀ y, q (s y) = y := by
    intro y
    simp only [s, LinearMap.coe_mk, AddHom.coe_mk, map_sum, map_smul, hs_vec]
    funext j; rw [Finset.sum_apply, Finset.sum_eq_single j]
    · simp
    · intro i _ hne; simp [Pi.single_eq_of_ne (Ne.symm hne)]
    · intro hni; exact (hni (Finset.mem_univ j)).elim
  -- Step 6: Compute `finrank κ (ker qκ) = b - 1` and lift a `κ`-basis into `ker q`!
  have hfinrank_ker : Module.finrank κ (LinearMap.ker qκ) = b - 1 := by
    have hrn := LinearMap.finrank_range_add_finrank_ker qκ
    have hrange : LinearMap.range qκ = ⊤ := LinearMap.range_eq_top.2 hqκ_surj
    rw [hrange, finrank_top, Module.finrank_fin_fun, Module.finrank_fin_fun] at hrn
    omega
  let β : Module.Basis (Fin (b - 1)) κ (LinearMap.ker qκ) :=
    Module.finBasisOfFinrankEq κ (LinearMap.ker qκ) hfinrank_ker
  have hlift_β : ∀ j : Fin (b - 1), ∃ w : Fin (a * b + b - 1) → B, πAlg ∘ w = (β j).1 := by
    intro j
    have h1 : ∀ m, ∃ r : B, π r = (β j).1 m := fun m => hπ_surj ((β j).1 m)
    choose w hw using h1
    exact ⟨w, funext hw⟩
  choose w_lift hw_lift using hlift_β
  let e_vec : Fin (b - 1) → (Fin (a * b + b - 1) → B) := fun j => w_lift j - s (q (w_lift j))
  have hq_e : ∀ j, q (e_vec j) = 0 := fun j => by
    simp only [e_vec, map_sub, hq_s, sub_self]
  have hπ_e : ∀ j, πAlg ∘ (e_vec j) = (β j).1 := by
    intro j
    funext m
    have hq_zero : ∀ i, πAlg (q (w_lift j) i) = 0 := by
      intro i
      change πAlg (phiA a u (w_lift j) (idx i).1) = 0
      rw [map_phiA, hw_lift j]
      have hker := congr_fun (LinearMap.mem_ker.1 (β j).2) i
      exact hker
    simp only [e_vec, Function.comp_apply, Pi.sub_apply, map_sub, s, LinearMap.coe_mk,
      AddHom.coe_mk, Finset.sum_apply, Pi.smul_apply, smul_eq_mul, map_sum, map_mul,
      hq_zero, zero_mul, Finset.sum_const_zero, sub_zero]
    exact congr_fun (hw_lift j) m
  -- Step 7: Assemble `Ψ : ((Fin (b-1) → B) × (Fin (a*b) → B)) →ₗ[B] (Fin (a*b+b-1) → B)`
  -- and prove it is an isomorphism via its square matrix determinant mod `𝔪`!
  let Ψ : ((Fin (b - 1) → B) × (Fin (a * b) → B)) →ₗ[B] (Fin (a * b + b - 1) → B) :=
    { toFun := fun p => ∑ j : Fin (b - 1), p.1 j • e_vec j + s p.2
      map_add' := fun p₁ p₂ => by
        simp only [Prod.fst_add, Prod.snd_add, Pi.add_apply, add_smul, Finset.sum_add_distrib, map_add]
        abel
      map_smul' := fun r p => by
        simp only [Prod.smul_fst, Prod.smul_snd, Pi.smul_apply, RingHom.id_apply, smul_add,
          Finset.smul_sum, smul_smul, map_smul, smul_eq_mul] }
  have hcard_sum : Fintype.card (Fin (b - 1) ⊕ Fin (a * b)) = Fintype.card (Fin (a * b + b - 1)) := by
    rw [Fintype.card_sum, Fintype.card_fin, Fintype.card_fin, Fintype.card_fin]; omega
  let μ : Fin (b - 1) ⊕ Fin (a * b) ≃ Fin (a * b + b - 1) := Fintype.equivOfCardEq hcard_sum
  let eqSum : ((Fin (b - 1) → B) × (Fin (a * b) → B)) ≃ₗ[B] (Fin (a * b + b - 1) → B) :=
    (LinearEquiv.sumArrowLequivProdArrow (Fin (b - 1)) (Fin (a * b)) B B).symm.trans
      (LinearEquiv.funCongrLeft B B μ.symm)
  let L : (Fin (a * b + b - 1) → B) →ₗ[B] (Fin (a * b + b - 1) → B) := Ψ.comp eqSum.symm.toLinearMap
  let M : Matrix (Fin (a * b + b - 1)) (Fin (a * b + b - 1)) B := LinearMap.toMatrix' L
  -- Show `(M.map π).mulVecLin` is injective over `κ`!
  have hMκ_inj : Function.Injective (Matrix.mulVecLin (M.map π)) := by
    rw [← LinearMap.ker_eq_bot]
    rw [Submodule.eq_bot_iff]
    intro v hv
    rw [LinearMap.mem_ker] at hv
    -- Decompose `v` along `μ`: `x j = v (μ (Sum.inl j))`, `y i = v (μ (Sum.inr i))`!
    let x : Fin (b - 1) → κ := fun j => v (μ (Sum.inl j))
    let y : Fin (a * b) → κ := fun i => v (μ (Sum.inr i))
    have hM_col : ∀ t m, M m t = L (Pi.single t 1) m := fun t m => by
      simp [M, LinearMap.toMatrix'_apply]
    have hL_inl : ∀ j, L (Pi.single (μ (Sum.inl j)) 1) = e_vec j := by
      intro j
      change Ψ (eqSum.symm (Pi.single (μ (Sum.inl j)) 1)) = e_vec j
      have heq : eqSum.symm (Pi.single (μ (Sum.inl j)) 1) = (Pi.single j 1, 0) := by
        apply eqSum.injective
        rw [LinearEquiv.apply_symm_apply]
        funext t
        obtain ⟨s', rfl⟩ := μ.surjective t
        cases s' with
        | inl j' =>
          simp only [eqSum, LinearEquiv.trans_apply, LinearEquiv.funCongrLeft_apply,
            LinearMap.funLeft_apply, Equiv.symm_apply_apply,
            LinearEquiv.sumArrowLequivProdArrow_symm_apply_inl]
          by_cases h : j' = j
          · subst h; simp
          · rw [Pi.single_eq_of_ne h, Pi.single_eq_of_ne (fun heq => h (Sum.inl.inj (μ.injective heq)))]
        | inr i' =>
          simp only [eqSum, LinearEquiv.trans_apply, LinearEquiv.funCongrLeft_apply,
            LinearMap.funLeft_apply, Equiv.symm_apply_apply,
            LinearEquiv.sumArrowLequivProdArrow_symm_apply_inr, Pi.zero_apply]
          rw [Pi.single_eq_of_ne (fun heq => by cases μ.injective heq)]
      rw [heq]
      simp only [Ψ, LinearMap.coe_mk, AddHom.coe_mk, map_zero, add_zero]
      rw [Finset.sum_eq_single j]
      · simp
      · intro j' _ hne; rw [Pi.single_eq_of_ne hne, zero_smul]
      · intro hni; exact (hni (Finset.mem_univ j)).elim
    have hL_inr : ∀ i, L (Pi.single (μ (Sum.inr i)) 1) = s_vec i := by
      intro i
      change Ψ (eqSum.symm (Pi.single (μ (Sum.inr i)) 1)) = s_vec i
      have heq : eqSum.symm (Pi.single (μ (Sum.inr i)) 1) = (0, Pi.single i 1) := by
        apply eqSum.injective
        rw [LinearEquiv.apply_symm_apply]
        funext t
        obtain ⟨s', rfl⟩ := μ.surjective t
        cases s' with
        | inl j' =>
          simp only [eqSum, LinearEquiv.trans_apply, LinearEquiv.funCongrLeft_apply,
            LinearMap.funLeft_apply, Equiv.symm_apply_apply,
            LinearEquiv.sumArrowLequivProdArrow_symm_apply_inl, Pi.zero_apply]
          rw [Pi.single_eq_of_ne (fun heq => by cases μ.injective heq)]
        | inr i' =>
          simp only [eqSum, LinearEquiv.trans_apply, LinearEquiv.funCongrLeft_apply,
            LinearMap.funLeft_apply, Equiv.symm_apply_apply,
            LinearEquiv.sumArrowLequivProdArrow_symm_apply_inr]
          by_cases h : i' = i
          · subst h; simp
          · rw [Pi.single_eq_of_ne h, Pi.single_eq_of_ne (fun heq => h (Sum.inr.inj (μ.injective heq)))]
      rw [heq]
      simp only [Ψ, LinearMap.coe_mk, AddHom.coe_mk, Pi.zero_apply, zero_smul,
        Finset.sum_const_zero, zero_add, s]
      rw [Finset.sum_eq_single i]
      · simp
      · intro i' _ hne; rw [Pi.single_eq_of_ne hne, zero_smul]
      · intro hni; exact (hni (Finset.mem_univ i)).elim
    -- Rewrite `hv : (M.map π).mulVec v = 0` as `∑ j, x j • (β j).1 + ∑ i, y i • (πAlg ∘ s_vec i) = 0`!
    have hcomb : (∑ j : Fin (b - 1), x j • (β j).1) + (∑ i : Fin (a * b), y i • (πAlg ∘ s_vec i)) = 0 := by
      funext m
      have hm := congr_fun hv m
      simp only [Matrix.mulVecLin_apply, Matrix.mulVec, dotProduct, Matrix.map_apply, Pi.zero_apply] at hm
      rw [← Equiv.sum_comp μ, Fintype.sum_sum_type] at hm
      simp only [hM_col, hL_inl, hL_inr] at hm
      rw [Pi.add_apply, Finset.sum_apply, Finset.sum_apply]
      have h1 : ∀ j, x j • (β j).1 m = π (e_vec j m) * v (μ (Sum.inl j)) := fun j => by
        rw [← congr_fun (hπ_e j) m]; simp [x, πAlg, mul_comm]
      have h2 : ∀ i, y i • (πAlg ∘ s_vec i) m = π (s_vec i m) * v (μ (Sum.inr i)) := fun i => by
        simp [y, πAlg, mul_comm]
      simp_rw [Pi.smul_apply, h1, h2]
      exact hm
    -- Apply `qκ` to `hcomb` to get `y = 0`!
    have hy0 : y = 0 := by
      have hq_comb := congr_arg qκ hcomb
      rw [map_zero, map_add, map_sum, map_sum] at hq_comb
      have hq_β : ∀ j : Fin (b - 1), qκ (x j • (β j).1) = 0 := fun j => by
        rw [map_smul, LinearMap.mem_ker.1 (β j).2, smul_zero]
      have hq_sκ : ∀ i : Fin (a * b), qκ (πAlg ∘ s_vec i) = Pi.single i 1 := fun i => by
        funext k
        change phiA a uκ (πAlg ∘ s_vec i) (idx k).1 = Pi.single (M := fun _ => κ) i (1 : κ) k
        rw [← map_phiA πAlg a u (s_vec i) (idx k).1]
        have := congr_fun (hs_vec i) k
        change phiA a u (s_vec i) (idx k).1 = Pi.single (M := fun _ => B) i (1 : B) k at this
        rw [this]
        by_cases hki : k = i
        · subst hki; simp
        · simp [Pi.single_eq_of_ne hki]
      simp_rw [hq_β, Finset.sum_const_zero, zero_add, map_smul, hq_sκ] at hq_comb
      funext k
      have hk := congr_fun hq_comb k
      rw [Finset.sum_apply, Finset.sum_eq_single k] at hk
      · simpa using hk
      · intro i _ hne; simp [Pi.single_eq_of_ne (Ne.symm hne)]
      · intro hni; exact (hni (Finset.mem_univ k)).elim
    -- Now `∑ j, x j • (β j).1 = 0`, so `x = 0` since `β` is a basis!
    rw [hy0] at hcomb
    simp only [Pi.zero_apply, zero_smul, Finset.sum_const_zero, add_zero] at hcomb
    have hx0 : x = 0 := by
      have hsub : ∑ j : Fin (b - 1), x j • β j = 0 := by
        apply Subtype.ext; simpa only [Submodule.coe_sum, SetLike.val_smul, Submodule.coe_zero] using hcomb
      have := β.linearIndependent
      rw [Fintype.linearIndependent_iff] at this
      funext j; exact this x hsub j
    funext t
    obtain ⟨s', rfl⟩ := μ.surjective t
    cases s' with
    | inl j => exact congr_fun hx0 j
    | inr i => exact congr_fun hy0 i
  -- Since `M.map π` is injective over `κ`, its determinant is nonzero, so `M.det` is a unit in `B`!
  have hdetκ_ne : (M.map π).det ≠ 0 := by
    let eκ := LinearEquiv.ofBijective (Matrix.mulVecLin (M.map π))
      ⟨hMκ_inj, LinearMap.injective_iff_surjective.1 hMκ_inj⟩
    let Nκ := LinearMap.toMatrix' eκ.symm.toLinearMap
    have hmul : Nκ * M.map π = 1 := by
      apply LinearMap.toMatrix'.symm.injective
      apply LinearMap.ext; intro v
      change (Matrix.toLin' (Nκ * M.map π)) v = (Matrix.toLin' 1) v
      rw [Matrix.toLin'_mul, Matrix.toLin'_one, LinearMap.comp_apply, LinearMap.id_apply]
      have h1 : Matrix.toLin' Nκ = eκ.symm.toLinearMap := LinearMap.toMatrix'.symm_apply_apply _
      have h2 : Matrix.toLin' (M.map π) = eκ.toLinearMap := rfl
      rw [h1, h2]
      exact eκ.symm_apply_apply v
    have hdet_mul := congr_arg Matrix.det hmul
    rw [Matrix.det_mul, Matrix.det_one] at hdet_mul
    exact right_ne_zero_of_mul_eq_one hdet_mul
  have hdet_unit : IsUnit M.det := by
    rw [← IsLocalRing.notMem_maximalIdeal]
    intro hmem
    apply hdetκ_ne
    have hmap_det : (M.map π).det = π M.det := (RingHom.map_det π M).symm
    rw [hmap_det]
    exact (IsLocalRing.residue_eq_zero_iff _).2 hmem
  have hM_unit : IsUnit M := (Matrix.isUnit_iff_isUnit_det M).2 hdet_unit
  obtain ⟨U, hU⟩ := hM_unit
  let Linv : (Fin (a * b + b - 1) → B) →ₗ[B] (Fin (a * b + b - 1) → B) :=
    Matrix.toLin' (↑U⁻¹ : Matrix (Fin (a * b + b - 1)) (Fin (a * b + b - 1)) B)
  have hL_left : ∀ v, Linv (L v) = v := fun v => by
    have h1 : L = Matrix.toLin' M := (LinearMap.toMatrix'.symm_apply_apply L).symm
    rw [h1, ← LinearMap.comp_apply, ← Matrix.toLin'_mul, ← hU, Units.inv_mul,
      Matrix.toLin'_one, LinearMap.id_apply]
  have hL_right : ∀ v, L (Linv v) = v := fun v => by
    have h1 : L = Matrix.toLin' M := (LinearMap.toMatrix'.symm_apply_apply L).symm
    rw [h1, ← LinearMap.comp_apply, ← Matrix.toLin'_mul, ← hU, Units.mul_inv,
      Matrix.toLin'_one, LinearMap.id_apply]
  let eL : (Fin (a * b + b - 1) → B) ≃ₗ[B] (Fin (a * b + b - 1) → B) :=
    LinearEquiv.ofLinearMap L Linv (LinearMap.ext hL_right) (LinearMap.ext hL_left)
  let e1 : ((Fin (b - 1) → B) × (Fin (a * b) → B)) ≃ₗ[B] (Fin (a * b + b - 1) → B) :=
    eqSum.trans eL
  refine ⟨e1, e0, ?_, fun y z => he0_theta (y, z)⟩
  intro x y
  have he1_eq : e1 (x, y) = Ψ (x, y) := by
    change L (eqSum (x, y)) = Ψ (x, y)
    simp [L]
  rw [he1_eq, hphi_eq_e0]
  congr 1
  apply Prod.ext
  · simp only [Ψ, LinearMap.coe_mk, AddHom.coe_mk, map_add, map_sum, map_smul, hq_e, smul_zero,
      Finset.sum_const_zero, zero_add, hq_s]
  · rfl

end MO181518_Mod3
end

section
namespace MO181518_Mod4d1
open MvPolynomial MO181518 MO181518_Mod3
noncomputable section
open scoped Classical
/-! ### Part 1: Extremal Coefficients of `G_u(T)^a` and Exact Monomial Division by `(X 0)^a` -/

section PolyDivision

/-- The universal polynomial tuple `u_j = X j ∈ Poly b`. -/
def uPoly (b : ℕ) : Fin (b + 1) → Poly b := fun j => MvPolynomial.X j

lemma fhCoeffA_uPoly_zero (a b : ℕ) :
    fhCoeffA a (uPoly b) ⟨0, Nat.succ_pos _⟩ = (MvPolynomial.X (0 : Fin (b + 1)) : Poly b) ^ a := by
  simp only [fhCoeffA]
  rw [Polynomial.coeff_zero_eq_eval_zero, Polynomial.eval_pow, ← Polynomial.coeff_zero_eq_eval_zero,
    genPolyA_coeff]
  simp [uPoly]

lemma poly_coeff_mul_top {R : Type*} [CommRing R] (P Q : Polynomial R) {m n : ℕ}
    (hm : P.natDegree ≤ m) (hn : Q.natDegree ≤ n) :
    (P * Q).coeff (m + n) = P.coeff m * Q.coeff n := by
  rw [Polynomial.coeff_mul, Finset.Nat.sum_antidiagonal_eq_sum_range_succ (fun i j => P.coeff i * Q.coeff j)]
  rw [Finset.sum_eq_single m]
  · simp
  · intro i hi hne
    rw [Finset.mem_range] at hi
    by_cases hlt : i < m
    · rw [Polynomial.coeff_eq_zero_of_natDegree_lt (by omega : Q.natDegree < m + n - i), mul_zero]
    · rw [Polynomial.coeff_eq_zero_of_natDegree_lt (by omega : P.natDegree < i), zero_mul]
  · intro hni; exact (hni (Finset.mem_range.2 (by omega))).elim

lemma fhCoeffA_uPoly_top (a b : ℕ) :
    fhCoeffA a (uPoly b) ⟨a * b, Nat.lt_succ_self _⟩ = (MvPolynomial.X (Fin.last b) : Poly b) ^ a := by
  simp only [fhCoeffA]
  induction a with
  | zero => simp
  | succ k ih =>
    rw [Nat.succ_mul, pow_succ, poly_coeff_mul_top _ _
      (le_trans Polynomial.natDegree_pow_le (Nat.mul_le_mul_left k (genPolyA_natDegree_le (uPoly b))))
      (genPolyA_natDegree_le (uPoly b)), ih, genPolyA_coeff]
    simp [uPoly, Fin.last]
    rw [pow_succ]

lemma scaleAlg_jacEntryA (a b : ℕ) (m : Fin (a * b + b - 1)) (k : Fin (a * b + 1)) :
    scaleAlg b (jacEntryA a (uPoly b) m k) = (2 : ℂ) • jacEntryA a (uPoly b) m k := by
  simp only [jacEntryA, uPoly]
  split_ifs with h
  · rw [map_smul, scaleAlg_X, ← smul_eq_C_mul, smul_comm]
  · rw [map_zero, smul_zero]

lemma scaleAlg_fhCoeffA (a b : ℕ) (k : Fin (a * b + 1)) :
    scaleAlg b (fhCoeffA a (uPoly b) k) = (2 : ℂ) ^ a • fhCoeffA a (uPoly b) k := by
  have hpoly : ∀ n : ℕ, scaleAlg b (((genPolyA (uPoly b)) ^ n).coeff k.val) =
      (2 : ℂ) ^ n • ((genPolyA (uPoly b)) ^ n).coeff k.val := by
    intro n
    have hmap : Polynomial.map (scaleAlg b : Poly b →+* Poly b) ((genPolyA (uPoly b)) ^ n) =
        Polynomial.C (C ((2 : ℂ) ^ n)) * (genPolyA (uPoly b)) ^ n := by
      rw [Polynomial.map_pow]
      have hg : Polynomial.map (scaleAlg b : Poly b →+* Poly b) (genPolyA (uPoly b)) =
          Polynomial.C (C (2 : ℂ)) * genPolyA (uPoly b) := by
        simp only [genPolyA, Polynomial.map_sum, Polynomial.map_mul, Polynomial.map_C,
          Polynomial.map_pow, Polynomial.map_X, Finset.mul_sum]
        refine Finset.sum_congr rfl fun j _ => ?_
        change Polynomial.C (scaleAlg b (X j)) * Polynomial.X ^ j.val = _
        rw [scaleAlg_X, Polynomial.C_mul, mul_assoc]
        rfl
      rw [hg, mul_pow, ← Polynomial.C_pow, ← map_pow]
    have hc := congr_arg (fun P : Polynomial (Poly b) => P.coeff k.val) hmap
    rw [Polynomial.coeff_map, Polynomial.coeff_C_mul, ← smul_eq_C_mul] at hc
    exact hc
  exact hpoly a

/-- Exact coefficientwise division of `P : Poly b` by `(X 0)^a` (drops terms with `μ 0 < a`). -/
def divX0Pow (a : ℕ) {b : ℕ} (P : Poly b) : Poly b :=
  ∑ μ ∈ P.support, if a ≤ μ 0 then MvPolynomial.monomial (μ - a • Finsupp.single (0 : Fin (b + 1)) 1) (P.coeff μ) else 0

lemma X_pow_eq_monomial (a : ℕ) {b : ℕ} (j : Fin (b + 1)) :
    (MvPolynomial.X j : Poly b) ^ a = MvPolynomial.monomial (a • Finsupp.single j 1) (1 : ℂ) := by
  rw [MvPolynomial.X, MvPolynomial.monomial_pow, one_pow]

lemma X0_pow_mul_divX0Pow {a b : ℕ} {P : Poly b}
    (hdiv : ∀ μ : Fin (b + 1) →₀ ℕ, μ 0 < a → P.coeff μ = 0) :
    (MvPolynomial.X (0 : Fin (b + 1)) : Poly b) ^ a * divX0Pow a P = P := by
  rw [divX0Pow, X_pow_eq_monomial, Finset.mul_sum]
  conv_rhs => rw [P.as_sum]
  refine Finset.sum_congr rfl fun μ hμ => ?_
  have hge : a ≤ μ 0 := by
    by_contra hlt; push Not at hlt
    exact (MvPolynomial.mem_support_iff.1 hμ) (hdiv μ hlt)
  rw [if_pos hge, MvPolynomial.monomial_mul, one_mul]
  refine congr_arg (fun ν => MvPolynomial.monomial ν (P.coeff μ)) (Finsupp.ext fun j => ?_)
  simp only [Finsupp.add_apply, Finsupp.tsub_apply, Finsupp.smul_apply, smul_eq_mul,
    Finsupp.single_apply]
  by_cases hj : j = 0
  · subst hj; rw [if_pos rfl, mul_one]; omega
  · rw [if_neg (Ne.symm hj)]; simp

lemma divX0Pow_scaleAlg {a b D : ℕ} (haD : a ≤ D) {P : Poly b}
    (hP : scaleAlg b P = (2 : ℂ) ^ D • P) :
    scaleAlg b (divX0Pow a P) = (2 : ℂ) ^ (D - a) • divX0Pow a P := by
  have hhom : P.IsHomogeneous D := (isHomogeneous_iff_scaleAlg b D P).2 hP
  rw [divX0Pow, map_sum, Finset.smul_sum]
  refine Finset.sum_congr rfl fun μ hμ => ?_
  by_cases hge : a ≤ μ 0
  · rw [if_pos hge, scaleAlg_monomial]
    have hdeg_μ : (μ.sum fun _ k => k) = D := by
      simpa [Finsupp.weight_apply] using hhom (MvPolynomial.mem_support_iff.1 hμ)
    have hsum_eq : ((μ - a • Finsupp.single (0 : Fin (b + 1)) 1).sum fun _ k => k) + a =
        (μ.sum fun _ k => k) := by
      have h1 : ∀ f : Fin (b + 1) →₀ ℕ, (f.sum fun _ k => k) = ∑ j : Fin (b + 1), f j := fun f => by
        rw [Finsupp.sum_fintype _ _ (fun _ => rfl)]
      rw [h1, h1]
      let ν : Fin (b + 1) →₀ ℕ := μ - a • Finsupp.single (0 : Fin (b + 1)) 1
      have hsplit : ∑ j : Fin (b + 1), ν j + a =
          ∑ j : Fin (b + 1), (ν j + if j = 0 then a else 0) := by
        rw [Finset.sum_add_distrib, Finset.sum_ite_eq', if_pos (Finset.mem_univ _)]
      change ∑ j : Fin (b + 1), ν j + a = _
      rw [hsplit]
      refine Finset.sum_congr rfl fun j _ => ?_
      simp only [ν, Finsupp.coe_tsub, Finsupp.coe_smul, Pi.sub_apply, Pi.smul_apply, smul_eq_mul,
        Finsupp.single_apply]
      by_cases hj : j = 0
      · subst hj; simp only [↓reduceIte, mul_one]; omega
      · rw [if_neg hj, if_neg (Ne.symm hj)]; simp
    have hdeg_sub : ((μ - a • Finsupp.single (0 : Fin (b + 1)) 1).sum fun _ k => k) = D - a := by omega
    rw [hdeg_sub]
  · rw [if_neg hge, map_zero, smul_zero]

lemma coeff_mul_X_pow_zero_of_lt {a b : ℕ} (hb : 1 ≤ b) {P Q : Poly b}
    (heq : P * (MvPolynomial.X (Fin.last b) : Poly b) ^ a = Q * (MvPolynomial.X (0 : Fin (b + 1)) : Poly b) ^ a)
    (μ : Fin (b + 1) →₀ ℕ) (hμ : μ 0 < a) : P.coeff μ = 0 := by
  let ν : Fin (b + 1) →₀ ℕ := μ + a • Finsupp.single (Fin.last b) 1
  have hL : (P * (MvPolynomial.X (Fin.last b) : Poly b) ^ a).coeff ν = P.coeff μ := by
    rw [X_pow_eq_monomial, MvPolynomial.coeff_mul_monomial, mul_one]
  have hR : (Q * (MvPolynomial.X (0 : Fin (b + 1)) : Poly b) ^ a).coeff ν = 0 := by
    rw [X_pow_eq_monomial, MvPolynomial.coeff_mul]
    refine Finset.sum_eq_zero fun x hx => ?_
    have hx' : x.1 + x.2 = ν := Finset.HasAntidiagonal.mem_antidiagonal.1 hx
    by_cases hx2 : x.2 = a • Finsupp.single (0 : Fin (b + 1)) 1
    · exfalso
      have h0 := congr_arg (fun f : Fin (b + 1) →₀ ℕ => f 0) hx'
      rw [hx2] at h0
      have hne : (Fin.last b : Fin (b + 1)) ≠ 0 := by
        intro h; have := congr_arg Fin.val h; simp [Fin.last] at this; omega
      simp only [ν, Finsupp.coe_add, Finsupp.coe_smul, Pi.add_apply, Pi.smul_apply, smul_eq_mul,
        Finsupp.single_apply, ↓reduceIte, if_neg hne, mul_one, mul_zero, add_zero] at h0
      omega
    · rw [MvPolynomial.coeff_monomial, if_neg (Ne.symm hx2), mul_zero]
  rw [← hL, heq, hR]

end PolyDivision

/-! ### Part 2: Jacobian Minors, Universal Cramer Identity, and `vEtaPoly` -/

section MinorsAndVEta

variable {A : Type*} [CommRing A] [Algebra ℂ A]

lemma compl_card_eq {a b : ℕ} (hb : 2 ≤ b) {S : Finset (Fin (a * b + b - 1))} (hS : S.card = b - 1) :
    Sᶜ.card = a * b := by
  have h := Finset.card_add_card_compl S
  simp only [Fintype.card_fin] at h
  omega

/-- The `(a*b) × (a*b)` minor matrix of `jacEntryA a u` on rows `Sᶜ` and columns `{k}ᶜ`. -/
def minorMat {a b : ℕ} (hb : 2 ≤ b) (u : Fin (b + 1) → A)
    (S : Finset (Fin (a * b + b - 1))) (hS : S.card = b - 1) (k : Fin (a * b + 1)) :
    Matrix (Fin (a * b)) (Fin (a * b)) A :=
  fun i j => jacEntryA a u (Sᶜ.orderEmbOfFin (compl_card_eq hb hS) i) (k.succAbove j)

/-- The determinant of `minorMat`. -/
def minorDet {a b : ℕ} (hb : 2 ≤ b) (u : Fin (b + 1) → A)
    (S : Finset (Fin (a * b + b - 1))) (hS : S.card = b - 1) (k : Fin (a * b + 1)) : A :=
  (minorMat hb u S hS k).det

/-- **Universal Cramer Identity** over ANY commutative `ℂ`-algebra `A`:
`(-1)^k₁ * minorDet S k₁ * fhCoeff k₂ = (-1)^k₂ * minorDet S k₂ * fhCoeff k₁`! -/
theorem minorDet_cramer {a b : ℕ} (ha : 1 ≤ a) (hb : 2 ≤ b) (u : Fin (b + 1) → A)
    (S : Finset (Fin (a * b + b - 1))) (hS : S.card = b - 1) (k₁ k₂ : Fin (a * b + 1)) :
    (-1 : A) ^ k₁.val * minorDet hb u S hS k₁ * fhCoeffA a u k₂ =
      (-1 : A) ^ k₂.val * minorDet hb u S hS k₂ * fhCoeffA a u k₁ := by
  let M : Matrix (Fin (a * b + 1)) (Fin (a * b + 1)) A := fun r c =>
    Fin.cases (if c = k₁ then (1 : A) else 0)
      (fun i => jacEntryA a u (Sᶜ.orderEmbOfFin (compl_card_eq hb hS) i) c) r
  have hsub : ∀ k : Fin (a * b + 1), M.submatrix Fin.succ k.succAbove = minorMat hb u S hS k := by
    intro k; ext i j; rfl
  have hMdet : M.det = (-1 : A) ^ k₁.val * minorDet hb u S hS k₁ := by
    rw [Matrix.det_succ_row_zero M, Finset.sum_eq_single k₁]
    · simp only [M, Fin.cases_zero, ↓reduceIte, mul_one, hsub, minorDet]
    · intro j _ hne; simp only [M, Fin.cases_zero, if_neg hne, mul_zero, zero_mul]
    · intro hni; exact (hni (Finset.mem_univ _)).elim
  have hMv : M.mulVec (fhCoeffA a u) = Pi.single (0 : Fin (a * b + 1)) (fhCoeffA a u k₁) := by
    funext r
    refine Fin.cases ?_ ?_ r
    · simp only [Matrix.mulVec, dotProduct, M, Fin.cases_zero, Pi.single_eq_same]
      rw [Finset.sum_eq_single k₁]
      · simp
      · intro j _ hne; simp [hne]
      · intro hni; exact (hni (Finset.mem_univ _)).elim
    · intro i
      simp only [Matrix.mulVec, dotProduct, M, Fin.cases_succ, Pi.single_eq_of_ne (Fin.succ_ne_zero i)]
      exact congr_fun (omegaA_fhCoeffA ha u) (Sᶜ.orderEmbOfFin (compl_card_eq hb hS) i)
  have hadj_vec : M.adjugate.mulVec (M.mulVec (fhCoeffA a u)) = M.det • fhCoeffA a u := by
    rw [Matrix.mulVec_mulVec, Matrix.adjugate_mul, Matrix.smul_mulVec, Matrix.one_mulVec]
  have hadj := congr_fun hadj_vec k₂
  rw [hMv] at hadj
  have hLHS : (M.det • fhCoeffA a u) k₂ = (-1 : A) ^ k₁.val * minorDet hb u S hS k₁ * fhCoeffA a u k₂ := by
    simp only [Pi.smul_apply, smul_eq_mul, hMdet]
  have hRHS : M.adjugate.mulVec (Pi.single (0 : Fin (a * b + 1)) (fhCoeffA a u k₁)) k₂ =
      (-1 : A) ^ k₂.val * minorDet hb u S hS k₂ * fhCoeffA a u k₁ := by
    simp only [Matrix.mulVec, dotProduct]
    rw [Finset.sum_eq_single (0 : Fin (a * b + 1))]
    · rw [Pi.single_eq_same, Matrix.adjugate_apply]
      -- Compute `M.updateRow 0 (Pi.single k₂ 1) |>.det` by expanding row 0!
      have hdet_upd : (M.updateRow 0 (Pi.single k₂ 1)).det = (-1 : A) ^ k₂.val * minorDet hb u S hS k₂ := by
        rw [Matrix.det_succ_row_zero, Finset.sum_eq_single k₂]
        · simp only [Matrix.updateRow_self, Pi.single_eq_same, mul_one]
          have hsm : (M.updateRow 0 (Pi.single k₂ 1)).submatrix Fin.succ k₂.succAbove = minorMat hb u S hS k₂ := by
            ext i j; simp only [Matrix.submatrix_apply, Matrix.updateRow_ne (Fin.succ_ne_zero i)]; rfl
          rw [hsm]; rfl
        · intro j _ hne
          simp only [Matrix.updateRow_self, Pi.single_eq_of_ne hne, mul_zero, zero_mul]
        · intro hni; exact (hni (Finset.mem_univ _)).elim
      rw [hdet_upd]
    · intro j _ hne; rw [Pi.single_eq_of_ne hne, mul_zero]
    · intro hni; exact (hni (Finset.mem_univ _)).elim
  rw [← hLHS, ← hRHS]
  exact hadj.symm

lemma minorDet_map {B : Type*} [CommRing B] [Algebra ℂ B] (φ : A →ₐ[ℂ] B)
    {a b : ℕ} (hb : 2 ≤ b) (u : Fin (b + 1) → A)
    (S : Finset (Fin (a * b + b - 1))) (hS : S.card = b - 1) (k : Fin (a * b + 1)) :
    φ (minorDet hb u S hS k) = minorDet hb (fun j => φ (u j)) S hS k := by
  change φ.toRingHom (minorMat hb u S hS k).det = _
  rw [RingHom.map_det]
  congr 1; ext i j
  simp only [RingHom.mapMatrix_apply, Matrix.map_apply, minorMat, jacEntryA]
  split_ifs with h
  · change φ ((_ : ℂ) • u _) = _; rw [map_smul]
  · exact map_zero φ

lemma scaleAlg_minorDet {a b : ℕ} (hb : 2 ≤ b)
    (S : Finset (Fin (a * b + b - 1))) (hS : S.card = b - 1) (k : Fin (a * b + 1)) :
    scaleAlg b (minorDet hb (uPoly b) S hS k) = (2 : ℂ) ^ (a * b) • minorDet hb (uPoly b) S hS k := by
  change (scaleAlg b).toAlgHom (minorDet hb (uPoly b) S hS k) = _
  rw [minorDet_map (scaleAlg b).toAlgHom]
  have hmat : minorMat hb (fun j => scaleAlg b (uPoly b j)) S hS k =
      ((2 : ℂ) • (1 : Poly b)) • minorMat hb (uPoly b) S hS k := by
    ext i j
    simp only [minorMat, Matrix.smul_apply, smul_eq_mul]
    have h1 : jacEntryA a (fun l => scaleAlg b (uPoly b l)) (Sᶜ.orderEmbOfFin (compl_card_eq hb hS) i) (k.succAbove j) =
        scaleAlg b (jacEntryA a (uPoly b) (Sᶜ.orderEmbOfFin (compl_card_eq hb hS) i) (k.succAbove j)) := by
      simp only [jacEntryA]; split_ifs <;> simp [map_smul]
    rw [h1, scaleAlg_jacEntryA, smul_mul_assoc, one_mul]
  change (minorMat hb (fun j => scaleAlg b (uPoly b j)) S hS k).det = _
  rw [hmat, Matrix.det_smul, Fintype.card_fin]
  simp only [smul_pow, one_pow, smul_mul_assoc, one_mul]; rfl

/-- **The Global Polynomial Cocycle Entry `vEtaPoly a b S hS : Poly b`**!
Defined as `(minorDet S 0) / (X 0)^a`, homogeneous of degree `a * b - a = (b - 1) * a`. -/
def vEtaPoly {a b : ℕ} (hb : 2 ≤ b) (S : Finset (Fin (a * b + b - 1))) (hS : S.card = b - 1) : Poly b :=
  divX0Pow a (minorDet hb (uPoly b) S hS ⟨0, Nat.succ_pos _⟩)

lemma X0_pow_mul_vEtaPoly {a b : ℕ} (ha : 1 ≤ a) (hb : 2 ≤ b)
    (S : Finset (Fin (a * b + b - 1))) (hS : S.card = b - 1) :
    (MvPolynomial.X (0 : Fin (b + 1)) : Poly b) ^ a * vEtaPoly hb S hS =
      minorDet hb (uPoly b) S hS ⟨0, Nat.succ_pos _⟩ := by
  apply X0_pow_mul_divX0Pow
  intro μ hμ
  have hcram := minorDet_cramer ha hb (uPoly b) S hS ⟨0, Nat.succ_pos _⟩ ⟨a * b, Nat.lt_succ_self _⟩
  simp only [pow_zero, one_mul, fhCoeffA_uPoly_zero, fhCoeffA_uPoly_top] at hcram
  exact coeff_mul_X_pow_zero_of_lt (by omega) hcram μ hμ

/-- **Master Global Identity**: for EVERY `k : Fin (a*b + 1)`,
`fhCoeffA a (uPoly b) k * vEtaPoly hb S hS = (-1)^k * minorDet hb (uPoly b) S hS k`! -/
theorem fhCoeffA_mul_vEtaPoly {a b : ℕ} (ha : 1 ≤ a) (hb : 2 ≤ b)
    (S : Finset (Fin (a * b + b - 1))) (hS : S.card = b - 1) (k : Fin (a * b + 1)) :
    fhCoeffA a (uPoly b) k * vEtaPoly hb S hS =
      (-1 : Poly b) ^ k.val * minorDet hb (uPoly b) S hS k := by
  have hX0_ne : (MvPolynomial.X (0 : Fin (b + 1)) : Poly b) ^ a ≠ 0 :=
    pow_ne_zero a (MvPolynomial.X_ne_zero _)
  apply mul_left_cancel₀ hX0_ne
  have hcram := minorDet_cramer ha hb (uPoly b) S hS ⟨0, Nat.succ_pos _⟩ k
  simp only [pow_zero, one_mul, fhCoeffA_uPoly_zero] at hcram
  calc (MvPolynomial.X 0 : Poly b) ^ a * (fhCoeffA a (uPoly b) k * vEtaPoly hb S hS)
      = ((MvPolynomial.X 0 : Poly b) ^ a * vEtaPoly hb S hS) * fhCoeffA a (uPoly b) k := by ring
    _ = minorDet hb (uPoly b) S hS ⟨0, Nat.succ_pos _⟩ * fhCoeffA a (uPoly b) k := by
        rw [X0_pow_mul_vEtaPoly ha hb S hS]
    _ = (-1 : Poly b) ^ k.val * minorDet hb (uPoly b) S hS k * (MvPolynomial.X 0 : Poly b) ^ a := hcram
    _ = (MvPolynomial.X 0 : Poly b) ^ a * ((-1 : Poly b) ^ k.val * minorDet hb (uPoly b) S hS k) := by ring

/-- **Homogeneity of `vEtaPoly`**: `vEtaPoly` is homogeneous of degree `(b - 1) * a` (`= a * b - a`)! -/
theorem scaleAlg_vEtaPoly {a b : ℕ} (hb : 2 ≤ b)
    (S : Finset (Fin (a * b + b - 1))) (hS : S.card = b - 1) :
    scaleAlg b (vEtaPoly hb S hS) = (2 : ℂ) ^ ((b - 1) * a) • vEtaPoly hb S hS := by
  have hle : a ≤ a * b := Nat.le_mul_of_pos_right a (by omega)
  have hsub : a * b - a = (b - 1) * a := by
    have : (b - 1) * a + a = a * b := by
      calc (b - 1) * a + a = (b - 1 + 1) * a := by ring
        _ = b * a := by rw [Nat.sub_add_cancel (by omega)]
        _ = a * b := mul_comm _ _
    omega
  rw [← hsub]
  exact divX0Pow_scaleAlg hle (scaleAlg_minorDet hb S hS ⟨0, Nat.succ_pos _⟩)

end MinorsAndVEta

/-- Shuffle sign `(-1)^(∑ j ∈ S, j.val)` on a subset `S ⊆ Fin N`. -/
def shufSgn {N : ℕ} (S : Finset (Fin N)) : ℂ :=
  (-1 : ℂ) ^ (∑ j ∈ S, j.val)

lemma shufSgn_insert {N : ℕ} {T : Finset (Fin N)} {m : Fin N} (hm : m ∉ T) :
    shufSgn (insert m T) = (-1 : ℂ) ^ m.val * shufSgn T := by
  simp only [shufSgn, Finset.sum_insert hm, pow_add]
end
end MO181518_Mod4d1
end

section
namespace MO181518_Mod4d2
open MvPolynomial MO181518 MO181518_Mod3 MO181518_Mod4d1
noncomputable section
open scoped Classical

/-- Strictly ordered pairs `(i, j)` in `Fin N × Fin N` with `i < j`. -/
def ordPairs (N : ℕ) : Finset (Fin N × Fin N) :=
  (Finset.univ ×ˢ Finset.univ).filter fun p => p.1 < p.2

/-- Sign of a permutation on `Fin N` equals `(-1)^(number of inversions)`, proved via Vandermonde. -/
lemma permSign_eq_invCard {N : ℕ} (ω : Equiv.Perm (Fin N)) :
    ((Equiv.Perm.sign ω : ℤ) : ℂ) =
      (-1 : ℂ) ^ (((ordPairs N).filter fun p => ω p.2 < ω p.1).card) := by
  let v : Fin N → ℂ := fun i => (i.val : ℂ)
  have hv_prod : ∀ f : Fin N → ℂ,
      (Matrix.vandermonde f).det = ∏ p ∈ ordPairs N, (f p.2 - f p.1) := fun f => by
    rw [Matrix.det_vandermonde]
    trans ∏ s ∈ (Finset.univ : Finset (Fin N)).sigma Finset.Ioi, (f s.2 - f s.1)
    · rw [Finset.prod_sigma']
    · refine Finset.prod_bij (fun s _ => (s.1, s.2)) ?_ ?_ ?_ ?_
      · intro s hs
        simp only [Finset.mem_sigma, Finset.mem_univ, Finset.mem_Ioi, true_and] at hs
        exact Finset.mem_filter.2 ⟨Finset.mem_product.2 ⟨Finset.mem_univ _, Finset.mem_univ _⟩, hs⟩
      · intro s₁ _ s₂ _ h
        exact Sigma.ext (congr_arg Prod.fst h) (heq_of_eq (congr_arg Prod.snd h))
      · intro p hp
        have hlt : p.1 < p.2 := (Finset.mem_filter.1 hp).2
        exact ⟨⟨p.1, p.2⟩, Finset.mem_sigma.2 ⟨Finset.mem_univ _, Finset.mem_Ioi.2 hlt⟩, rfl⟩
      · intro _ _; rfl
  have hv_ne : ∏ p ∈ ordPairs N, (v p.2 - v p.1) ≠ 0 := by
    rw [Finset.prod_ne_zero_iff]
    intro p hp
    have hlt : p.1 < p.2 := (Finset.mem_filter.1 hp).2
    have hne : (p.2.val : ℂ) ≠ (p.1.val : ℂ) := by exact_mod_cast (Fin.lt_def.1 hlt).ne'
    exact sub_ne_zero.2 hne
  have h1 : (Matrix.vandermonde (v ∘ ω)).det =
      ((Equiv.Perm.sign ω : ℤ) : ℂ) * (Matrix.vandermonde v).det := by
    have hsub : Matrix.vandermonde (v ∘ ω) = (Matrix.vandermonde v).submatrix ω id := by
      ext i j; rfl
    rw [hsub, Matrix.det_permute]
  have h2 : ∏ p ∈ ordPairs N, (v (ω p.2) - v (ω p.1)) =
      (-1 : ℂ) ^ (((ordPairs N).filter fun p => ω p.2 < ω p.1).card) *
        ∏ p ∈ ordPairs N, (v p.2 - v p.1) := by
    have hstep : ∀ p ∈ ordPairs N,
        v (ω p.2) - v (ω p.1) =
          (if ω p.2 < ω p.1 then (-1 : ℂ) else 1) *
            (if ω p.2 < ω p.1 then v (ω p.1) - v (ω p.2) else v (ω p.2) - v (ω p.1)) := by
      intro p _; split_ifs <;> ring
    rw [Finset.prod_congr rfl hstep, Finset.prod_mul_distrib]
    congr 1
    · rw [← Finset.prod_filter, Finset.prod_const]
    · let g : Fin N × Fin N → Fin N × Fin N := fun p =>
        if ω p.2 < ω p.1 then (ω p.2, ω p.1) else (ω p.1, ω p.2)
      refine Finset.prod_bij (fun p _ => g p) ?_ ?_ ?_ ?_
      · intro p hp
        have hlt : p.1 < p.2 := (Finset.mem_filter.1 hp).2
        have hne : ω p.1 ≠ ω p.2 := fun h => hlt.ne (ω.injective h)
        simp only [g, ordPairs, Finset.mem_filter, Finset.mem_product, Finset.mem_univ, true_and]
        split_ifs with h
        · exact h
        · exact lt_of_le_of_ne (not_lt.1 h) hne
      · intro p₁ hp₁ p₂ hp₂ h
        have hlt₁ : p₁.1 < p₁.2 := (Finset.mem_filter.1 hp₁).2
        have hlt₂ : p₂.1 < p₂.2 := (Finset.mem_filter.1 hp₂).2
        simp only [g] at h
        split_ifs at h with h1 h2 h2
        · exact Prod.ext (ω.injective (congr_arg Prod.snd h)) (ω.injective (congr_arg Prod.fst h))
        · have heq1 := ω.injective (congr_arg Prod.fst h)
          have heq2 := ω.injective (congr_arg Prod.snd h)
          exact absurd (heq1 ▸ heq2 ▸ hlt₁) (not_lt.2 hlt₂.le)
        · have heq1 := ω.injective (congr_arg Prod.fst h)
          have heq2 := ω.injective (congr_arg Prod.snd h)
          exact absurd (heq1 ▸ heq2 ▸ hlt₁) (not_lt.2 hlt₂.le)
        · exact Prod.ext (ω.injective (congr_arg Prod.fst h)) (ω.injective (congr_arg Prod.snd h))
      · intro q hq
        have hlt : q.1 < q.2 := (Finset.mem_filter.1 hq).2
        have hne : ω.symm q.1 ≠ ω.symm q.2 := fun h => hlt.ne (ω.symm.injective h)
        by_cases hord : ω.symm q.1 < ω.symm q.2
        · refine ⟨(ω.symm q.1, ω.symm q.2),
            Finset.mem_filter.2 ⟨Finset.mem_product.2 ⟨Finset.mem_univ _, Finset.mem_univ _⟩, hord⟩, ?_⟩
          simp only [g, Equiv.apply_symm_apply, not_lt.2 hlt.le, ↓reduceIte]
        · have hord' : ω.symm q.2 < ω.symm q.1 := lt_of_le_of_ne (not_lt.1 hord) hne.symm
          refine ⟨(ω.symm q.2, ω.symm q.1),
            Finset.mem_filter.2 ⟨Finset.mem_product.2 ⟨Finset.mem_univ _, Finset.mem_univ _⟩, hord'⟩, ?_⟩
          simp only [g, Equiv.apply_symm_apply, hlt, ↓reduceIte]
      · intro p _; simp only [g]; split_ifs <;> rfl
  rw [hv_prod (v ∘ ω), hv_prod v] at h1
  exact mul_right_cancel₀ hv_ne (h1.symm.trans h2)


/-! ### Part 1: Shuffle Permutation & Generalized Block Laplace Expansion -/

section BlockLaplace

/-- The shuffle permutation `ω_S : Perm (Fin N)` mapping `0..r-1` increasingly onto `S`
and `r..N-1` increasingly onto `Sᶜ`. -/
def shufPerm {r d N : ℕ} (hN : r + d = N) (S : Finset (Fin N)) (hS : S.card = r) (hSc : Sᶜ.card = d) :
    Equiv.Perm (Fin N) :=
  let f : Fin N → Fin N := fun c =>
    if hc : c.val < r then S.orderEmbOfFin hS ⟨c.val, hc⟩
    else Sᶜ.orderEmbOfFin hSc ⟨c.val - r, by omega⟩
  Equiv.ofBijective f (Finite.injective_iff_bijective.1 fun c₁ c₂ heq => by
    dsimp only [f] at heq
    split_ifs at heq with h1 h2 h2
    · have := congr_arg Fin.val ((S.orderEmbOfFin hS).injective heq); dsimp at this
      exact Fin.ext this
    · exact ((Finset.mem_compl.1 (Finset.orderEmbOfFin_mem Sᶜ hSc _))
        (heq ▸ Finset.orderEmbOfFin_mem S hS _)).elim
    · exact ((Finset.mem_compl.1 (Finset.orderEmbOfFin_mem Sᶜ hSc _))
        (heq.symm ▸ Finset.orderEmbOfFin_mem S hS _)).elim
    · have := congr_arg Fin.val ((Sᶜ.orderEmbOfFin hSc).injective heq); dsimp at this
      exact Fin.ext (by omega))

lemma shufPerm_of_lt {r d N : ℕ} (hN : r + d = N) (S : Finset (Fin N)) (hS : S.card = r) (hSc : Sᶜ.card = d)
    {c : Fin N} (hc : c.val < r) :
    shufPerm hN S hS hSc c = S.orderEmbOfFin hS ⟨c.val, hc⟩ :=
  dif_pos hc

lemma shufPerm_of_ge {r d N : ℕ} (hN : r + d = N) (S : Finset (Fin N)) (hS : S.card = r) (hSc : Sᶜ.card = d)
    {c : Fin N} (hc : ¬c.val < r) :
    shufPerm hN S hS hSc c = Sᶜ.orderEmbOfFin hSc ⟨c.val - r, by omega⟩ :=
  dif_neg hc

lemma compl_card_of_add {r d N : ℕ} (hN : r + d = N) {S : Finset (Fin N)} (hS : S.card = r) :
    Sᶜ.card = d := by
  have h := Finset.card_add_card_compl S
  simp only [Fintype.card_fin] at h
  omega

/-- Sign of the shuffle permutation: `sign (shufPerm S) = (-1)^(choose r 2) * shufSgn S`! -/
lemma shufPerm_sign {r d N : ℕ} (hN : r + d = N) (S : Finset (Fin N)) (hS : S.card = r) (hSc : Sᶜ.card = d) :
    ((Equiv.Perm.sign (shufPerm hN S hS hSc) : ℤ) : ℂ) =
      (-1 : ℂ) ^ (Nat.choose r 2) * shufSgn S := by
  let ω := shufPerm hN S hS hSc
  let invSet : Finset (Fin N × Fin N) := (ordPairs N).filter fun p => ω p.2 < ω p.1
  rw [permSign_eq_invCard ω]
  have hinv_card : invSet.card + Nat.choose r 2 = ∑ s ∈ S, s.val := by
    have hcard_inv : invSet.card = ∑ i : Fin r, (Sᶜ.filter (· < S.orderEmbOfFin hS i)).card := by
      have hbi : invSet = Finset.univ.biUnion fun i : Fin r =>
          (Finset.univ.filter fun j : Fin d => Sᶜ.orderEmbOfFin hSc j < S.orderEmbOfFin hS i).image
            (fun j : Fin d => (⟨i.val, by omega⟩, ⟨r + j.val, by omega⟩)) := by
        ext p
        simp only [invSet, ordPairs, Finset.mem_filter, Finset.mem_biUnion, Finset.mem_image,
          Finset.mem_univ, true_and]
        constructor
        · rintro ⟨⟨_, hp_lt⟩, hinv⟩
          have h1 : p.1.val < r := by
            by_contra hge
            have h2 : ¬p.2.val < r := by have := Fin.lt_def.1 hp_lt; omega
            rw [show ω p.1 = Sᶜ.orderEmbOfFin hSc ⟨p.1.val - r, by omega⟩ from shufPerm_of_ge hN S hS hSc hge,
                show ω p.2 = Sᶜ.orderEmbOfFin hSc ⟨p.2.val - r, by omega⟩ from shufPerm_of_ge hN S hS hSc h2] at hinv
            have hmono := (Sᶜ.orderEmbOfFin hSc).strictMono
              (Fin.mk_lt_mk.2 (by have := Fin.lt_def.1 hp_lt; omega) :
                (⟨p.1.val - r, by omega⟩ : Fin d) < ⟨p.2.val - r, by omega⟩)
            exact not_lt_of_gt hmono hinv
          have h2 : ¬p.2.val < r := by
            intro h2lt
            rw [show ω p.1 = S.orderEmbOfFin hS ⟨p.1.val, h1⟩ from shufPerm_of_lt hN S hS hSc h1,
                show ω p.2 = S.orderEmbOfFin hS ⟨p.2.val, h2lt⟩ from shufPerm_of_lt hN S hS hSc h2lt] at hinv
            have hmono := (S.orderEmbOfFin hS).strictMono
              (Fin.mk_lt_mk.2 (Fin.lt_def.1 hp_lt) : (⟨p.1.val, h1⟩ : Fin r) < ⟨p.2.val, h2lt⟩)
            exact not_lt_of_gt hmono hinv
          refine ⟨⟨p.1.val, h1⟩, ⟨p.2.val - r, by omega⟩, ?_, ?_⟩
          · rw [show ω p.1 = S.orderEmbOfFin hS ⟨p.1.val, h1⟩ from shufPerm_of_lt hN S hS hSc h1,
                show ω p.2 = Sᶜ.orderEmbOfFin hSc ⟨p.2.val - r, by omega⟩ from shufPerm_of_ge hN S hS hSc h2] at hinv
            exact hinv
          · exact Prod.ext (Fin.ext rfl) (Fin.ext (by dsimp; omega))
        · rintro ⟨i, j, hlt, rfl⟩
          refine ⟨⟨Finset.mem_product.2 ⟨Finset.mem_univ _, Finset.mem_univ _⟩, by simp [Fin.lt_def]; omega⟩, ?_⟩
          have h1 : (⟨i.val, by omega⟩ : Fin N).val < r := i.isLt
          have h2 : ¬(⟨r + j.val, by omega⟩ : Fin N).val < r := by dsimp; omega
          rw [show ω ⟨i.val, by omega⟩ = S.orderEmbOfFin hS i from shufPerm_of_lt hN S hS hSc h1,
              show ω ⟨r + j.val, by omega⟩ = Sᶜ.orderEmbOfFin hSc ⟨r + j.val - r, by omega⟩ from shufPerm_of_ge hN S hS hSc h2]
          have hfin : (⟨r + j.val - r, by omega⟩ : Fin d) = j := Fin.ext (by simp)
          rw [hfin]; exact hlt
      rw [hbi, Finset.card_biUnion]
      · refine Finset.sum_congr rfl fun i _ => ?_
        rw [Finset.card_image_of_injective]
        · apply Finset.card_bij (fun j _ => Sᶜ.orderEmbOfFin hSc j)
          · intro j hj
            exact Finset.mem_filter.2 ⟨Finset.orderEmbOfFin_mem Sᶜ hSc j, (Finset.mem_filter.1 hj).2⟩
          · intro j₁ _ j₂ _ h; exact (Sᶜ.orderEmbOfFin hSc).injective h
          · intro x hx
            rw [Finset.mem_filter] at hx
            have hmem : x ∈ Set.range (Sᶜ.orderEmbOfFin hSc) := by rw [Finset.range_orderEmbOfFin]; exact hx.1
            obtain ⟨j, rfl⟩ := hmem
            exact ⟨j, Finset.mem_filter.2 ⟨Finset.mem_univ j, hx.2⟩, rfl⟩
        · intro j₁ j₂ h
          have hv := congr_arg (fun p : Fin N × Fin N => p.2.val) h
          dsimp at hv; exact Fin.ext (by omega)
      · intro i₁ _ i₂ _ hne
        change Disjoint _ _
        rw [Finset.disjoint_left]
        intro p hp1 hp2
        obtain ⟨j₁, _, rfl⟩ := Finset.mem_image.1 hp1
        obtain ⟨j₂, _, heq⟩ := Finset.mem_image.1 hp2
        have hv := congr_arg (fun q : Fin N × Fin N => q.1.val) heq
        dsimp at hv; exact hne (Fin.ext hv.symm)
    have hterm : ∀ i : Fin r, (Sᶜ.filter (· < S.orderEmbOfFin hS i)).card + i.val = (S.orderEmbOfFin hS i).val := by
      intro i
      let s := S.orderEmbOfFin hS i
      have hi_card : (S.filter (· < s)).card = i.val := by
        have hbi : S.filter (· < s) = (Finset.univ.filter (fun j : Fin r => j < i)).map (S.orderEmbOfFin hS).toEmbedding := by
          ext x; simp only [Finset.mem_filter, Finset.mem_map, Finset.mem_univ, true_and, RelEmbedding.coe_toEmbedding]
          constructor
          · rintro ⟨hxS, hxs⟩
            have hmem : x ∈ Set.range (S.orderEmbOfFin hS) := by rw [Finset.range_orderEmbOfFin]; exact hxS
            obtain ⟨j, rfl⟩ := hmem
            exact ⟨j, (S.orderEmbOfFin hS).lt_iff_lt.1 hxs, rfl⟩
          · rintro ⟨j, hji, rfl⟩
            exact ⟨Finset.orderEmbOfFin_mem S hS j, (S.orderEmbOfFin hS).strictMono hji⟩
        rw [hbi, Finset.card_map]
        have hinv : Finset.univ.filter (fun j : Fin r => j < i) =
            Finset.univ.map ⟨fun k : Fin i.val => ⟨k.val, lt_trans k.isLt i.isLt⟩,
              fun u v h => Fin.ext (by simpa using congr_arg Fin.val h)⟩ := by
          ext j; simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_map, Fin.lt_def]
          exact ⟨fun hj => ⟨⟨j.val, hj⟩, rfl⟩, fun ⟨k, hk⟩ => hk ▸ k.isLt⟩
        rw [hinv, Finset.card_map, Finset.card_univ, Fintype.card_fin]
      have hdisj : Disjoint (S.filter (· < s)) (Sᶜ.filter (· < s)) :=
        Finset.disjoint_left.2 fun x hx1 hx2 =>
          (Finset.mem_compl.1 (Finset.mem_filter.1 hx2).1) (Finset.mem_filter.1 hx1).1
      have hunion : S.filter (· < s) ∪ Sᶜ.filter (· < s) = Finset.univ.filter (· < s) := by
        ext x; simp only [Finset.mem_union, Finset.mem_filter, Finset.mem_compl, Finset.mem_univ, true_and]; tauto
      have hs_card : (Finset.univ.filter (· < s)).card = s.val := by
        have hinv : Finset.univ.filter (· < s) =
            Finset.univ.map ⟨fun k : Fin s.val => ⟨k.val, lt_trans k.isLt s.isLt⟩,
              fun u v h => Fin.ext (by simpa using congr_arg Fin.val h)⟩ := by
          ext j; simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_map, Fin.lt_def]
          exact ⟨fun hj => ⟨⟨j.val, hj⟩, rfl⟩, fun ⟨k, hk⟩ => hk ▸ k.isLt⟩
        rw [hinv, Finset.card_map, Finset.card_univ, Fintype.card_fin]
      have hcu := Finset.card_union_of_disjoint hdisj
      rw [hunion, hs_card, hi_card] at hcu
      dsimp only [s] at hcu; omega
    have hsum_fin : (∑ i : Fin r, i.val) = Nat.choose r 2 := by
      rw [Fin.sum_univ_eq_sum_range (fun k => k) r]
      have h2 : (∑ k ∈ Finset.range r, k) * 2 = r * (r - 1) := by
        rw [Finset.sum_range_id_mul_two]
      have hc : Nat.choose r 2 * 2 = r * (r - 1) := by
        rw [Nat.choose_two_right, Nat.div_mul_cancel (Nat.even_mul_pred_self r).two_dvd]
      omega
    have hsum_S : (∑ i : Fin r, (S.orderEmbOfFin hS i).val) = ∑ s ∈ S, s.val := by
      have hmap : S = Finset.univ.map (S.orderEmbOfFin hS).toEmbedding := by
        ext x; simp only [Finset.mem_map, Finset.mem_univ, true_and, RelEmbedding.coe_toEmbedding]
        constructor
        · intro hx
          have hmem : x ∈ Set.range (S.orderEmbOfFin hS) := by rw [Finset.range_orderEmbOfFin]; exact hx
          exact hmem
        · rintro ⟨i, rfl⟩; exact Finset.orderEmbOfFin_mem S hS i
      conv_rhs => rw [hmap, Finset.sum_map]
      rfl
    rw [hcard_inv, ← hsum_fin, ← Finset.sum_add_distrib]
    simpa only [hterm] using hsum_S
  rw [shufSgn, ← hinv_card, pow_add]
  have hsq : (-1 : ℂ) ^ (Nat.choose r 2) * (-1 : ℂ) ^ (Nat.choose r 2) = 1 := by
    rw [← mul_pow]; norm_num
  calc (-1 : ℂ) ^ invSet.card
      = (-1 : ℂ) ^ invSet.card * 1 := (mul_one _).symm
    _ = (-1 : ℂ) ^ invSet.card * ((-1 : ℂ) ^ (Nat.choose r 2) * (-1 : ℂ) ^ (Nat.choose r 2)) := by rw [hsq]
    _ = (-1 : ℂ) ^ (Nat.choose r 2) * ((-1 : ℂ) ^ invSet.card * (-1 : ℂ) ^ (Nat.choose r 2)) := by ring

/-- Combine `σ : Perm (Fin r)` and `τ : Perm (Fin d)` into a block permutation on `Fin N` (`r + d = N`). -/
def blockPerm {r d N : ℕ} (hN : r + d = N) (σ : Equiv.Perm (Fin r)) (τ : Equiv.Perm (Fin d)) :
    Equiv.Perm (Fin N) :=
  let e : Fin r ⊕ Fin d ≃ Fin N := finSumFinEquiv.trans (finCongr hN)
  e.symm.trans ((Equiv.sumCongr σ τ).trans e)

lemma blockPerm_of_lt {r d N : ℕ} (hN : r + d = N) (σ : Equiv.Perm (Fin r)) (τ : Equiv.Perm (Fin d))
    {c : Fin N} (hc : c.val < r) :
    blockPerm hN σ τ c = ⟨(σ ⟨c.val, hc⟩).val, by have := (σ ⟨c.val, hc⟩).isLt; omega⟩ := by
  simp only [blockPerm, Equiv.trans_apply, Equiv.symm_trans_apply, finCongr_symm, finCongr_apply,
    Equiv.sumCongr_apply]
  have h1 : finSumFinEquiv.symm (Fin.cast hN.symm c) = Sum.inl ⟨c.val, hc⟩ := by
    apply finSumFinEquiv.injective; rw [Equiv.apply_symm_apply]
    exact Fin.ext (by simp [finSumFinEquiv_apply_left])
  rw [h1, Sum.map_inl]
  exact Fin.ext (by simp [finSumFinEquiv_apply_left])

lemma blockPerm_of_ge {r d N : ℕ} (hN : r + d = N) (σ : Equiv.Perm (Fin r)) (τ : Equiv.Perm (Fin d))
    {c : Fin N} (hc : ¬c.val < r) :
    blockPerm hN σ τ c = ⟨r + (τ ⟨c.val - r, by omega⟩).val, by have := (τ ⟨c.val - r, by omega⟩).isLt; omega⟩ := by
  simp only [blockPerm, Equiv.trans_apply, Equiv.symm_trans_apply, finCongr_symm, finCongr_apply,
    Equiv.sumCongr_apply]
  have h1 : finSumFinEquiv.symm (Fin.cast hN.symm c) = Sum.inr ⟨c.val - r, by omega⟩ := by
    apply finSumFinEquiv.injective; rw [Equiv.apply_symm_apply]
    exact Fin.ext (by simp [finSumFinEquiv_apply_right]; omega)
  rw [h1, Sum.map_inr]
  exact Fin.ext (by simp [finSumFinEquiv_apply_right])

lemma blockPerm_sign {r d N : ℕ} (hN : r + d = N) (σ : Equiv.Perm (Fin r)) (τ : Equiv.Perm (Fin d)) :
    Equiv.Perm.sign (blockPerm hN σ τ) = Equiv.Perm.sign σ * Equiv.Perm.sign τ := by
  let e : Fin r ⊕ Fin d ≃ Fin N := finSumFinEquiv.trans (finCongr hN)
  have hconj : blockPerm hN σ τ = Equiv.permCongr e (Equiv.Perm.sumCongr σ τ) := by
    ext c; rfl
  rw [hconj, Equiv.Perm.sign_permCongr, Equiv.Perm.sign_sumCongr]

/-- Bijection `({S // S.card = r} × Perm (Fin r) × Perm (Fin d)) ≃ Perm (Fin N)` via `shufPerm * blockPerm`! -/
def permBlockEquiv {r d N : ℕ} (hN : r + d = N) :
    ({S : Finset (Fin N) // S.card = r} × Equiv.Perm (Fin r) × Equiv.Perm (Fin d)) ≃ Equiv.Perm (Fin N) :=
  let toF : ({S : Finset (Fin N) // S.card = r} × Equiv.Perm (Fin r) × Equiv.Perm (Fin d)) → Equiv.Perm (Fin N) :=
    fun p => shufPerm hN p.1.1 p.1.2 (compl_card_of_add hN p.1.2) * blockPerm hN p.2.1 p.2.2
  have hlt_eval : ∀ (p : {S : Finset (Fin N) // S.card = r} × Equiv.Perm (Fin r) × Equiv.Perm (Fin d))
      (j : Fin r), toF p ⟨j.val, by omega⟩ = p.1.1.orderEmbOfFin p.1.2 (p.2.1 j) := fun p j => by
    change shufPerm hN p.1.1 p.1.2 _ (blockPerm hN p.2.1 p.2.2 ⟨j.val, by omega⟩) = _
    rw [blockPerm_of_lt hN p.2.1 p.2.2 j.isLt, shufPerm_of_lt hN p.1.1 p.1.2 _ (p.2.1 j).isLt]
  have hge_eval : ∀ (p : {S : Finset (Fin N) // S.card = r} × Equiv.Perm (Fin r) × Equiv.Perm (Fin d))
      (k : Fin d), toF p ⟨r + k.val, by omega⟩ =
        p.1.1ᶜ.orderEmbOfFin (compl_card_of_add hN p.1.2) (p.2.2 k) := fun p k => by
    change shufPerm hN p.1.1 p.1.2 _ (blockPerm hN p.2.1 p.2.2 ⟨r + k.val, by omega⟩) = _
    have hge : ¬(⟨r + k.val, by omega⟩ : Fin N).val < r := by dsimp; omega
    rw [blockPerm_of_ge hN p.2.1 p.2.2 hge, shufPerm_of_ge hN p.1.1 p.1.2 _ (by dsimp; omega)]
    congr 1; apply Fin.ext; dsimp
    have hfin : (⟨r + k.val - r, by omega⟩ : Fin d) = k := Fin.ext (by simp)
    rw [hfin]; omega
  have hinj : Function.Injective toF := by
    rintro ⟨S₁, σ₁, τ₁⟩ ⟨S₂, σ₂, τ₂⟩ heq
    have hS : S₁ = S₂ := by
      apply Subtype.ext; ext x
      have him : ∀ (p : {S : Finset (Fin N) // S.card = r} × Equiv.Perm (Fin r) × Equiv.Perm (Fin d)),
          x ∈ p.1.1 ↔ ∃ j : Fin r, toF p ⟨j.val, by omega⟩ = x := fun p => by
        constructor
        · intro hx
          have hmem : x ∈ Set.range (p.1.1.orderEmbOfFin p.1.2) := by rw [Finset.range_orderEmbOfFin]; exact hx
          obtain ⟨i, rfl⟩ := hmem
          exact ⟨p.2.1.symm i, by rw [hlt_eval]; simp⟩
        · rintro ⟨j, rfl⟩; rw [hlt_eval]; exact Finset.orderEmbOfFin_mem p.1.1 p.1.2 _
      rw [him ⟨S₁, σ₁, τ₁⟩, him ⟨S₂, σ₂, τ₂⟩, heq]
    subst hS
    have hblk : blockPerm hN σ₁ τ₁ = blockPerm hN σ₂ τ₂ := mul_left_cancel heq
    have hσ : σ₁ = σ₂ := by
      ext j
      have hc := congr_fun (congr_arg DFunLike.coe hblk) ⟨j.val, by omega⟩
      rw [blockPerm_of_lt hN σ₁ τ₁ j.isLt, blockPerm_of_lt hN σ₂ τ₂ j.isLt] at hc
      have hv := congr_arg Fin.val hc; exact hv
    have hτ : τ₁ = τ₂ := by
      ext k
      have hc := congr_fun (congr_arg DFunLike.coe hblk) ⟨r + k.val, by omega⟩
      have hge : ¬(⟨r + k.val, by omega⟩ : Fin N).val < r := by dsimp; omega
      rw [blockPerm_of_ge hN σ₁ τ₁ hge, blockPerm_of_ge hN σ₂ τ₂ hge] at hc
      have hv := congr_arg Fin.val hc; dsimp at hv
      have hfin : (⟨r + k.val - r, by omega⟩ : Fin d) = k := Fin.ext (by simp)
      rw [hfin] at hv; omega
    subst hσ; subst hτ; rfl
  have hsurj : Function.Surjective toF := by
    intro π
    let S₀ : Finset (Fin N) := Finset.univ.image (fun j : Fin r => π ⟨j.val, by omega⟩)
    have hS₀ : S₀.card = r := by
      rw [Finset.card_image_of_injective, Finset.card_univ, Fintype.card_fin]
      intro j₁ j₂ h; have := congr_arg Fin.val (π.injective h); exact Fin.ext this
    have hSc₀ : S₀ᶜ.card = d := compl_card_of_add hN hS₀
    let σ_f : Fin r → Fin r := fun j =>
      (S₀.orderIsoOfFin hS₀).symm ⟨π ⟨j.val, by omega⟩, Finset.mem_image_of_mem _ (Finset.mem_univ j)⟩
    have hσ_inj : Function.Injective σ_f := fun j₁ j₂ h => by
      have h1 := congr_arg Subtype.val ((S₀.orderIsoOfFin hS₀).symm.injective h)
      have := congr_arg Fin.val (π.injective h1); exact Fin.ext this
    let σ : Equiv.Perm (Fin r) := Equiv.ofBijective σ_f (Finite.injective_iff_bijective.1 hσ_inj)
    have hmem_compl : ∀ k : Fin d, π ⟨r + k.val, by omega⟩ ∈ S₀ᶜ := fun k => by
      rw [Finset.mem_compl]; intro hm
      obtain ⟨j, _, hj⟩ := Finset.mem_image.1 hm
      have hv := congr_arg Fin.val (π.injective hj); dsimp at hv; omega
    let τ_f : Fin d → Fin d := fun k =>
      (S₀ᶜ.orderIsoOfFin hSc₀).symm ⟨π ⟨r + k.val, by omega⟩, hmem_compl k⟩
    have hτ_inj : Function.Injective τ_f := fun k₁ k₂ h => by
      have h1 := congr_arg Subtype.val ((S₀ᶜ.orderIsoOfFin hSc₀).symm.injective h)
      have hv := congr_arg Fin.val (π.injective h1); dsimp at hv; exact Fin.ext (by omega)
    let τ : Equiv.Perm (Fin d) := Equiv.ofBijective τ_f (Finite.injective_iff_bijective.1 hτ_inj)
    refine ⟨⟨⟨S₀, hS₀⟩, σ, τ⟩, ?_⟩
    ext c
    by_cases hc : c.val < r
    · have h1 := hlt_eval ⟨⟨S₀, hS₀⟩, σ, τ⟩ ⟨c.val, hc⟩
      have hc' : (⟨c.val, by omega⟩ : Fin N) = c := Fin.ext rfl
      rw [hc'] at h1; rw [h1]
      exact congr_arg (fun x : S₀ => x.1.val) ((S₀.orderIsoOfFin hS₀).apply_symm_apply _)
    · have h1 := hge_eval ⟨⟨S₀, hS₀⟩, σ, τ⟩ ⟨c.val - r, by omega⟩
      have hc' : (⟨r + (c.val - r), by omega⟩ : Fin N) = c := Fin.ext (by dsimp; omega)
      rw [hc'] at h1; rw [h1]
      exact congr_arg Fin.val (by
        have hsub : (⟨π ⟨r + (c.val - r), by omega⟩, hmem_compl ⟨c.val - r, by omega⟩⟩ : {x // x ∈ S₀ᶜ}) =
            ⟨π c, by have := hmem_compl ⟨c.val - r, by omega⟩; rwa [hc'] at this⟩ :=
          Subtype.ext (by dsimp; rw [hc'])
        change (S₀ᶜ.orderIsoOfFin hSc₀ ((S₀ᶜ.orderIsoOfFin hSc₀).symm ⟨π ⟨r + (c.val - r), _⟩, _⟩)).1 = π c
        rw [hsub, (S₀ᶜ.orderIsoOfFin hSc₀).apply_symm_apply])
  Equiv.ofBijective toF ⟨hinj, hsurj⟩

/-- **Generalized Block Laplace Expansion** of an `N × N` matrix (`r + d = N`)
along its first `r` columns and last `d` columns! -/
theorem blockLaplace_det {B : Type*} [CommRing B] [Algebra ℂ B] {r d N : ℕ} (hN : r + d = N)
    (M : Matrix (Fin N) (Fin N) B) :
    M.det = (-1 : B) ^ (Nat.choose r 2) *
      ∑ S : {S : Finset (Fin N) // S.card = r},
        (shufSgn S.1) •
          ((Matrix.of fun i j : Fin r => M (S.1.orderEmbOfFin S.2 i) ⟨j.val, by omega⟩).det *
           (Matrix.of fun i j : Fin d =>
              M (S.1ᶜ.orderEmbOfFin (compl_card_of_add hN S.2) i) ⟨r + j.val, by omega⟩).det) := by
  rw [Matrix.det_apply', ← Equiv.sum_comp (permBlockEquiv hN), Fintype.sum_prod_type, Finset.mul_sum]
  refine Finset.sum_congr rfl fun S _ => ?_
  rw [Fintype.sum_prod_type]
  have hSc : S.1ᶜ.card = d := compl_card_of_add hN S.2
  have hsgn_shuf : ((Equiv.Perm.sign (shufPerm hN S.1 S.2 hSc) : ℤ) : B) =
      (-1 : B) ^ (Nat.choose r 2) * algebraMap ℂ B (shufSgn S.1) := by
    have hC := shufPerm_sign hN S.1 S.2 hSc
    have hB := congr_arg (algebraMap ℂ B) hC
    simp only [map_intCast, map_mul, map_pow, map_neg, map_one] at hB
    exact hB
  have hprod_split : ∀ (σ : Equiv.Perm (Fin r)) (τ : Equiv.Perm (Fin d)),
      (∏ c : Fin N, M ((permBlockEquiv hN (S, σ, τ)) c) c) =
      (∏ j : Fin r, M (S.1.orderEmbOfFin S.2 (σ j)) ⟨j.val, by omega⟩) *
      (∏ k : Fin d, M (S.1ᶜ.orderEmbOfFin hSc (τ k)) ⟨r + k.val, by omega⟩) := by
    intro σ τ
    let e : Fin r ⊕ Fin d ≃ Fin N := finSumFinEquiv.trans (finCongr hN)
    rw [← Equiv.prod_comp e, Fintype.prod_sum_type]
    congr 1
    · refine Finset.prod_congr rfl fun j _ => ?_
      have hej : e (Sum.inl j) = ⟨j.val, by omega⟩ := Fin.ext (by simp [e, finSumFinEquiv_apply_left])
      rw [hej]
      change M (shufPerm hN S.1 S.2 hSc (blockPerm hN σ τ ⟨j.val, by omega⟩)) _ = _
      rw [blockPerm_of_lt hN σ τ j.isLt, shufPerm_of_lt hN S.1 S.2 hSc (σ j).isLt]
    · refine Finset.prod_congr rfl fun k _ => ?_
      have hek : e (Sum.inr k) = ⟨r + k.val, by omega⟩ := Fin.ext (by simp [e, finSumFinEquiv_apply_right])
      rw [hek]
      change M (shufPerm hN S.1 S.2 hSc (blockPerm hN σ τ ⟨r + k.val, by omega⟩)) _ = _
      rw [blockPerm_of_ge hN σ τ (by dsimp; omega), shufPerm_of_ge hN S.1 S.2 hSc (by dsimp; omega)]
      congr 2; apply Fin.ext; dsimp
      have hfin : (⟨r + k.val - r, by omega⟩ : Fin d) = k := Fin.ext (by simp)
      rw [hfin]; omega
  have hterm : ∀ (σ : Equiv.Perm (Fin r)) (τ : Equiv.Perm (Fin d)),
      ((Equiv.Perm.sign (permBlockEquiv hN (S, σ, τ)) : ℤ) : B) *
        (∏ c : Fin N, M ((permBlockEquiv hN (S, σ, τ)) c) c) =
      ((-1 : B) ^ (Nat.choose r 2) * algebraMap ℂ B (shufSgn S.1)) *
        ((((Equiv.Perm.sign σ : ℤ) : B) * ∏ j : Fin r, M (S.1.orderEmbOfFin S.2 (σ j)) ⟨j.val, by omega⟩) *
         (((Equiv.Perm.sign τ : ℤ) : B) * ∏ k : Fin d, M (S.1ᶜ.orderEmbOfFin hSc (τ k)) ⟨r + k.val, by omega⟩)) := by
    intro σ τ
    have hp : permBlockEquiv hN (S, σ, τ) = shufPerm hN S.1 S.2 hSc * blockPerm hN σ τ := rfl
    rw [hprod_split σ τ, hp, map_mul, blockPerm_sign, Units.val_mul, Units.val_mul,
      Int.cast_mul, Int.cast_mul, hsgn_shuf]
    ring
  simp_rw [hterm, ← Finset.mul_sum, ← Finset.sum_mul]
  rw [Algebra.smul_def, mul_assoc]
  congr 1; congr 1
  rw [Matrix.det_apply', Matrix.det_apply']; rfl

end BlockLaplace

section LocalUnit

variable {B : Type} [CommRing B] [Algebra ℂ B]

/-- The direct determinant-sum form of the local pairing scalar `cUnit`. -/
def cUnitDirect {a b : ℕ} (φ : MO181518.Poly b →ₐ[ℂ] B) (_ha : 1 ≤ a) (hb : 2 ≤ b)
    (e1 : ((Fin (b - 1) → B) × (Fin (a * b) → B)) ≃ₗ[B] (Fin (a * b + b - 1) → B)) : B :=
  ∑ S : {S : Finset (Fin (a * b + b - 1)) // S.card = b - 1},
    (-1 : B) ^ (∑ i ∈ S.1, i.val) *
      (Matrix.of fun i j : Fin (b - 1) =>
        (e1.symm (Pi.single (M := fun _ => B) (S.1.orderEmbOfFin S.2 i) 1)).1 j).det *
      φ (vEtaPoly hb S.1 S.2)

/-- The `N × N` augmented Jacobian matrix `B_k` with first `b - 1` columns from `e1.symm`
and last `a * b` columns from `jacEntryA` (omitting column `k`). -/
def augJacMat {a b : ℕ} (u : Fin (b + 1) → B)
    (e1 : ((Fin (b - 1) → B) × (Fin (a * b) → B)) ≃ₗ[B] (Fin (a * b + b - 1) → B))
    (k : Fin (a * b + 1)) :
    Matrix (Fin (a * b + b - 1)) (Fin (a * b + b - 1)) B := fun m c =>
  if hc : c.val < b - 1 then
    (e1.symm (Pi.single (M := fun _ => B) m 1)).1 ⟨c.val, hc⟩
  else
    jacEntryA a u m (k.succAbove ⟨c.val - (b - 1), by omega⟩)

theorem fhCoeffA_mul_cUnitDirect {a b : ℕ} (φ : MO181518.Poly b →ₐ[ℂ] B) (ha : 1 ≤ a) (hb : 2 ≤ b)
    (e1 : ((Fin (b - 1) → B) × (Fin (a * b) → B)) ≃ₗ[B] (Fin (a * b + b - 1) → B))
    (k : Fin (a * b + 1)) :
    let u := fun j => φ (uPoly b j)
    fhCoeffA a u k * cUnitDirect φ ha hb e1 =
      (-1 : B) ^ (Nat.choose (b - 1) 2) * (-1 : B) ^ k.val * (augJacMat u e1 k).det := by
  intro u
  let r := b - 1
  let d := a * b
  let N := a * b + b - 1
  have hN : r + d = N := by dsimp [r, d, N]; omega
  have hfh_map : φ (fhCoeffA a (uPoly b) k) = fhCoeffA a u k := by
    have hpoly : Polynomial.map (φ : MO181518.Poly b →+* B) ((genPolyA (uPoly b)) ^ a) =
        (genPolyA u) ^ a := by
      rw [Polynomial.map_pow]; congr 1
      simp only [genPolyA, Polynomial.map_sum, Polynomial.map_mul, Polynomial.map_C,
        Polynomial.map_pow, Polynomial.map_X]; rfl
    have hc := congr_arg (fun P : Polynomial B => P.coeff k.val) hpoly
    rw [Polynomial.coeff_map] at hc; exact hc
  rw [blockLaplace_det hN (augJacMat u e1 k)]
  have hsign_sq : (-1 : B) ^ (Nat.choose r 2) * (-1 : B) ^ (Nat.choose r 2) = 1 := by
    rw [← mul_pow]; norm_num
  have hRHS : (-1 : B) ^ (Nat.choose r 2) * (-1 : B) ^ k.val *
      ((-1 : B) ^ (Nat.choose r 2) *
        ∑ S : {S : Finset (Fin N) // S.card = r},
          shufSgn S.1 •
            ((Matrix.of fun i j : Fin r => augJacMat u e1 k (S.1.orderEmbOfFin S.2 i) ⟨j.val, by omega⟩).det *
             (Matrix.of fun i j : Fin d =>
                augJacMat u e1 k (S.1ᶜ.orderEmbOfFin (compl_card_of_add hN S.2) i) ⟨r + j.val, by omega⟩).det)) =
      ∑ S : {S : Finset (Fin N) // S.card = r},
        (-1 : B) ^ k.val *
          (shufSgn S.1 •
            ((Matrix.of fun i j : Fin r => augJacMat u e1 k (S.1.orderEmbOfFin S.2 i) ⟨j.val, by omega⟩).det *
             (Matrix.of fun i j : Fin d =>
                augJacMat u e1 k (S.1ᶜ.orderEmbOfFin (compl_card_of_add hN S.2) i) ⟨r + j.val, by omega⟩).det)) := by
    rw [← Finset.mul_sum]
    have hcoeff : (-1 : B) ^ (Nat.choose r 2) * (-1 : B) ^ k.val * (-1 : B) ^ (Nat.choose r 2) = (-1 : B) ^ k.val := by
      linear_combination (-1 : B) ^ k.val * hsign_sq
    rw [← mul_assoc, hcoeff]
  rw [hRHS, cUnitDirect, Finset.mul_sum]
  refine Finset.sum_congr rfl fun S _ => ?_
  have hminor_eq : (Matrix.of fun i j : Fin d =>
      augJacMat u e1 k (S.1ᶜ.orderEmbOfFin (compl_card_of_add hN S.2) i) ⟨r + j.val, by omega⟩) =
      minorMat hb u S.1 S.2 k := by
    apply Matrix.ext; intro i j
    simp only [Matrix.of_apply, augJacMat, minorMat]
    have hge : ¬(⟨r + j.val, by omega⟩ : Fin N).val < b - 1 := by dsimp [r]; omega
    rw [dif_neg hge]
    congr 1
    exact congr_arg (k.succAbove) (Fin.ext (by simp [r]))
  have hQ_eq : (Matrix.of fun i j : Fin r =>
      augJacMat u e1 k (S.1.orderEmbOfFin S.2 i) ⟨j.val, by omega⟩) =
      Matrix.of fun i j : Fin (b - 1) =>
        (e1.symm (Pi.single (M := fun _ => B) (S.1.orderEmbOfFin S.2 i) 1)).1 j := by
    apply Matrix.ext; intro i j
    have hj : j.val < b - 1 := j.isLt
    simp only [Matrix.of_apply, augJacMat, dif_pos hj, Fin.eta]
  have hfh_vEta : fhCoeffA a u k * φ (vEtaPoly hb S.1 S.2) =
      (-1 : B) ^ k.val * minorDet hb u S.1 S.2 k := by
    rw [← hfh_map, ← map_mul, fhCoeffA_mul_vEtaPoly ha hb S.1 S.2 k, map_mul, map_pow, map_neg, map_one,
      minorDet_map φ hb (uPoly b) S.1 S.2 k]
  have hshuf : algebraMap ℂ B (shufSgn S.1) = (-1 : B) ^ (∑ i ∈ S.1, i.val) := by
    simp only [shufSgn, map_pow, map_neg, map_one]
  rw [hminor_eq, hQ_eq, show (minorMat hb u S.1 S.2 k).det = minorDet hb u S.1 S.2 k from rfl,
    Algebra.smul_def, hshuf]
  calc fhCoeffA a u k * ((-1 : B) ^ (∑ i ∈ S.1, i.val) *
        (Matrix.of fun i j : Fin (b - 1) =>
          (e1.symm (Pi.single (M := fun _ => B) (S.1.orderEmbOfFin S.2 i) 1)).1 j).det *
        φ (vEtaPoly hb S.1 S.2))
      = (-1 : B) ^ (∑ i ∈ S.1, i.val) *
        (Matrix.of fun i j : Fin (b - 1) =>
          (e1.symm (Pi.single (M := fun _ => B) (S.1.orderEmbOfFin S.2 i) 1)).1 j).det *
        (fhCoeffA a u k * φ (vEtaPoly hb S.1 S.2)) := by ring
    _ = (-1 : B) ^ (∑ i ∈ S.1, i.val) *
        (Matrix.of fun i j : Fin (b - 1) =>
          (e1.symm (Pi.single (M := fun _ => B) (S.1.orderEmbOfFin S.2 i) 1)).1 j).det *
        ((-1 : B) ^ k.val * minorDet hb u S.1 S.2 k) := by rw [hfh_vEta]
    _ = _ := by ring

/-- **Main Local Unit Theorem**: Over ANY `ℂ`-algebra `B` with a splitting `(e1, e0, hphi, htheta)`,
the local pairing scalar `cUnitDirect φ ha hb e1` is a **UNIT** in `B`! -/
theorem vEta_local_unit {a b : ℕ} (φ : MO181518.Poly b →ₐ[ℂ] B) (ha : 1 ≤ a) (hb : 2 ≤ b)
    (e1 : ((Fin (b - 1) → B) × (Fin (a * b) → B)) ≃ₗ[B] (Fin (a * b + b - 1) → B))
    (e0 : ((Fin (a * b) → B) × B) ≃ₗ[B] (Fin (a * b + 1) → B))
    (hphi : ∀ x y, phiA a (fun j => φ (uPoly b j)) (e1 (x, y)) = e0 (y, 0))
    (htheta : ∀ y z, thetaA a (fun j => φ (uPoly b j)) (e0 (y, z)) = z) :
    IsUnit (cUnitDirect φ ha hb e1) := by
  let u := fun j => φ (uPoly b j)
  let r := b - 1
  let d := a * b
  let N := a * b + b - 1
  have hN : r + d = N := by dsimp [r, d, N]; omega
  -- Define `E1T : Matrix (Fin N) (Fin N) B` whose rows are `e1 (δ_i, 0)` (for `i < r`) and `e1 (0, δ_u)` (for `i = r + u`)!
  let E1T : Matrix (Fin N) (Fin N) B := fun i m =>
    if hi : i.val < r then (e1 (Pi.single (M := fun _ => B) ⟨i.val, hi⟩ 1, 0)) m
    else (e1 (0, Pi.single (M := fun _ => B) ⟨i.val - r, by omega⟩ 1)) m
  -- Define `E0T : Matrix (Fin (d + 1)) (Fin (d + 1)) B` with row 0 = `e0 (0, 1)` and row `u.succ` = `e0 (δ_u, 0)`!
  let E0T : Matrix (Fin (d + 1)) (Fin (d + 1)) B := fun i k =>
    Fin.cases ((e0 (0, 1)) k) (fun t => (e0 (Pi.single (M := fun _ => B) t 1, 0)) k) i
  -- Step 1: `E0T.det` is a UNIT (since `E0Tᵀ` is the matrix of a `LinearEquiv` `Fin (d+1) → B ≃ Fin (d+1) → B`)!
  have hE0_unit : IsUnit E0T.det := by
    let eq0 : (Fin (d + 1) → B) ≃ₗ[B] ((Fin d → B) × B) :=
      { toFun := fun v => (fun t => v t.succ, v 0)
        invFun := fun p => Fin.cases p.2 p.1
        map_add' := fun _ _ => rfl
        map_smul' := fun _ _ => rfl
        left_inv := fun v => funext fun i => Fin.cases rfl (fun _ => rfl) i
        right_inv := fun ⟨p1, p2⟩ => Prod.ext rfl rfl }
    let L0 : (Fin (d + 1) → B) ≃ₗ[B] (Fin (d + 1) → B) := eq0.trans e0
    let M0 : Matrix (Fin (d + 1)) (Fin (d + 1)) B := LinearMap.toMatrix' L0.toLinearMap
    let M0inv : Matrix (Fin (d + 1)) (Fin (d + 1)) B := LinearMap.toMatrix' L0.symm.toLinearMap
    have hM0_mul : M0inv * M0 = 1 := by
      rw [← LinearMap.toMatrix'_comp, LinearEquiv.symm_comp, LinearMap.toMatrix'_id]
    have hM0_det_unit : IsUnit M0.det :=
      isUnit_iff_exists_inv.2 ⟨M0inv.det, by rw [mul_comm, ← Matrix.det_mul, hM0_mul, Matrix.det_one]⟩
    have hE0T_eq : E0T = M0.transpose := by
      apply Matrix.ext; intro i k
      simp only [Matrix.transpose_apply, M0, LinearMap.toMatrix'_apply, LinearEquiv.coe_coe,
        L0, LinearEquiv.trans_apply, eq0, LinearEquiv.coe_mk, LinearMap.coe_mk, AddHom.coe_mk]
      refine Fin.cases ?_ ?_ i
      · simp only [E0T, Fin.cases_zero]
        refine congr_fun (congr_arg e0 (Prod.ext ?_ ?_)) k
        · funext t; dsimp; exact (Pi.single_eq_of_ne (M := fun _ => B) (Fin.succ_ne_zero t) (1 : B)).symm
        · dsimp; exact (Pi.single_eq_same (M := fun _ => B) (0 : Fin (d + 1)) (1 : B)).symm
      · intro t
        simp only [E0T, Fin.cases_succ]
        refine congr_fun (congr_arg e0 (Prod.ext ?_ ?_)) k
        · funext t'; dsimp
          by_cases h : t' = t
          · subst h; simp
          · rw [Pi.single_eq_of_ne h, Pi.single_eq_of_ne (fun heq => h (Fin.succ_injective _ heq))]
        · dsimp; exact (Pi.single_eq_of_ne (M := fun _ => B) (Fin.succ_ne_zero t).symm (1 : B)).symm
    rw [hE0T_eq, Matrix.det_transpose]
    exact hM0_det_unit
  -- Step 2: Compute `E1T * augJacMat u e1 k` as a block-diagonal matrix → `E1T.det * (augJacMat u e1 k).det = (E0T.submatrix Fin.succ k.succAbove).det`!
  have hlin_fin : ∀ {n : ℕ} (v : Fin n → B),
      v = ∑ j : Fin n, v j • Pi.single (M := fun _ => B) j 1 := fun v => by
    funext j'; rw [Finset.sum_apply, Finset.sum_eq_single j']
    · simp
    · intro j _ hne; simp [Pi.single_eq_of_ne (Ne.symm hne)]
    · intro hni; exact (hni (Finset.mem_univ _)).elim
  have hblock_det : ∀ k : Fin (d + 1),
      E1T.det * (augJacMat u e1 k).det = (E0T.submatrix Fin.succ k.succAbove).det := by
    intro k
    rw [← Matrix.det_mul]
    let eIdx : Fin r ⊕ Fin d ≃ Fin N := finSumFinEquiv.trans (finCongr hN)
    rw [← Matrix.det_reindex_self eIdx.symm (E1T * augJacMat u e1 k)]
    have hblk : Matrix.reindex eIdx.symm eIdx.symm (E1T * augJacMat u e1 k) =
        Matrix.fromBlocks (1 : Matrix (Fin r) (Fin r) B) (0 : Matrix (Fin r) (Fin d) B)
                          (0 : Matrix (Fin d) (Fin r) B) (E0T.submatrix Fin.succ k.succAbove) := by
      apply Matrix.ext; intro i j
      simp only [Matrix.reindex_apply, Matrix.submatrix_apply, Equiv.symm_symm, Matrix.mul_apply]
      cases i with
      | inl i =>
        have hei : eIdx (Sum.inl i) = ⟨i.val, by omega⟩ := Fin.ext (by simp [eIdx, finSumFinEquiv_apply_left])
        cases j with
        | inl j =>
          have hej : eIdx (Sum.inl j) = ⟨j.val, by omega⟩ := Fin.ext (by simp [eIdx, finSumFinEquiv_apply_left])
          rw [hei, hej, Matrix.fromBlocks_apply₁₁]
          have hj : j.val < b - 1 := j.isLt
          simp only [E1T, augJacMat, dif_pos i.isLt, dif_pos hj, Fin.eta]
          have hsum : (∑ m : Fin N, (e1 (Pi.single (M := fun _ => B) i 1, 0)) m *
              (e1.symm (Pi.single (M := fun _ => B) m 1)).1 j) =
              (e1.symm (e1 (Pi.single (M := fun _ => B) i 1, 0))).1 j := by
            conv_rhs => rw [hlin_fin (e1 (Pi.single (M := fun _ => B) i 1, 0))]
            simp only [map_sum, map_smul, Prod.fst_sum, Prod.smul_fst, Finset.sum_apply,
              Pi.smul_apply, smul_eq_mul]
            rfl
          rw [hsum, e1.symm_apply_apply]
          by_cases hij : i = j
          · subst hij; simp
          · simp [Matrix.one_apply_ne hij, Pi.single_eq_of_ne (Ne.symm hij)]
        | inr j =>
          have hej : eIdx (Sum.inr j) = ⟨r + j.val, by omega⟩ := Fin.ext (by simp [eIdx, finSumFinEquiv_apply_right])
          rw [hei, hej, Matrix.fromBlocks_apply₁₂, Matrix.zero_apply]
          have hge : ¬(⟨r + j.val, by omega⟩ : Fin N).val < b - 1 := by dsimp [r]; omega
          simp only [E1T, augJacMat, dif_pos i.isLt, dif_neg hge]
          have hfin : (⟨r + j.val - (b - 1), by omega⟩ : Fin d) = j := Fin.ext (by simp [r])
          rw [hfin]
          have h0 := congr_fun (hphi (Pi.single (M := fun _ => B) i 1) 0) (k.succAbove j)
          change (∑ m : Fin N, jacEntryA a u m (k.succAbove j) *
            (e1 (Pi.single (M := fun _ => B) i 1, 0)) m) = (e0 0) (k.succAbove j) at h0
          rw [map_zero, Pi.zero_apply] at h0
          rw [← h0]; exact Finset.sum_congr rfl fun m _ => mul_comm _ _
      | inr i =>
        have hei : eIdx (Sum.inr i) = ⟨r + i.val, by omega⟩ := Fin.ext (by simp [eIdx, finSumFinEquiv_apply_right])
        have hgei : ¬(⟨r + i.val, by omega⟩ : Fin N).val < r := by dsimp; omega
        cases j with
        | inl j =>
          have hej : eIdx (Sum.inl j) = ⟨j.val, by omega⟩ := Fin.ext (by simp [eIdx, finSumFinEquiv_apply_left])
          rw [hei, hej, Matrix.fromBlocks_apply₂₁, Matrix.zero_apply]
          have hj : j.val < b - 1 := j.isLt
          simp only [E1T, augJacMat, dif_neg hgei, dif_pos hj, Fin.eta]
          have hfini : (⟨r + i.val - r, by omega⟩ : Fin d) = i := Fin.ext (by simp)
          rw [hfini]
          have hsum : (∑ m : Fin N, (e1 (0, Pi.single (M := fun _ => B) i 1)) m *
              (e1.symm (Pi.single (M := fun _ => B) m 1)).1 j) =
              (e1.symm (e1 (0, Pi.single (M := fun _ => B) i 1))).1 j := by
            conv_rhs => rw [hlin_fin (e1 (0, Pi.single (M := fun _ => B) i 1))]
            simp only [map_sum, map_smul, Prod.fst_sum, Prod.smul_fst, Finset.sum_apply,
              Pi.smul_apply, smul_eq_mul]
            rfl
          rw [hsum, e1.symm_apply_apply]; rfl
        | inr j =>
          have hej : eIdx (Sum.inr j) = ⟨r + j.val, by omega⟩ := Fin.ext (by simp [eIdx, finSumFinEquiv_apply_right])
          rw [hei, hej, Matrix.fromBlocks_apply₂₂]
          have hgej : ¬(⟨r + j.val, by omega⟩ : Fin N).val < b - 1 := by dsimp [r]; omega
          simp only [E1T, augJacMat, dif_neg hgei, dif_neg hgej]
          have hfini : (⟨r + i.val - r, by omega⟩ : Fin d) = i := Fin.ext (by simp)
          have hfinj : (⟨r + j.val - (b - 1), by omega⟩ : Fin d) = j := Fin.ext (by simp [r])
          rw [hfini, hfinj]
          change (∑ m : Fin N, (e1 (0, Pi.single (M := fun _ => B) i 1)) m *
            jacEntryA a u m (k.succAbove j)) = (e0 (Pi.single (M := fun _ => B) i 1, 0)) (k.succAbove j)
          have h1 := congr_fun (hphi 0 (Pi.single (M := fun _ => B) i 1)) (k.succAbove j)
          change (∑ m : Fin N, jacEntryA a u m (k.succAbove j) *
            (e1 (0, Pi.single (M := fun _ => B) i 1)) m) =
            (e0 (Pi.single (M := fun _ => B) i 1, 0)) (k.succAbove j) at h1
          rw [← h1]; exact Finset.sum_congr rfl fun m _ => mul_comm _ _
    rw [hblk, Matrix.det_fromBlocks_zero₂₁, Matrix.det_one, one_mul]
  -- Step 3: Multiply by `(-1)^k * (e0 (0, 1)) k` and sum over `k : Fin (d + 1)`!
  have hmaster : E1T.det * (-1 : B) ^ (Nat.choose r 2) * cUnitDirect φ ha hb e1 = E0T.det := by
    have hE0_lap : E0T.det = ∑ k : Fin (d + 1), (-1 : B) ^ k.val * (e0 (0, 1)) k *
        (E0T.submatrix Fin.succ k.succAbove).det := Matrix.det_succ_row_zero E0T
    rw [hE0_lap]
    have hsign_sq : (-1 : B) ^ (Nat.choose r 2) * (-1 : B) ^ (Nat.choose r 2) = 1 := by
      rw [← mul_pow]; norm_num
    have hterm_k : ∀ k : Fin (d + 1),
        (-1 : B) ^ k.val * (e0 (0, 1)) k * (E0T.submatrix Fin.succ k.succAbove).det =
        E1T.det * (-1 : B) ^ (Nat.choose r 2) * (fhCoeffA a u k * (e0 (0, 1)) k) * cUnitDirect φ ha hb e1 := by
      intro k
      rw [← hblock_det k]
      have hpair := fhCoeffA_mul_cUnitDirect φ ha hb e1 k
      have hk_sq : (-1 : B) ^ k.val * (-1 : B) ^ k.val = 1 := by rw [← mul_pow]; norm_num
      calc (-1 : B) ^ k.val * (e0 (0, 1)) k * (E1T.det * (augJacMat u e1 k).det)
          = E1T.det * (-1 : B) ^ (Nat.choose r 2) * (e0 (0, 1)) k *
            ((-1 : B) ^ (Nat.choose r 2) * (-1 : B) ^ k.val * (augJacMat u e1 k).det) := by
            linear_combination ((-1 : B) ^ k.val * (e0 (0, 1)) k * E1T.det * (augJacMat u e1 k).det) * (-hsign_sq)
        _ = E1T.det * (-1 : B) ^ (Nat.choose r 2) * (e0 (0, 1)) k *
            (fhCoeffA a u k * cUnitDirect φ ha hb e1) := by rw [← hpair]
        _ = _ := by ring
    simp_rw [hterm_k, ← Finset.sum_mul, ← Finset.mul_sum]
    have hth1 : (∑ k : Fin (d + 1), fhCoeffA a u k * (e0 (0, 1)) k) = 1 := by
      simpa only [thetaA, LinearMap.coe_mk, AddHom.coe_mk, u, mul_comm] using htheta 0 1
    rw [hth1, mul_one]
  exact isUnit_of_mul_isUnit_right (hmaster.symm ▸ hE0_unit)

end LocalUnit

end
end MO181518_Mod4d2
end

theorem OMA.solution : OMA.R_mo_181518_R1.H2 := by
  intro a b ha hb
  dsimp only
  refine ⟨?_, ?_⟩
  · intro B _ _ _ u hu
    obtain ⟨e1, e0, hphi, htheta⟩ :=
      MO181518_Mod3.local_splitting_over_localRing ha (by omega : 1 ≤ b) u hu
    exact ⟨e1, e0, fun x y k => congr_fun (hphi x y) k, htheta⟩
  · refine ⟨fun S => MO181518_Mod4d1.vEtaPoly hb S.1 S.2, ?_, ?_, ?_⟩
    · intro S
      exact (MO181518.isHomogeneous_iff_scaleAlg b ((b - 1) * a) _).2
        (MO181518_Mod4d1.scaleAlg_vEtaPoly hb S.1 S.2)
    · intro S k
      exact MO181518_Mod4d1.fhCoeffA_mul_vEtaPoly ha hb S.1 S.2 k
    · intro B _ _ φ e1 e0 ⟨hphi, htheta⟩
      exact MO181518_Mod4d2.vEta_local_unit φ ha hb e1 e0 (fun x y => funext (hphi x y)) htheta
