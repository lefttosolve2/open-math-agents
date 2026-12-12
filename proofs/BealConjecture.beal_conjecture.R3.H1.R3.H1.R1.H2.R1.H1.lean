import OMAReductions.R_BealConjecture_beal_conjecture_R3_H1_R3_H1_R1_H2_R1

/-!
# Square descent in the pure quintic field

Credit: @para1lel. The element Γ and the proposed ideal descent are due to @njridings
(PR #260175). The field model and coordinate arithmetic are shared with my proof of H2
(PR #265712). The invariants tabulated in https://www.lmfdb.org/NumberField/5.1.50000.1
are established here directly, using Eisenstein at 2 and 5 and the Minkowski bound.
-/

namespace QuinticSquare
noncomputable section
open Polynomial NumberField Ideal
open scoped nonZeroDivisors

private def poly : ℚ[X] := X^5 - C 2

local instance irr : Fact (Irreducible poly) := by
  refine ⟨X_pow_sub_C_irreducible_of_prime (by decide : Nat.Prime 5) ?_⟩
  intro x h
  have h₁ := padicValRat.pow (p := 2) x (k := 5)
  have h₂ := padicValRat.self (p := 2) (by decide)
  rw [h] at h₁
  norm_num at h₁ h₂
  omega

private abbrev K := AdjoinRoot poly
private abbrev α := AdjoinRoot.root poly
private abbrev O := 𝓞 K
private abbrev pb := AdjoinRoot.powerBasis irr.out.ne_zero

private theorem root_five : α ^ 5 = 2 := by
  have h := AdjoinRoot.mk_self (f := poly)
  change AdjoinRoot.mk poly (X^5 - C 2) = 0 at h
  rw [map_sub, map_pow, AdjoinRoot.mk_X, AdjoinRoot.mk_C, map_ofNat] at h
  exact sub_eq_zero.mp h

private theorem degree_five : Module.finrank ℚ K = 5 := by
  rw [pb.finrank, AdjoinRoot.powerBasis_dim]
  exact natDegree_X_pow_sub_C

private def r : O := ⟨α, by
  change IsIntegral ℤ α
  apply IsIntegral.of_pow (show 0 < 5 by decide)
  rw [root_five]
  exact_mod_cast (isIntegral_intCast (R := ℤ) (B := K) 2)⟩

private theorem r_five : r^5 = 2 := by
  apply RingOfIntegers.coe_injective
  rw [map_pow, map_ofNat]
  exact root_five

private theorem int_root : IsIntegral ℤ α := r.property

private theorem min_root : minpoly ℚ α = X^5 - C 2 := by
  have hm : poly.Monic := monic_X_pow_sub_C _ (by decide)
  erw [AdjoinRoot.minpoly_root irr.out.ne_zero, hm.leadingCoeff, inv_one, C_1, mul_one]
  rfl

private theorem disc_pb : Algebra.discr ℚ pb.basis = 50000 := by
  have hN : Algebra.norm ℚ α = 2 := by
    apply (show Odd 5 by decide).strictMono_pow.injective
    change (Algebra.norm ℚ α)^5 = (2:ℚ)^5
    rw [← map_pow, root_five, ← map_ofNat (algebraMap ℚ K) 2, Algebra.norm_algebraMap, degree_five]
  erw [Algebra.discr_powerBasis_eq_norm ℚ pb, degree_five]
  change _ * Algebra.norm ℚ (aeval α (derivative (minpoly ℚ α))) = _
  rw [min_root]
  simp only [derivative_sub, derivative_X_pow, derivative_C, sub_zero, map_mul, map_pow,
    aeval_X, map_natCast, Algebra.norm_natCast, degree_five, hN]
  norm_num

private theorem eis_two : (minpoly ℤ α).IsEisensteinAt (Ideal.span {(2:ℤ)}) := by
  have hm : minpoly ℤ α = X^5 - C 2 := by
    apply Polynomial.map_injective _ (algebraMap ℤ ℚ).injective_int
    rw [← minpoly.isIntegrallyClosed_eq_field_fractions' ℚ int_root, min_root]
    simp [map_ofNat]
  apply (minpoly.monic int_root).isEisensteinAt_of_mem_of_notMem
  · rw [Ne, Ideal.span_singleton_eq_top]
    norm_num [Int.isUnit_iff]
  · intro i hi
    rw [hm,natDegree_X_pow_sub_C] at hi
    rw [hm,Ideal.mem_span_singleton]
    interval_cases i <;> norm_num [coeff_sub,coeff_X_pow,coeff_C]
  · rw [hm, Ideal.span_singleton_pow, Ideal.mem_span_singleton]
    norm_num [coeff_sub,coeff_X_pow,coeff_C]

private theorem int_shift : IsIntegral ℤ (α-2) :=
  int_root.sub (by exact_mod_cast (isIntegral_intCast (R := ℤ) (B := K) 2))

private theorem eis_five : (minpoly ℤ (α-2)).IsEisensteinAt (Ideal.span {(5:ℤ)}) := by
  have hm : minpoly ℤ (α-2) = X^5 + C 10*X^4 + C 40*X^3 + C 80*X^2 + C 80*X^1 + C 30 := by
    apply Polynomial.map_injective _ (algebraMap ℤ ℚ).injective_int
    rw [← minpoly.isIntegrallyClosed_eq_field_fractions' ℚ int_shift,
      ← map_ofNat (algebraMap ℚ K) 2, minpoly.sub_algebraMap, min_root]
    simp [sub_comp, pow_comp, map_ofNat]
    ring
  have hd : (minpoly ℤ (α-2)).natDegree = 5 := by
    rw [← natDegree_map_eq_of_injective (algebraMap ℤ ℚ).injective_int,
      ← minpoly.isIntegrallyClosed_eq_field_fractions' ℚ int_shift,
      ← map_ofNat (algebraMap ℚ K) 2, minpoly.sub_algebraMap, min_root,
      natDegree_comp, natDegree_X_pow_sub_C, natDegree_X_add_C, mul_one]
  apply (minpoly.monic int_shift).isEisensteinAt_of_mem_of_notMem
  · rw [Ne, Ideal.span_singleton_eq_top]
    norm_num [Int.isUnit_iff]
  · intro i hi
    rw [hd] at hi
    rw [hm,Ideal.mem_span_singleton]
    interval_cases i <;> norm_num [coeff_add,coeff_C_mul,coeff_X_pow,coeff_X,coeff_C]
  · rw [hm, Ideal.span_singleton_pow, Ideal.mem_span_singleton]
    norm_num [coeff_add,coeff_C_mul,coeff_X_pow,coeff_C]

private theorem shift_adjoin (R : Type) [CommRing R] [Algebra R K] :
    Algebra.adjoin R ({α-2} : Set K) = Algebra.adjoin R {α} := by
  apply le_antisymm <;> apply Algebra.adjoin_le <;> apply Set.singleton_subset_iff.mpr
  · exact sub_mem (Algebra.self_mem_adjoin_singleton R α) (by
      exact_mod_cast ((Algebra.adjoin R ({α} : Set K)).natCast_mem 2))
  · have h := add_mem (Algebra.self_mem_adjoin_singleton R (α-2))
      ((Algebra.adjoin R ({α-2} : Set K)).natCast_mem 2)
    simpa using h

private theorem monogenic (x : O) : algebraMap O K x ∈ Algebra.adjoin ℤ ({α} : Set K) := by
  have hi : IsIntegral ℤ (algebraMap O K x) := x.property
  have hi' : IsIntegral ℤ ((5:ℤ)^5 • algebraMap O K x) := by
    rw [zsmul_eq_mul]
    exact (isIntegral_intCast _).mul hi
  have h := Algebra.discr_mul_isIntegral_mem_adjoin ℚ (B := pb) int_root hi
  erw [disc_pb, AdjoinRoot.powerBasis_gen] at h
  have h₂ : (2:ℤ)^4 • (5:ℤ)^5 • algebraMap O K x ∈ Algebra.adjoin ℤ ({α} : Set K) := by
    rw [← mul_smul, ← Int.cast_smul_eq_zsmul ℚ]
    norm_num
    exact h
  have h₅ := mem_adjoin_of_smul_prime_pow_smul_of_minpoly_isEisensteinAt (B := pb)
    (Int.prime_iff_natAbs_prime.mpr (by decide : Nat.Prime (2:ℤ).natAbs)) int_root hi' h₂ eis_two
  erw [AdjoinRoot.powerBasis_gen, ← shift_adjoin] at h₅
  have ht : Algebra.adjoin ℚ ({α-2} : Set K) = ⊤ := by
    rw [shift_adjoin]
    exact pb.adjoin_gen_eq_top
  have h' := mem_adjoin_of_smul_prime_pow_smul_of_minpoly_isEisensteinAt
    (B := PowerBasis.ofAdjoinEqTop (int_shift.tower_top (A := ℚ)) ht)
    (Int.prime_iff_natAbs_prime.mpr (by decide : Nat.Prime (5:ℤ).natAbs)) int_shift hi h₅ eis_five
  rw [PowerBasis.ofAdjoinEqTop_gen, shift_adjoin] at h'
  exact h'

private def E (a b c d e : ℤ) : O := a + b*r + c*r^2 + d*r^3 + e*r^4

private theorem E_mul (a b c d e f g h i j : ℤ) :
    E a b c d e * E f g h i j =
      E (a*f + 2*(b*j+c*i+d*h+e*g)) (a*g+b*f+2*(c*j+d*i+e*h))
        (a*h+b*g+c*f+2*(d*j+e*i)) (a*i+b*h+c*g+d*f+2*(e*j)) (a*j+b*i+c*h+d*g+e*f) := by
  unfold E
  push_cast
  linear_combination ((b:O)*j+c*i+d*h+e*g + (c*j+d*i+e*h : O)*r +
    (d*j+e*i : O)*r^2 + (e*j : O)*r^3) * r_five

private theorem E_sq (a b c d e : ℤ) :
    E a b c d e ^ 2 = E (a*a + 2*(2*b*e+2*c*d)) (2*a*b+2*(2*c*e+d*d))
      (2*a*c+b*b+2*(2*d*e)) (2*a*d+2*b*c+2*(e*e)) (2*a*e+2*b*d+c*c) := by
  rw [pow_two, E_mul]
  congr 1 <;> ring

private theorem coords (x : O) : ∃ a b c d e, x = E a b c d e := by
  have rep (y : K) (hy : y ∈ Algebra.adjoin ℤ ({α} : Set K)) :
      ∃ a b c d e, y = algebraMap O K (E a b c d e) := by
    induction hy using Algebra.adjoin_induction with
    | mem y hy =>
      obtain rfl : y = α := hy
      exact ⟨0,1,0,0,0,by simp [E, show algebraMap O K r = α from rfl]⟩
    | algebraMap n => exact ⟨n,0,0,0,0,by simp [E]⟩
    | add y z _ _ ih jh =>
      obtain ⟨a,b,c,d,e,rfl⟩ := ih
      obtain ⟨f,g,h,i,j,rfl⟩ := jh
      exact ⟨a+f,b+g,c+h,d+i,e+j,by rw [← map_add]; congr 1; unfold E; push_cast; ring⟩
    | mul y z _ _ ih jh =>
      obtain ⟨a,b,c,d,e,rfl⟩ := ih
      obtain ⟨f,g,h,i,j,rfl⟩ := jh
      rw [← map_mul,E_mul]
      exact ⟨_,_,_,_,_,rfl⟩
  obtain ⟨a,b,c,d,e,h⟩ := rep _ (monogenic x)
  exact ⟨a,b,c,d,e,RingOfIntegers.coe_injective h⟩

private def basis : Module.Basis (Fin 5) ℤ O := by
  refine Module.Basis.mk (v := fun i : Fin 5 => r ^ i.val) ?_ ?_
  · have hn : pb.dim = 5 := pb.finrank.symm.trans degree_five
    have hl : LinearIndependent ℚ (fun k : Fin 5 => α ^ k.val) := by
      have h := pb.basis.linearIndependent.comp (finCongr hn.symm) (finCongr hn.symm).injective
      simp only [Function.comp_def, PowerBasis.basis_eq_pow] at h
      exact h
    have hl' : LinearIndependent ℤ (fun k : Fin 5 => α ^ k.val) := by
      apply hl.restrict_scalars
      simpa only [zsmul_eq_mul, mul_one] using (Int.cast_injective (α := ℚ))
    apply Fintype.linearIndependent_iff.mpr
    intro f hf
    apply Fintype.linearIndependent_iff.mp hl' f
    simpa only [map_sum,map_zsmul,map_pow,map_zero,show algebraMap O K r = α from rfl] using
      congrArg (algebraMap O K) hf
  · intro x _
    obtain ⟨a,b,c,d,e,rfl⟩ := coords x
    have H : ∑ i : Fin 5, ![a,b,c,d,e] i • r ^ i.val ∈
        Submodule.span ℤ (Set.range (fun i : Fin 5 => r ^ i.val)) :=
      Submodule.sum_mem _ fun i _ => Submodule.smul_mem _ _
        (Submodule.subset_span (Set.mem_range_self i))
    simpa [E,Fin.sum_univ_five,zsmul_eq_mul] using H

private theorem basis_apply (i : Fin 5) : basis i = r ^ i.val := Module.Basis.mk_apply _ _ i

private theorem E_repr (a b c d e : ℤ) : basis.equivFun (E a b c d e) = ![a,b,c,d,e] := by
  apply basis.equivFun.symm.injective
  rw [basis.equivFun.symm_apply_apply,Module.Basis.equivFun_symm_apply]
  simp [E,Fin.sum_univ_five,basis_apply,zsmul_eq_mul]

private theorem E_inj {a b c d e f g h i j : ℤ} (he : E a b c d e = E f g h i j) :
    a = f ∧ b = g ∧ c = h ∧ d = i ∧ e = j := by
  have h' := congrArg basis.equivFun he
  rw [E_repr,E_repr] at h'
  exact ⟨congrFun h' 0,congrFun h' 1,congrFun h' 2,congrFun h' 3,congrFun h' 4⟩

private theorem disc_field : NumberField.discr K = 50000 := by
  have h := Algebra.discr_localizationLocalization ℤ (Rₘ := ℚ) ℤ⁰ K basis
  let e : Fin pb.dim ≃ Fin 5 := finCongr (pb.finrank.symm.trans degree_five)
  have he : ⇑(basis.localizationLocalization ℚ ℤ⁰ K) = ⇑pb.basis ∘ e.symm := by
    funext i
    rw [Module.Basis.localizationLocalization_apply, basis_apply, map_pow,Function.comp_apply,
      PowerBasis.basis_eq_pow]
    rfl
  rw [he, Algebra.discr_reindex, disc_pb, NumberField.discr_eq_discr] at h
  rw [eq_intCast] at h
  exact_mod_cast h.symm

private def M (a b c d e : ℤ) : Matrix (Fin 5) (Fin 5) ℤ :=
  !![a,2*e,2*d,2*c,2*b; b,a,2*e,2*d,2*c; c,b,a,2*e,2*d; d,c,b,a,2*e; e,d,c,b,a]

private theorem matrix_E (a b c d e : ℤ) : Algebra.leftMulMatrix basis (E a b c d e) = M a b c d e := by
  ext i j
  rw [Algebra.leftMulMatrix_apply,LinearMap.toMatrix_apply,basis_apply]
  change basis.equivFun (E a b c d e * r ^ j.val) i = _
  have h0 : r^0 = E 1 0 0 0 0 := by simp [E]
  have h1 : r^1 = E 0 1 0 0 0 := by simp [E]
  have h2 : r^2 = E 0 0 1 0 0 := by simp [E]
  have h3 : r^3 = E 0 0 0 1 0 := by simp [E]
  have h4 : r^4 = E 0 0 0 0 1 := by simp [E]
  fin_cases j <;> norm_num only [Fin.val_mk,h0,h1,h2,h3,h4,E_mul,E_repr,
    mul_one,one_mul,mul_zero,zero_mul,zero_add,add_zero] <;> fin_cases i <;> rfl

private def normForm (a b c d e : ℤ) : ℤ :=
  a^5 - 10*a^3*b*e - 10*a^3*c*d + 10*a^2*b^2*d + 10*a^2*b*c^2 + 20*a^2*c*e^2 +
  20*a^2*d^2*e - 10*a*b^3*c + 20*a*b^2*e^2 - 20*a*b*c*d*e - 20*a*b*d^3 - 20*a*c^3*e +
  20*a*c^2*d^2 - 40*a*d*e^3 + 2*b^5 - 20*b^3*d*e + 20*b^2*c^2*e + 20*b^2*c*d^2 -
  20*b*c^3*d - 40*b*c*e^3 + 40*b*d^2*e^2 + 4*c^5 + 40*c^2*d*e^2 - 40*c*d^3*e + 8*d^5 + 16*e^5

private def minor (a b c d e f g h i : ℤ) :=
  a*e*i-a*f*h-b*d*i+b*f*g+c*d*h-c*e*g

set_option maxHeartbeats 2000000 in
private theorem norm_E (a b c d e : ℤ) : Algebra.norm ℤ (E a b c d e) = normForm a b c d e := by
  have h : (M a b c d e).det =
    (-1)^0*a*(
      (-1)^0*a*minor a (2*e) (2*d) b a (2*e) c b a
      + (-1)^1*(2*e)*minor b (2*e) (2*d) c a (2*e) d b a
      + (-1)^2*(2*d)*minor b a (2*d) c b (2*e) d c a
      + (-1)^3*(2*c)*minor b a (2*e) c b a d c b)
    + (-1)^1*(2*e)*(
      (-1)^0*b*minor a (2*e) (2*d) b a (2*e) c b a
      + (-1)^1*(2*e)*minor c (2*e) (2*d) d a (2*e) e b a
      + (-1)^2*(2*d)*minor c a (2*d) d b (2*e) e c a
      + (-1)^3*(2*c)*minor c a (2*e) d b a e c b)
    + (-1)^2*(2*d)*(
      (-1)^0*b*minor b (2*e) (2*d) c a (2*e) d b a
      + (-1)^1*a*minor c (2*e) (2*d) d a (2*e) e b a
      + (-1)^2*(2*d)*minor c b (2*d) d c (2*e) e d a
      + (-1)^3*(2*c)*minor c b (2*e) d c a e d b)
    + (-1)^3*(2*c)*(
      (-1)^0*b*minor b a (2*d) c b (2*e) d c a
      + (-1)^1*a*minor c a (2*d) d b (2*e) e c a
      + (-1)^2*(2*e)*minor c b (2*d) d c (2*e) e d a
      + (-1)^3*(2*c)*minor c b a d c b e d c)
    + (-1)^4*(2*b)*(
      (-1)^0*b*minor b a (2*e) c b a d c b
      + (-1)^1*a*minor c a (2*e) d b a e c b
      + (-1)^2*(2*e)*minor c b (2*e) d c a e d b
      + (-1)^3*(2*d)*minor c b a d c b e d c) := by
    simp only [Matrix.det_succ_row_zero (n := 4), Fin.sum_univ_five,
      Matrix.det_succ_row_zero (n := 3), Fin.sum_univ_four, Matrix.det_fin_three]
    rfl
  rw [Algebra.norm_eq_matrix_det basis, matrix_E, h]
  unfold normForm minor
  ring

private theorem principal_of_mem {P : Ideal O} [hP : P.IsMaximal] (x : O) (hx : x ∈ P)
    (hp : Nat.Prime (Algebra.norm ℤ x).natAbs) : Submodule.IsPrincipal P := by
  have hp' : Nat.Prime (absNorm (Ideal.span {x})) := by rwa [Ideal.absNorm_span_singleton]
  have h := Ideal.isPrime_of_irreducible_absNorm ((Nat.irreducible_iff_nat_prime _).mpr hp')
  have hm := h.isMaximal (fun h0 => hp'.ne_zero (Ideal.absNorm_eq_zero_iff.mpr h0))
  exact (Submodule.isPrincipal_iff _).mpr ⟨x,(hm.eq_of_le hP.ne_top
    ((Ideal.span_singleton_le_iff_mem P).mpr hx)).symm⟩

private theorem residue_five (P : Ideal O) : Ideal.Quotient.mk P r ^ 5 = 2 := by
  rw [← map_pow,r_five,map_ofNat]

-- Except at 2 and 11, the possible residue fields have order q with q−1 dividing 24.
-- In them the fifth root of 2 equals 2⁵. The q=11 case is impossible.
private theorem small_root {P : Ideal O} [P.IsMaximal] {p : ℕ} (hp : p.Prime)
    (hm : (p : O) ∈ P) (h₂ : p ≠ 2) (hbound : absNorm P ≤ 13)
    {n : ℕ} (hn : 0 < n) (hcard : absNorm P = p ^ n) :
    Ideal.Quotient.mk P r = 32 ∧ p ≠ 11 := by
  classical
  let _ := Ideal.Quotient.field P
  have h0 : (p : O ⧸ P) = 0 := by simpa using (Ideal.Quotient.eq_zero_iff_mem.mpr hm)
  have : CharP (O ⧸ P) p := (CharP.charP_iff_prime_eq_zero hp).mpr h0
  have : Finite (O ⧸ P) := (Ideal.absNorm_ne_zero_iff P).mp (by rw [hcard]; exact pow_ne_zero _ hp.ne_zero)
  let _ := Fintype.ofFinite (O ⧸ P)
  have hq : Fintype.card (O ⧸ P) = p^n := by rw [← Nat.card_eq_fintype_card]; exact hcard
  let x := Ideal.Quotient.mk P r
  have hx : x ^ 5 = 2 := residue_five P
  have hnz : x ≠ 0 := by
    intro he
    have hd := (CharP.cast_eq_zero_iff (O ⧸ P) p 2).mp (by simpa [he] using hx.symm)
    exact h₂ ((Nat.prime_dvd_prime_iff_eq hp (by decide)).mp hd)
  have hc := FiniteField.pow_card_sub_one_eq_one x hnz
  rw [hq] at hc
  have h3 : 3 ≤ p := by have := hp.two_le; omega
  have hsmall : p ^ n ≤ 13 := hcard ▸ hbound
  have hpn : p ≤ 13 := le_trans (Nat.le_self_pow hn.ne' p) hsmall
  have hn2 : n ≤ 2 := by
    by_contra! h
    have := (Nat.pow_le_pow_left h3 n).trans hsmall
    have := (Nat.pow_le_pow_right (by decide : 0 < 3) h).trans this
    norm_num at this
  have h11 : p ≠ 11 := by
    rintro rfl
    have h1 : n = 1 := by
      by_contra h
      have := (Nat.pow_le_pow_right (by decide : 0 < 11) (show 2 ≤ n by omega)).trans hsmall
      norm_num at this
    rw [h1] at hc
    have he : (4:O ⧸ P) = 1 := by
      calc 4 = (x^5)^2 := by rw [hx]; ring
           _ = 1 := by rw [← pow_mul]; exact hc
    have hd := (CharP.cast_eq_zero_iff (O ⧸ P) 11 3).mp (by norm_num; linear_combination he)
    norm_num at hd
  have hd : p ^ n - 1 ∣ 24 := by
    clear * - p hp hpn n hn hn2 hsmall h3 h11
    have hcases : p = 3 ∨ p = 5 ∨ p = 7 ∨ p = 13 := by
      interval_cases p <;> first | omega | norm_num at hp
    rcases hcases with rfl | rfl | rfl | rfl <;> interval_cases n <;> first | decide | norm_num at hsmall
  obtain ⟨d,hd⟩ := hd
  have hx24 : x^24 = 1 := by rw [hd,pow_mul,hc,one_pow]
  refine ⟨?_,h11⟩
  calc x = x^24 * x := by rw [hx24,one_mul]
       _ = (x^5)^5 := by ring
       _ = 32 := by rw [hx]; ring

private theorem small_principal {P : Ideal O} [P.IsMaximal] (hbound : absNorm P ≤ 13) :
    Submodule.IsPrincipal P := by
  obtain ⟨p,n,hn,hm,hp,hcard⟩ := Ideal.exists_prime_and_absNorm_eq_pow P
  have hpn : p ≤ 13 := (Nat.le_self_pow hn.ne' p).trans (hcard ▸ hbound)
  have h0 : (p : O ⧸ P) = 0 := by simpa using (Ideal.Quotient.eq_zero_iff_mem.mpr hm)
  by_cases h₂ : p = 2
  · subst p
    have hx : Ideal.Quotient.mk P r = 0 := by
      apply eq_zero_of_pow_eq_zero (n := 5)
      rw [residue_five]
      exact_mod_cast h0
    apply principal_of_mem (E 0 1 0 0 0)
    · rw [← Ideal.Quotient.eq_zero_iff_mem]; simp [E,hx]
    · rw [norm_E]; decide
  obtain ⟨hx,h11⟩ := small_root hp hm h₂ hbound hn hcard
  have hcases : p = 3 ∨ p = 5 ∨ p = 7 ∨ p = 13 := by
    have := hp.two_le
    interval_cases p <;> first | omega | norm_num at hp
  rcases hcases with rfl|rfl|rfl|rfl
  · apply principal_of_mem (E 1 0 (-1) 0 0)
    · rw [← Ideal.Quotient.eq_zero_iff_mem]; simp [E,hx]; norm_num at h0; linear_combination -341*h0
    · rw [norm_E]; decide
  · apply principal_of_mem (E 1 0 1 0 0)
    · rw [← Ideal.Quotient.eq_zero_iff_mem]; simp [E,hx]; norm_num at h0; linear_combination 205*h0
    · rw [norm_E]; decide
  · apply principal_of_mem (E 1 0 0 (-1) 0)
    · rw [← Ideal.Quotient.eq_zero_iff_mem]; simp [E,hx]; norm_num at h0; linear_combination -4681*h0
    · rw [norm_E]; decide
  · apply principal_of_mem (E 1 0 0 1 (-1))
    · rw [← Ideal.Quotient.eq_zero_iff_mem]; simp [E,hx]; norm_num at h0; linear_combination -78139*h0
    · rw [norm_E]; decide

private theorem pid : IsPrincipalIdealRing O := by
  apply _root_.RingOfIntegers.isPrincipalIdealRing_of_isPrincipal_of_norm_le_of_isPrime
  intro I hI hM
  have : (I : Ideal O).IsMaximal := hI.isMaximal (nonZeroDivisors.coe_ne_zero I)
  apply small_principal
  rw [degree_five,disc_field] at hM
  have hr := InfinitePlace.card_add_two_mul_card_eq_rank K
  rw [degree_five] at hr
  have hc : InfinitePlace.nrComplexPlaces K ≤ 2 := by omega
  have hpi : 4 / Real.pi ≤ (200:ℝ)/157 := by
    rw [div_le_iff₀ Real.pi_pos]; linarith [Real.pi_gt_d20]
  have h1 := pow_le_pow_left₀ (by positivity) hpi (InfinitePlace.nrComplexPlaces K)
  have h2 := h1.trans (pow_le_pow_right₀ (by norm_num) hc)
  have h3 : Real.sqrt |((50000:ℤ):ℝ)| ≤ 224 := by
    rw [Real.sqrt_le_iff]; norm_num
  have h4 := hM.trans (mul_le_mul h2
    (mul_le_mul_of_nonneg_left h3 (by positivity)) (by positivity) (by positivity))
  have : (absNorm (I : Ideal O) : ℝ) < 14 := h4.trans_lt (by norm_num [Nat.factorial])
  exact Nat.le_of_lt_succ (by exact_mod_cast this)

-- In every residue field supporting Γ, the image of r is forced by s,m alone.
private def A {F : Type} [CommRing F] (x : F) := -15-9*x-3*x^2+9*x^3+9*x^4
private def B {F : Type} [CommRing F] (x : F) := -48-24*x+4*x^2+28*x^3+16*x^4
private def T {F : Type} [CommRing F] (x : F) := 10+4*x+4*x^2+3*x^3+2*x^4
private def D {F : Type} [CommRing F] (y : F) := 6*y^4-260*y^3+3065*y^2-14300*y+24100

private theorem B_aux {F : Type} [CommRing F] {x : F} (h : x^5 = 2) :
    B x * (661*x^4 + 759*x^3 + 872*x^2 + 1002*x + 1150) = 40 := by
  unfold B
  linear_combination (10576*x^3 + 30652*x^2 + 37848*x + 27620) * h

private theorem T_aux {F : Type} [CommRing F] {x : F} (h : x^5 = 2) :
    40*A x = 3*B x*T x := by
  unfold A B T
  linear_combination (-96*x^3 - 312*x^2 - 468*x - 420) * h

set_option maxHeartbeats 800000 in
private theorem D_aux {F : Type} [CommRing F] {x : F} (h : x^5 = 2) :
    50*x = D (T x) := by
  unfold D T
  linear_combination (-96*x^11 - 576*x^10 - 2064*x^9 - 5520*x^8 - 11270*x^7 - 18768*x^6 -
     26088*x^5 - 30852*x^4 - 29300*x^3 - 23080*x^2 - 14025*x - 6200) * h

private theorem recover {F : Type} [Field F] (x : F) (s m : ℤ)
    (h2 : (2:F) ≠ 0) (h3 : (3:F) ≠ 0) (h5 : (5:F) ≠ 0)
    (hc : IsCoprime m s) (hr : x^5 = 2) (hg : (s:F)^2*A x + m*B x = 0) :
    x = D (-(40:F)*m/(3*s^2))/50 := by
  have h40 : (40:F) ≠ 0 := by
    rw [show (40:F) = 2^3*5 by ring]
    exact mul_ne_zero (pow_ne_zero _ h2) h5
  have h50 : (50:F) ≠ 0 := by
    rw [show (50:F) = 2*5^2 by ring]
    exact mul_ne_zero h2 (pow_ne_zero _ h5)
  have hb : B x ≠ 0 := by
    intro he
    exact h40 (by simpa [he] using (B_aux hr).symm)
  have hs : (s:F) ≠ 0 := by
    intro he
    have hm : (m:F) = 0 := (mul_eq_zero.mp (by simpa [he] using hg : (m:F)*B x = 0)).resolve_right hb
    exact (hc.map (Int.castRingHom F)).ne_zero_or_ne_zero.elim (· hm) (· he)
  have ht : T x = -(40:F)*m/(3*s^2) := by
    apply (eq_div_iff (mul_ne_zero h3 (pow_ne_zero _ hs))).mpr
    apply mul_left_cancel₀ hb
    linear_combination 40*hg - (s:F)^2 * T_aux hr
  apply (eq_div_iff h50).mpr
  rw [← ht,mul_comm,D_aux hr]

private def Γ (s m : ℤ) :=
  E (-15*s^2-48*m) (-9*s^2-24*m) (-3*s^2+4*m) (9*s^2+28*m) (9*s^2+16*m)

private theorem Γ_eq (s m : ℤ) : Γ s m = (s:O)^2*A r + m*B r := by
  unfold Γ E A B
  push_cast
  ring

set_option maxHeartbeats 1200000 in
private theorem norm_Γ (s m : ℤ) : Algebra.norm ℤ (Γ s m) =
    6561*s^10+64800*m*s^8+250560*m^2*s^6+460800*m^3*s^4+384000*m^4*s^2+102400*m^5 := by
  unfold Γ
  rw [norm_E]
  unfold normForm
  ring

private def supported (g : O) (p : ℕ) (z : ZMod p) : Prop :=
  ∀ (P : Ideal O) [P.IsMaximal] [CharP (O ⧸ P) p], g ∈ P →
    Ideal.Quotient.mk P r = ZMod.castHom (dvd_refl p) (O ⧸ P) z

private theorem residue {s m : ℤ} (hc : IsCoprime m s) (p : ℕ) (hp : p.Prime)
    (h₂ : p ≠ 2) (h₃ : p ≠ 3) : ∃ z : ZMod p, supported (Γ s m) p z := by
  have : Fact (Nat.Prime p) := ⟨hp⟩
  by_cases h₅ : p = 5
  · subst p
    refine ⟨2,?_⟩
    intro P hm hchar _
    rw [map_ofNat]
    apply sub_eq_zero.mp
    apply eq_zero_of_pow_eq_zero (n := 5)
    rw [sub_pow_char, residue_five]
    have h : (5:O ⧸ P) = 0 := by exact_mod_cast CharP.cast_eq_zero (O ⧸ P) 5
    linear_combination -6*h
  refine ⟨D (-(40:ZMod p)*m/(3*s^2))/50,?_⟩
  intro P hm hchar hΓ
  let _ := Ideal.Quotient.field P
  have hne (n : ℕ) (hn : n.Prime) (hpn : p ≠ n) : (n:O ⧸ P) ≠ 0 := by
    rw [Ne, CharP.cast_eq_zero_iff _ p, Nat.prime_dvd_prime_iff_eq hp hn]; exact hpn
  have hg : (s:O ⧸ P)^2*A (Ideal.Quotient.mk P r) + m*B (Ideal.Quotient.mk P r) = 0 := by
    simpa [Γ_eq,A,B,map_ofNat] using Ideal.Quotient.eq_zero_iff_mem.mpr hΓ
  have he := recover _ s m (by exact_mod_cast hne 2 (by decide) h₂)
    (by exact_mod_cast hne 3 (by decide) h₃) (by exact_mod_cast hne 5 (by decide) h₅)
    hc (residue_five P) hg
  simpa only [D,map_div₀,map_ofNat,map_intCast,map_neg,map_add,map_sub,map_mul,map_pow] using he

private def N (x : O) := (Algebra.norm ℤ x).natAbs

private theorem N_mul (x y : O) : N (x*y) = N x * N y := by
  rw [N,map_mul,Int.natAbs_mul]; rfl

private theorem find_prime {v : O} {p : ℕ} (hp : p.Prime) (hd : p ∣ N v) :
    ∃ P : Ideal O, P.IsMaximal ∧ CharP (O ⧸ P) p ∧ v ∈ P := by
  have h : p ∣ absNorm (Ideal.span {v}) := by rwa [Ideal.absNorm_span_singleton]
  obtain ⟨P,hm,hp',hv⟩ := Ideal.exists_isMaximal_dvd_of_dvd_absNorm' hp _ h
  have hu : (p:ℤ) ∈ P.under ℤ := by rw [hp']; exact Ideal.mem_span_singleton_self _
  have hpP : (p:O) ∈ P := by simpa using (Ideal.mem_under ℤ P).mp hu
  have hP := (Ideal.span_singleton_le_iff_mem P).mp (Ideal.dvd_iff_le.mp hv)
  refine ⟨P,hm,(CharP.charP_iff_prime_eq_zero hp).mpr ?_,hP⟩
  simpa using Ideal.Quotient.eq_zero_iff_mem.mpr hpP

private theorem evaluate {p : ℕ} (z : ZMod p) (x : O) :
    ∃ k : ZMod p, ∀ (P : Ideal O) [CharP (O ⧸ P) p],
      Ideal.Quotient.mk P r = ZMod.castHom (dvd_refl p) (O ⧸ P) z →
      Ideal.Quotient.mk P x = ZMod.castHom (dvd_refl p) (O ⧸ P) k := by
  obtain ⟨a,b,c,d,e,rfl⟩ := coords x
  refine ⟨a+b*z+c*z^2+d*z^3+e*z^4,?_⟩
  intro P hP hz
  simp only [E,map_add,map_mul,map_pow,map_intCast,hz]

-- The same evaluation map works at every prime over p containing g. Thus there
-- is only one such prime, and its residue field has cardinality p.
private theorem prime_factor {g v : O} {p : ℕ} (hp : p.Prime) (hd : p ∣ N v)
    (hv : v ∣ g) {z : ZMod p} (hz : supported g p z) :
    ∃ x : O, N x = p ∧ ∀ w : O, w ∣ g → p ∣ N w → x ∣ w := by
  obtain ⟨P,hm,hchar,hP⟩ := find_prime hp hd
  have hg : g ∈ P := Ideal.mem_of_dvd P hv hP
  have hsurj : Function.Surjective (ZMod.castHom (dvd_refl p) (O ⧸ P)) := by
    intro u
    obtain ⟨a,rfl⟩ := Ideal.Quotient.mk_surjective u
    obtain ⟨k,hk⟩ := evaluate z a
    exact ⟨k,(hk P (hz P hg)).symm⟩
  have hN : absNorm P = p := by
    change Nat.card (O ⧸ P) = p
    exact (Nat.card_eq_of_bijective _ ⟨ZMod.castHom_injective (O ⧸ P),hsurj⟩).symm.trans
      (Nat.card_zmod p)
  obtain ⟨x,hx⟩ := (Submodule.isPrincipal_iff P).mp (pid.principal P)
  change P = Ideal.span {x} at hx
  refine ⟨x,by rw [hx,Ideal.absNorm_span_singleton] at hN; exact hN,?_⟩
  intro w hw hdw
  obtain ⟨Q,hQm,hQchar,hQ⟩ := find_prime hp hdw
  obtain ⟨k,hk⟩ := evaluate z w
  have hzero : k = 0 := by
    apply ZMod.castHom_injective (O ⧸ Q)
    rw [← hk Q (hz Q (Ideal.mem_of_dvd Q hw hQ)), map_zero]
    exact Ideal.Quotient.eq_zero_iff_mem.mpr hQ
  rw [← Ideal.mem_span_singleton, ← hx, ← Ideal.Quotient.eq_zero_iff_mem, hk P (hz P hg),hzero,map_zero]

private theorem square_descent (g : O) (y : ℕ) (hy : y ≠ 0) (hN : N g = y^2)
    (hs : ∀ p : ℕ, p.Prime → p ∣ y → ∃ z : ZMod p, supported g p z) :
    ∃ u d : O, IsUnit u ∧ g = u*d^2 := by
  suffices h : ∀ (n : ℕ) (a : O), n ≠ 0 → a ∣ g → N a = n^2 → ∃ u d : O, IsUnit u ∧ a = u*d^2 by
    exact h y g hy (dvd_refl g) hN
  intro n
  induction n using Nat.strong_induction_on with
  | h n ih =>
    intro a hn ha hna
    by_cases h1 : n = 1
    · refine ⟨a,1,?_,by simp⟩
      rw [← Ideal.span_singleton_eq_top,← Ideal.absNorm_eq_one_iff,Ideal.absNorm_span_singleton]
      exact hna.trans (by simp [h1])
    obtain ⟨p,hp,hpn⟩ := Nat.exists_prime_and_dvd h1
    have hpa : p ∣ N a := hna ▸ dvd_pow hpn (by decide : 2 ≠ 0)
    have hpy : p ∣ y := by
      apply hp.dvd_of_dvd_pow (n := 2)
      rw [← hN]
      obtain ⟨b,hb⟩ := ha
      rw [hb,N_mul]
      exact dvd_mul_of_dvd_left hpa _
    obtain ⟨z,hz⟩ := hs p hp hpy
    obtain ⟨x,hx,hd⟩ := prime_factor hp hpa ha hz
    obtain ⟨b,hb⟩ := hd a ha hpa
    obtain ⟨k,hk⟩ := hpn
    have hb' : b ∣ g := dvd_trans (show b ∣ a from hb ▸ dvd_mul_left _ _) ha
    have hNb : N b = p*k^2 := by
      apply Nat.eq_of_mul_eq_mul_left hp.pos
      rw [← hx,← N_mul,← hb,hna,hk,hx]; ring
    obtain ⟨c,hc⟩ := hd b hb' (hNb ▸ dvd_mul_right p _)
    have hNc : N c = k^2 := by
      rw [hc,N_mul,hx] at hNb
      exact Nat.eq_of_mul_eq_mul_left hp.pos hNb
    have hk0 : k ≠ 0 := fun h0 => hn (by rw [hk,h0,mul_zero])
    have hkn : k < n := by
      rw [hk]
      exact lt_mul_of_one_lt_left (Nat.pos_of_ne_zero hk0) hp.one_lt
    have hc' : c ∣ g := dvd_trans (show c ∣ b from hc ▸ dvd_mul_left _ _) hb'
    obtain ⟨u,d,hu,he⟩ := ih k hkn c hk0 hc' hNc
    exact ⟨u,x*d,hu,by rw [hb,hc,he]; ring⟩

end
end QuinticSquare

open QuinticSquare in
theorem OMA.solution : OMA.R_BealConjecture_beal_conjecture_R3_H1_R3_H1_R1_H2_R1.H1 := by
  intro s m y _ _ _ hc _ _ _ hodd h3 _ _ hy
  have hn : y.natAbs ≠ 0 := by
    intro h
    exact h3 (Int.natAbs_eq_zero.mp h ▸ dvd_zero 3)
  have hN : N (Γ s m) = y.natAbs^2 := by rw [N,norm_Γ,← hy,Int.natAbs_pow]
  have hs : ∀ p : ℕ, p.Prime → p ∣ y.natAbs → ∃ z : ZMod p, supported (Γ s m) p z := by
    intro p hp hd
    have hd' := Int.natCast_dvd.mpr hd
    apply residue hc.of_mul_right_right p hp
    · intro he
      subst p
      obtain ⟨k,hk⟩ := hd'
      obtain ⟨j,hj⟩ := hodd
      omega
    · rintro rfl
      exact h3 (by exact_mod_cast hd')
  obtain ⟨u,d,hu,he⟩ := square_descent _ _ hn hN hs
  obtain ⟨v,hv⟩ := hu.exists_right_inv
  obtain ⟨a,b,c,e,f,rfl⟩ := coords u
  obtain ⟨i,j,k,l,o,rfl⟩ := coords v
  obtain ⟨q,t,w,x,z,rfl⟩ := coords d
  refine ⟨a,b,c,e,f,i,j,k,l,o,q,t,w,x,z,?_,?_⟩
  · rw [E_mul,show (1:O) = E 1 0 0 0 0 by simp [E]] at hv
    exact E_inj hv
  · rw [Γ,E_sq,E_mul] at he
    exact E_inj he
