import OMAStatements.S_mo_484430
import Mathlib

open scoped BigOperators

namespace OMA.S_mo_484430

open Matrix

section Rep
variable {A : Type*} [CommRing A] {ι : Type*} [Fintype ι] [DecidableEq ι]

abbrev Rep (b : Module.Basis ι ℤ A) (M : Matrix ι ι ℤ) (a : A) : Prop :=
  ∀ x, M *ᵥ b.equivFun x = b.equivFun (a * x)

variable (b : Module.Basis ι ℤ A)

lemma Rep.mul {M N : Matrix ι ι ℤ} {a c : A} (hM : Rep b M a) (hN : Rep b N c) :
    Rep b (M * N) (a * c) := by
  intro x
  rw [← Matrix.mulVec_mulVec, hN, hM, mul_assoc]

lemma Rep.one : Rep b (1 : Matrix ι ι ℤ) 1 := by
  intro x; simp

lemma Rep.sub {M N : Matrix ι ι ℤ} {a c : A} (hM : Rep b M a) (hN : Rep b N c) :
    Rep b (M - N) (a - c) := by
  intro x
  rw [Matrix.sub_mulVec, hM, hN, sub_mul, map_sub]

lemma Rep.add {M N : Matrix ι ι ℤ} {a c : A} (hM : Rep b M a) (hN : Rep b N c) :
    Rep b (M + N) (a + c) := by
  intro x
  rw [Matrix.add_mulVec, hM, hN, add_mul, map_add]

lemma Rep.pow {M : Matrix ι ι ℤ} {a : A} (hM : Rep b M a) (n : ℕ) :
    Rep b (M ^ n) (a ^ n) := by
  induction n with
  | zero => simpa using Rep.one b
  | succ n ih => rw [pow_succ, pow_succ]; exact ih.mul b hM

lemma Rep.smul_one (c : ℤ) : Rep b (c • (1 : Matrix ι ι ℤ)) (c : A) := by
  intro x
  rw [Matrix.smul_mulVec, Matrix.one_mulVec, ← zsmul_eq_mul, map_zsmul]

lemma Rep.sum {κ : Type*} (s : Finset κ) (M : κ → Matrix ι ι ℤ) (a : κ → A)
    (h : ∀ k ∈ s, Rep b (M k) (a k)) : Rep b (∑ k ∈ s, M k) (∑ k ∈ s, a k) := by
  classical
  induction s using Finset.induction_on with
  | empty => intro x; simp
  | insert k s hk ih =>
    rw [Finset.sum_insert hk, Finset.sum_insert hk]
    exact (h k (Finset.mem_insert_self _ _)).add b (ih fun j hj => h j (Finset.mem_insert_of_mem hj))

lemma Rep.of_cols {M : Matrix ι ι ℤ} {a : A} (h : ∀ j, (fun i => M i j) = b.equivFun (a * b j)) :
    Rep b M a := by
  have : (Matrix.mulVecLin M).comp (b.equivFun : A →ₗ[ℤ] ι → ℤ) =
      (b.equivFun : A →ₗ[ℤ] ι → ℤ).comp (LinearMap.mulLeft ℤ a) := by
    refine b.ext fun j => ?_
    simp only [LinearMap.coe_comp, LinearEquiv.coe_coe, Function.comp_apply,
      Module.Basis.equivFun_self, Matrix.mulVecLin_apply, LinearMap.mulLeft_apply]
    rw [← h j]
    ext i
    simp [Finsupp.single_eq_pi_single, Matrix.mulVec_single_one]
  intro x
  exact LinearMap.congr_fun this x

abbrev Cok (M : Matrix ι ι ℤ) := (ι → ℤ) ⧸ LinearMap.range M.mulVecLin

lemma Rep.range {M : Matrix ι ι ℤ} {a : A} (h : Rep b M a) :
    (LinearMap.range (LinearMap.mulLeft ℤ a)).map (b.equivFun : A →ₗ[ℤ] ι → ℤ) =
      LinearMap.range M.mulVecLin := by
  ext v
  simp only [Submodule.mem_map, LinearMap.mem_range, LinearMap.mulLeft_apply,
    LinearEquiv.coe_coe, Matrix.mulVecLin_apply]
  constructor
  · rintro ⟨_, ⟨x, rfl⟩, rfl⟩
    exact ⟨b.equivFun x, h x⟩
  · rintro ⟨w, rfl⟩
    refine ⟨a * b.equivFun.symm w, ⟨_, rfl⟩, ?_⟩
    rw [← h, LinearEquiv.apply_symm_apply]

lemma range_mulLeft (a : A) :
    LinearMap.range (LinearMap.mulLeft ℤ a) = (Ideal.span {a}).restrictScalars ℤ := by
  ext x
  simp only [LinearMap.mem_range, LinearMap.mulLeft_apply, Submodule.restrictScalars_mem,
    Ideal.mem_span_singleton']
  constructor
  · rintro ⟨y, rfl⟩; exact ⟨y, mul_comm _ _⟩
  · rintro ⟨y, rfl⟩; exact ⟨y, mul_comm _ _⟩

noncomputable def Rep.equiv {M : Matrix ι ι ℤ} {a : A} (h : Rep b M a) :
    Cok M ≃+ A ⧸ Ideal.span {a} :=
  ((Submodule.Quotient.equiv _ _ b.equivFun.symm (by
      rw [← h.range, range_mulLeft, ← Submodule.map_comp]
      simp)).trans (Submodule.Quotient.restrictScalarsEquiv ℤ _ )).toAddEquiv
end Rep


section Conc
open Polynomial

lemma monic_Xn (n : ℕ) (hn : 0 < n) : (X ^ n - 1 : ℤ[X]).Monic := by
  simpa using monic_X_pow_sub_C (1 : ℤ) hn.ne'

lemma natDeg_Xn (n : ℕ) (hn : 0 < n) : (X ^ n - 1 : ℤ[X]).natDegree = n := by
  simpa using natDegree_X_pow_sub_C (n := n) (r := (1 : ℤ))

noncomputable def bB (n : ℕ) (hn : 0 < n) : Module.Basis (Fin n) ℤ (AdjoinRoot (X ^ n - 1 : ℤ[X])) :=
  (AdjoinRoot.powerBasis' (monic_Xn n hn)).basis.reindex (finCongr (natDeg_Xn n hn))

lemma bB_apply (n : ℕ) (hn : 0 < n) (i : Fin n) :
    bB n hn i = AdjoinRoot.root (X ^ n - 1 : ℤ[X]) ^ (i : ℕ) := by
  simp [bB]
  rfl

lemma rootB_pow (n : ℕ) : (AdjoinRoot.root (X ^ n - 1 : ℤ[X])) ^ n = 1 := by
  have h := AdjoinRoot.mk_self (f := (X ^ n - 1 : ℤ[X]))
  rw [map_sub, map_pow, AdjoinRoot.mk_X, map_one, sub_eq_zero] at h
  exact h

lemma rep_shift (n : ℕ) (hn : 0 < n) : Rep (bB n hn) (shift n) (AdjoinRoot.root _) := by
  apply Rep.of_cols
  intro j
  have : AdjoinRoot.root (X ^ n - 1 : ℤ[X]) * bB n hn j = bB n hn ⟨(j.val + 1) % n, Nat.mod_lt _ hn⟩ := by
    rw [bB_apply, bB_apply, ← pow_succ']
    conv_lhs => rw [← Nat.mod_add_div (j.val + 1) n, pow_add, pow_mul, rootB_pow, one_pow, mul_one]
  rw [this]
  ext i
  rw [Module.Basis.equivFun_self]
  simp [shift, Fin.ext_iff]
  split_ifs <;> omega

lemma jp_coeff_top (r : ℕ) (S : Finset ℕ) (hr : 0 < r) (hS : r ∈ S)
    (hS' : ∀ j ∈ S, 0 < j ∧ j ≤ r) (m : ℕ) (hm : 2 * r ≤ m) :
    (jumpPolynomial r S).coeff m = if m = 2 * r then 1 else 0 := by
  simp only [jumpPolynomial, coeff_sub, finsetSum_coeff, coeff_add, coeff_X_pow, coeff_C_mul]
  have h1 : (if m = r then (1 : ℤ) else 0) = 0 := if_neg (by omega)
  rw [h1, mul_zero, sub_zero]
  rw [Finset.sum_congr rfl (g := fun j => if j = r then (if m = 2 * r then (1 : ℤ) else 0) else 0)]
  · rw [Finset.sum_ite_eq' S r, if_pos hS]
  · intro j hj
    have := hS' j hj
    by_cases hjr : j = r
    · subst hjr; by_cases hm2 : m = 2 * j <;> simp [hm2] <;> omega
    · rw [if_neg hjr, if_neg (by omega), if_neg (by omega)]; rfl

lemma jp_natDegree (r : ℕ) (S : Finset ℕ) (hr : 0 < r) (hS : r ∈ S)
    (hS' : ∀ j ∈ S, 0 < j ∧ j ≤ r) : (jumpPolynomial r S).natDegree = 2 * r := by
  apply le_antisymm
  · rw [natDegree_le_iff_coeff_eq_zero]
    intro m hm
    have hm' : 2 * r < m := by exact_mod_cast hm
    rw [jp_coeff_top r S hr hS hS' m hm'.le, if_neg (by omega)]
  · apply le_natDegree_of_ne_zero
    rw [jp_coeff_top r S hr hS hS' _ le_rfl, if_pos rfl]; exact one_ne_zero

lemma jp_monic (r : ℕ) (S : Finset ℕ) (hr : 0 < r) (hS : r ∈ S)
    (hS' : ∀ j ∈ S, 0 < j ∧ j ≤ r) : (jumpPolynomial r S).Monic := by
  rw [Monic, leadingCoeff, jp_natDegree r S hr hS hS', jp_coeff_top r S hr hS hS' _ le_rfl, if_pos rfl]


section ASide
variable (r : ℕ) (S : Finset ℕ) (hr : 0 < r) (hS : r ∈ S) (hS' : ∀ j ∈ S, 0 < j ∧ j ≤ r)
include hr hS hS'

noncomputable def bA : Module.Basis (Fin (2 * r)) ℤ (AdjoinRoot (jumpPolynomial r S)) :=
  (AdjoinRoot.powerBasis' (jp_monic r S hr hS hS')).basis.reindex
    (finCongr (jp_natDegree r S hr hS hS'))

lemma bA_apply (i : Fin (2 * r)) :
    bA r S hr hS hS' i = AdjoinRoot.root (jumpPolynomial r S) ^ (i : ℕ) := by
  simp [bA]
  rfl

lemma rootA_top : AdjoinRoot.root (jumpPolynomial r S) ^ (2 * r) =
    ∑ i : Fin (2 * r), (-(jumpPolynomial r S).coeff i) • AdjoinRoot.root (jumpPolynomial r S) ^ (i : ℕ) := by
  have h := AdjoinRoot.aeval_eq (f := jumpPolynomial r S) (jumpPolynomial r S)
  rw [AdjoinRoot.mk_self, aeval_eq_sum_range, jp_natDegree r S hr hS hS', Finset.sum_range_succ,
    jp_coeff_top r S hr hS hS' _ le_rfl, if_pos rfl, one_smul] at h
  rw [Fin.sum_univ_eq_sum_range (fun i => (-(jumpPolynomial r S).coeff i) • AdjoinRoot.root (jumpPolynomial r S) ^ i)]
  simp only [neg_smul, Finset.sum_neg_distrib]
  rw [eq_neg_iff_add_eq_zero, add_comm]
  exact h

lemma rep_rec : Rep (bA r S hr hS hS') (recurrenceMatrix r S) (AdjoinRoot.root _) := by
  apply Rep.of_cols
  intro j
  rw [bA_apply, ← pow_succ']
  by_cases hj : j.val + 1 = 2 * r
  · rw [hj, rootA_top r S hr hS hS']
    have : (∑ i : Fin (2 * r), (-(jumpPolynomial r S).coeff i) • AdjoinRoot.root (jumpPolynomial r S) ^ (i : ℕ))
        = (bA r S hr hS hS').equivFun.symm (fun i => -(jumpPolynomial r S).coeff i) := by
      rw [Module.Basis.equivFun_symm_apply]
      simp only [bA_apply]
    rw [this, LinearEquiv.apply_symm_apply]
    ext i
    simp [recurrenceMatrix, hj]
  · have hlt : j.val + 1 < 2 * r := by omega
    have : AdjoinRoot.root (jumpPolynomial r S) ^ (j.val + 1) = bA r S hr hS hS' ⟨j.val + 1, hlt⟩ := by
      rw [bA_apply]
    rw [this]
    ext i
    rw [Module.Basis.equivFun_self]
    simp [recurrenceMatrix, hj, Fin.ext_iff]
    split_ifs <;> omega

end ASide

end Conc

section Glue
open Polynomial

noncomputable def quotEq (f g : ℤ[X]) :
    ((ℤ[X] ⧸ Ideal.span {f}) ⧸ Ideal.span {Ideal.Quotient.mk (Ideal.span {f}) g}) ≃+*
      ℤ[X] ⧸ (Ideal.span {f} ⊔ Ideal.span {g}) :=
  (Ideal.quotEquivOfEq (by rw [Ideal.map_span, Set.image_singleton])).trans
    (DoubleQuot.quotQuotEquivQuotSup (Ideal.span {f}) (Ideal.span {g}))

lemma ell_mul (n r : ℕ) (S : Finset ℕ) (h2r : 2 * r < n) (hS' : ∀ j ∈ S, 0 < j ∧ j ≤ r) :
    (((2 * (S.card : ℤ) : ℤ) : AdjoinRoot (X ^ n - 1 : ℤ[X])) -
      ∑ j ∈ S, (AdjoinRoot.root (X ^ n - 1 : ℤ[X]) ^ j + AdjoinRoot.root (X ^ n - 1 : ℤ[X]) ^ (n - j))) *
      AdjoinRoot.root (X ^ n - 1 : ℤ[X]) ^ r = - AdjoinRoot.mk (X ^ n - 1 : ℤ[X]) (jumpPolynomial r S) := by
  set x := AdjoinRoot.root (X ^ n - 1 : ℤ[X])
  have hx : x ^ n = 1 := rootB_pow n
  have hsum : (∑ j ∈ S, (x ^ j + x ^ (n - j))) * x ^ r = ∑ j ∈ S, (x ^ (r + j) + x ^ (r - j)) := by
    rw [Finset.sum_mul]
    refine Finset.sum_congr rfl fun j hj => ?_
    have := hS' j hj
    rw [add_mul, ← pow_add, ← pow_add]
    have e : n - j + r = (r - j) + n := by omega
    rw [e, pow_add x (r - j) n, hx, mul_one, add_comm j r]
  rw [sub_mul, hsum]
  simp only [jumpPolynomial, map_sub, map_sum, map_add, map_pow, AdjoinRoot.mk_X, map_mul, AdjoinRoot.mk_C]
  simp only [x, map_mul, map_natCast, map_ofNat, eq_intCast, Int.cast_mul, Int.cast_ofNat, Int.cast_natCast]
  ring

lemma rootB_unit (n : ℕ) (hn : 0 < n) : IsUnit (AdjoinRoot.root (X ^ n - 1 : ℤ[X])) := by
  refine isUnit_iff_exists_inv.mpr ⟨AdjoinRoot.root (X ^ n - 1 : ℤ[X]) ^ (n - 1), ?_⟩
  rw [← pow_succ', Nat.sub_add_cancel hn, rootB_pow]

end Glue

open Polynomial in
theorem part1 (n r : ℕ) (S : Finset ℕ) (hr : 0 < r) (h2r : 2 * r < n) (hS : r ∈ S)
    (hS' : ∀ j ∈ S, 0 < j ∧ j ≤ r) :
    Nonempty (Cokernel (laplacian n S) ≃+ Cokernel ((recurrenceMatrix r S) ^ n - 1)) := by
  have hn : 0 < n := by omega
  have hL : Rep (bB n hn) (laplacian n S) (((2 * (S.card : ℤ) : ℤ) : AdjoinRoot (X ^ n - 1 : ℤ[X])) -
      ∑ j ∈ S, (AdjoinRoot.root (X ^ n - 1 : ℤ[X]) ^ j + AdjoinRoot.root (X ^ n - 1 : ℤ[X]) ^ (n - j))) :=
    (Rep.smul_one _ _).sub _ (Rep.sum _ _ _ _ fun j _ =>
      ((rep_shift n hn).pow _ j).add _ ((rep_shift n hn).pow _ (n - j)))
  have hR : Rep (bA r S hr hS hS') ((recurrenceMatrix r S) ^ n - 1)
      (AdjoinRoot.root (jumpPolynomial r S) ^ n - 1) :=
    ((rep_rec r S hr hS hS').pow _ n).sub _ (Rep.one _)
  have hI : Ideal.span {(((2 * (S.card : ℤ) : ℤ) : AdjoinRoot (X ^ n - 1 : ℤ[X])) -
      ∑ j ∈ S, (AdjoinRoot.root (X ^ n - 1 : ℤ[X]) ^ j + AdjoinRoot.root (X ^ n - 1 : ℤ[X]) ^ (n - j)))} =
      Ideal.span {AdjoinRoot.mk (X ^ n - 1 : ℤ[X]) (jumpPolynomial r S)} := by
    rw [← Ideal.span_singleton_mul_right_unit ((rootB_unit n hn).pow r), ell_mul n r S h2r hS',
      Ideal.span_singleton_neg]
  have hJ : AdjoinRoot.root (jumpPolynomial r S) ^ n - 1 =
      AdjoinRoot.mk (jumpPolynomial r S) (X ^ n - 1) := by simp
  exact ⟨((hL.equiv _).trans (Ideal.quotEquivOfEq hI).toAddEquiv).trans
    ((quotEq _ _).toAddEquiv.trans ((Ideal.quotEquivOfEq (sup_comm _ _)).toAddEquiv.trans
      ((quotEq _ _).symm.toAddEquiv.trans ((Ideal.quotEquivOfEq (congrArg (fun z => Ideal.span {z}) hJ.symm)).toAddEquiv.trans
        (hR.equiv _).symm))))⟩

lemma rec11 : recurrenceMatrix 1 {1} = !![0, -1; 1, 2] := by
  ext i j
  fin_cases i <;> fin_cases j <;>
    simp [recurrenceMatrix, jumpPolynomial, Polynomial.coeff_X_pow, Polynomial.coeff_C_mul,
      Polynomial.coeff_one]

lemma Cpow (n : ℕ) : (!![0, -1; 1, 2] : Matrix (Fin 2) (Fin 2) ℤ) ^ n =
    1 + (n : ℤ) • !![-1, -1; 1, 1] := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [pow_succ, ih]
    ext i j
    fin_cases i <;> fin_cases j <;> simp [Matrix.mul_apply, Fin.sum_univ_two] <;> ring

noncomputable def phi (n : ℕ) : (Fin 2 → ℤ) →ₗ[ℤ] ℤ × ZMod n :=
  (AddMonoidHom.mk' (fun v : Fin 2 → ℤ => (v 0 + v 1, ((v 1 : ℤ) : ZMod n))) (by
    intro v w; simp only [Pi.add_apply, Int.cast_add, Prod.mk_add_mk]; ring_nf)).toIntLinearMap

lemma phi_surj (n : ℕ) : Function.Surjective (phi n) := by
  rintro ⟨a, b⟩
  refine ⟨![a - (b.cast : ℤ), (b.cast : ℤ)], ?_⟩
  simp [phi]

lemma phi_ker (n : ℕ) : LinearMap.ker (phi n) =
    LinearMap.range ((n : ℤ) • (!![-1, -1; 1, 1] : Matrix (Fin 2) (Fin 2) ℤ)).mulVecLin := by
  ext v
  simp only [LinearMap.mem_ker, LinearMap.mem_range, Matrix.mulVecLin_apply]
  simp only [phi, AddMonoidHom.coe_toIntLinearMap, AddMonoidHom.mk'_apply, Prod.mk_eq_zero,
    ZMod.intCast_zmod_eq_zero_iff_dvd]
  constructor
  · rintro ⟨h1, t, ht⟩
    refine ⟨![0, t], ?_⟩
    ext i
    fin_cases i <;> simp [Matrix.mulVec, dotProduct, Fin.sum_univ_two] <;> linarith
  · rintro ⟨w, rfl⟩
    refine ⟨?_, ⟨w 0 + w 1, ?_⟩⟩ <;>
      simp [Matrix.mulVec, dotProduct, Fin.sum_univ_two] <;> ring


end OMA.S_mo_484430

open OMA.S_mo_484430

theorem OMA.solution : type_of% @OMA.S_mo_484430.main := by
  refine ⟨fun n r S hr h2r hS hS' => (part1 n r S hr h2r hS hS').map AddEquiv.toIntLinearEquiv, ?_⟩
  intro n hn
  obtain ⟨e⟩ := part1 n 1 {1} one_pos (by omega) (by simp) (by simp)
  rw [rec11, Cpow, add_sub_cancel_left] at e
  exact ⟨e.toIntLinearEquiv.trans ((Submodule.quotEquivOfEq _ _ (phi_ker n).symm).trans
    ((phi n).quotKerEquivOfSurjective (phi_surj n)))⟩
