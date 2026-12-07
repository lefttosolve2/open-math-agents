import OMAStatements.S_mo_48033
import Mathlib.Algebra.Field.ZMod
import Mathlib.Algebra.MvPolynomial.CommRing
import Mathlib.Algebra.MvPolynomial.Equiv
import Mathlib.Data.ZMod.Basic
import Mathlib.FieldTheory.IsAlgClosed.AlgebraicClosure
import Mathlib.RingTheory.MvPolynomial.Basic
import Mathlib.RingTheory.Polynomial.Basic
import Mathlib.RingTheory.PrincipalIdealDomain
import Mathlib.Tactic.Abel

open CategoryTheory TensorProduct MvPolynomial
open scoped NNRat

namespace OMA.P_mo_48033

open OMA.S_mo_48033

universe u

/-! ### Additive group scheme Hopf algebra `O(G_a^n) = k[X_i]` -/

noncomputable def gaComulAlg (k ι : Type u) [Field k] :
    MvPolynomial ι k →ₐ[k] MvPolynomial ι k ⊗[k] MvPolynomial ι k :=
  MvPolynomial.aeval fun i => X i ⊗ₜ[k] (1 : MvPolynomial ι k) + 1 ⊗ₜ[k] X i

noncomputable def gaCounitAlg (k ι : Type u) [Field k] : MvPolynomial ι k →ₐ[k] k :=
  MvPolynomial.aeval 0

noncomputable def gaAntipodeAlg (k ι : Type u) [Field k] :
    MvPolynomial ι k →ₐ[k] MvPolynomial ι k :=
  MvPolynomial.aeval fun i => -(X i : MvPolynomial ι k)

noncomputable abbrev gaCoalgebra (k ι : Type u) [Field k] : Coalgebra k (MvPolynomial ι k) where
  comul := (gaComulAlg k ι).toLinearMap
  counit := (gaCounitAlg k ι).toLinearMap
  coassoc := by
    let A := MvPolynomial ι k
    let lhs : A →ₐ[k] A ⊗[k] (A ⊗[k] A) :=
      (Algebra.TensorProduct.assoc k k k A A A).toAlgHom.comp
        ((Algebra.TensorProduct.map (gaComulAlg k ι) (AlgHom.id k A)).comp (gaComulAlg k ι))
    let rhs : A →ₐ[k] A ⊗[k] (A ⊗[k] A) :=
      (Algebra.TensorProduct.map (AlgHom.id k A) (gaComulAlg k ι)).comp (gaComulAlg k ι)
    have h : lhs = rhs := MvPolynomial.algHom_ext fun i => by
      simp only [lhs, rhs, gaComulAlg, AlgHom.comp_apply, aeval_X, map_add,
        Algebra.TensorProduct.map_tmul, AlgHom.coe_id, id_eq, map_one,
        TensorProduct.add_tmul, TensorProduct.tmul_add]; abel
    exact congrArg AlgHom.toLinearMap h
  rTensor_counit_comp_comul := by
    let A := MvPolynomial ι k
    let lhs : A →ₐ[k] k ⊗[k] A :=
      (Algebra.TensorProduct.map (gaCounitAlg k ι) (AlgHom.id k A)).comp (gaComulAlg k ι)
    let rhs : A →ₐ[k] k ⊗[k] A := Algebra.TensorProduct.includeRight
    have h : lhs = rhs := MvPolynomial.algHom_ext fun i => by
      simp [lhs, rhs, gaComulAlg, gaCounitAlg]
    exact congrArg AlgHom.toLinearMap h
  lTensor_counit_comp_comul := by
    let A := MvPolynomial ι k
    let lhs : A →ₐ[k] A ⊗[k] k :=
      (Algebra.TensorProduct.map (AlgHom.id k A) (gaCounitAlg k ι)).comp (gaComulAlg k ι)
    let rhs : A →ₐ[k] A ⊗[k] k := Algebra.TensorProduct.includeLeft
    have h : lhs = rhs := MvPolynomial.algHom_ext fun i => by
      simp [lhs, rhs, gaComulAlg, gaCounitAlg]
    exact congrArg AlgHom.toLinearMap h

noncomputable abbrev gaBialgebra (k ι : Type u) [Field k] : Bialgebra k (MvPolynomial ι k) :=
  letI := gaCoalgebra k ι
  Bialgebra.mk' k (MvPolynomial ι k)
    (map_one (gaCounitAlg k ι))
    (fun {a b} => map_mul (gaCounitAlg k ι) a b)
    (map_one (gaComulAlg k ι))
    (fun {a b} => map_mul (gaComulAlg k ι) a b)

noncomputable abbrev gaHopfAlgebra (k ι : Type u) [Field k] : HopfAlgebra k (MvPolynomial ι k) :=
  letI := gaBialgebra k ι
  { toBialgebra := gaBialgebra k ι
    antipode := (gaAntipodeAlg k ι).toLinearMap
    mul_antipode_rTensor_comul := by
      let A := MvPolynomial ι k
      let lhs : A →ₐ[k] A :=
        (Algebra.TensorProduct.lmul' k (S := A)).comp
          ((Algebra.TensorProduct.map (gaAntipodeAlg k ι) (AlgHom.id k A)).comp (gaComulAlg k ι))
      let rhs : A →ₐ[k] A := (Algebra.ofId k A).comp (gaCounitAlg k ι)
      have h : lhs = rhs := MvPolynomial.algHom_ext fun i => by
        simp [lhs, rhs, gaComulAlg, gaAntipodeAlg, gaCounitAlg]
      exact congrArg AlgHom.toLinearMap h
    mul_antipode_lTensor_comul := by
      let A := MvPolynomial ι k
      let lhs : A →ₐ[k] A :=
        (Algebra.TensorProduct.lmul' k (S := A)).comp
          ((Algebra.TensorProduct.map (AlgHom.id k A) (gaAntipodeAlg k ι)).comp (gaComulAlg k ι))
      let rhs : A →ₐ[k] A := (Algebra.ofId k A).comp (gaCounitAlg k ι)
      have h : lhs = rhs := MvPolynomial.algHom_ext fun i => by
        simp [lhs, rhs, gaComulAlg, gaAntipodeAlg, gaCounitAlg]
      exact congrArg AlgHom.toLinearMap h }

/-! ### Binary bit decomposition of monomials in characteristic 2 -/

def natBits (n : ℕ) : Finset ℕ :=
  (Finset.range n).filter (fun b => Nat.testBit n b)

lemma mem_natBits {n b : ℕ} : b ∈ natBits n ↔ Nat.testBit n b = true := by
  simp only [natBits, Finset.mem_filter, Finset.mem_range, and_iff_right_iff_imp]
  intro hb
  exact lt_of_lt_of_le Nat.lt_two_pow_self (Nat.ge_two_pow_of_testBit hb)

lemma sum_natBits : ∀ n : ℕ, ∑ b ∈ natBits n, 2 ^ b = n := by
  intro n
  induction n using Nat.binaryRec with
  | zero => simp [natBits]
  | bit c m ih =>
    have hshift : natBits (Nat.bit c m) =
        (if c then {0} else ∅) ∪ (natBits m).map ⟨Nat.succ, Nat.succ_injective⟩ := by
      ext b
      cases b with
      | zero => cases c <;> simp [mem_natBits]
      | succ b =>
        simp only [mem_natBits, Nat.testBit_bit_succ, Finset.mem_union, Finset.mem_map,
          Function.Embedding.coeFn_mk]
        cases c <;> simp
    have hdisj : Disjoint (if c then ({0} : Finset ℕ) else ∅)
        ((natBits m).map ⟨Nat.succ, Nat.succ_injective⟩) := by
      cases c <;> simp
    rw [hshift, Finset.sum_union hdisj, Finset.sum_map]
    simp only [Function.Embedding.coeFn_mk, pow_succ, ← Finset.sum_mul, ih]
    cases c <;> simp [Nat.bit_val] <;> omega

lemma sum_two_pow_lt {s : Finset ℕ} {m : ℕ} (h : ∀ b ∈ s, b < m) :
    ∑ b ∈ s, 2 ^ b < 2 ^ m := by
  induction m generalizing s with
  | zero =>
    have hs : s = ∅ := Finset.eq_empty_iff_forall_notMem.mpr fun b hb => by linarith [h b hb]
    simp [hs]
  | succ m ih =>
    have hsub : ∀ b ∈ s.erase m, b < m := fun b hb => by
      have hm := Finset.mem_erase.mp hb
      exact lt_of_le_of_ne (Nat.lt_succ_iff.mp (h b hm.2)) hm.1
    by_cases hm : m ∈ s
    · rw [← Finset.add_sum_erase s _ hm, pow_succ']
      linarith [ih hsub]
    · have heq : s.erase m = s := Finset.erase_eq_of_notMem hm
      rw [← heq, pow_succ']
      linarith [ih hsub, Nat.zero_le (2 ^ m)]

lemma natBits_sum_two_pow (s : Finset ℕ) : natBits (∑ b ∈ s, 2 ^ b) = s := by
  have hsub : natBits (∑ b ∈ s, 2 ^ b) ⊆ s := by
    intro x hx
    rw [mem_natBits] at hx
    by_contra hxs
    let lo := s.filter (· < x)
    let hi := s.filter (x < ·)
    have hsplit : s = lo ∪ hi := by
      ext b
      simp only [lo, hi, Finset.mem_union, Finset.mem_filter]
      exact ⟨fun hb => (lt_or_gt_of_ne fun h : b = x => hxs (h ▸ hb)).imp (⟨hb, ·⟩) (⟨hb, ·⟩),
        fun h => h.elim And.left And.left⟩
    have hdisj : Disjoint lo hi :=
      Finset.disjoint_filter.mpr fun _ _ h1 h2 => not_lt_of_gt h1 h2
    have hlo : ∑ b ∈ lo, 2 ^ b < 2 ^ x :=
      sum_two_pow_lt fun b hb => (Finset.mem_filter.mp hb).2
    have hhi : ∑ b ∈ hi, 2 ^ b = 2 ^ (x + 1) * ∑ b ∈ hi, 2 ^ (b - (x + 1)) := by
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun b hb => ?_
      rw [← pow_add, Nat.add_sub_of_le (Nat.succ_le_of_lt (Finset.mem_filter.mp hb).2)]
    set q := ∑ b ∈ hi, 2 ^ (b - (x + 1))
    rw [hsplit, Finset.sum_union hdisj, hhi] at hx
    have hdiv : (∑ b ∈ lo, 2 ^ b + 2 ^ (x + 1) * q) / 2 ^ x = 2 * q := by
      rw [pow_succ, mul_assoc, add_comm, Nat.mul_add_div (by positivity),
        Nat.div_eq_of_lt hlo, add_zero]
    rw [Nat.testBit, Nat.shiftRight_eq_div_pow, hdiv, Nat.one_and_eq_mod_two] at hx
    simp at hx
  refine Finset.Subset.antisymm hsub fun y hys => ?_
  by_contra hyn
  have hsum := sum_natBits (∑ b ∈ s, 2 ^ b)
  have hle : ∑ b ∈ natBits (∑ b ∈ s, 2 ^ b), 2 ^ b + 2 ^ y ≤ ∑ b ∈ s, 2 ^ b := by
    rw [add_comm, ← Finset.sum_insert hyn]
    exact Finset.sum_le_sum_of_subset (Finset.insert_subset_iff.mpr ⟨hys, hsub⟩)
  have hpos : 0 < 2 ^ y := by positivity
  omega

noncomputable def bitEquiv (ι : Type u) [DecidableEq ι] :
    Finset (ι × ULift.{u} ℕ) ≃ (ι →₀ ℕ) where
  toFun S := ∑ p ∈ S, Finsupp.single p.1 (2 ^ p.2.down)
  invFun d := d.support.biUnion fun i =>
    (natBits (d i)).map ⟨fun b => (i, ULift.up b), fun _ _ h => ULift.up.inj (Prod.mk.inj h).2⟩
  left_inv S := by
    ext ⟨i, ⟨b⟩⟩
    have hval : (∑ p ∈ S, Finsupp.single p.1 (2 ^ p.2.down)) i =
        ∑ x ∈ (S.filter fun p => p.1 = i).image (fun p => p.2.down), 2 ^ x := by
      rw [Finsupp.finsetSum_apply, Finset.sum_image (by
        intro ⟨i₁, ⟨b₁⟩⟩ h1 ⟨i₂, ⟨b₂⟩⟩ h2 hb
        have hi1 : i₁ = i := (Finset.mem_filter.mp h1).2
        have hi2 : i₂ = i := (Finset.mem_filter.mp h2).2
        subst hi1; subst hi2; subst hb; rfl)]
      rw [Finset.sum_filter]
      refine Finset.sum_congr rfl fun p _ => ?_
      simp [Finsupp.single_apply, eq_comm]
    simp only [Finset.mem_biUnion, Finsupp.mem_support_iff, Finset.mem_map]
    constructor
    · rintro ⟨j, _, a, ha, rfl, rfl⟩
      rw [hval, natBits_sum_two_pow, Finset.mem_image] at ha
      obtain ⟨⟨j', ⟨a'⟩⟩, hmem, rfl⟩ := ha
      obtain ⟨hS, rfl⟩ := Finset.mem_filter.mp hmem
      exact hS
    · intro hS
      have hmem : b ∈ (S.filter fun p => p.1 = i).image (fun p => p.2.down) :=
        Finset.mem_image.mpr ⟨(i, ⟨b⟩), Finset.mem_filter.mpr ⟨hS, rfl⟩, rfl⟩
      have hne : (∑ p ∈ S, Finsupp.single p.1 (2 ^ p.2.down)) i ≠ 0 := by
        rw [hval]
        exact ne_of_gt (lt_of_lt_of_le (by positivity : 0 < 2 ^ b)
          (Finset.single_le_sum (fun _ _ => Nat.zero_le _) hmem))
      exact ⟨i, hne, b, by rw [hval, natBits_sum_two_pow]; exact hmem, rfl⟩
  right_inv d := by
    ext i
    rw [Finsupp.finsetSum_apply, Finset.sum_biUnion (by
      intro j₁ _ j₂ _ hne
      refine Finset.disjoint_left.mpr fun p h1 h2 => hne ?_
      simp only [Finset.mem_map] at h1 h2
      obtain ⟨_, _, rfl⟩ := h1
      obtain ⟨_, _, h⟩ := h2
      exact (Prod.mk.inj h).1.symm)]
    by_cases hi : i ∈ d.support
    · rw [Finset.sum_eq_single i]
      · rw [Finset.sum_map]
        exact (Finset.sum_congr rfl fun _ _ => Finsupp.single_eq_same).trans (sum_natBits _)
      · intro j _ hji
        rw [Finset.sum_map]
        exact Finset.sum_eq_zero fun _ _ => Finsupp.single_eq_of_ne' hji
      · intro h; exact absurd hi h
    · rw [Finset.sum_eq_zero]
      · exact (Finsupp.notMem_support_iff.mp hi).symm
      · intro j hj
        have hji : j ≠ i := fun h => hi (h ▸ hj)
        rw [Finset.sum_map]
        exact Finset.sum_eq_zero fun _ _ => Finsupp.single_eq_of_ne' hji

noncomputable def bitBasis (k ι : Type u) [Field k] [DecidableEq ι] :
    Module.Basis (Finset (ι × ULift.{u} ℕ)) k (MvPolynomial ι k) :=
  (MvPolynomial.basisMonomials ι k).reindex (bitEquiv ι).symm

lemma bitBasis_apply (k ι : Type u) [Field k] [DecidableEq ι]
    (S : Finset (ι × ULift.{u} ℕ)) :
    bitBasis k ι S = monomial (bitEquiv ι S) (1 : k) := by
  simp [bitBasis, MvPolynomial.coe_basisMonomials]

lemma bitBasis_empty (k ι : Type u) [Field k] [DecidableEq ι] :
    bitBasis k ι ∅ = 1 := by
  simp [bitBasis_apply, bitEquiv]

lemma bitBasis_mul_of_disjoint (k ι : Type u) [Field k] [DecidableEq ι]
    {S T : Finset (ι × ULift.{u} ℕ)} (h : Disjoint S T) :
    bitBasis k ι S * bitBasis k ι T = bitBasis k ι (S ∪ T) := by
  simp [bitBasis_apply, bitEquiv, MvPolynomial.monomial_mul, Finset.sum_union h]

lemma bitBasis_singleton (k ι : Type u) [Field k] [DecidableEq ι] (p : ι × ULift.{u} ℕ) :
    bitBasis k ι {p} = (X p.1 : MvPolynomial ι k) ^ (2 ^ p.2.down) := by
  simp [bitBasis_apply, bitEquiv, MvPolynomial.X_pow_eq_monomial]

lemma add_pow_two_pow_of_two_eq_zero {R : Type u} [CommRing R] (h2 : (2 : R) = 0)
    (a b : R) : ∀ m : ℕ, (a + b) ^ (2 ^ m) = a ^ (2 ^ m) + b ^ (2 ^ m)
  | 0 => by simp
  | m + 1 => by
    have hsq : ∀ x y : R, (x + y) ^ 2 = x ^ 2 + y ^ 2 := fun x y => by
      rw [add_sq, mul_assoc, h2, zero_mul, add_zero]
    rw [pow_succ, pow_mul, pow_mul, pow_mul, add_pow_two_pow_of_two_eq_zero h2 a b m, hsq]

lemma gaCounit_bitBasis (k ι : Type u) [Field k] [DecidableEq ι]
    (S : Finset (ι × ULift.{u} ℕ)) :
    gaCounitAlg k ι (bitBasis k ι S) = if S = ∅ then 1 else 0 := by
  induction S using Finset.induction_on with
  | empty => simp [bitBasis_empty]
  | @insert p S hp ih =>
    have hdisj : Disjoint ({p} : Finset _) S := Finset.disjoint_singleton_left.mpr hp
    have hu : ({p} : Finset _) ∪ S = insert p S := Finset.singleton_union p S
    rw [← hu, ← bitBasis_mul_of_disjoint k ι hdisj, map_mul, bitBasis_singleton, map_pow]
    have h0 : gaCounitAlg k ι (X p.1) = 0 := by simp [gaCounitAlg]
    rw [h0, zero_pow (by positivity), zero_mul, hu, if_neg (Finset.insert_ne_empty p S)]

lemma gaComul_bitBasis (k ι : Type u) [Field k] [CharP k 2] [DecidableEq ι]
    (S : Finset (ι × ULift.{u} ℕ)) :
    gaComulAlg k ι (bitBasis k ι S) =
      ∑ T ∈ S.powerset, bitBasis k ι T ⊗ₜ[k] bitBasis k ι (S \ T) := by
  let A := MvPolynomial ι k
  have h2 : (2 : A ⊗[k] A) = 0 := by
    have hk2 : (2 : k) = 0 := by simpa using (CharP.cast_eq_zero k 2)
    rw [← map_ofNat (algebraMap k (A ⊗[k] A)) 2, hk2, map_zero]
  induction S using Finset.induction_on with
  | empty => simp [bitBasis_empty, Algebra.TensorProduct.one_def]
  | @insert p S hp ih =>
    have hdisj : Disjoint ({p} : Finset _) S := Finset.disjoint_singleton_left.mpr hp
    have hu : ({p} : Finset _) ∪ S = insert p S := Finset.singleton_union p S
    have hsingle : gaComulAlg k ι (bitBasis k ι {p}) =
        bitBasis k ι {p} ⊗ₜ[k] (1 : A) + 1 ⊗ₜ[k] bitBasis k ι {p} := by
      have htp : ∀ (x y : A) (n : ℕ), (x ⊗ₜ[k] y) ^ n = (x ^ n) ⊗ₜ[k] (y ^ n) := fun x y n => by
        induction n with
        | zero => rfl
        | succ n ih =>
          rw [pow_succ, ih, Algebra.TensorProduct.tmul_mul_tmul, ← pow_succ, ← pow_succ]
      rw [bitBasis_singleton, map_pow, gaComulAlg, aeval_X,
        add_pow_two_pow_of_two_eq_zero h2, htp, htp, one_pow]
    rw [← hu, ← bitBasis_mul_of_disjoint k ι hdisj, map_mul, hsingle, ih, hu,
      add_mul, Finset.mul_sum, Finset.mul_sum, Finset.sum_powerset_insert hp, add_comm]
    congr 1
    · refine Finset.sum_congr rfl fun T hT => ?_
      have hpT : p ∉ T := fun h => hp (Finset.mem_powerset.mp hT h)
      have hpST : p ∉ S \ T := fun h => hp (Finset.mem_sdiff.mp h).1
      rw [Algebra.TensorProduct.tmul_mul_tmul, one_mul,
        bitBasis_mul_of_disjoint k ι (Finset.disjoint_singleton_left.mpr hpST),
        Finset.singleton_union, Finset.insert_sdiff_of_notMem _ hpT]
    · refine Finset.sum_congr rfl fun T hT => ?_
      have hpT : p ∉ T := fun h => hp (Finset.mem_powerset.mp hT h)
      have hsd : insert p S \ insert p T = S \ T := by
        ext q; by_cases hq : q = p <;> simp [hq, hp, hpT]
      rw [Algebra.TensorProduct.tmul_mul_tmul, one_mul,
        bitBasis_mul_of_disjoint k ι (Finset.disjoint_singleton_left.mpr hpT),
        Finset.singleton_union, hsd]

/-! ### Tensor product coordinates along a basis -/

section TensorCoord

variable {k V A α : Type u} [Field k] [AddCommGroup V] [Module k V]
  [AddCommGroup A] [Module k A] [DecidableEq α]

noncomputable def tcoord (b : Module.Basis α k A) (i : α) : V ⊗[k] A →ₗ[k] V :=
  (TensorProduct.rid k V).toLinearMap ∘ₗ (b.coord i).lTensor V

omit [DecidableEq α] in
lemma tcoord_tmul (b : Module.Basis α k A) (i : α) (v : V) (a : A) :
    tcoord b i (v ⊗ₜ[k] a) = (b.repr a i) • v := rfl

lemma tcoord_tmul_basis (b : Module.Basis α k A) (i j : α) (v : V) :
    tcoord b i (v ⊗ₜ[k] b j) = if i = j then v else 0 := by
  rw [tcoord_tmul, Module.Basis.repr_self, Finsupp.single_apply]
  by_cases h : i = j
  · subst h; simp
  · rw [if_neg (Ne.symm h), if_neg h, zero_smul]

lemma tcoord_finite_and_sum (b : Module.Basis α k A) (z : V ⊗[k] A) :
    ∃ F : Finset α, (∀ i, i ∉ F → tcoord b i z = 0) ∧
      z = ∑ i ∈ F, tcoord b i z ⊗ₜ[k] b i := by
  induction z using TensorProduct.induction_on with
  | zero => exact ⟨∅, fun _ _ => map_zero _, by simp⟩
  | tmul v a =>
    refine ⟨(b.repr a).support, fun i hi => ?_, ?_⟩
    · rw [tcoord_tmul, Finsupp.notMem_support_iff.mp hi, zero_smul]
    · conv_lhs => rw [← b.linearCombination_repr a]
      rw [Finsupp.linearCombination_apply, Finsupp.sum, TensorProduct.tmul_sum]
      refine Finset.sum_congr rfl fun i _ => ?_
      rw [tcoord_tmul, TensorProduct.smul_tmul]
  | add x y ihx ihy =>
    obtain ⟨Fx, hFx0, hFxs⟩ := ihx
    obtain ⟨Fy, hFy0, hFys⟩ := ihy
    refine ⟨Fx ∪ Fy, fun i hi => ?_, ?_⟩
    · rw [Finset.mem_union, not_or] at hi
      rw [map_add, hFx0 i hi.1, hFy0 i hi.2, add_zero]
    · have hx' : x = ∑ i ∈ Fx ∪ Fy, tcoord b i x ⊗ₜ[k] b i :=
        hFxs.trans (Finset.sum_subset Finset.subset_union_left fun i _ hi => by
          rw [hFx0 i hi, TensorProduct.zero_tmul])
      have hy' : y = ∑ i ∈ Fx ∪ Fy, tcoord b i y ⊗ₜ[k] b i :=
        hFys.trans (Finset.sum_subset Finset.subset_union_right fun i _ hi => by
          rw [hFy0 i hi, TensorProduct.zero_tmul])
      conv_lhs => rw [hx', hy']
      rw [← Finset.sum_add_distrib]
      refine Finset.sum_congr rfl fun i _ => ?_
      rw [map_add, TensorProduct.add_tmul]

lemma tensor_ext_tcoord (b : Module.Basis α k A) {x y : V ⊗[k] A}
    (h : ∀ i, tcoord b i x = tcoord b i y) : x = y := by
  obtain ⟨F, h0, hs⟩ := tcoord_finite_and_sum b (x - y)
  have hzero : x - y = 0 := by
    rw [hs]
    exact Finset.sum_eq_zero fun i _ => by rw [map_sub, h i, sub_self, TensorProduct.zero_tmul]
  exact sub_eq_zero.mp hzero

noncomputable def tcoord₂ (b : Module.Basis α k A) (i j : α) :
    V ⊗[k] (A ⊗[k] A) →ₗ[k] V :=
  (TensorProduct.rid k V).toLinearMap ∘ₗ
    ((TensorProduct.rid k k).toLinearMap ∘ₗ
      TensorProduct.map (b.coord i) (b.coord j)).lTensor V

omit [DecidableEq α] in
lemma tcoord₂_tmul (b : Module.Basis α k A) (i j : α) (v : V) (a₁ a₂ : A) :
    tcoord₂ b i j (v ⊗ₜ[k] (a₁ ⊗ₜ[k] a₂)) = ((b.repr a₂ j) * (b.repr a₁ i)) • v := rfl

lemma tcoord₂_tmul_basis (b : Module.Basis α k A) (i j i' j' : α) (v : V) :
    tcoord₂ b i j (v ⊗ₜ[k] (b i' ⊗ₜ[k] b j')) = if i' = i ∧ j' = j then v else 0 := by
  rw [tcoord₂_tmul, Module.Basis.repr_self, Module.Basis.repr_self,
    Finsupp.single_apply, Finsupp.single_apply]
  by_cases hi : i' = i <;> by_cases hj : j' = j <;> simp [hi, hj]

lemma tensor₂_ext_tcoord₂ (b : Module.Basis α k A) {x y : V ⊗[k] (A ⊗[k] A)}
    (h : ∀ i j, tcoord₂ b i j x = tcoord₂ b i j y) : x = y := by
  let bb : Module.Basis (α × α) k (A ⊗[k] A) := b.tensorProduct b
  refine tensor_ext_tcoord bb fun ⟨i, j⟩ => ?_
  have heq : tcoord (V := V) bb (i, j) = tcoord₂ b i j := by
    apply TensorProduct.ext'
    intro v z
    induction z using TensorProduct.induction_on with
    | zero => simp
    | tmul a₁ a₂ =>
      simp [tcoord_tmul, tcoord₂_tmul, bb, Module.Basis.tensorProduct_repr_tmul_apply, mul_comm]
    | add z₁ z₂ h1 h2 => rw [TensorProduct.tmul_add, map_add, map_add, h1, h2]
  rw [heq]
  exact h i j

end TensorCoord

/-! ### Bit-indexed operator description of `Rep k (MvPolynomial ι k)` -/

structure BitSys (k J : Type u) [Field k] [DecidableEq J] where
  V : Type u
  [addCommGroup : AddCommGroup V]
  [module : Module k V]
  [finite : Module.Finite k V]
  φ : Finset J → (V →ₗ[k] V)
  supp : ∃ F : Finset (Finset J), ∀ S, S ∉ F → φ S = 0
  φ_empty : φ ∅ = LinearMap.id
  φ_mul : ∀ S T, φ S ∘ₗ φ T = if Disjoint S T then φ (S ∪ T) else 0

instance {k J : Type u} [Field k] [DecidableEq J] (M : BitSys k J) : AddCommGroup M.V :=
  M.addCommGroup

instance {k J : Type u} [Field k] [DecidableEq J] (M : BitSys k J) : Module k M.V :=
  M.module

instance {k J : Type u} [Field k] [DecidableEq J] (M : BitSys k J) : Module.Finite k M.V :=
  M.finite

structure BitHom {k J : Type u} [Field k] [DecidableEq J] (M N : BitSys k J) where
  hom : M.V →ₗ[k] N.V
  comm : ∀ S, hom ∘ₗ M.φ S = N.φ S ∘ₗ hom

lemma BitHom.ext {k J : Type u} [Field k] [DecidableEq J] {M N : BitSys k J}
    {f g : BitHom M N} (h : f.hom = g.hom) : f = g := by
  cases f; cases g; cases h; rfl

lemma RepHom_ext {k A : Type u} [Field k] [CommRing A] [HopfAlgebra k A]
    {M N : Rep k A} {f g : M ⟶ N} (h : RepHom.hom f = RepHom.hom g) : f = g :=
  match f, g, h with | ⟨_, _⟩, ⟨_, _⟩, rfl => rfl

instance {k J : Type u} [Field k] [DecidableEq J] : Category (BitSys k J) where
  Hom M N := BitHom M N
  id M := ⟨LinearMap.id, fun _ => rfl⟩
  comp f g := ⟨g.hom ∘ₗ f.hom, fun S => by
    rw [LinearMap.comp_assoc, f.comm S, ← LinearMap.comp_assoc, g.comm S, LinearMap.comp_assoc]⟩

noncomputable def trivialBitSys (k J : Type u) [Field k] [DecidableEq J] : BitSys k J where
  V := k
  φ S := if S = ∅ then LinearMap.id else 0
  supp := ⟨{∅}, fun S hS => if_neg (Finset.notMem_singleton.mp hS)⟩
  φ_empty := if_pos rfl
  φ_mul S T := by
    by_cases hS : S = ∅ <;> by_cases hT : T = ∅ <;> simp [hS, hT]

section BitEquivRep

variable (k ι : Type u) [Field k] [CharP k 2] [DecidableEq ι]

lemma rep_uniform_supp (M : @Rep k (MvPolynomial ι k) _ _ (gaHopfAlgebra k ι)) :
    letI := gaHopfAlgebra k ι
    ∃ F : Finset (Finset (ι × ULift.{u} ℕ)),
      ∀ S, S ∉ F → tcoord (bitBasis k ι) S ∘ₗ M.coact = 0 := by
  letI := gaHopfAlgebra k ι
  obtain ⟨s, hs⟩ := Module.Finite.fg_top (R := k) (M := M.V)
  classical
  let Fs : M.V → Finset (Finset (ι × ULift.{u} ℕ)) :=
    fun v => (tcoord_finite_and_sum (bitBasis k ι) (M.coact v)).choose
  refine ⟨s.biUnion Fs, fun S hS => ?_⟩
  have hzero : ∀ v ∈ (s : Set M.V), (tcoord (bitBasis k ι) S ∘ₗ M.coact) v = 0 := fun v hv =>
    (tcoord_finite_and_sum (bitBasis k ι) (M.coact v)).choose_spec.1 S
      (fun h => hS (Finset.mem_biUnion.mpr ⟨v, hv, h⟩))
  ext v
  have hv : v ∈ Submodule.span k (s : Set M.V) := hs.symm ▸ Submodule.mem_top
  exact Submodule.span_induction (p := fun w _ => (tcoord (bitBasis k ι) S ∘ₗ M.coact) w = 0)
    (fun x hx => hzero x hx) (map_zero _)
    (fun x y _ _ hx hy => by rw [map_add, hx, hy, add_zero])
    (fun r x _ hx => by rw [map_smul, hx, smul_zero]) hv

noncomputable def repToBitObj (M : @Rep k (MvPolynomial ι k) _ _ (gaHopfAlgebra k ι)) :
    BitSys k (ι × ULift.{u} ℕ) := by
  letI := gaHopfAlgebra k ι
  let b := bitBasis k ι
  let φ : Finset (ι × ULift.{u} ℕ) → (M.V →ₗ[k] M.V) := fun S => tcoord b S ∘ₗ M.coact
  have hsupp := rep_uniform_supp k ι M
  refine
    { V := M.V
      φ := φ
      supp := hsupp
      φ_empty := ?_
      φ_mul := ?_ }
  · ext v
    obtain ⟨F, hF0v, hsum⟩ := tcoord_finite_and_sum b (M.coact v)
    have hc := LinearMap.congr_fun M.counit_coact v
    simp only [LinearMap.comp_apply, LinearMap.id_apply] at hc
    rw [hsum, map_sum, map_sum] at hc
    have hterm : ∑ S ∈ F, (TensorProduct.rid k M.V)
        ((Coalgebra.counit (R := k)).lTensor M.V (tcoord b S (M.coact v) ⊗ₜ[k] b S)) =
        φ ∅ v := by
      have h1 : ∀ S ∈ F, (TensorProduct.rid k M.V)
          ((Coalgebra.counit (R := k)).lTensor M.V (tcoord b S (M.coact v) ⊗ₜ[k] b S)) =
          if S = ∅ then φ ∅ v else 0 := fun S _ => by
        change (gaCounitAlg k ι (b S)) • (φ S v) = _
        rw [gaCounit_bitBasis]
        split_ifs with hS
        · subst hS; exact one_smul k _
        · exact zero_smul k _
      rw [Finset.sum_congr rfl h1]
      by_cases he : (∅ : Finset _) ∈ F
      · simp [he]
      · simp only [Finset.sum_ite_eq', if_neg he]
        exact (hF0v ∅ he).symm
    exact hterm.symm.trans hc
  · intro S T
    ext v
    obtain ⟨F, hF0⟩ := hsupp
    have hcoact : ∀ w : M.V, M.coact w = ∑ U ∈ F, φ U w ⊗ₜ[k] b U := fun w => by
      obtain ⟨G, hG0, hGsum⟩ := tcoord_finite_and_sum b (M.coact w)
      calc M.coact w
          = ∑ U ∈ G ∪ F, φ U w ⊗ₜ[k] b U := by
            rw [hGsum]
            exact Finset.sum_subset (f := fun U => φ U w ⊗ₜ[k] b U)
              Finset.subset_union_left fun U _ hU => by
                change tcoord b U (M.coact w) ⊗ₜ[k] b U = 0
                rw [hG0 U hU, TensorProduct.zero_tmul]
        _ = ∑ U ∈ F, φ U w ⊗ₜ[k] b U :=
            (Finset.sum_subset (f := fun U => φ U w ⊗ₜ[k] b U)
              Finset.subset_union_right fun U _ hU => by
                have h0 : φ U w = 0 := LinearMap.congr_fun (hF0 U hU) w
                rw [h0, TensorProduct.zero_tmul]).symm
    have hca := congrArg (tcoord₂ b S T) (LinearMap.congr_fun M.coassoc_coact v)
    simp only [LinearMap.comp_apply] at hca
    have hlhs : tcoord₂ b S T
        ((TensorProduct.assoc k M.V _ _) ((M.coact.rTensor _) (M.coact v))) = φ S (φ T v) := by
      refine (congrArg (fun z => tcoord₂ b S T
        ((TensorProduct.assoc k M.V _ _) ((M.coact.rTensor _) z))) (hcoact v)).trans ?_
      rw [map_sum, map_sum, map_sum]
      have h1 : ∀ U ∈ F, tcoord₂ b S T
          ((TensorProduct.assoc k M.V _ _) ((M.coact.rTensor _) (φ U v ⊗ₜ[k] b U))) =
          if U = T then φ S (φ T v) else 0 := fun U _ => by
        change tcoord₂ b S T ((TensorProduct.assoc k M.V _ _) (M.coact (φ U v) ⊗ₜ[k] b U)) = _
        rw [hcoact (φ U v), TensorProduct.sum_tmul, map_sum, map_sum]
        have h2 : ∀ W ∈ F, tcoord₂ b S T ((TensorProduct.assoc k M.V _ _)
            ((φ W (φ U v) ⊗ₜ[k] b W) ⊗ₜ[k] b U)) =
            if W = S ∧ U = T then φ W (φ U v) else 0 := fun W _ =>
          tcoord₂_tmul_basis b S T W U (φ W (φ U v))
        rw [Finset.sum_congr rfl h2]
        by_cases hUT : U = T
        · subst hUT
          by_cases hSF : S ∈ F
          · rw [Finset.sum_eq_single S]
            · simp
            · intro W _ hWS; simp [hWS]
            · intro h; exact absurd hSF h
          · rw [Finset.sum_eq_zero (fun W hW => if_neg fun h : W = S ∧ U = U => hSF (h.1 ▸ hW)),
              if_pos rfl]
            exact (LinearMap.congr_fun (hF0 S hSF) (φ U v)).symm
        · rw [if_neg hUT]
          exact Finset.sum_eq_zero fun W _ => if_neg fun h : W = S ∧ U = T => hUT h.2
      rw [Finset.sum_congr rfl h1]
      by_cases hTF : T ∈ F
      · simp [hTF]
      · simp only [Finset.sum_ite_eq', if_neg hTF]
        exact ((map_zero (φ S)).symm.trans
          (congrArg (φ S) (LinearMap.congr_fun (hF0 T hTF) v).symm))
    have hrhs : tcoord₂ b S T
        (((Coalgebra.comul (R := k)).lTensor M.V) (M.coact v)) =
        (if Disjoint S T then φ (S ∪ T) else 0) v := by
      refine (congrArg (fun z => tcoord₂ b S T
        (((Coalgebra.comul (R := k)).lTensor M.V) z)) (hcoact v)).trans ?_
      rw [map_sum, map_sum]
      have h1 : ∀ U ∈ F, tcoord₂ b S T
          (((Coalgebra.comul (R := k)).lTensor M.V) (φ U v ⊗ₜ[k] b U)) =
          if Disjoint S T ∧ U = S ∪ T then φ U v else 0 := fun U _ => by
        change tcoord₂ b S T (φ U v ⊗ₜ[k] gaComulAlg k ι (b U)) = _
        rw [gaComul_bitBasis, TensorProduct.tmul_sum, map_sum]
        have h2 : ∀ W ∈ U.powerset,
            tcoord₂ b S T (φ U v ⊗ₜ[k] (b W ⊗ₜ[k] b (U \ W))) =
            if W = S ∧ U \ W = T then φ U v else 0 := fun W _ =>
          tcoord₂_tmul_basis b S T W (U \ W) (φ U v)
        rw [Finset.sum_congr rfl h2]
        by_cases hcond : Disjoint S T ∧ U = S ∪ T
        · obtain ⟨hd, rfl⟩ := hcond
          rw [if_pos ⟨hd, rfl⟩, Finset.sum_eq_single S]
          · rw [if_pos ⟨rfl, Finset.union_sdiff_cancel_left hd⟩]
          · intro W _ hWS; exact if_neg fun h => hWS h.1
          · intro hS; exact absurd (Finset.mem_powerset.mpr Finset.subset_union_left) hS
        · rw [if_neg hcond]
          refine Finset.sum_eq_zero fun W hW => if_neg fun ⟨hWS, hUW⟩ => hcond ?_
          subst hWS; subst hUW
          exact ⟨Finset.disjoint_sdiff,
            (Finset.union_sdiff_of_subset (Finset.mem_powerset.mp hW)).symm⟩
      rw [Finset.sum_congr rfl h1]
      by_cases hd : Disjoint S T
      · simp only [hd, true_and, if_pos hd]
        by_cases hUF : S ∪ T ∈ F
        · simp [hUF]
        · simp only [Finset.sum_ite_eq', if_neg hUF]
          exact (LinearMap.congr_fun (hF0 (S ∪ T) hUF) v).symm
      · simp [hd]
    exact hlhs.symm.trans (hca.trans hrhs)

noncomputable def bitToRepObj (N : BitSys k (ι × ULift.{u} ℕ)) :
    @Rep k (MvPolynomial ι k) _ _ (gaHopfAlgebra k ι) := by
  letI := gaHopfAlgebra k ι
  let b := bitBasis k ι
  let F := N.supp.choose
  have hF0 : ∀ S, S ∉ F → N.φ S = 0 := N.supp.choose_spec
  let coact : N.V →ₗ[k] N.V ⊗[k] MvPolynomial ι k :=
    ∑ S ∈ F, ((TensorProduct.mk k N.V (MvPolynomial ι k)).flip (b S)) ∘ₗ N.φ S
  have hcoact : ∀ v, coact v = ∑ S ∈ F, N.φ S v ⊗ₜ[k] b S := fun v => by
    simp [coact]
  refine
    { V := N.V
      coact := coact
      counit_coact := ?_
      coassoc_coact := ?_ }
  · ext v
    simp only [LinearMap.comp_apply, LinearMap.id_apply, hcoact v, map_sum]
    refine (Finset.sum_congr rfl fun S _ => show
        (TensorProduct.rid k N.V).toLinearMap
          ((Coalgebra.counit (R := k)).lTensor N.V (N.φ S v ⊗ₜ[k] b S)) =
          if S = ∅ then N.φ ∅ v else 0 from by
      change (gaCounitAlg k ι (b S)) • N.φ S v = _
      rw [gaCounit_bitBasis]
      split_ifs with hS
      · subst hS; exact one_smul k _
      · exact zero_smul k _).trans ?_
    by_cases he : (∅ : Finset _) ∈ F
    · simp [he, N.φ_empty]
    · simp only [Finset.sum_ite_eq', if_neg he]
      have h0 := LinearMap.congr_fun (hF0 ∅ he) v
      rw [N.φ_empty] at h0
      exact h0.symm
  · ext v
    refine tensor₂_ext_tcoord₂ b fun S T => ?_
    simp only [LinearMap.comp_apply, hcoact v, map_sum]
    have hlhs : ∑ U ∈ F, tcoord₂ b S T
        ((TensorProduct.assoc k N.V _ _) ((coact.rTensor _) (N.φ U v ⊗ₜ[k] b U))) =
        N.φ S (N.φ T v) := by
      have h1 : ∀ U ∈ F, tcoord₂ b S T
          ((TensorProduct.assoc k N.V _ _) ((coact.rTensor _) (N.φ U v ⊗ₜ[k] b U))) =
          if U = T then N.φ S (N.φ T v) else 0 := fun U _ => by
        change tcoord₂ b S T ((TensorProduct.assoc k N.V _ _) (coact (N.φ U v) ⊗ₜ[k] b U)) = _
        rw [hcoact (N.φ U v), TensorProduct.sum_tmul, map_sum, map_sum]
        refine (Finset.sum_congr rfl fun W _ =>
          tcoord₂_tmul_basis b S T W U (N.φ W (N.φ U v))).trans ?_
        by_cases hUT : U = T
        · subst hUT
          rw [if_pos rfl]
          by_cases hSF : S ∈ F
          · rw [Finset.sum_eq_single S]
            · simp
            · intro W _ hWS; simp [hWS]
            · intro h; exact absurd hSF h
          · rw [Finset.sum_eq_zero (fun W hW => if_neg fun h : W = S ∧ U = U => hSF (h.1 ▸ hW))]
            exact (LinearMap.congr_fun (hF0 S hSF) (N.φ U v)).symm
        · rw [if_neg hUT]
          exact Finset.sum_eq_zero fun W _ => if_neg fun h : W = S ∧ U = T => hUT h.2
      rw [Finset.sum_congr rfl h1]
      by_cases hTF : T ∈ F
      · simp [hTF]
      · simp only [Finset.sum_ite_eq', if_neg hTF]
        exact ((map_zero (N.φ S)).symm.trans
          (congrArg (N.φ S) (LinearMap.congr_fun (hF0 T hTF) v).symm))
    have hrhs : ∑ U ∈ F, tcoord₂ b S T
        (((Coalgebra.comul (R := k)).lTensor N.V) (N.φ U v ⊗ₜ[k] b U)) =
        (if Disjoint S T then N.φ (S ∪ T) else 0) v := by
      have h1 : ∀ U ∈ F, tcoord₂ b S T
          (((Coalgebra.comul (R := k)).lTensor N.V) (N.φ U v ⊗ₜ[k] b U)) =
          if Disjoint S T ∧ U = S ∪ T then N.φ U v else 0 := fun U _ => by
        change tcoord₂ b S T (N.φ U v ⊗ₜ[k] gaComulAlg k ι (b U)) = _
        rw [gaComul_bitBasis, TensorProduct.tmul_sum, map_sum]
        refine (Finset.sum_congr rfl fun W _ =>
          tcoord₂_tmul_basis b S T W (U \ W) (N.φ U v)).trans ?_
        by_cases hcond : Disjoint S T ∧ U = S ∪ T
        · obtain ⟨hd, rfl⟩ := hcond
          rw [if_pos ⟨hd, rfl⟩, Finset.sum_eq_single S]
          · rw [if_pos ⟨rfl, Finset.union_sdiff_cancel_left hd⟩]
          · intro W _ hWS; exact if_neg fun h => hWS h.1
          · intro hS; exact absurd (Finset.mem_powerset.mpr Finset.subset_union_left) hS
        · rw [if_neg hcond]
          refine Finset.sum_eq_zero fun W hW => if_neg fun ⟨hWS, hUW⟩ => hcond ?_
          subst hWS; subst hUW
          exact ⟨Finset.disjoint_sdiff,
            (Finset.union_sdiff_of_subset (Finset.mem_powerset.mp hW)).symm⟩
      rw [Finset.sum_congr rfl h1]
      by_cases hd : Disjoint S T
      · simp only [hd, true_and, if_pos hd]
        by_cases hUF : S ∪ T ∈ F
        · simp [hUF]
        · simp only [Finset.sum_ite_eq', if_neg hUF]
          exact (LinearMap.congr_fun (hF0 (S ∪ T) hUF) v).symm
      · simp [hd]
    exact hlhs.trans ((LinearMap.congr_fun (N.φ_mul S T) v).trans hrhs.symm)

lemma tcoord_rTensor {V W : Type u} [AddCommGroup V] [Module k V]
    [AddCommGroup W] [Module k W] (f : V →ₗ[k] W) (S : Finset (ι × ULift.{u} ℕ))
    (z : V ⊗[k] MvPolynomial ι k) :
    tcoord (bitBasis k ι) S (f.rTensor _ z) = f (tcoord (bitBasis k ι) S z) := by
  induction z using TensorProduct.induction_on with
  | zero => simp
  | tmul v a => simp [tcoord_tmul]
  | add x y hx hy => rw [map_add, map_add, map_add, map_add, hx, hy]

lemma tcoord_bitToRep (N : BitSys k (ι × ULift.{u} ℕ)) (S : Finset (ι × ULift.{u} ℕ)) :
    letI := gaHopfAlgebra k ι
    tcoord (bitBasis k ι) S ∘ₗ (bitToRepObj k ι N).coact = N.φ S := by
  letI := gaHopfAlgebra k ι
  ext v
  change tcoord (bitBasis k ι) S
    ((∑ U ∈ N.supp.choose,
      ((TensorProduct.mk k N.V (MvPolynomial ι k)).flip (bitBasis k ι U)) ∘ₗ N.φ U) v) = N.φ S v
  have hsum_ap : ∀ (s : Finset (Finset (ι × ULift.{u} ℕ)))
      (g : Finset (ι × ULift.{u} ℕ) → N.V →ₗ[k] N.V ⊗[k] MvPolynomial ι k),
      (∑ U ∈ s, g U) v = ∑ U ∈ s, g U v := fun s g => by
    classical
    induction s using Finset.induction_on with
    | empty => rfl
    | insert a s ha ih => rw [Finset.sum_insert ha, Finset.sum_insert ha, ← ih]; rfl
  rw [hsum_ap, map_sum]
  refine (Finset.sum_congr rfl fun U _ =>
    tcoord_tmul_basis (bitBasis k ι) S U (N.φ U v)).trans ?_
  by_cases hS : S ∈ N.supp.choose
  · simp [hS]
  · rw [Finset.sum_eq_zero (fun U hU => if_neg fun h : S = U => hS (h.symm ▸ hU))]
    exact (LinearMap.congr_fun (N.supp.choose_spec S hS) v).symm

noncomputable def repEquivBit :
    letI := gaHopfAlgebra k ι
    Rep k (MvPolynomial ι k) ≌ BitSys k (ι × ULift.{u} ℕ) := by
  letI := gaHopfAlgebra k ι
  refine
    { functor :=
        { obj := repToBitObj k ι
          map := fun {M N} f =>
            { hom := RepHom.hom f
              comm := fun S => by
                ext v
                refine (tcoord_rTensor k ι (RepHom.hom f) S (M.coact v)).symm.trans ?_
                exact congrArg (tcoord (bitBasis k ι) S)
                  (LinearMap.congr_fun (RepHom.comm f) v) } }
      inverse :=
        { obj := bitToRepObj k ι
          map := fun {M N} g =>
            RepHom.mk g.hom (by
                ext v
                refine tensor_ext_tcoord (bitBasis k ι) fun S => ?_
                have hM := LinearMap.congr_fun (tcoord_bitToRep k ι M S) v
                have hN := LinearMap.congr_fun (tcoord_bitToRep k ι N S) (g.hom v)
                exact (tcoord_rTensor k ι g.hom S ((bitToRepObj k ι M).coact v)).trans
                  ((congrArg g.hom hM).trans
                    ((LinearMap.congr_fun (g.comm S) v).trans hN.symm))) }
      unitIso := NatIso.ofComponents (fun M =>
        { hom := RepHom.mk LinearMap.id (by
            ext v
            refine tensor_ext_tcoord (bitBasis k ι) fun S => ?_
            refine (tcoord_rTensor k ι LinearMap.id S (M.coact v)).trans ?_
            exact (LinearMap.congr_fun
              (tcoord_bitToRep k ι (repToBitObj k ι M) S) v).symm)
          inv := RepHom.mk LinearMap.id (by
            ext v
            refine tensor_ext_tcoord (bitBasis k ι) fun S => ?_
            refine (tcoord_rTensor k ι LinearMap.id S
              ((bitToRepObj k ι (repToBitObj k ι M)).coact v)).trans ?_
            exact LinearMap.congr_fun
              (tcoord_bitToRep k ι (repToBitObj k ι M) S) v) })
        (fun _ => RepHom_ext rfl)
      counitIso := NatIso.ofComponents (fun N =>
        { hom :=
            { hom := LinearMap.id
              comm := fun S => by
                exact tcoord_bitToRep k ι N S }
          inv :=
            { hom := LinearMap.id
              comm := fun S => by
                exact (tcoord_bitToRep k ι N S).symm } })
        (fun _ => BitHom.ext rfl)
      functor_unitIso_comp := fun _ => BitHom.ext rfl }

noncomputable def repToBitTrivialIso :
    letI := gaHopfAlgebra k ι
    repToBitObj k ι (trivialRep k (MvPolynomial ι k)) ≅ trivialBitSys k (ι × ULift.{u} ℕ) := by
  letI := gaHopfAlgebra k ι
  have hφ : ∀ S, (repToBitObj k ι (trivialRep k (MvPolynomial ι k))).φ S =
      (trivialBitSys k (ι × ULift.{u} ℕ)).φ S := fun S => by
    apply LinearMap.ext; intro x
    change tcoord (bitBasis k ι) S (x ⊗ₜ[k] (1 : MvPolynomial ι k)) =
      (if S = ∅ then LinearMap.id else 0) x
    rw [← bitBasis_empty k ι, tcoord_tmul_basis]
    split_ifs <;> rfl
  exact
    { hom := BitHom.mk LinearMap.id (fun S => by rw [hφ S]; rfl)
      inv := BitHom.mk LinearMap.id (fun S => by rw [hφ S]; rfl) }

lemma ga_isProUnipotent :
    letI := gaHopfAlgebra k ι
    IsProUnipotent k (MvPolynomial ι k) := by
  letI := gaHopfAlgebra k ι
  intro M hM
  obtain ⟨v₀, hv₀⟩ := exists_ne (0 : M.V)
  let B := repToBitObj k ι M
  obtain ⟨F, hF0⟩ := B.supp
  classical
  let G := F.filter fun S => B.φ S v₀ ≠ 0
  have hempty : (∅ : Finset (ι × ULift.{u} ℕ)) ∈ G := by
    have h0v : B.φ ∅ v₀ ≠ 0 := by rw [B.φ_empty]; exact hv₀
    exact Finset.mem_filter.mpr
      ⟨by_contra fun h => h0v (LinearMap.congr_fun (hF0 ∅ h) v₀), h0v⟩
  obtain ⟨S₀, hS₀, hmax⟩ := G.exists_max_image Finset.card ⟨∅, hempty⟩
  refine ⟨B.φ S₀ v₀, (Finset.mem_filter.mp hS₀).2, ?_⟩
  refine tensor_ext_tcoord (bitBasis k ι) fun T => ?_
  have hrhs0 : tcoord (bitBasis k ι) T (B.φ S₀ v₀ ⊗ₜ[k] (1 : MvPolynomial ι k)) =
      if T = ∅ then B.φ S₀ v₀ else 0 := by
    rw [← bitBasis_empty k ι]
    exact tcoord_tmul_basis (bitBasis k ι) T ∅ (B.φ S₀ v₀)
  refine Eq.trans ?_ hrhs0.symm
  change (B.φ T ∘ₗ B.φ S₀) v₀ = if T = ∅ then B.φ S₀ v₀ else 0
  by_cases hT : T = ∅
  · subst hT; simp [B.φ_empty]
  · rw [if_neg hT, B.φ_mul]
    split_ifs with hd
    · by_contra hne
      have hmem : T ∪ S₀ ∈ G := Finset.mem_filter.mpr
        ⟨by_contra fun h => hne (LinearMap.congr_fun (hF0 _ h) v₀), hne⟩
      have hle := hmax (T ∪ S₀) hmem
      rw [Finset.card_union_of_disjoint hd] at hle
      have hpos : 0 < T.card := Finset.card_pos.mpr (Finset.nonempty_iff_ne_empty.mpr hT)
      omega
    · rfl

end BitEquivRep

/-! ### Reindexing `BitSys` along any bijection -/

noncomputable def reindexBitObj {k J₁ J₂ : Type u} [Field k] [DecidableEq J₁] [DecidableEq J₂]
    (e : J₁ ≃ J₂) (M : BitSys k J₁) : BitSys k J₂ where
  V := M.V
  φ S := M.φ (S.map e.symm.toEmbedding)
  supp := by
    obtain ⟨F, hF⟩ := M.supp
    refine ⟨F.map ⟨fun S => S.map e.toEmbedding, fun S T h => by
      simpa using congrArg (Finset.map e.symm.toEmbedding) h⟩, fun S hS => hF _ fun hm => hS ?_⟩
    simp only [Finset.mem_map]
    refine ⟨S.map e.symm.toEmbedding, hm, ?_⟩
    ext x
    change x ∈ (S.map e.symm.toEmbedding).map e.toEmbedding ↔ x ∈ S
    simp only [Finset.mem_map, Equiv.coe_toEmbedding]
    exact ⟨fun ⟨_, ⟨z, hz, h1⟩, h2⟩ => by rw [← h2, ← h1, e.apply_symm_apply]; exact hz,
      fun hx => ⟨e.symm x, ⟨x, hx, rfl⟩, e.apply_symm_apply x⟩⟩
  φ_empty := M.φ_empty
  φ_mul S T := by
    rw [M.φ_mul, ← Finset.map_union]
    by_cases h : Disjoint S T <;> simp [h]

noncomputable def bitReindexEquiv (k : Type u) [Field k] {J₁ J₂ : Type u}
    [DecidableEq J₁] [DecidableEq J₂] (e : J₁ ≃ J₂) :
    BitSys k J₁ ≌ BitSys k J₂ where
  functor :=
    { obj := reindexBitObj e
      map := fun f => ⟨f.hom, fun S => f.comm (S.map e.symm.toEmbedding)⟩ }
  inverse :=
    { obj := reindexBitObj e.symm
      map := fun g => ⟨g.hom, fun S => g.comm (S.map e.toEmbedding)⟩ }
  unitIso := NatIso.ofComponents (fun M =>
    { hom := BitHom.mk LinearMap.id (fun S => by
        have hs : (S.map e.symm.symm.toEmbedding).map e.symm.toEmbedding = S := by ext x; simp
        change LinearMap.id ∘ₗ M.φ S = M.φ _ ∘ₗ LinearMap.id; rw [hs]; rfl)
      inv := BitHom.mk LinearMap.id (fun S => by
        have hs : (S.map e.symm.symm.toEmbedding).map e.symm.toEmbedding = S := by ext x; simp
        change LinearMap.id ∘ₗ M.φ _ = M.φ S ∘ₗ LinearMap.id; rw [hs]; rfl) })
    (fun _ => BitHom.ext rfl)
  counitIso := NatIso.ofComponents (fun N =>
    { hom := BitHom.mk LinearMap.id (fun S => by
        have hs : (S.map e.symm.toEmbedding).map e.symm.symm.toEmbedding = S := by ext x; simp
        change LinearMap.id ∘ₗ N.φ _ = N.φ S ∘ₗ LinearMap.id; rw [hs]; rfl)
      inv := BitHom.mk LinearMap.id (fun S => by
        have hs : (S.map e.symm.toEmbedding).map e.symm.symm.toEmbedding = S := by ext x; simp
        change LinearMap.id ∘ₗ N.φ S = N.φ _ ∘ₗ LinearMap.id; rw [hs]; rfl) })
    (fun _ => BitHom.ext rfl)
  functor_unitIso_comp _ := BitHom.ext rfl

noncomputable def bitIndexEquiv :
    ULift.{u} (Fin 1) × ULift.{u} ℕ ≃ ULift.{u} (Fin 2) × ULift.{u} ℕ where
  toFun p := (ULift.up ⟨p.2.down % 2, Nat.mod_lt _ (by omega)⟩, ULift.up (p.2.down / 2))
  invFun q := (ULift.up 0, ULift.up (2 * q.2.down + q.1.down.val))
  left_inv := fun ⟨⟨⟨i, hi⟩⟩, ⟨n⟩⟩ => by
    have hi0 : i = 0 := by omega
    subst hi0
    ext <;> simp [Nat.div_add_mod]
  right_inv := fun ⟨⟨⟨j, hj⟩⟩, ⟨m⟩⟩ => by
    have hmod : (2 * m + j) % 2 = j := by omega
    have hdiv : (2 * m + j) / 2 = m := by omega
    ext <;> simp [hmod, hdiv]

/-! ### Non-isomorphism `k[X] ≇ k[X_0, X_1]` -/

lemma mvPoly_fin1_not_equiv_fin2 (k : Type u) [Field k] :
    IsEmpty (MvPolynomial (ULift.{u} (Fin 1)) k ≃+* MvPolynomial (ULift.{u} (Fin 2)) k) := by
  refine ⟨fun e => ?_⟩
  letI : Unique (ULift.{u} (Fin 1)) :=
    { default := ULift.up 0
      uniq := fun x => ULift.ext _ _ (Fin.ext (by have := x.down.2; omega)) }
  let e1 : Polynomial k ≃+* MvPolynomial (ULift.{u} (Fin 1)) k :=
    (MvPolynomial.uniqueAlgEquiv k (ULift.{u} (Fin 1))).symm.toRingEquiv
  have hpid : IsPrincipalIdealRing (MvPolynomial (ULift.{u} (Fin 2)) k) :=
    IsPrincipalIdealRing.of_surjective (e1.trans e).toRingHom (e1.trans e).surjective
  let i0 : ULift.{u} (Fin 2) := ULift.up 0
  let i1 : ULift.{u} (Fin 2) := ULift.up 1
  have hne : i0 ≠ i1 := fun h => by
    have : (0 : Fin 2) = 1 := ULift.up.inj h
    exact Fin.zero_ne_one this
  let I : Ideal (MvPolynomial (ULift.{u} (Fin 2)) k) := Ideal.span {X i0, X i1}
  obtain ⟨g, hg⟩ := hpid.principal I
  have h0 : (X i0 : MvPolynomial (ULift.{u} (Fin 2)) k) ∈ Ideal.span {g} := by
    change X i0 ∈ Submodule.span (MvPolynomial (ULift.{u} (Fin 2)) k) {g}
    rw [← hg]; exact Ideal.subset_span (by simp)
  have h1 : (X i1 : MvPolynomial (ULift.{u} (Fin 2)) k) ∈ Ideal.span {g} := by
    change X i1 ∈ Submodule.span (MvPolynomial (ULift.{u} (Fin 2)) k) {g}
    rw [← hg]; exact Ideal.subset_span (by simp)
  rw [Ideal.mem_span_singleton'] at h0 h1
  obtain ⟨p, hp'⟩ := h0; have hp : X i0 = g * p := by rw [mul_comm, hp']
  obtain ⟨q, hq'⟩ := h1; have hq : X i1 = g * q := by rw [mul_comm, hq']
  let ev0 : MvPolynomial (ULift.{u} (Fin 2)) k →ₐ[k] Polynomial k :=
    MvPolynomial.aeval fun i => if i = i0 then Polynomial.X else 0
  let ev1 : MvPolynomial (ULift.{u} (Fin 2)) k →ₐ[k] Polynomial k :=
    MvPolynomial.aeval fun i => if i = i1 then Polynomial.X else 0
  have h0x : ev0 g * ev0 p = Polynomial.X := by simpa [ev0, map_mul] using (congrArg ev0 hp).symm
  have h1x : ev1 g * ev1 q = Polynomial.X := by simpa [ev1, map_mul] using (congrArg ev1 hq).symm
  have hg0_ne : ev0 g ≠ 0 := left_ne_zero_of_mul (h0x.symm ▸ Polynomial.X_ne_zero)
  have hp0_ne : ev0 p ≠ 0 := right_ne_zero_of_mul (h0x.symm ▸ Polynomial.X_ne_zero)
  have hnd0 : (ev0 g).natDegree + (ev0 p).natDegree = 1 := by
    rw [← Polynomial.natDegree_mul hg0_ne hp0_ne, h0x, Polynomial.natDegree_X]
  have hev_comp : ∀ (j : ULift.{u} (Fin 2)) (f : MvPolynomial (ULift.{u} (Fin 2)) k),
      Polynomial.eval 0 (MvPolynomial.aeval (fun i => if i = j then Polynomial.X else 0) f) =
        MvPolynomial.aeval (0 : ULift.{u} (Fin 2) → k) f := fun j f => by
    change ((Polynomial.aeval (0 : k)).comp
      (MvPolynomial.aeval fun i => if i = j then Polynomial.X else 0)) f = _
    congr 1; apply MvPolynomial.algHom_ext; intro i; by_cases hi : i = j <;> simp [hi]
  have hev0_0 : Polynomial.eval 0 (ev0 g) = 0 := by
    rw [hev_comp i0 g]
    have hgI : g ∈ I := by rw [hg]; exact Ideal.subset_span rfl
    exact Submodule.span_induction (p := fun f _ => MvPolynomial.aeval 0 f = 0)
      (fun f hf => by rcases hf with rfl | rfl <;> simp) (map_zero _)
      (fun a b _ _ ha hb => by rw [map_add, ha, hb, add_zero])
      (fun a b _ hb => by rw [smul_eq_mul, map_mul, hb, mul_zero]) hgI
  have hgd1 : (ev0 g).natDegree = 1 := by
    rcases (show (ev0 g).natDegree = 0 ∨ (ev0 g).natDegree = 1 by omega) with h0d | h1d
    · rw [Polynomial.eq_C_of_natDegree_eq_zero h0d] at hg0_ne hev0_0
      simp at hev0_0; exact absurd (by simp [hev0_0]) hg0_ne
    · exact h1d
  have hpd0 : (ev0 p).natDegree = 0 := by omega
  let c : k := (ev0 p).coeff 0
  have hpc : ev0 p = Polynomial.C c := Polynomial.eq_C_of_natDegree_eq_zero hpd0
  have hc_ne : c ≠ 0 := fun hc => hp0_ne (by simp [hpc, hc])
  have hp_zero : MvPolynomial.aeval (0 : ULift.{u} (Fin 2) → k) p = c := by
    rw [← hev_comp i0 p, hpc, Polynomial.eval_C]
  have h01 : ev1 g * ev1 p = 0 := by simpa [ev1, map_mul, hne] using (congrArg ev1 hp).symm
  have hev1g_ne : ev1 g ≠ 0 := left_ne_zero_of_mul (h1x.symm ▸ Polynomial.X_ne_zero)
  have hev1p_0 : ev1 p = 0 := (mul_eq_zero.mp h01).resolve_left hev1g_ne
  have hc_zero : c = 0 := by rw [← hp_zero, ← hev_comp i1 p, hev1p_0, Polynomial.eval_zero]
  exact hc_ne hc_zero

/-! ### Universe-polymorphic algebraically closed field of characteristic 2 -/

noncomputable abbrev uliftZMod2Field : Field (ULift.{u} (ZMod 2)) :=
  haveI : Fact (Nat.Prime 2) := ⟨Nat.prime_two⟩
  letI : Zero (ULift.{u} (ZMod 2)) := ⟨⟨0⟩⟩
  letI : One (ULift.{u} (ZMod 2)) := ⟨⟨1⟩⟩
  letI : Add (ULift.{u} (ZMod 2)) := ⟨fun a b => ⟨a.down + b.down⟩⟩
  letI : Mul (ULift.{u} (ZMod 2)) := ⟨fun a b => ⟨a.down * b.down⟩⟩
  letI : Neg (ULift.{u} (ZMod 2)) := ⟨fun a => ⟨-a.down⟩⟩
  letI : Sub (ULift.{u} (ZMod 2)) := ⟨fun a b => ⟨a.down - b.down⟩⟩
  letI : Inv (ULift.{u} (ZMod 2)) := ⟨fun a => ⟨a.down⁻¹⟩⟩
  letI : Div (ULift.{u} (ZMod 2)) := ⟨fun a b => ⟨a.down / b.down⟩⟩
  letI : SMul ℕ (ULift.{u} (ZMod 2)) := ⟨fun n a => ⟨n • a.down⟩⟩
  letI : SMul ℤ (ULift.{u} (ZMod 2)) := ⟨fun z a => ⟨z • a.down⟩⟩
  letI : SMul ℚ≥0 (ULift.{u} (ZMod 2)) := ⟨fun q a => ⟨q • a.down⟩⟩
  letI : SMul ℚ (ULift.{u} (ZMod 2)) := ⟨fun q a => ⟨q • a.down⟩⟩
  letI : NNRatCast (ULift.{u} (ZMod 2)) := ⟨fun q => ⟨(q : ZMod 2)⟩⟩
  letI : RatCast (ULift.{u} (ZMod 2)) := ⟨fun q => ⟨(q : ZMod 2)⟩⟩
  letI : Pow (ULift.{u} (ZMod 2)) ℕ := ⟨fun a n => ⟨a.down ^ n⟩⟩
  letI : Pow (ULift.{u} (ZMod 2)) ℤ := ⟨fun a z => ⟨a.down ^ z⟩⟩
  letI : NatCast (ULift.{u} (ZMod 2)) := ⟨fun n => ⟨n⟩⟩
  letI : IntCast (ULift.{u} (ZMod 2)) := ⟨fun z => ⟨z⟩⟩
  ULift.down_injective.field ULift.down
    rfl rfl (fun _ _ => rfl) (fun _ _ => rfl) (fun _ => rfl) (fun _ _ => rfl)
    (fun _ => rfl) (fun _ _ => rfl) (fun _ _ => rfl) (fun _ _ => rfl)
    (fun _ _ => rfl) (fun _ _ => rfl) (fun _ _ => rfl) (fun _ _ => rfl)
    (fun _ => rfl) (fun _ => rfl) (fun _ => rfl) (fun _ => rfl)

lemma uliftZMod2_charP :
    letI := uliftZMod2Field.{u}
    CharP (ULift.{u} (ZMod 2)) 2 := by
  letI := uliftZMod2Field.{u}
  refine ⟨fun n => ?_⟩
  change ULift.up (n : ZMod 2) = ULift.up 0 ↔ 2 ∣ n
  rw [ULift.up.injEq]
  exact CharP.cast_eq_zero_iff (ZMod 2) 2 n

theorem main_false : ¬ (type_of% @OMA.S_mo_48033.main.{u}) := by
  intro hmain
  letI : Field (ULift.{u} (ZMod 2)) := uliftZMod2Field.{u}
  haveI : CharP (ULift.{u} (ZMod 2)) 2 := uliftZMod2_charP.{u}
  let k : Type u := AlgebraicClosure (ULift.{u} (ZMod 2))
  let A : Type u := MvPolynomial (ULift.{u} (Fin 1)) k
  let B : Type u := MvPolynomial (ULift.{u} (Fin 2)) k
  letI hA : HopfAlgebra k A := gaHopfAlgebra k (ULift.{u} (Fin 1))
  letI hB : HopfAlgebra k B := gaHopfAlgebra k (ULift.{u} (Fin 2))
  let E1 := repEquivBit k (ULift.{u} (Fin 1))
  let E12 := bitReindexEquiv k bitIndexEquiv.{u}
  let E2 := repEquivBit k (ULift.{u} (Fin 2))
  let F : Rep k A ≌ Rep k B := E1.trans (E12.trans E2.symm)
  have hAdd : F.functor.Additive := ⟨fun {_ _ _ _} => RepHom_ext (LinearMap.ext fun _ => rfl)⟩
  have hLin : F.functor.Linear k := ⟨fun {_ _ _ _} => RepHom_ext (LinearMap.ext fun _ => rfl)⟩
  have htriv12 : E12.functor.obj (trivialBitSys k (ULift.{u} (Fin 1) × ULift.{u} ℕ)) ≅
      trivialBitSys k (ULift.{u} (Fin 2) × ULift.{u} ℕ) :=
    { hom := BitHom.mk LinearMap.id (fun S => LinearMap.ext fun x => by
        change (if S.map bitIndexEquiv.symm.toEmbedding = ∅ then LinearMap.id else 0) x =
          (if S = ∅ then LinearMap.id else 0) x
        by_cases hS : S = ∅ <;> simp [hS])
      inv := BitHom.mk LinearMap.id (fun S => LinearMap.ext fun x => by
        change (if S = ∅ then LinearMap.id else 0) x =
          (if S.map bitIndexEquiv.symm.toEmbedding = ∅ then LinearMap.id else 0) x
        by_cases hS : S = ∅ <;> simp [hS]) }
  have htriv : F.functor.obj (trivialRep k A) ≅ trivialRep k B :=
    (E2.inverse.mapIso ((E12.functor.mapIso
      (repToBitTrivialIso k (ULift.{u} (Fin 1)))).trans htriv12)).trans
      ((E2.inverse.mapIso (repToBitTrivialIso k (ULift.{u} (Fin 2))).symm).trans
        (E2.unitIso.app (trivialRep k B)).symm)
  obtain ⟨e⟩ := @hmain k A B _ _ hA _ hB
    (ga_isProUnipotent k (ULift.{u} (Fin 1))) F hAdd hLin ⟨htriv⟩
  exact (mvPoly_fin1_not_equiv_fin2 k).false e.toAlgEquiv.toRingEquiv

end OMA.P_mo_48033

/-- Disproof of `OMA.S_mo_48033.main`: over an algebraically closed field `k` of characteristic `2`,
the smooth connected commutative unipotent algebraic groups `G = G_a` (`A = k[X]`) and `H = G_a^2`
(`B = k[X_0, X_1]`) have `k`-linearly equivalent abelian representation categories via an
equivalence preserving the trivial representation, yet `A` and `B` are not isomorphic. -/
theorem OMA.disproof : ¬ (type_of% @OMA.S_mo_48033.main) :=
  OMA.P_mo_48033.main_false
