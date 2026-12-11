import OMAStatements.S_mo_499106
import Mathlib.RingTheory.Ideal.AssociatedPrime.Finiteness
import Mathlib.RingTheory.Polynomial.Basic
import Mathlib.Algebra.Module.Submodule.Union
import Mathlib.LinearAlgebra.Dimension.Constructions
import Mathlib.LinearAlgebra.Dimension.StrongRankCondition
import Mathlib.LinearAlgebra.FiniteDimensional.Lemmas

open OMA.S_mo_499106

namespace OMA.P_mo_499106

section Part1Helpers

lemma homogeneousSubmodule_finite {k : Type*} [Field k] {n : Nat} (j : Nat) :
    Module.Finite k (MvPolynomial.homogeneousSubmodule (Fin n) k j) :=
  Module.Finite.iff_fg.mpr (MvPolynomial.homogeneousSubmodule_fg (Fin n) k j)

lemma quotient_idealDegreePart_finite {k : Type*} [Field k] {n : Nat}
    (I : Ideal (MvPolynomial (Fin n) k)) (j : Nat) :
    Module.Finite k ((MvPolynomial.homogeneousSubmodule (Fin n) k j) ⧸ idealDegreePart I j) :=
  haveI := homogeneousSubmodule_finite (k := k) (n := n) j
  Module.Finite.quotient k (idealDegreePart I j)

lemma exists_regular_linearForm {k : Type*} [Field k] [Infinite k] {n : Nat}
    (I : Ideal (MvPolynomial (Fin n) k)) (hSat : IsSaturated I) :
    ∃ L : MvPolynomial (Fin n) k, L.IsHomogeneous 1 ∧ ∀ f : MvPolynomial (Fin n) k, L * f ∈ I → f ∈ I := by
  let S := MvPolynomial (Fin n) k
  let Q := S ⧸ I
  have hfin : (associatedPrimes S Q).Finite := associatedPrimes.finite S Q
  letI : Finite (associatedPrimes S Q) := hfin.to_subtype
  let S₁ := MvPolynomial.homogeneousSubmodule (Fin n) k 1
  have hne : ∀ p : associatedPrimes S Q, Submodule.comap S₁.subtype (p.1.restrictScalars k) ≠ ⊤ := by
    rintro ⟨p, hp⟩ htop
    rw [AssociatedPrimes.mem_iff, isAssociatedPrime_iff] at hp
    rcases hp with ⟨hp_prime, x, rfl⟩
    rcases Ideal.Quotient.mk_surjective x with ⟨f, rfl⟩
    have hf_not : f ∉ I := by
      intro hf
      have hx0 : (Ideal.Quotient.mk I f : Q) = 0 := Ideal.Quotient.eq_zero_iff_mem.mpr hf
      apply hp_prime.ne_top
      rw [Submodule.eq_top_iff']
      intro r
      rw [Submodule.mem_colon_singleton, hx0, smul_zero, Submodule.mem_bot]
    have hsat_hyp : ∀ i : Fin n, ∃ N : Nat, MvPolynomial.X i ^ N * f ∈ I := by
      intro i
      refine ⟨1, ?_⟩
      have hXi_S1 : (MvPolynomial.X i : S) ∈ S₁ := MvPolynomial.isHomogeneous_X k i
      have hXi_mem : (⟨MvPolynomial.X i, hXi_S1⟩ : S₁) ∈ (⊤ : Submodule k S₁) := trivial
      rw [← htop, Submodule.mem_comap] at hXi_mem
      change (MvPolynomial.X i : S) ∈ Submodule.colon (⊥ : Submodule S Q) {Ideal.Quotient.mk I f} at hXi_mem
      rw [Submodule.mem_colon_singleton, Submodule.mem_bot] at hXi_mem
      change (MvPolynomial.X i : S) • (Submodule.Quotient.mk f : Q) = 0 at hXi_mem
      rw [← Submodule.Quotient.mk_smul, smul_eq_mul, Submodule.Quotient.mk_eq_zero] at hXi_mem
      simpa using hXi_mem
    exact hf_not (hSat f hsat_hyp)
  obtain ⟨⟨L, hL⟩, hL_not⟩ := Submodule.exists_forall_notMem_of_forall_ne_top
    (fun p : associatedPrimes S Q => Submodule.comap S₁.subtype (p.1.restrictScalars k)) hne
  refine ⟨L, hL, ?_⟩
  intro f hLf
  by_contra hf_not
  have hx0 : (Ideal.Quotient.mk I f : Q) ≠ 0 := by
    intro h
    exact hf_not (Ideal.Quotient.eq_zero_iff_mem.mp h)
  have hLx0 : L • (Ideal.Quotient.mk I f : Q) = 0 := by
    change (L : S) • (Submodule.Quotient.mk f : Q) = 0
    rw [← Submodule.Quotient.mk_smul, smul_eq_mul, Submodule.Quotient.mk_eq_zero]
    exact hLf
  have hmem : L ∈ ⋃ p ∈ associatedPrimes S Q, (p : Set S) := by
    rw [biUnion_associatedPrimes_eq_zero_divisors S Q]
    exact ⟨Ideal.Quotient.mk I f, hx0, hLx0⟩
  rw [Set.mem_iUnion₂] at hmem
  rcases hmem with ⟨p, hp, hLp⟩
  exact hL_not ⟨p, hp⟩ hLp

noncomputable def mulLinearMap {k : Type*} [Field k] {n : Nat}
    (I : Ideal (MvPolynomial (Fin n) k)) (L : MvPolynomial (Fin n) k) (hL : L.IsHomogeneous 1)
    (j : Nat) :
    ((MvPolynomial.homogeneousSubmodule (Fin n) k j) ⧸ idealDegreePart I j) →ₗ[k]
      ((MvPolynomial.homogeneousSubmodule (Fin n) k (j + 1)) ⧸ idealDegreePart I (j + 1)) :=
  Submodule.liftQ (idealDegreePart I j)
    { toFun := fun x => Submodule.Quotient.mk
        ⟨L * x.1, by simpa [add_comm] using hL.mul x.2⟩
      map_add' := fun x y => by
        rw [← Submodule.Quotient.mk_add]
        congr 1
        ext
        simp [mul_add]
      map_smul' := fun r x => by
        rw [← Submodule.Quotient.mk_smul]
        congr 1
        ext
        simp [Algebra.smul_def, mul_left_comm] }
    (fun x hx => by
      rw [LinearMap.mem_ker, LinearMap.coe_mk, AddHom.coe_mk, Submodule.Quotient.mk_eq_zero]
      rw [idealDegreePart, Submodule.mem_comap] at hx ⊢
      exact I.mul_mem_left L hx)

lemma mulLinearMap_injective {k : Type*} [Field k] {n : Nat}
    (I : Ideal (MvPolynomial (Fin n) k)) (L : MvPolynomial (Fin n) k) (hL : L.IsHomogeneous 1)
    (hLreg : ∀ f : MvPolynomial (Fin n) k, L * f ∈ I → f ∈ I) (j : Nat) :
    Function.Injective (mulLinearMap I L hL j) := by
  rw [← LinearMap.ker_eq_bot, Submodule.eq_bot_iff]
  intro q hq
  rcases Submodule.Quotient.mk_surjective _ q with ⟨x, rfl⟩
  rw [LinearMap.mem_ker, mulLinearMap, Submodule.liftQ_apply, LinearMap.coe_mk, AddHom.coe_mk,
    Submodule.Quotient.mk_eq_zero] at hq
  rw [idealDegreePart, Submodule.mem_comap] at hq
  rw [Submodule.Quotient.mk_eq_zero, idealDegreePart, Submodule.mem_comap]
  exact hLreg x.1 hq

lemma hilbertFunction_mono_step {k : Type*} [Field k] {n : Nat}
    (I : Ideal (MvPolynomial (Fin n) k)) (L : MvPolynomial (Fin n) k) (hL : L.IsHomogeneous 1)
    (hLreg : ∀ f : MvPolynomial (Fin n) k, L * f ∈ I → f ∈ I) (j : Nat) :
    hilbertFunction I j ≤ hilbertFunction I (j + 1) := by
  haveI := quotient_idealDegreePart_finite I j
  haveI := quotient_idealDegreePart_finite I (j + 1)
  exact (mulLinearMap I L hL j).finrank_le_finrank_of_injective
    (mulLinearMap_injective I L hL hLreg j)

lemma hilbertFunction_succ_eq_of_eq {k : Type*} [Field k] {n : Nat}
    (I : Ideal (MvPolynomial (Fin n) k)) (L : MvPolynomial (Fin n) k) (hL : L.IsHomogeneous 1)
    (hLreg : ∀ f : MvPolynomial (Fin n) k, L * f ∈ I → f ∈ I) (j : Nat)
    (heq : hilbertFunction I j = hilbertFunction I (j + 1)) :
    hilbertFunction I (j + 1) = hilbertFunction I (j + 2) := by
  haveI := quotient_idealDegreePart_finite I j
  haveI := quotient_idealDegreePart_finite I (j + 1)
  haveI := quotient_idealDegreePart_finite I (j + 2)
  have hsurj_j : Function.Surjective (mulLinearMap I L hL j) :=
    (LinearMap.injective_iff_surjective_of_finrank_eq_finrank heq).mp
      (mulLinearMap_injective I L hL hLreg j)
  let K : Submodule k (MvPolynomial (Fin n) k) :=
    Submodule.map (LinearMap.mulLeft k L) (MvPolynomial.homogeneousSubmodule (Fin n) k (j + 1)) ⊔
      I.restrictScalars k
  have hsub1 : ∀ g ∈ MvPolynomial.homogeneousSubmodule (Fin n) k (j + 1),
      ∃ f ∈ MvPolynomial.homogeneousSubmodule (Fin n) k j, g - L * f ∈ I := by
    intro g hg
    obtain ⟨q, hq⟩ := hsurj_j (Submodule.Quotient.mk ⟨g, hg⟩)
    rcases Submodule.Quotient.mk_surjective _ q with ⟨f, rfl⟩
    rw [mulLinearMap, Submodule.liftQ_apply, LinearMap.coe_mk, AddHom.coe_mk,
      Submodule.Quotient.eq] at hq
    rw [idealDegreePart, Submodule.mem_comap] at hq
    refine ⟨f.1, f.2, ?_⟩
    simpa using I.neg_mem hq
  have hle : MvPolynomial.homogeneousSubmodule (Fin n) k (j + 2) ≤ K := by
    have hpow : MvPolynomial.homogeneousSubmodule (Fin n) k (j + 2) =
        MvPolynomial.homogeneousSubmodule (Fin n) k 1 *
          MvPolynomial.homogeneousSubmodule (Fin n) k (j + 1) := by
      rw [← MvPolynomial.homogeneousSubmodule_one_pow (σ := Fin n) (R := k) (j + 2),
        ← MvPolynomial.homogeneousSubmodule_one_pow (σ := Fin n) (R := k) (j + 1), pow_succ']
    rw [hpow, Submodule.mul_le]
    intro a ha b hb
    obtain ⟨f, hf, hbf⟩ := hsub1 b hb
    have hsplit : a * b = L * (a * f) + a * (b - L * f) := by ring
    rw [hsplit]
    refine Submodule.add_mem _ (Submodule.mem_sup_left ?_) (Submodule.mem_sup_right ?_)
    · refine ⟨a * f, ?_, rfl⟩
      simpa [add_comm] using MvPolynomial.IsHomogeneous.mul ha hf
    · exact I.mul_mem_left a hbf
  have hsurj_j1 : Function.Surjective (mulLinearMap I L hL (j + 1)) := by
    intro q
    rcases Submodule.Quotient.mk_surjective _ q with ⟨y, rfl⟩
    have hyK : y.1 ∈ K := hle y.2
    rw [Submodule.mem_sup] at hyK
    rcases hyK with ⟨u, hu, v, hv, huv⟩
    rcases hu with ⟨f, hf, rfl⟩
    refine ⟨Submodule.Quotient.mk ⟨f, hf⟩, ?_⟩
    rw [mulLinearMap, Submodule.liftQ_apply, LinearMap.coe_mk, AddHom.coe_mk,
      Submodule.Quotient.eq]
    rw [idealDegreePart, Submodule.mem_comap]
    have hdiff : L * f - y.1 = -v := by
      simp only [LinearMap.mulLeft_apply] at huv
      calc L * f - y.1 = L * f - (L * f + v) := by rw [huv]
        _ = -v := by ring
    change L * f - y.1 ∈ I
    rw [hdiff]
    exact I.neg_mem hv
  exact (LinearEquiv.ofBijective (mulLinearMap I L hL (j + 1))
    ⟨mulLinearMap_injective I L hL hLreg (j + 1), hsurj_j1⟩).finrank_eq

lemma hilbertFunction_zero_eq_one {k : Type*} [Field k] {n : Nat}
    (I : Ideal (MvPolynomial (Fin n) k)) (h1 : (1 : MvPolynomial (Fin n) k) ∉ I) :
    hilbertFunction I 0 = 1 := by
  have hbot : idealDegreePart I 0 = ⊥ := by
    rw [Submodule.eq_bot_iff]
    intro x hx
    rw [idealDegreePart, Submodule.mem_comap] at hx
    have hx0 : x.1 = MvPolynomial.C (MvPolynomial.coeff 0 x.1) := by
      rw [← MvPolynomial.homogeneousComponent_zero,
        MvPolynomial.homogeneousComponent_eq_self x.2]
    by_contra hne
    have hcoeff : MvPolynomial.coeff 0 x.1 ≠ 0 := by
      intro hc
      apply hne
      ext1
      rw [hx0, hc, map_zero]
      rfl
    have hmul : MvPolynomial.C (MvPolynomial.coeff 0 x.1)⁻¹ * x.1 = 1 := by
      nth_rw 2 [hx0]
      rw [← map_mul, inv_mul_cancel₀ hcoeff, map_one]
    exact h1 (hmul ▸ I.mul_mem_left _ hx)
  let e : ((MvPolynomial.homogeneousSubmodule (Fin n) k 0) ⧸ idealDegreePart I 0) ≃ₗ[k] k :=
    (Submodule.quotEquivOfEqBot _ hbot).trans
      { toFun := fun x => MvPolynomial.coeff 0 x.1
        map_add' := fun x y => by simp
        map_smul' := fun r x => by simp
        invFun := fun r => ⟨MvPolynomial.C r, MvPolynomial.isHomogeneous_C _ r⟩
        left_inv := fun x => by
          ext1
          change MvPolynomial.C (MvPolynomial.coeff 0 x.1) = x.1
          rw [← MvPolynomial.homogeneousComponent_zero,
            MvPolynomial.homogeneousComponent_eq_self x.2]
        right_inv := fun r => by simp }
  rw [hilbertFunction, e.finrank_eq, Module.finrank_self]

end Part1Helpers

section MonomialIdeals

noncomputable def monomialIdeal {k : Type*} [Field k] {n : Nat} (G : Set (Fin n →₀ Nat)) :
    Ideal (MvPolynomial (Fin n) k) :=
  Ideal.span ((fun g => MvPolynomial.monomial g (1 : k)) '' G)

lemma mem_monomialIdeal_iff {k : Type*} [Field k] {n : Nat} (G : Set (Fin n →₀ Nat))
    (f : MvPolynomial (Fin n) k) :
    f ∈ monomialIdeal (k := k) G ↔ ∀ d ∈ f.support, ∃ g ∈ G, g ≤ d := by
  constructor
  · intro hf
    let J : Ideal (MvPolynomial (Fin n) k) :=
      { carrier := { p | ∀ d ∈ p.support, ∃ g ∈ G, g ≤ d }
        zero_mem' := fun d hd => by simp at hd
        add_mem' := fun {p q} hp hq d hd => by
          rcases Finset.mem_union.mp (MvPolynomial.support_add hd) with hd | hd
          · exact hp d hd
          · exact hq d hd
        smul_mem' := fun r p hp d hd => by
          rw [smul_eq_mul, MvPolynomial.mem_support_iff, MvPolynomial.coeff_mul] at hd
          obtain ⟨⟨d₁, d₂⟩, hde, hne⟩ := Finset.exists_ne_zero_of_sum_ne_zero hd
          have hd2 : d₂ ∈ p.support := by
            rw [MvPolynomial.mem_support_iff]
            intro h0
            apply hne
            simp [h0]
          obtain ⟨g, hg, hgd2⟩ := hp d₂ hd2
          refine ⟨g, hg, hgd2.trans ?_⟩
          rw [← Finset.mem_antidiagonal.mp hde]
          exact le_add_self }
    have hle : monomialIdeal (k := k) G ≤ J := by
      rw [monomialIdeal, Ideal.span_le]
      rintro - ⟨g, hg, rfl⟩ d hd
      have hdg : d = g := Finset.mem_singleton.mp (MvPolynomial.support_monomial_subset hd)
      rw [hdg]
      exact ⟨g, hg, le_rfl⟩
    exact hle hf
  · intro hf
    rw [← MvPolynomial.support_sum_monomial_coeff f]
    refine Ideal.sum_mem _ fun d hd => ?_
    obtain ⟨g, hg, hgd⟩ := hf d hd
    have hmul : MvPolynomial.monomial d (MvPolynomial.coeff d f) =
        MvPolynomial.monomial (d - g) (MvPolynomial.coeff d f) * MvPolynomial.monomial g (1 : k) := by
      rw [MvPolynomial.monomial_mul, mul_one, tsub_add_cancel_of_le hgd]
    rw [hmul]
    exact Ideal.mul_mem_left _ _ (Ideal.subset_span ⟨g, hg, rfl⟩)

lemma monomialIdeal_isHomogeneous {k : Type*} [Field k] {n : Nat} (G : Set (Fin n →₀ Nat)) :
    IsHomogeneousIdeal (monomialIdeal (k := k) G) := by
  intro f hf j
  rw [mem_monomialIdeal_iff] at hf ⊢
  intro d hd
  rw [MvPolynomial.support_homogeneousComponent, Finset.mem_filter] at hd
  exact hf d hd.1

lemma hilbertFunction_monomialIdeal {k : Type*} [Field k] {n : Nat}
    (G : Set (Fin n →₀ Nat)) (j : Nat) :
    let B : Set (Fin n →₀ Nat) := { d | d.degree = j ∧ ¬ ∃ g ∈ G, g ≤ d }
    ∃ (hB : B.Finite),
      hilbertFunction (monomialIdeal (k := k) G) j = @Fintype.card B hB.fintype := by
  intro B
  have hB : B.Finite :=
    (Finsupp.finite_of_nat_weight_eq (1 : Fin n → Nat) (fun _ => one_ne_zero) j).subset
      (fun d hd => by
        change Finsupp.weight (1 : Fin n → Nat) d = j
        rw [Pi.one_def, ← Finsupp.degree_eq_weight_one]
        exact hd.1)
  refine ⟨hB, ?_⟩
  letI : Fintype B := hB.fintype
  let Φ : MvPolynomial.homogeneousSubmodule (Fin n) k j →ₗ[k] (B → k) :=
    { toFun := fun f d => MvPolynomial.coeff d.1 f.1
      map_add' := fun f g => by ext d; simp
      map_smul' := fun r f => by ext d; simp }
  have hker : LinearMap.ker Φ = idealDegreePart (monomialIdeal (k := k) G) j := by
    ext f
    rw [LinearMap.mem_ker, idealDegreePart, Submodule.mem_comap, Submodule.coe_subtype]
    change _ ↔ f.1 ∈ monomialIdeal (k := k) G
    rw [mem_monomialIdeal_iff]
    constructor
    · intro hf d hd
      by_contra hno
      have hd_deg : d.degree = j := by
        have hhd := f.2 (MvPolynomial.mem_support_iff.mp hd)
        rw [Finsupp.degree_eq_weight_one, ← Pi.one_def]
        exact hhd
      have h0 : MvPolynomial.coeff d f.1 = 0 := congr_fun hf ⟨d, hd_deg, hno⟩
      exact MvPolynomial.mem_support_iff.mp hd h0
    · intro hf
      ext ⟨d, hd_deg, hd_no⟩
      change MvPolynomial.coeff d f.1 = 0
      by_contra hne
      exact hd_no (hf d (MvPolynomial.mem_support_iff.mpr hne))
  have hsurj : Function.Surjective Φ := by
    intro v
    let p : MvPolynomial (Fin n) k := ∑ d : B, MvPolynomial.monomial d.1 (v d)
    have hp : p ∈ MvPolynomial.homogeneousSubmodule (Fin n) k j :=
      Submodule.sum_mem _ fun d _ => MvPolynomial.isHomogeneous_monomial (v d) d.2.1
    refine ⟨⟨p, hp⟩, ?_⟩
    ext d
    change MvPolynomial.coeff d.1 (∑ e : B, MvPolynomial.monomial e.1 (v e)) = v d
    rw [MvPolynomial.coeff_sum]
    simp [MvPolynomial.coeff_monomial, Subtype.coe_inj]
  have heq : ((MvPolynomial.homogeneousSubmodule (Fin n) k j) ⧸
      idealDegreePart (monomialIdeal (k := k) G) j) ≃ₗ[k] (B → k) :=
    (Submodule.quotEquivOfEq _ _ hker.symm).trans (Φ.quotKerEquivOfSurjective hsurj)
  rw [hilbertFunction, heq.finrank_eq, Module.finrank_fintype_fun_eq_card]

lemma two_var_finsupp_ext {n : Nat} (d : Fin n →₀ Nat) (i₀ i₁ : Fin n)
    (hi₀ : i₀.1 = 0) (hi₁ : i₁.1 = 1) (a b : Nat)
    (ha : d i₀ = a) (hb : d i₁ = b)
    (hrest : ∀ i : Fin n, 2 ≤ i.1 → d i = 0) :
    d = Finsupp.single i₀ a + Finsupp.single i₁ b := by
  ext i
  rcases Nat.lt_trichotomy i.1 1 with hi0 | hi1 | hi2
  · have hi : i = i₀ := Fin.ext (by omega)
    rw [hi]
    have h01 : i₀ ≠ i₁ := Fin.ne_of_val_ne (by omega)
    simp [ha, h01]
  · have hi : i = i₁ := Fin.ext (by omega)
    rw [hi]
    have h01 : i₀ ≠ i₁ := Fin.ne_of_val_ne (by omega)
    simp [hb, h01.symm]
  · have hge2 : 2 ≤ i.1 := by omega
    have hne0 : i₀ ≠ i := Fin.ne_of_val_ne (by omega)
    have hne1 : i₁ ≠ i := Fin.ne_of_val_ne (by omega)
    simp [hne0, hne1, hrest i hge2]

end MonomialIdeals

end OMA.P_mo_499106

theorem OMA.solution : type_of% @OMA.S_mo_499106.main := by
  intro k _
  refine ⟨?_, ?_, ?_, ?_⟩
  · -- Part 1
    intro _ n I c hn hc hHom hSat hConst
    obtain ⟨L, hL, hLreg⟩ := OMA.P_mo_499106.exists_regular_linearForm I hSat
    have hmono : ∀ j : Nat, hilbertFunction I j ≤ hilbertFunction I (j + 1) :=
      OMA.P_mo_499106.hilbertFunction_mono_step I L hL hLreg
    have hstab : ∀ j : Nat, hilbertFunction I j = hilbertFunction I (j + 1) →
        ∀ m ≥ j, hilbertFunction I m = hilbertFunction I j := by
      intro j heq m hm
      obtain ⟨d, rfl⟩ := Nat.exists_eq_add_of_le hm
      induction d with
      | zero => simp
      | succ d ih =>
        have hstep : hilbertFunction I (j + d) = hilbertFunction I (j + d + 1) := by
          clear ih hm
          induction d with
          | zero => simpa using heq
          | succ d ihd =>
            exact OMA.P_mo_499106.hilbertFunction_succ_eq_of_eq I L hL hLreg (j + d) ihd
        rw [← add_assoc, ← hstep, ih (Nat.le_add_right j d)]
    refine ⟨hmono, hstab, ?_⟩
    rcases hConst with ⟨j₀, hj₀⟩
    have h1 : (1 : MvPolynomial (Fin n) k) ∉ I := by
      intro h1I
      have htop : I = ⊤ := (Ideal.eq_top_iff_one I).mpr h1I
      have hzero : hilbertFunction I j₀ = 0 := by
        have hsub : idealDegreePart I j₀ = ⊤ := by
          rw [Submodule.eq_top_iff']
          intro x
          rw [idealDegreePart, Submodule.mem_comap, htop]
          trivial
        have : Subsingleton ((MvPolynomial.homogeneousSubmodule (Fin n) k j₀) ⧸
            idealDegreePart I j₀) := Submodule.Quotient.subsingleton_iff.mpr hsub
        rw [hilbertFunction, Module.finrank_eq_zero_of_subsingleton]
      have hc0 : c = 0 := (hj₀ j₀ le_rfl).symm.trans hzero
      omega
    have h0 : hilbertFunction I 0 = 1 := OMA.P_mo_499106.hilbertFunction_zero_eq_one I h1
    have hle_c : ∀ t : Nat, hilbertFunction I t ≤ c := by
      intro t
      have hmono_le : ∀ a b : Nat, a ≤ b → hilbertFunction I a ≤ hilbertFunction I b := by
        intro a b hab
        obtain ⟨d, rfl⟩ := Nat.exists_eq_add_of_le hab
        induction d with
        | zero => simp
        | succ d ih =>
          exact (ih (Nat.le_add_right a d)).trans (hmono (a + d))
      calc hilbertFunction I t ≤ hilbertFunction I (max t j₀) := hmono_le t _ (le_max_left _ _)
        _ = c := hj₀ _ (le_max_right _ _)
    have hlower : ∀ t : Nat, min c (t + 1) ≤ hilbertFunction I t := by
      intro t
      induction t with
      | zero =>
        rw [h0]
        omega
      | succ t ih =>
        by_cases hlt : hilbertFunction I t < c
        · have hneq : hilbertFunction I t ≠ hilbertFunction I (t + 1) := by
            intro heq
            have hc_eq : c = hilbertFunction I t := by
              calc c = hilbertFunction I (max t j₀) := (hj₀ _ (le_max_right _ _)).symm
                _ = hilbertFunction I t := hstab t heq _ (le_max_left _ _)
            omega
          have hsucc : hilbertFunction I t + 1 ≤ hilbertFunction I (t + 1) :=
            Nat.lt_of_le_of_ne (hmono t) hneq
          omega
        · have hle : c ≤ hilbertFunction I t := Nat.le_of_not_lt hlt
          have hle1 : c ≤ hilbertFunction I (t + 1) := hle.trans (hmono t)
          omega
    intro j hj
    have h1' : c ≤ hilbertFunction I j := by
      have := hlower j
      omega
    exact le_antisymm (hle_c j) h1'
  · -- Part 2
    intro n c hn hc
    let i₀ : Fin n := ⟨0, by omega⟩
    let i₁ : Fin n := ⟨1, by omega⟩
    let G : Set (Fin n →₀ Nat) :=
      { g | g = Finsupp.single i₁ c ∨ ∃ i : Fin n, 2 ≤ i.1 ∧ g = Finsupp.single i 1 }
    let I := OMA.P_mo_499106.monomialIdeal (k := k) G
    have hmem : ∀ d : Fin n →₀ Nat,
        (∃ g ∈ G, g ≤ d) ↔ (c ≤ d i₁ ∨ ∃ i : Fin n, 2 ≤ i.1 ∧ 1 ≤ d i) := by
      intro d
      constructor
      · rintro ⟨g, rfl | ⟨i, hi, rfl⟩, hgd⟩
        · left; simpa using hgd i₁
        · right; exact ⟨i, hi, by simpa using hgd i⟩
      · rintro (hc1 | ⟨i, hi, hi1⟩)
        · refine ⟨Finsupp.single i₁ c, Or.inl rfl, ?_⟩
          intro a
          by_cases ha : a = i₁
          · subst ha; simpa
          · simp [ha]
        · refine ⟨Finsupp.single i 1, Or.inr ⟨i, hi, rfl⟩, ?_⟩
          intro a
          by_cases ha : a = i
          · subst ha; simpa
          · simp [ha]
    have hSat : IsSaturated I := by
      intro f hf
      obtain ⟨N, hN⟩ := hf i₀
      rw [OMA.P_mo_499106.mem_monomialIdeal_iff] at hN ⊢
      intro d hd
      have hdN : Finsupp.single i₀ N + d ∈ (MvPolynomial.X i₀ ^ N * f).support := by
        rw [MvPolynomial.mem_support_iff, MvPolynomial.X_pow_eq_monomial,
          MvPolynomial.coeff_monomial_mul, one_mul]
        exact MvPolynomial.mem_support_iff.mp hd
      obtain ⟨g, hg, hgd⟩ := hN _ hdN
      have hg' : ∃ g ∈ G, g ≤ Finsupp.single i₀ N + d := ⟨g, hg, hgd⟩
      rw [hmem] at hg' ⊢
      rcases hg' with h1 | ⟨i, hi, hi1⟩
      · left
        have h01 : i₀ ≠ i₁ := Fin.ne_of_val_ne (by simp [i₀, i₁])
        simpa [h01] using h1
      · right
        have h0i : i₀ ≠ i := fun h => by subst h; simp [i₀] at hi
        refine ⟨i, hi, ?_⟩
        simpa [h0i] using hi1
    have hHF : ∀ j : Nat, hilbertFunction I j = min (j + 1) c := by
      intro j
      obtain ⟨hB, hcard⟩ := OMA.P_mo_499106.hilbertFunction_monomialIdeal (k := k) G j
      rw [hcard]
      let : Fintype { d : Fin n →₀ Nat | d.degree = j ∧ ¬ ∃ g ∈ G, g ≤ d } := hB.fintype
      have e : { d : Fin n →₀ Nat | d.degree = j ∧ ¬ ∃ g ∈ G, g ≤ d } ≃ Fin (min (j + 1) c) :=
        { toFun := fun d => ⟨d.1 i₁, by
            have hnot : ¬ (c ≤ d.1 i₁ ∨ ∃ i : Fin n, 2 ≤ i.1 ∧ 1 ≤ d.1 i) := by
              rw [← hmem]
              exact d.2.2
            have hc_lt : d.1 i₁ < c := by omega
            have hdeg : d.1 i₁ ≤ j := (Finsupp.le_degree i₁ d.1).trans_eq d.2.1
            omega⟩
          invFun := fun a => ⟨Finsupp.single i₀ (j - a.1) + Finsupp.single i₁ a.1, by
            refine ⟨?_, ?_⟩
            · simp only [map_add, Finsupp.degree_single]
              omega
            · rw [hmem]
              have h01 : i₀ ≠ i₁ := Fin.ne_of_val_ne (by simp [i₀, i₁])
              push Not
              refine ⟨by simp [h01]; omega, ?_⟩
              intro i hi
              have h0i : i₀ ≠ i := fun h => by subst h; simp [i₀] at hi
              have h1i : i₁ ≠ i := fun h => by subst h; simp [i₁] at hi
              simp [h0i, h1i]⟩
          left_inv := fun d => by
            ext1
            have hnot : ¬ (c ≤ d.1 i₁ ∨ ∃ i : Fin n, 2 ≤ i.1 ∧ 1 ≤ d.1 i) := by
              rw [← hmem]
              exact d.2.2
            have hrest : ∀ i : Fin n, 2 ≤ i.1 → d.1 i = 0 := by
              intro i hi
              by_contra hne
              apply hnot
              right
              exact ⟨i, hi, Nat.pos_of_ne_zero hne⟩
            have hsum : d.1 i₀ + d.1 i₁ = j := by
              have hdeg : d.1.degree = j := d.2.1
              rw [Finsupp.degree_eq_sum] at hdeg
              have hsub : ({i₀, i₁} : Finset (Fin n)) ⊆ Finset.univ := Finset.subset_univ _
              rw [← Finset.sum_sdiff hsub] at hdeg
              have hsdiff : ∑ i ∈ Finset.univ \ {i₀, i₁}, d.1 i = 0 := by
                refine Finset.sum_eq_zero fun i hi => ?_
                rw [Finset.mem_sdiff, Finset.mem_insert, Finset.mem_singleton, not_or] at hi
                have hne0 : i.1 ≠ 0 := fun h => hi.2.1 (Fin.ext h)
                have hne1 : i.1 ≠ 1 := fun h => hi.2.2 (Fin.ext h)
                exact hrest i (by omega)
              have h01 : i₀ ≠ i₁ := Fin.ne_of_val_ne (by simp [i₀, i₁])
              rw [hsdiff, zero_add, Finset.sum_pair h01] at hdeg
              exact hdeg
            have hi0 : d.1 i₀ = j - d.1 i₁ := by omega
            exact (OMA.P_mo_499106.two_var_finsupp_ext d.1 i₀ i₁ rfl rfl (j - d.1 i₁) (d.1 i₁)
              hi0 rfl hrest).symm
          right_inv := fun a => by
            ext1
            have h01 : i₀ ≠ i₁ := Fin.ne_of_val_ne (by simp [i₀, i₁])
            simp [h01] }
      rw [Fintype.card_congr e, Fintype.card_fin]
    refine ⟨I, OMA.P_mo_499106.monomialIdeal_isHomogeneous G, hSat, ⟨c - 1, ?_⟩, ?_, ?_⟩
    · intro j hj
      rw [hHF j]
      omega
    · intro j hj
      rw [hHF j]
      omega
    · intro j hj
      rw [hHF j]
      omega
  · -- Part 3
    intro n d hn hd
    let G : Set (Fin n →₀ Nat) := { g | ∃ i : Fin n, g = Finsupp.single i d }
    let I := OMA.P_mo_499106.monomialIdeal (k := k) G
    have hmem : ∀ e : Fin n →₀ Nat, (∃ g ∈ G, g ≤ e) ↔ ∃ i : Fin n, d ≤ e i := by
      intro e
      constructor
      · rintro ⟨g, ⟨i, rfl⟩, hge⟩
        exact ⟨i, by simpa using hge i⟩
      · rintro ⟨i, hi⟩
        refine ⟨Finsupp.single i d, ⟨i, rfl⟩, ?_⟩
        intro a
        by_cases ha : a = i
        · subst ha; simpa
        · simp [ha]
    have hdeg_gen : IsGeneratedInDegLe I d := by
      refine ⟨(fun g => MvPolynomial.monomial g (1 : k)) '' G, rfl, ?_⟩
      rintro - ⟨g, ⟨i, rfl⟩, rfl⟩
      refine ⟨d, le_rfl, MvPolynomial.isHomogeneous_monomial 1 (Finsupp.degree_single i d)⟩
    have htop : ∀ j > n * (d - 1), hilbertFunction I j = 0 := by
      intro j hj
      obtain ⟨hB, hcard⟩ := OMA.P_mo_499106.hilbertFunction_monomialIdeal (k := k) G j
      rw [hcard]
      let : Fintype { e : Fin n →₀ Nat | e.degree = j ∧ ¬ ∃ g ∈ G, g ≤ e } := hB.fintype
      have hemp : IsEmpty { e : Fin n →₀ Nat | e.degree = j ∧ ¬ ∃ g ∈ G, g ≤ e } := by
        refine ⟨fun e => ?_⟩
        have hnot : ∀ i : Fin n, e.1 i ≤ d - 1 := by
          intro i
          by_contra hgt
          apply e.2.2
          rw [hmem]
          exact ⟨i, by omega⟩
        have hsum : e.1.degree ≤ n * (d - 1) := by
          rw [Finsupp.degree_eq_sum]
          calc ∑ i : Fin n, e.1 i ≤ ∑ _i : Fin n, (d - 1) := Finset.sum_le_sum fun i _ => hnot i
            _ = n * (d - 1) := by simp
        have hdeg : e.1.degree = j := e.2.1
        omega
      exact Fintype.card_eq_zero
    refine ⟨I, OMA.P_mo_499106.monomialIdeal_isHomogeneous G, hdeg_gen,
      ⟨n * (d - 1) + 1, fun j hj => htop j (by omega)⟩, ?_, htop⟩
    obtain ⟨hB, hcard⟩ := OMA.P_mo_499106.hilbertFunction_monomialIdeal (k := k) G (n * (d - 1))
    rw [hcard]
    let : Fintype { e : Fin n →₀ Nat | e.degree = n * (d - 1) ∧ ¬ ∃ g ∈ G, g ≤ e } := hB.fintype
    let e₀ : Fin n →₀ Nat := Finsupp.equivFunOnFinite.symm (fun _ => d - 1)
    have he₀_deg : e₀.degree = n * (d - 1) := by
      rw [Finsupp.degree_eq_sum]
      simp [e₀]
    have he₀_not : ¬ ∃ g ∈ G, g ≤ e₀ := by
      rw [hmem]
      rintro ⟨i, hi⟩
      simp [e₀] at hi
      omega
    have huniq : { e : Fin n →₀ Nat | e.degree = n * (d - 1) ∧ ¬ ∃ g ∈ G, g ≤ e } ≃ Unit :=
      { toFun := fun _ => ()
        invFun := fun _ => ⟨e₀, he₀_deg, he₀_not⟩
        left_inv := fun e => by
          ext i
          have hnot : ∀ i' : Fin n, e.1 i' ≤ d - 1 := by
            intro i'
            by_contra hgt
            apply e.2.2
            rw [hmem]
            exact ⟨i', by omega⟩
          have hdiff : ∑ i' : Fin n, (d - 1 - e.1 i') = 0 := by
            have hsum : ∑ i' : Fin n, e.1 i' = n * (d - 1) := by
              rw [← Finsupp.degree_eq_sum]
              exact e.2.1
            have hsum_le : ∑ i' : Fin n, (d - 1 - e.1 i' + e.1 i') = n * (d - 1) := by
              calc ∑ i' : Fin n, (d - 1 - e.1 i' + e.1 i')
                  = ∑ i' : Fin n, (d - 1) := Finset.sum_congr rfl fun i' _ => tsub_add_cancel_of_le (hnot i')
                _ = n * (d - 1) := by simp
            rw [Finset.sum_add_distrib, hsum] at hsum_le
            omega
          have hi0 : d - 1 - e.1 i = 0 := Finset.sum_eq_zero_iff.mp hdiff i (Finset.mem_univ i)
          have hle : e.1 i ≤ d - 1 := hnot i
          change e₀ i = e.1 i
          simp [e₀]
          omega
        right_inv := fun u => rfl }
    rw [Fintype.card_congr huniq, Fintype.card_unit]
  · -- Part 4
    intro n c M hn hc
    let i₀ : Fin n := ⟨0, by omega⟩
    let i₁ : Fin n := ⟨1, by omega⟩
    let G : Set (Fin n →₀ Nat) :=
      { g | g = Finsupp.single i₀ (M + 1) + Finsupp.single i₁ c ∨
            g = Finsupp.single i₁ (c + 1) ∨
            ∃ i : Fin n, 2 ≤ i.1 ∧ g = Finsupp.single i 1 }
    let I := OMA.P_mo_499106.monomialIdeal (k := k) G
    have h01 : i₀ ≠ i₁ := Fin.ne_of_val_ne (by simp [i₀, i₁])
    have hmem : ∀ e : Fin n →₀ Nat,
        (∃ g ∈ G, g ≤ e) ↔
          ((M + 1 ≤ e i₀ ∧ c ≤ e i₁) ∨ c + 1 ≤ e i₁ ∨ ∃ i : Fin n, 2 ≤ i.1 ∧ 1 ≤ e i) := by
      intro e
      constructor
      · rintro ⟨g, rfl | rfl | ⟨i, hi, rfl⟩, hge⟩
        · left
          refine ⟨?_, ?_⟩
          · simpa [h01] using hge i₀
          · simpa [h01.symm] using hge i₁
        · right; left; simpa using hge i₁
        · right; right; exact ⟨i, hi, by simpa using hge i⟩
      · rintro (⟨hM, hc1⟩ | hc2 | ⟨i, hi, hi1⟩)
        · refine ⟨Finsupp.single i₀ (M + 1) + Finsupp.single i₁ c, Or.inl rfl, ?_⟩
          intro a
          by_cases ha0 : a = i₀
          · subst ha0; simpa [h01] using hM
          · by_cases ha1 : a = i₁
            · subst ha1; simpa [h01.symm] using hc1
            · simp [ha0, ha1]
        · refine ⟨Finsupp.single i₁ (c + 1), Or.inr (Or.inl rfl), ?_⟩
          intro a
          by_cases ha1 : a = i₁
          · subst ha1; simpa
          · simp [ha1]
        · refine ⟨Finsupp.single i 1, Or.inr (Or.inr ⟨i, hi, rfl⟩), ?_⟩
          intro a
          by_cases ha : a = i
          · subst ha; simpa
          · simp [ha]
    have htail : ∀ j ≥ c + M + 1, hilbertFunction I j = c := by
      intro j hj
      obtain ⟨hB, hcard⟩ := OMA.P_mo_499106.hilbertFunction_monomialIdeal (k := k) G j
      rw [hcard]
      let : Fintype { e : Fin n →₀ Nat | e.degree = j ∧ ¬ ∃ g ∈ G, g ≤ e } := hB.fintype
      have e : { e : Fin n →₀ Nat | e.degree = j ∧ ¬ ∃ g ∈ G, g ≤ e } ≃ Fin c :=
        { toFun := fun x => ⟨x.1 i₁, by
            have hnot : ¬ ((M + 1 ≤ x.1 i₀ ∧ c ≤ x.1 i₁) ∨ c + 1 ≤ x.1 i₁ ∨
                ∃ i : Fin n, 2 ≤ i.1 ∧ 1 ≤ x.1 i) := by
              rw [← hmem]
              exact x.2.2
            have hrest : ∀ i : Fin n, 2 ≤ i.1 → x.1 i = 0 := by
              intro i hi
              by_contra hne
              apply hnot
              right; right
              exact ⟨i, hi, Nat.pos_of_ne_zero hne⟩
            have hsum : x.1 i₀ + x.1 i₁ = j := by
              have hdeg : x.1.degree = j := x.2.1
              rw [Finsupp.degree_eq_sum] at hdeg
              have hsub : ({i₀, i₁} : Finset (Fin n)) ⊆ Finset.univ := Finset.subset_univ _
              rw [← Finset.sum_sdiff hsub] at hdeg
              have hsdiff : ∑ i ∈ Finset.univ \ {i₀, i₁}, x.1 i = 0 := by
                refine Finset.sum_eq_zero fun i hi => ?_
                rw [Finset.mem_sdiff, Finset.mem_insert, Finset.mem_singleton, not_or] at hi
                have hne0 : i.1 ≠ 0 := fun h => hi.2.1 (Fin.ext h)
                have hne1 : i.1 ≠ 1 := fun h => hi.2.2 (Fin.ext h)
                exact hrest i (by omega)
              rw [hsdiff, zero_add, Finset.sum_pair h01] at hdeg
              exact hdeg
            omega⟩
          invFun := fun a => ⟨Finsupp.single i₀ (j - a.1) + Finsupp.single i₁ a.1, by
            refine ⟨?_, ?_⟩
            · simp only [map_add, Finsupp.degree_single]
              omega
            · rw [hmem]
              push Not
              refine ⟨?_, ?_, ?_⟩
              · intro _
                simp [h01.symm]
              · simp [h01]
              · intro i hi
                have h0i : i₀ ≠ i := fun h => by subst h; simp [i₀] at hi
                have h1i : i₁ ≠ i := fun h => by subst h; simp [i₁] at hi
                simp [h0i, h1i]⟩
          left_inv := fun x => by
            ext1
            have hnot : ¬ ((M + 1 ≤ x.1 i₀ ∧ c ≤ x.1 i₁) ∨ c + 1 ≤ x.1 i₁ ∨
                ∃ i : Fin n, 2 ≤ i.1 ∧ 1 ≤ x.1 i) := by
              rw [← hmem]
              exact x.2.2
            have hrest : ∀ i : Fin n, 2 ≤ i.1 → x.1 i = 0 := by
              intro i hi
              by_contra hne
              apply hnot
              right; right
              exact ⟨i, hi, Nat.pos_of_ne_zero hne⟩
            have hsum : x.1 i₀ + x.1 i₁ = j := by
              have hdeg : x.1.degree = j := x.2.1
              rw [Finsupp.degree_eq_sum] at hdeg
              have hsub : ({i₀, i₁} : Finset (Fin n)) ⊆ Finset.univ := Finset.subset_univ _
              rw [← Finset.sum_sdiff hsub] at hdeg
              have hsdiff : ∑ i ∈ Finset.univ \ {i₀, i₁}, x.1 i = 0 := by
                refine Finset.sum_eq_zero fun i hi => ?_
                rw [Finset.mem_sdiff, Finset.mem_insert, Finset.mem_singleton, not_or] at hi
                have hne0 : i.1 ≠ 0 := fun h => hi.2.1 (Fin.ext h)
                have hne1 : i.1 ≠ 1 := fun h => hi.2.2 (Fin.ext h)
                exact hrest i (by omega)
              rw [hsdiff, zero_add, Finset.sum_pair h01] at hdeg
              exact hdeg
            exact (OMA.P_mo_499106.two_var_finsupp_ext x.1 i₀ i₁ rfl rfl (j - x.1 i₁) (x.1 i₁)
              (by omega) rfl hrest).symm
          right_inv := fun a => by
            ext1
            simp [h01] }
      rw [Fintype.card_congr e, Fintype.card_fin]
    refine ⟨I, OMA.P_mo_499106.monomialIdeal_isHomogeneous G,
      ⟨c + M + 1, htail⟩, ?_, htail⟩
    obtain ⟨hB, hcard⟩ := OMA.P_mo_499106.hilbertFunction_monomialIdeal (k := k) G (c + M)
    rw [hcard]
    let : Fintype { e : Fin n →₀ Nat | e.degree = c + M ∧ ¬ ∃ g ∈ G, g ≤ e } := hB.fintype
    have e : { e : Fin n →₀ Nat | e.degree = c + M ∧ ¬ ∃ g ∈ G, g ≤ e } ≃ Fin (c + 1) :=
      { toFun := fun x => ⟨x.1 i₁, by
          have hnot : ¬ ((M + 1 ≤ x.1 i₀ ∧ c ≤ x.1 i₁) ∨ c + 1 ≤ x.1 i₁ ∨
              ∃ i : Fin n, 2 ≤ i.1 ∧ 1 ≤ x.1 i) := by
            rw [← hmem]
            exact x.2.2
          omega⟩
        invFun := fun a => ⟨Finsupp.single i₀ (c + M - a.1) + Finsupp.single i₁ a.1, by
          refine ⟨?_, ?_⟩
          · simp only [map_add, Finsupp.degree_single]
            omega
          · rw [hmem]
            push Not
            refine ⟨?_, ?_, ?_⟩
            · intro hM
              simp [h01] at hM
              simp [h01.symm]
              omega
            · simp [h01]
              omega
            · intro i hi
              have h0i : i₀ ≠ i := fun h => by subst h; simp [i₀] at hi
              have h1i : i₁ ≠ i := fun h => by subst h; simp [i₁] at hi
              simp [h0i, h1i]⟩
        left_inv := fun x => by
          ext1
          have hnot : ¬ ((M + 1 ≤ x.1 i₀ ∧ c ≤ x.1 i₁) ∨ c + 1 ≤ x.1 i₁ ∨
              ∃ i : Fin n, 2 ≤ i.1 ∧ 1 ≤ x.1 i) := by
            rw [← hmem]
            exact x.2.2
          have hrest : ∀ i : Fin n, 2 ≤ i.1 → x.1 i = 0 := by
            intro i hi
            by_contra hne
            apply hnot
            right; right
            exact ⟨i, hi, Nat.pos_of_ne_zero hne⟩
          have hsum : x.1 i₀ + x.1 i₁ = c + M := by
            have hdeg : x.1.degree = c + M := x.2.1
            rw [Finsupp.degree_eq_sum] at hdeg
            have hsub : ({i₀, i₁} : Finset (Fin n)) ⊆ Finset.univ := Finset.subset_univ _
            rw [← Finset.sum_sdiff hsub] at hdeg
            have hsdiff : ∑ i ∈ Finset.univ \ {i₀, i₁}, x.1 i = 0 := by
              refine Finset.sum_eq_zero fun i hi => ?_
              rw [Finset.mem_sdiff, Finset.mem_insert, Finset.mem_singleton, not_or] at hi
              have hne0 : i.1 ≠ 0 := fun h => hi.2.1 (Fin.ext h)
              have hne1 : i.1 ≠ 1 := fun h => hi.2.2 (Fin.ext h)
              exact hrest i (by omega)
            rw [hsdiff, zero_add, Finset.sum_pair h01] at hdeg
            exact hdeg
          exact (OMA.P_mo_499106.two_var_finsupp_ext x.1 i₀ i₁ rfl rfl (c + M - x.1 i₁) (x.1 i₁)
            (by omega) rfl hrest).symm
        right_inv := fun a => by
          ext1
          simp [h01] }
    rw [Fintype.card_congr e, Fintype.card_fin]
