import OMAStatements.S_mo_334882
import Mathlib

namespace OMA.P_mo_334882

open AlgebraicGeometry CategoryTheory Limits MvPolynomial
open scoped DirectSum TensorProduct
open OMA.S_mo_334882

noncomputable section

local instance (R : Type*) [CommSemiring R] (σ : Type*) :
    GradedAlgebra (MvPolynomial.homogeneousSubmodule σ R) :=
  MvPolynomial.gradedAlgebra

/-! ### Part A: The local Artinian ℂ-algebra `Dualℂ = DualNumber ℂ` -/

abbrev Dualℂ : Type := DualNumber ℂ

def dualEps : Dualℂ := DualNumber.eps

def dualAug : Dualℂ →ₐ[ℂ] ℂ := TrivSqZeroExt.fstHom ℂ ℂ ℂ

private lemma dualℂ_isUnit_iff (a : Dualℂ) : IsUnit a ↔ a.fst ≠ 0 := by
  constructor
  · rintro ⟨u, rfl⟩ h
    have h1 : (u.val * u.inv).fst = (1 : Dualℂ).fst := congr_arg TrivSqZeroExt.fst u.val_inv
    rw [TrivSqZeroExt.fst_mul, TrivSqZeroExt.fst_one, h, zero_mul] at h1
    exact zero_ne_one h1
  · intro h
    refine isUnit_iff_exists_inv.mpr ⟨TrivSqZeroExt.inl a.fst⁻¹ -
      TrivSqZeroExt.inr (a.fst⁻¹ * a.fst⁻¹ * a.snd), ?_⟩
    apply TrivSqZeroExt.ext
    · simp [h]
    · simp only [TrivSqZeroExt.snd_mul, TrivSqZeroExt.snd_sub, TrivSqZeroExt.snd_inl,
        TrivSqZeroExt.snd_inr, TrivSqZeroExt.fst_sub, TrivSqZeroExt.fst_inl,
        TrivSqZeroExt.fst_inr, TrivSqZeroExt.snd_one, sub_zero, zero_sub,
        smul_eq_mul, MulOpposite.smul_eq_mul_unop, MulOpposite.unop_op]
      field_simp [h]
      ring

private instance instIsLocalRingDualℂ : IsLocalRing Dualℂ := by
  refine IsLocalRing.of_isUnit_or_isUnit_one_sub_self fun a => ?_
  by_cases h : a.fst = 0
  · right
    rw [dualℂ_isUnit_iff]
    simp [h]
  · left
    exact (dualℂ_isUnit_iff a).mpr h

private lemma dualAug_eq_zero_iff (a : Dualℂ) :
    dualAug a = 0 ↔ a ∈ IsLocalRing.maximalIdeal Dualℂ := by
  rw [IsLocalRing.mem_maximalIdeal, mem_nonunits_iff, dualℂ_isUnit_iff, not_not]
  rfl

private def dualℂLinearEquivProd : Dualℂ ≃ₗ[ℂ] ℂ × ℂ where
  toFun a := (a.fst, a.snd)
  invFun p := TrivSqZeroExt.inl p.1 + TrivSqZeroExt.inr p.2
  left_inv a := by apply TrivSqZeroExt.ext <;> simp
  right_inv p := by ext <;> simp
  map_add' _ _ := by ext <;> simp
  map_smul' _ _ := by ext <;> simp

private instance instModuleFiniteDualℂ : Module.Finite ℂ Dualℂ :=
  Module.Finite.equiv dualℂLinearEquivProd.symm

private instance instIsArtinianRingDualℂ : IsArtinianRing Dualℂ :=
  isArtinian_of_tower ℂ (inferInstance : IsArtinian ℂ Dualℂ)

/-! ### Part B: Graded homogeneous coordinate ring `QuotF R c = R[X, Y, Z] / (F_c)` -/

private def polyF (R : Type) [CommRing R] (c : R) : MvPolynomial (Fin 3) R :=
  X 1 ^ 2 * X 2 - X 0 ^ 3 + X 0 * X 2 ^ 2 + C c * X 2 ^ 3

private lemma polyF_isHomogeneous (R : Type) [CommRing R] (c : R) :
    (polyF R c).IsHomogeneous 3 := by
  unfold polyF
  have h0 : (X (0 : Fin 3) : MvPolynomial (Fin 3) R).IsHomogeneous 1 := isHomogeneous_X R 0
  have h1 : (X (1 : Fin 3) : MvPolynomial (Fin 3) R).IsHomogeneous 1 := isHomogeneous_X R 1
  have h2 : (X (2 : Fin 3) : MvPolynomial (Fin 3) R).IsHomogeneous 1 := isHomogeneous_X R 2
  have ht1 : (X (1 : Fin 3) ^ 2 * X 2 : MvPolynomial (Fin 3) R).IsHomogeneous 3 := by
    simpa using (h1.pow 2).mul h2
  have ht2 : (X (0 : Fin 3) ^ 3 : MvPolynomial (Fin 3) R).IsHomogeneous 3 := by
    simpa using h0.pow 3
  have ht3 : (X (0 : Fin 3) * X 2 ^ 2 : MvPolynomial (Fin 3) R).IsHomogeneous 3 := by
    simpa using h0.mul (h2.pow 2)
  have ht4 : (C c * X (2 : Fin 3) ^ 3 : MvPolynomial (Fin 3) R).IsHomogeneous 3 := by
    have h2p : (X (2 : Fin 3) ^ 3 : MvPolynomial (Fin 3) R).IsHomogeneous 3 := by
      simpa using h2.pow 3
    have hc : (C c : MvPolynomial (Fin 3) R).IsHomogeneous 0 := isHomogeneous_C (Fin 3) c
    simpa using hc.mul h2p
  exact ((ht1.sub ht2).add ht3).add ht4

private abbrev idealF (R : Type) [CommRing R] (c : R) : Ideal (MvPolynomial (Fin 3) R) :=
  Ideal.span {polyF R c}

private abbrev QuotF (R : Type) [CommRing R] (c : R) : Type :=
  MvPolynomial (Fin 3) R ⧸ idealF R c

private lemma idealF_isHomogeneous (R : Type) [CommRing R] (c : R) :
    (idealF R c).IsHomogeneous (MvPolynomial.homogeneousSubmodule (Fin 3) R) := by
  refine Ideal.homogeneous_span _ _ ?_
  rintro p rfl
  exact ⟨3, polyF_isHomogeneous R c⟩

private def gradF (R : Type) [CommRing R] (c : R) (n : ℕ) : Submodule R (QuotF R c) :=
  (MvPolynomial.homogeneousSubmodule (Fin 3) R n).map
    (Ideal.Quotient.mkₐ R (idealF R c)).toLinearMap

private instance instGradedMonoidGradF (R : Type) [CommRing R] (c : R) :
    SetLike.GradedMonoid (gradF R c) where
  one_mem := ⟨1, MvPolynomial.isHomogeneous_one (Fin 3) R,
    (Ideal.Quotient.mk (idealF R c)).map_one⟩
  mul_mem i j _ _ := by
    rintro ⟨p, hp, rfl⟩ ⟨q, hq, rfl⟩
    exact ⟨p * q, hp.mul hq, (Ideal.Quotient.mk (idealF R c)).map_mul p q⟩

private lemma proj_mem_idealF (R : Type) [CommRing R] (c : R) {p : MvPolynomial (Fin 3) R}
    (hp : p ∈ idealF R c) (n : ℕ) :
    ((DirectSum.decompose (MvPolynomial.homogeneousSubmodule (Fin 3) R) p n :
      MvPolynomial.homogeneousSubmodule (Fin 3) R n) : MvPolynomial (Fin 3) R) ∈ idealF R c := by
  have h := idealF_isHomogeneous R c n hp
  simpa [GradedRing.proj_apply] using h

private def decomposeAux (R : Type) [CommRing R] (c : R) :
    MvPolynomial (Fin 3) R →+ ⨁ n, gradF R c n :=
  (DirectSum.map fun n =>
    { toFun := fun x => ⟨Ideal.Quotient.mk (idealF R c) x.1, ⟨x.1, x.2, rfl⟩⟩
      map_zero' := by ext; exact map_zero _
      map_add' := fun x y => by ext; exact map_add _ x.1 y.1 }).comp
    (DirectSum.decomposeAddEquiv (MvPolynomial.homogeneousSubmodule (Fin 3) R)).toAddMonoidHom

private lemma decomposeAux_eq_zero_of_mem (R : Type) [CommRing R] (c : R)
    {p : MvPolynomial (Fin 3) R} (hp : p ∈ idealF R c) :
    decomposeAux R c p = 0 := by
  ext n
  simp only [decomposeAux, AddMonoidHom.coe_comp, Function.comp_apply,
    DirectSum.map_apply, DirectSum.zero_apply]
  change Ideal.Quotient.mk (idealF R c) _ = 0
  rw [Ideal.Quotient.eq_zero_iff_mem]
  exact proj_mem_idealF R c hp n

private def decomposeQuot (R : Type) [CommRing R] (c : R) :
    QuotF R c →+ ⨁ n, gradF R c n :=
  QuotientAddGroup.lift (idealF R c).toAddSubgroup (decomposeAux R c) fun _ hp =>
    decomposeAux_eq_zero_of_mem R c hp

private instance instDecompositionGradF (R : Type) [CommRing R] (c : R) :
    DirectSum.Decomposition (gradF R c) where
  decompose' := decomposeQuot R c
  left_inv x := by
    refine Quotient.inductionOn' x fun p => ?_
    change DirectSum.coeAddMonoidHom (gradF R c) (decomposeAux R c p) =
      Ideal.Quotient.mk (idealF R c) p
    have hcomp :
        (DirectSum.coeAddMonoidHom (gradF R c)).comp (decomposeAux R c) =
          (Ideal.Quotient.mk (idealF R c)).toAddMonoidHom := by
      ext m r
      have h1 : (monomial m r : MvPolynomial (Fin 3) R) ∈
          MvPolynomial.homogeneousSubmodule (Fin 3) R m.degree :=
        MvPolynomial.isHomogeneous_monomial (d := m) r rfl
      simp only [AddMonoidHom.coe_comp, Function.comp_apply, decomposeAux,
        RingHom.toAddMonoidHom_eq_coe]
      change DirectSum.coeAddMonoidHom (gradF R c)
        (DirectSum.map _ (DirectSum.decompose (MvPolynomial.homogeneousSubmodule (Fin 3) R)
          (monomial m r))) = _
      rw [DirectSum.decompose_of_mem _ h1, DirectSum.map_of, DirectSum.coeAddMonoidHom_of]
      rfl
    exact DFunLike.congr_fun hcomp p
  right_inv y := by
    refine DirectSum.induction_on y ?_ ?_ ?_
    · exact map_zero _
    · rintro n ⟨_, ⟨p, hp, rfl⟩⟩
      rw [DirectSum.coeAddMonoidHom_of]
      change decomposeAux R c p = DirectSum.of (fun i => gradF R c i) n _
      simp only [decomposeAux, AddMonoidHom.coe_comp, Function.comp_apply]
      change DirectSum.map _
        (DirectSum.decompose (MvPolynomial.homogeneousSubmodule (Fin 3) R) p) = _
      rw [DirectSum.decompose_of_mem _ hp, DirectSum.map_of]
      rfl
    · intro x y hx hy
      rw [map_add, map_add, hx, hy]

private instance instGradedRingGradF (R : Type) [CommRing R] (c : R) :
    GradedRing (gradF R c) where

private lemma weight_one_eq_sum (d : Fin 3 →₀ ℕ) :
    Finsupp.weight (1 : Fin 3 → ℕ) d = d 0 + d 1 + d 2 := by
  simp [Finsupp.weight_apply, Finsupp.sum_fintype, Fin.sum_univ_three]

private lemma C_mem_idealF_iff (R : Type) [CommRing R] (c : R) (r : R) :
    (C r : MvPolynomial (Fin 3) R) ∈ idealF R c ↔ r = 0 := by
  constructor
  · intro hr
    rw [Ideal.mem_span_singleton] at hr
    rcases hr with ⟨q, hq⟩
    have hcoeff := congr_arg (MvPolynomial.coeff 0) hq
    rw [MvPolynomial.coeff_C, if_pos rfl] at hcoeff
    have hmul0 : MvPolynomial.coeff 0 (polyF R c * q) = 0 := by
      rw [MvPolynomial.coeff_mul]
      refine Finset.sum_eq_zero fun x hx => ?_
      have hx0 : x = (0, 0) := by simpa using hx
      have hx1 : x.1 = 0 := congr_arg Prod.fst hx0
      by_cases hc : MvPolynomial.coeff x.1 (polyF R c) = 0
      · simp [hc]
      · have hd : Finsupp.weight (1 : Fin 3 → ℕ) x.1 = 3 := polyF_isHomogeneous R c hc
        rw [hx1, map_zero] at hd
        omega
    rw [hmul0] at hcoeff
    exact hcoeff
  · rintro rfl
    simp

private def degZeroHom (R : Type) [CommRing R] (c : R) : R →+* gradF R c 0 where
  toFun r := ⟨Ideal.Quotient.mk (idealF R c) (C r),
    ⟨C r, (mem_homogeneousSubmodule 0 (C r)).mpr (isHomogeneous_C (Fin 3) r), rfl⟩⟩
  map_one' := by ext; change Ideal.Quotient.mk (idealF R c) (C 1) = 1; rw [map_one, map_one]
  map_mul' a b := by
    ext; change Ideal.Quotient.mk (idealF R c) (C (a * b)) = _
    rw [map_mul, map_mul]; rfl
  map_zero' := by ext; change Ideal.Quotient.mk (idealF R c) (C 0) = 0; rw [map_zero, map_zero]
  map_add' a b := by
    ext; change Ideal.Quotient.mk (idealF R c) (C (a + b)) = _
    rw [map_add, map_add]; rfl

private def degZeroEquiv (R : Type) [CommRing R] (c : R) :
    R ≃+* gradF R c 0 :=
  RingEquiv.ofBijective (degZeroHom R c)
    ⟨fun a b h => by
      have h' : Ideal.Quotient.mk (idealF R c) (C a - C b) = 0 := by
        rw [map_sub, sub_eq_zero]
        simpa [degZeroHom] using congr_arg Subtype.val h
      rw [← map_sub, Ideal.Quotient.eq_zero_iff_mem, C_mem_idealF_iff] at h'
      exact sub_eq_zero.mp h',
     fun ⟨_, ⟨p, hp, rfl⟩⟩ => by
      refine ⟨MvPolynomial.coeff 0 p, ?_⟩
      ext
      have hp0 : p = C (MvPolynomial.coeff 0 p) := by
        ext d
        by_cases hd : d = 0
        · subst hd; simp
        · rw [MvPolynomial.coeff_C, if_neg (Ne.symm hd)]
          by_contra hne
          have hdeg : Finsupp.weight (1 : Fin 3 → ℕ) d = 0 := hp hne
          rw [weight_one_eq_sum] at hdeg
          apply hd
          ext i
          fin_cases i <;> simp <;> omega
      simpa [degZeroHom] using congr_arg (Ideal.Quotient.mk (idealF R c)) hp0.symm⟩

private lemma finiteType_quotF (R : Type) [CommRing R] (c : R) :
    Algebra.FiniteType (gradF R c 0) (QuotF R c) := by
  classical
  refine ⟨⟨{Ideal.Quotient.mk (idealF R c) (X 0),
    Ideal.Quotient.mk (idealF R c) (X 1),
    Ideal.Quotient.mk (idealF R c) (X 2)}, ?_⟩⟩
  rw [eq_top_iff]
  rintro x -
  refine Quotient.inductionOn' x fun p => ?_
  refine MvPolynomial.induction_on (motive := fun q => Ideal.Quotient.mk (idealF R c) q ∈
    (Algebra.adjoin (gradF R c 0) _ : Subalgebra (gradF R c 0) (QuotF R c))) p ?_ ?_ ?_
  · intro r
    exact Subalgebra.algebraMap_mem _ (degZeroHom R c r)
  · intro p q hp hq
    rw [map_add]
    exact add_mem hp hq
  · intro p i hp
    rw [map_mul]
    refine mul_mem hp (Algebra.subset_adjoin ?_)
    fin_cases i <;> simp

/-! ### Part C: Affine charts `R0`, `R1`, and 2-chart open cover of `Proj (gradF R c)` -/

private def polyG0 (R : Type) [CommRing R] (c : R) : MvPolynomial (Fin 2) R :=
  X 1 ^ 2 - X 0 ^ 3 + X 0 + C c

private def polyG1 (R : Type) [CommRing R] (c : R) : MvPolynomial (Fin 2) R :=
  X 1 - X 0 ^ 3 + X 0 * X 1 ^ 2 + C c * X 1 ^ 3

private abbrev R0 (R : Type) [CommRing R] (c : R) : Type :=
  MvPolynomial (Fin 2) R ⧸ Ideal.span {polyG0 R c}

private abbrev R1 (R : Type) [CommRing R] (c : R) : Type :=
  MvPolynomial (Fin 2) R ⧸ Ideal.span {polyG1 R c}

private def xBar (R : Type) [CommRing R] (c : R) : QuotF R c :=
  Ideal.Quotient.mk (idealF R c) (X 0)

private def yBar (R : Type) [CommRing R] (c : R) : QuotF R c :=
  Ideal.Quotient.mk (idealF R c) (X 1)

private def zBar (R : Type) [CommRing R] (c : R) : QuotF R c :=
  Ideal.Quotient.mk (idealF R c) (X 2)

private lemma xBar_mem (R : Type) [CommRing R] (c : R) : xBar R c ∈ gradF R c 1 :=
  ⟨X 0, isHomogeneous_X R 0, rfl⟩

private lemma yBar_mem (R : Type) [CommRing R] (c : R) : yBar R c ∈ gradF R c 1 :=
  ⟨X 1, isHomogeneous_X R 1, rfl⟩

private lemma zBar_mem (R : Type) [CommRing R] (c : R) : zBar R c ∈ gradF R c 1 :=
  ⟨X 2, isHomogeneous_X R 2, rfl⟩

private lemma proj_mem_basicOpen_z_or_y (R : Type) [CommRing R] (c : R)
    (x : Proj (gradF R c)) :
    x ∈ Proj.basicOpen (gradF R c) (zBar R c) ∨
      x ∈ Proj.basicOpen (gradF R c) (yBar R c) := by
  by_contra h
  rw [not_or, Proj.mem_basicOpen, Proj.mem_basicOpen, not_not, not_not] at h
  rcases h with ⟨hz, hy⟩
  have hrel : xBar R c ^ 3 = yBar R c ^ 2 * zBar R c + xBar R c * zBar R c ^ 2 +
      Ideal.Quotient.mk (idealF R c) (C c) * zBar R c ^ 3 := by
    have h0 : Ideal.Quotient.mk (idealF R c) (polyF R c) = 0 :=
      Ideal.Quotient.eq_zero_iff_mem.mpr (Ideal.subset_span rfl)
    unfold polyF at h0
    simp only [map_add, map_sub, map_mul, map_pow] at h0
    change yBar R c ^ 2 * zBar R c - xBar R c ^ 3 + xBar R c * zBar R c ^ 2 +
      Ideal.Quotient.mk (idealF R c) (C c) * zBar R c ^ 3 = 0 at h0
    linear_combination -h0
  have hx3 : xBar R c ^ 3 ∈ x.asHomogeneousIdeal.toIdeal := by
    rw [hrel]
    refine add_mem (add_mem ?_ ?_) ?_
    · exact Ideal.mul_mem_left _ _ hz
    · rw [sq, ← mul_assoc]; exact Ideal.mul_mem_left _ _ hz
    · rw [pow_succ, ← mul_assoc]; exact Ideal.mul_mem_left _ _ hz
  have hx : xBar R c ∈ x.asHomogeneousIdeal.toIdeal := x.isPrime.mem_of_pow_mem 3 hx3
  apply x.not_irrelevant_le
  change (HomogeneousIdeal.irrelevant (gradF R c)).toIdeal ≤ x.asHomogeneousIdeal.toIdeal
  rw [HomogeneousIdeal.toIdeal_irrelevant_le]
  intro n hn u hu
  rcases hu with ⟨p, hp, rfl⟩
  change Ideal.Quotient.mk (idealF R c) p ∈ x.asHomogeneousIdeal.toIdeal
  rw [p.as_sum, map_sum]
  refine Ideal.sum_mem _ fun d hd => ?_
  have hdeg : d 0 + d 1 + d 2 = n := by
    have := hp (Finsupp.mem_support_iff.mp hd)
    rwa [weight_one_eq_sum] at this
  have hmon : monomial d (coeff d p) =
      C (coeff d p) * X 0 ^ d 0 * X 1 ^ d 1 * X 2 ^ d 2 := by
    rw [MvPolynomial.monomial_eq, Finsupp.prod_fintype _ _ (fun _ => pow_zero _),
      Fin.prod_univ_three]
    ring
  rw [hmon, map_mul, map_mul, map_mul]
  by_cases h2 : 0 < d 2
  · obtain ⟨k, hk⟩ := Nat.exists_eq_succ_of_ne_zero (Nat.ne_of_gt h2)
    rw [hk, pow_succ, map_mul, ← mul_assoc]
    exact Ideal.mul_mem_left _ _ hz
  · by_cases h1 : 0 < d 1
    · obtain ⟨k, hk⟩ := Nat.exists_eq_succ_of_ne_zero (Nat.ne_of_gt h1)
      rw [hk, pow_succ, map_mul]
      have hm1 := Ideal.mul_mem_left _ (Ideal.Quotient.mk (idealF R c) (C (coeff d p) * X 0 ^ d 0) *
        Ideal.Quotient.mk (idealF R c) (X 1 ^ k)) hy
      have hm2 := Ideal.mul_mem_right (Ideal.Quotient.mk (idealF R c) (X 2 ^ d 2)) _ hm1
      simpa [yBar, mul_assoc] using hm2
    · have h0 : 0 < d 0 := by omega
      obtain ⟨k, hk⟩ := Nat.exists_eq_succ_of_ne_zero (Nat.ne_of_gt h0)
      rw [hk, pow_succ, map_mul]
      have hm1 := Ideal.mul_mem_left _ (Ideal.Quotient.mk (idealF R c) (C (coeff d p)) *
        Ideal.Quotient.mk (idealF R c) (X 0 ^ k)) hx
      have hm2 := Ideal.mul_mem_right (Ideal.Quotient.mk (idealF R c) (X 1 ^ d 1)) _ hm1
      have hm3 := Ideal.mul_mem_right (Ideal.Quotient.mk (idealF R c) (X 2 ^ d 2)) _ hm2
      simpa [xBar, mul_assoc] using hm3

private def twoChartCover (R : Type) [CommRing R] (c : R) :
    (Proj (gradF R c)).AffineOpenCover where
  I₀ := Bool
  X b := .of (HomogeneousLocalization.Away (gradF R c) (if b then yBar R c else zBar R c))
  f b := Proj.awayι (gradF R c) (if b then yBar R c else zBar R c)
    (by cases b <;> [exact zBar_mem R c; exact yBar_mem R c]) Nat.one_pos
  idx x := by
    classical
    exact if x ∈ Proj.basicOpen (gradF R c) (zBar R c) then false else true
  covers x := by
    classical
    by_cases hz : x ∈ Proj.basicOpen (gradF R c) (zBar R c)
    · rw [if_pos hz]
      change x ∈ (Proj.awayι (gradF R c) (zBar R c) (zBar_mem R c) Nat.one_pos).opensRange
      rw [Proj.opensRange_awayι]
      exact hz
    · rw [if_neg hz]
      change x ∈ (Proj.awayι (gradF R c) (yBar R c) (yBar_mem R c) Nat.one_pos).opensRange
      rw [Proj.opensRange_awayι]
      exact (proj_mem_basicOpen_z_or_y R c x).resolve_left hz

private def awayValHom (R : Type) [CommRing R] (c : R) (s : QuotF R c) :
    HomogeneousLocalization.Away (gradF R c) s →+* Localization.Away s where
  toFun := HomogeneousLocalization.val
  map_one' := HomogeneousLocalization.val_one
  map_mul' := HomogeneousLocalization.val_mul
  map_zero' := HomogeneousLocalization.val_zero
  map_add' := HomogeneousLocalization.val_add

private def evalZMap (R : Type) [CommRing R] (c : R) :
    MvPolynomial (Fin 3) R →+* R0 R c :=
  MvPolynomial.eval₂Hom ((Ideal.Quotient.mk (Ideal.span {polyG0 R c})).comp MvPolynomial.C)
    (fun i : Fin 3 =>
      match i with
      | 0 => Ideal.Quotient.mk (Ideal.span {polyG0 R c}) (X 0)
      | 1 => Ideal.Quotient.mk (Ideal.span {polyG0 R c}) (X 1)
      | 2 => 1)

private def evalZHom (R : Type) [CommRing R] (c : R) :
    QuotF R c →+* R0 R c :=
  Ideal.Quotient.lift (idealF R c) (evalZMap R c) (by
    intro p hp
    rw [Ideal.mem_span_singleton] at hp
    rcases hp with ⟨q, rfl⟩
    rw [map_mul]
    have h0 : evalZMap R c (polyF R c) = 0 := by
      have heq : evalZMap R c (polyF R c) =
          Ideal.Quotient.mk (Ideal.span {polyG0 R c}) (polyG0 R c) := by
        simp only [evalZMap, polyF, map_add, map_sub, map_mul, map_pow, eval₂Hom_X', eval₂Hom_C,
          RingHom.coe_comp, Function.comp_apply, one_pow, mul_one]
        change _ = Ideal.Quotient.mk (Ideal.span {polyG0 R c}) (X 1 ^ 2 - X 0 ^ 3 + X 0 + C c)
        simp only [map_add, map_sub, map_pow]
      rw [heq, Ideal.Quotient.eq_zero_iff_mem]
      exact Ideal.subset_span rfl
    rw [h0, zero_mul])

private def evalYMap (R : Type) [CommRing R] (c : R) :
    MvPolynomial (Fin 3) R →+* R1 R c :=
  MvPolynomial.eval₂Hom ((Ideal.Quotient.mk (Ideal.span {polyG1 R c})).comp MvPolynomial.C)
    (fun i : Fin 3 =>
      match i with
      | 0 => Ideal.Quotient.mk (Ideal.span {polyG1 R c}) (X 0)
      | 1 => 1
      | 2 => Ideal.Quotient.mk (Ideal.span {polyG1 R c}) (X 1))

private def evalYHom (R : Type) [CommRing R] (c : R) :
    QuotF R c →+* R1 R c :=
  Ideal.Quotient.lift (idealF R c) (evalYMap R c) (by
    intro p hp
    rw [Ideal.mem_span_singleton] at hp
    rcases hp with ⟨q, rfl⟩
    rw [map_mul]
    have h0 : evalYMap R c (polyF R c) = 0 := by
      have heq : evalYMap R c (polyF R c) =
          Ideal.Quotient.mk (Ideal.span {polyG1 R c}) (polyG1 R c) := by
        simp only [evalYMap, polyF, map_add, map_sub, map_mul, map_pow, eval₂Hom_X', eval₂Hom_C,
          RingHom.coe_comp, Function.comp_apply, one_pow, one_mul]
        change _ = Ideal.Quotient.mk (Ideal.span {polyG1 R c})
          (X 1 - X 0 ^ 3 + X 0 * X 1 ^ 2 + C c * X 1 ^ 3)
        simp only [map_add, map_sub, map_mul, map_pow]
      rw [heq, Ideal.Quotient.eq_zero_iff_mem]
      exact Ideal.subset_span rfl
    rw [h0, zero_mul])

private lemma evalZHom_zBar (R : Type) [CommRing R] (c : R) :
    evalZHom R c (zBar R c) = 1 := by
  simp [evalZHom, evalZMap, zBar]

private lemma evalYHom_yBar (R : Type) [CommRing R] (c : R) :
    evalYHom R c (yBar R c) = 1 := by
  simp [evalYHom, evalYMap, yBar]

private def awayZToR0 (R : Type) [CommRing R] (c : R) :
    HomogeneousLocalization.Away (gradF R c) (zBar R c) →+* R0 R c :=
  (IsLocalization.lift (M := Submonoid.powers (zBar R c)) (S := Localization.Away (zBar R c))
    (g := evalZHom R c) (by
      rintro ⟨_, k, rfl⟩
      rw [map_pow, evalZHom_zBar, one_pow]
      exact isUnit_one)).comp (awayValHom R c (zBar R c))

private def xzElem (R : Type) [CommRing R] (c : R) :
    HomogeneousLocalization.Away (gradF R c) (zBar R c) :=
  HomogeneousLocalization.mk ⟨1, ⟨xBar R c, xBar_mem R c⟩,
    ⟨zBar R c, zBar_mem R c⟩, ⟨1, pow_one _⟩⟩

private def yzElem (R : Type) [CommRing R] (c : R) :
    HomogeneousLocalization.Away (gradF R c) (zBar R c) :=
  HomogeneousLocalization.mk ⟨1, ⟨yBar R c, yBar_mem R c⟩,
    ⟨zBar R c, zBar_mem R c⟩, ⟨1, pow_one _⟩⟩

private def algRZ (R : Type) [CommRing R] (c : R) :
    R →+* HomogeneousLocalization.Away (gradF R c) (zBar R c) :=
  (HomogeneousLocalization.fromZeroRingHom (gradF R c) _).comp (degZeroHom R c)

private lemma submonoid_coe_mul {M : Type*} [CommMonoid M] (S : Submonoid M) (u v : S) :
    ((u * v : S) : M) = u.1 * v.1 := rfl

private lemma submonoid_coe_pow {M : Type*} [CommMonoid M] (S : Submonoid M) (u : S) (n : ℕ) :
    ((u ^ n : S) : M) = u.1 ^ n := rfl

private lemma submonoid_coe_one {M : Type*} [CommMonoid M] (S : Submonoid M) :
    ((1 : S) : M) = 1 := rfl

private lemma val_algRZ (R : Type) [CommRing R] (c : R) (r : R) :
    (algRZ R c r).val = Localization.mk (Ideal.Quotient.mk (idealF R c) (C r)) 1 := rfl

private lemma val_xzElem (R : Type) [CommRing R] (c : R) :
    (xzElem R c).val =
      Localization.mk (xBar R c)
        (⟨zBar R c, Submonoid.mem_powers _⟩ : Submonoid.powers (zBar R c)) := rfl

private lemma val_yzElem (R : Type) [CommRing R] (c : R) :
    (yzElem R c).val =
      Localization.mk (yBar R c)
        (⟨zBar R c, Submonoid.mem_powers _⟩ : Submonoid.powers (zBar R c)) := rfl

private lemma awayZToR0_apply (R : Type) [CommRing R] (c : R)
    (a : HomogeneousLocalization.Away (gradF R c) (zBar R c))
    (num : QuotF R c) (k : ℕ)
    (ha : a.val = Localization.mk num (⟨zBar R c ^ k, ⟨k, rfl⟩⟩ : Submonoid.powers (zBar R c))) :
    awayZToR0 R c a = evalZHom R c num := by
  change IsLocalization.lift _ a.val = _
  rw [ha, Localization.mk_eq_mk', IsLocalization.lift_mk'_spec]
  rw [map_pow, evalZHom_zBar, one_pow, one_mul]

private def r0ToAwayZ (R : Type) [CommRing R] (c : R) :
    R0 R c →+* HomogeneousLocalization.Away (gradF R c) (zBar R c) :=
  Ideal.Quotient.lift (Ideal.span {polyG0 R c})
    (MvPolynomial.eval₂Hom (algRZ R c)
      (fun i : Fin 2 => match i with | 0 => xzElem R c | 1 => yzElem R c))
    (by
      intro p hp
      rw [Ideal.mem_span_singleton] at hp
      rcases hp with ⟨q, rfl⟩
      rw [map_mul]
      have h0 : MvPolynomial.eval₂Hom (algRZ R c)
          (fun i : Fin 2 => match i with | 0 => xzElem R c | 1 => yzElem R c) (polyG0 R c) = 0 := by
        apply HomogeneousLocalization.val_injective
        simp only [polyG0, map_add, map_sub, map_pow, MvPolynomial.coe_eval₂Hom, eval₂_X, eval₂_C,
          HomogeneousLocalization.val_add, HomogeneousLocalization.val_sub,
          HomogeneousLocalization.val_pow, HomogeneousLocalization.val_zero,
          val_xzElem, val_yzElem, val_algRZ]
        have hF : Ideal.Quotient.mk (idealF R c) (polyF R c) = 0 :=
          Ideal.Quotient.eq_zero_iff_mem.mpr (Ideal.subset_span rfl)
        have hF' : yBar R c ^ 2 * zBar R c - xBar R c ^ 3 + xBar R c * zBar R c ^ 2 +
            Ideal.Quotient.mk (idealF R c) (C c) * zBar R c ^ 3 = 0 := by
          unfold polyF at hF
          simpa [xBar, yBar, zBar] using hF
        rw [Localization.mk_pow, Localization.mk_pow, Localization.sub_mk,
          Localization.add_mk, Localization.add_mk,
          ← Localization.mk_zero (1 : Submonoid.powers (zBar R c)),
          Localization.mk_eq_mk_iff, Localization.r_iff_exists]
        refine ⟨1, ?_⟩
        simp only [submonoid_coe_one, submonoid_coe_mul, submonoid_coe_pow, one_mul, mul_one,
          mul_zero]
        linear_combination zBar R c ^ 3 * hF'
      rw [h0, zero_mul])

private lemma r0ToAwayZ_mk_C (R : Type) [CommRing R] (c : R) (r : R) :
    r0ToAwayZ R c (Ideal.Quotient.mk _ (C r)) = algRZ R c r := by
  simp [r0ToAwayZ]

private lemma r0ToAwayZ_mk_X0 (R : Type) [CommRing R] (c : R) :
    r0ToAwayZ R c (Ideal.Quotient.mk _ (X 0)) = xzElem R c := by
  simp [r0ToAwayZ]

private lemma r0ToAwayZ_mk_X1 (R : Type) [CommRing R] (c : R) :
    r0ToAwayZ R c (Ideal.Quotient.mk _ (X 1)) = yzElem R c := by
  simp [r0ToAwayZ]

private def awayZEquiv (R : Type) [CommRing R] (c : R) :
    HomogeneousLocalization.Away (gradF R c) (zBar R c) ≃+* R0 R c :=
  RingEquiv.ofRingHom (awayZToR0 R c) (r0ToAwayZ R c)
    (by
      apply Ideal.Quotient.ringHom_ext
      apply MvPolynomial.ringHom_ext
      · intro r
        change awayZToR0 R c (r0ToAwayZ R c (Ideal.Quotient.mk _ (C r))) = _
        rw [r0ToAwayZ_mk_C]
        rw [awayZToR0_apply R c _ (Ideal.Quotient.mk (idealF R c) (C r)) 0
          (by rw [val_algRZ]; congr 1)]
        simp [evalZHom, evalZMap]
      · intro i
        fin_cases i
        · change awayZToR0 R c (r0ToAwayZ R c (Ideal.Quotient.mk _ (X 0))) = _
          rw [r0ToAwayZ_mk_X0]
          rw [awayZToR0_apply R c _ (xBar R c) 1 (by rw [val_xzElem]; simp)]
          simp [evalZHom, evalZMap, xBar]
        · change awayZToR0 R c (r0ToAwayZ R c (Ideal.Quotient.mk _ (X 1))) = _
          rw [r0ToAwayZ_mk_X1]
          rw [awayZToR0_apply R c _ (yBar R c) 1 (by rw [val_yzElem]; simp)]
          simp [evalZHom, evalZMap, yBar])
    (by
      apply RingHom.ext
      intro a
      obtain ⟨⟨d, ⟨num, hnum⟩, ⟨den, hden⟩, ⟨k, hk⟩⟩, rfl⟩ :=
        HomogeneousLocalization.mk_surjective a
      have hk' : den = zBar R c ^ k := hk.symm
      subst hk'
      by_cases hzk : zBar R c ^ k = 0
      · have hsub := HomogeneousLocalization.subsingleton (gradF R c)
          (x := Submonoid.powers (zBar R c)) ⟨k, hzk⟩
        exact @Subsingleton.elim _ hsub _ _
      · rcases hnum with ⟨p, hp, rfl⟩
        have hkd : k = d := by
          have hkmem : zBar R c ^ k ∈ gradF R c k := by
            simpa using SetLike.pow_mem_graded k (zBar_mem R c)
          exact DirectSum.degree_eq_of_mem_mem (gradF R c) hkmem hden hzk
        subst hkd
        apply HomogeneousLocalization.val_injective
        change (r0ToAwayZ R c (awayZToR0 R c _)).val =
          Localization.mk (Ideal.Quotient.mk (idealF R c) p)
            (⟨zBar R c ^ k, ⟨k, rfl⟩⟩ : Submonoid.powers (zBar R c))
        rw [awayZToR0_apply R c _ (Ideal.Quotient.mk (idealF R c) p) k rfl]
        rw [p.as_sum, map_sum, map_sum, map_sum]
        have hvalsum : ∀ (s : Finset (Fin 3 →₀ ℕ))
            (f : (Fin 3 →₀ ℕ) → HomogeneousLocalization.Away (gradF R c) (zBar R c)),
            (∑ m ∈ s, f m).val = ∑ m ∈ s, (f m).val := fun s f =>
          map_sum (awayValHom R c (zBar R c)) f s
        rw [hvalsum]
        have hterm : ∀ m ∈ p.support,
            (r0ToAwayZ R c (evalZHom R c (Ideal.Quotient.mk (idealF R c)
              (monomial m (coeff m p))))).val =
              Localization.mk (Ideal.Quotient.mk (idealF R c) (monomial m (coeff m p)))
                (⟨zBar R c ^ k, ⟨k, rfl⟩⟩ : Submonoid.powers (zBar R c)) := by
          intro m hm
          have hdeg : m 0 + m 1 + m 2 = k := by
            have h1 := hp (Finsupp.mem_support_iff.mp hm)
            rwa [weight_one_eq_sum] at h1
          have hmon : monomial m (coeff m p) =
              C (coeff m p) * X 0 ^ m 0 * X 1 ^ m 1 * X 2 ^ m 2 := by
            rw [MvPolynomial.monomial_eq, Finsupp.prod_fintype _ _ (fun _ => pow_zero _),
              Fin.prod_univ_three]
            ring
          rw [hmon]
          have hev : evalZHom R c (Ideal.Quotient.mk (idealF R c)
              (C (coeff m p) * X 0 ^ m 0 * X 1 ^ m 1 * X 2 ^ m 2)) =
              Ideal.Quotient.mk _ (C (coeff m p)) * Ideal.Quotient.mk _ (X 0) ^ m 0 *
                Ideal.Quotient.mk _ (X 1) ^ m 1 := by
            simp [evalZHom, evalZMap]
          rw [hev, map_mul, map_mul, map_pow, map_pow,
            r0ToAwayZ_mk_C, r0ToAwayZ_mk_X0, r0ToAwayZ_mk_X1,
            HomogeneousLocalization.val_mul, HomogeneousLocalization.val_mul,
            HomogeneousLocalization.val_pow, HomogeneousLocalization.val_pow,
            val_algRZ, val_xzElem, val_yzElem,
            Localization.mk_pow, Localization.mk_pow, Localization.mk_mul,
            Localization.mk_mul, Localization.mk_eq_mk_iff, Localization.r_iff_exists]
          refine ⟨1, ?_⟩
          simp only [submonoid_coe_one, submonoid_coe_mul, submonoid_coe_pow, one_mul]
          simp only [xBar, yBar, zBar, ← map_pow, ← map_mul]
          congr 1
          rw [← hdeg]
          ring
        rw [Finset.sum_congr rfl hterm]
        clear hterm
        refine Finset.induction_on p.support ?_ ?_
        · simp [Localization.mk_zero]
        · intro m s hms ih
          rw [Finset.sum_insert hms, Finset.sum_insert hms, ih, Localization.add_mk_self])

private def uyElem (R : Type) [CommRing R] (c : R) :
    HomogeneousLocalization.Away (gradF R c) (yBar R c) :=
  HomogeneousLocalization.mk ⟨1, ⟨xBar R c, xBar_mem R c⟩,
    ⟨yBar R c, yBar_mem R c⟩, ⟨1, pow_one _⟩⟩

private def wyElem (R : Type) [CommRing R] (c : R) :
    HomogeneousLocalization.Away (gradF R c) (yBar R c) :=
  HomogeneousLocalization.mk ⟨1, ⟨zBar R c, zBar_mem R c⟩,
    ⟨yBar R c, yBar_mem R c⟩, ⟨1, pow_one _⟩⟩

private def algRY (R : Type) [CommRing R] (c : R) :
    R →+* HomogeneousLocalization.Away (gradF R c) (yBar R c) :=
  (HomogeneousLocalization.fromZeroRingHom (gradF R c) _).comp (degZeroHom R c)

private lemma val_algRY (R : Type) [CommRing R] (c : R) (r : R) :
    (algRY R c r).val = Localization.mk (Ideal.Quotient.mk (idealF R c) (C r)) 1 := rfl

private lemma val_uyElem (R : Type) [CommRing R] (c : R) :
    (uyElem R c).val =
      Localization.mk (xBar R c)
        (⟨yBar R c, Submonoid.mem_powers _⟩ : Submonoid.powers (yBar R c)) := rfl

private lemma val_wyElem (R : Type) [CommRing R] (c : R) :
    (wyElem R c).val =
      Localization.mk (zBar R c)
        (⟨yBar R c, Submonoid.mem_powers _⟩ : Submonoid.powers (yBar R c)) := rfl

private def awayYToR1 (R : Type) [CommRing R] (c : R) :
    HomogeneousLocalization.Away (gradF R c) (yBar R c) →+* R1 R c :=
  (IsLocalization.lift (M := Submonoid.powers (yBar R c)) (S := Localization.Away (yBar R c))
    (g := evalYHom R c) (by
      rintro ⟨_, k, rfl⟩
      rw [map_pow, evalYHom_yBar, one_pow]
      exact isUnit_one)).comp (awayValHom R c (yBar R c))

private lemma awayYToR1_apply (R : Type) [CommRing R] (c : R)
    (a : HomogeneousLocalization.Away (gradF R c) (yBar R c))
    (num : QuotF R c) (k : ℕ)
    (ha : a.val = Localization.mk num (⟨yBar R c ^ k, ⟨k, rfl⟩⟩ : Submonoid.powers (yBar R c))) :
    awayYToR1 R c a = evalYHom R c num := by
  change IsLocalization.lift _ a.val = _
  rw [ha, Localization.mk_eq_mk', IsLocalization.lift_mk'_spec]
  rw [map_pow, evalYHom_yBar, one_pow, one_mul]

private def r1ToAwayY (R : Type) [CommRing R] (c : R) :
    R1 R c →+* HomogeneousLocalization.Away (gradF R c) (yBar R c) :=
  Ideal.Quotient.lift (Ideal.span {polyG1 R c})
    (MvPolynomial.eval₂Hom (algRY R c)
      (fun i : Fin 2 => match i with | 0 => uyElem R c | 1 => wyElem R c))
    (by
      intro p hp
      rw [Ideal.mem_span_singleton] at hp
      rcases hp with ⟨q, rfl⟩
      rw [map_mul]
      have h0 : MvPolynomial.eval₂Hom (algRY R c)
          (fun i : Fin 2 => match i with | 0 => uyElem R c | 1 => wyElem R c) (polyG1 R c) = 0 := by
        apply HomogeneousLocalization.val_injective
        simp only [polyG1, map_add, map_sub, map_mul, map_pow, MvPolynomial.coe_eval₂Hom,
          eval₂_X, eval₂_C,
          HomogeneousLocalization.val_add, HomogeneousLocalization.val_sub,
          HomogeneousLocalization.val_mul, HomogeneousLocalization.val_pow,
          HomogeneousLocalization.val_zero, val_uyElem, val_wyElem, val_algRY]
        have hF : Ideal.Quotient.mk (idealF R c) (polyF R c) = 0 :=
          Ideal.Quotient.eq_zero_iff_mem.mpr (Ideal.subset_span rfl)
        have hF' : yBar R c ^ 2 * zBar R c - xBar R c ^ 3 + xBar R c * zBar R c ^ 2 +
            Ideal.Quotient.mk (idealF R c) (C c) * zBar R c ^ 3 = 0 := by
          unfold polyF at hF
          simpa [xBar, yBar, zBar] using hF
        rw [Localization.mk_pow, Localization.mk_pow, Localization.mk_pow,
          Localization.mk_mul, Localization.mk_mul, Localization.sub_mk,
          Localization.add_mk, Localization.add_mk,
          ← Localization.mk_zero (1 : Submonoid.powers (yBar R c)),
          Localization.mk_eq_mk_iff, Localization.r_iff_exists]
        refine ⟨1, ?_⟩
        simp only [submonoid_coe_one, submonoid_coe_mul, submonoid_coe_pow, one_mul, mul_zero]
        linear_combination yBar R c ^ 7 * hF'
      rw [h0, zero_mul])

private lemma r1ToAwayY_mk_C (R : Type) [CommRing R] (c : R) (r : R) :
    r1ToAwayY R c (Ideal.Quotient.mk _ (C r)) = algRY R c r := by
  simp [r1ToAwayY]

private lemma r1ToAwayY_mk_X0 (R : Type) [CommRing R] (c : R) :
    r1ToAwayY R c (Ideal.Quotient.mk _ (X 0)) = uyElem R c := by
  simp [r1ToAwayY]

private lemma r1ToAwayY_mk_X1 (R : Type) [CommRing R] (c : R) :
    r1ToAwayY R c (Ideal.Quotient.mk _ (X 1)) = wyElem R c := by
  simp [r1ToAwayY]

private def awayYEquiv (R : Type) [CommRing R] (c : R) :
    HomogeneousLocalization.Away (gradF R c) (yBar R c) ≃+* R1 R c :=
  RingEquiv.ofRingHom (awayYToR1 R c) (r1ToAwayY R c)
    (by
      apply Ideal.Quotient.ringHom_ext
      apply MvPolynomial.ringHom_ext
      · intro r
        change awayYToR1 R c (r1ToAwayY R c (Ideal.Quotient.mk _ (C r))) = _
        rw [r1ToAwayY_mk_C]
        rw [awayYToR1_apply R c _ (Ideal.Quotient.mk (idealF R c) (C r)) 0
          (by rw [val_algRY]; congr 1)]
        simp [evalYHom, evalYMap]
      · intro i
        fin_cases i
        · change awayYToR1 R c (r1ToAwayY R c (Ideal.Quotient.mk _ (X 0))) = _
          rw [r1ToAwayY_mk_X0]
          rw [awayYToR1_apply R c _ (xBar R c) 1 (by rw [val_uyElem]; simp)]
          simp [evalYHom, evalYMap, xBar]
        · change awayYToR1 R c (r1ToAwayY R c (Ideal.Quotient.mk _ (X 1))) = _
          rw [r1ToAwayY_mk_X1]
          rw [awayYToR1_apply R c _ (zBar R c) 1 (by rw [val_wyElem]; simp)]
          simp [evalYHom, evalYMap, zBar])
    (by
      apply RingHom.ext
      intro a
      obtain ⟨⟨d, ⟨num, hnum⟩, ⟨den, hden⟩, ⟨k, hk⟩⟩, rfl⟩ :=
        HomogeneousLocalization.mk_surjective a
      have hk' : den = yBar R c ^ k := hk.symm
      subst hk'
      by_cases hyk : yBar R c ^ k = 0
      · have hsub := HomogeneousLocalization.subsingleton (gradF R c)
          (x := Submonoid.powers (yBar R c)) ⟨k, hyk⟩
        exact @Subsingleton.elim _ hsub _ _
      · rcases hnum with ⟨p, hp, rfl⟩
        have hkd : k = d := by
          have hkmem : yBar R c ^ k ∈ gradF R c k := by
            simpa using SetLike.pow_mem_graded k (yBar_mem R c)
          exact DirectSum.degree_eq_of_mem_mem (gradF R c) hkmem hden hyk
        subst hkd
        apply HomogeneousLocalization.val_injective
        change (r1ToAwayY R c (awayYToR1 R c _)).val =
          Localization.mk (Ideal.Quotient.mk (idealF R c) p)
            (⟨yBar R c ^ k, ⟨k, rfl⟩⟩ : Submonoid.powers (yBar R c))
        rw [awayYToR1_apply R c _ (Ideal.Quotient.mk (idealF R c) p) k rfl]
        rw [p.as_sum, map_sum, map_sum, map_sum]
        have hvalsum : ∀ (s : Finset (Fin 3 →₀ ℕ))
            (f : (Fin 3 →₀ ℕ) → HomogeneousLocalization.Away (gradF R c) (yBar R c)),
            (∑ m ∈ s, f m).val = ∑ m ∈ s, (f m).val := fun s f =>
          map_sum (awayValHom R c (yBar R c)) f s
        rw [hvalsum]
        have hterm : ∀ m ∈ p.support,
            (r1ToAwayY R c (evalYHom R c (Ideal.Quotient.mk (idealF R c)
              (monomial m (coeff m p))))).val =
              Localization.mk (Ideal.Quotient.mk (idealF R c) (monomial m (coeff m p)))
                (⟨yBar R c ^ k, ⟨k, rfl⟩⟩ : Submonoid.powers (yBar R c)) := by
          intro m hm
          have hdeg : m 0 + m 1 + m 2 = k := by
            have h1 := hp (Finsupp.mem_support_iff.mp hm)
            rwa [weight_one_eq_sum] at h1
          have hmon : monomial m (coeff m p) =
              C (coeff m p) * X 0 ^ m 0 * X 1 ^ m 1 * X 2 ^ m 2 := by
            rw [MvPolynomial.monomial_eq, Finsupp.prod_fintype _ _ (fun _ => pow_zero _),
              Fin.prod_univ_three]
            ring
          rw [hmon]
          have hev : evalYHom R c (Ideal.Quotient.mk (idealF R c)
              (C (coeff m p) * X 0 ^ m 0 * X 1 ^ m 1 * X 2 ^ m 2)) =
              Ideal.Quotient.mk _ (C (coeff m p)) * Ideal.Quotient.mk _ (X 0) ^ m 0 *
                Ideal.Quotient.mk _ (X 1) ^ m 2 := by
            simp [evalYHom, evalYMap]
          rw [hev, map_mul, map_mul, map_pow, map_pow,
            r1ToAwayY_mk_C, r1ToAwayY_mk_X0, r1ToAwayY_mk_X1,
            HomogeneousLocalization.val_mul, HomogeneousLocalization.val_mul,
            HomogeneousLocalization.val_pow, HomogeneousLocalization.val_pow,
            val_algRY, val_uyElem, val_wyElem,
            Localization.mk_pow, Localization.mk_pow, Localization.mk_mul,
            Localization.mk_mul, Localization.mk_eq_mk_iff, Localization.r_iff_exists]
          refine ⟨1, ?_⟩
          simp only [submonoid_coe_one, submonoid_coe_mul, submonoid_coe_pow, one_mul]
          simp only [xBar, yBar, zBar, ← map_pow, ← map_mul]
          congr 1
          rw [← hdeg]
          ring
        rw [Finset.sum_congr rfl hterm]
        clear hterm
        refine Finset.induction_on p.support ?_ ?_
        · simp [Localization.mk_zero]
        · intro m s hms ih
          rw [Finset.sum_insert hms, Finset.sum_insert hms, ih, Localization.add_mk_self])

/-! ### Part D: The smooth, proper, integral curve `X0 = Proj (gradF ℂ 0)` over `Spec ℂ` -/

private def projMap (R : Type) [CommRing R] (c : R) :
    Proj (gradF R c) ⟶ Spec (CommRingCat.of R) :=
  Proj.toSpecZero (gradF R c) ≫
    Spec.map (CommRingCat.ofHom (degZeroEquiv R c).toRingHom)

private lemma awayZToR0_comp_algRZ (R : Type) [CommRing R] (c : R) :
    (awayZToR0 R c).comp (algRZ R c) = algebraMap R (R0 R c) := by
  ext r
  simp only [RingHom.coe_comp, Function.comp_apply]
  rw [awayZToR0_apply R c _ (Ideal.Quotient.mk (idealF R c) (C r)) 0
    (by rw [val_algRZ]; congr 1)]
  simp only [evalZHom, evalZMap, Ideal.Quotient.lift_mk, MvPolynomial.coe_eval₂Hom,
    MvPolynomial.eval₂_C, RingHom.coe_comp, Function.comp_apply]
  rfl

private lemma awayYToR1_comp_algRY (R : Type) [CommRing R] (c : R) :
    (awayYToR1 R c).comp (algRY R c) = algebraMap R (R1 R c) := by
  ext r
  simp only [RingHom.coe_comp, Function.comp_apply]
  rw [awayYToR1_apply R c _ (Ideal.Quotient.mk (idealF R c) (C r)) 0
    (by rw [val_algRY]; congr 1)]
  simp only [evalYHom, evalYMap, Ideal.Quotient.lift_mk, MvPolynomial.coe_eval₂Hom,
    MvPolynomial.eval₂_C, RingHom.coe_comp, Function.comp_apply]
  rfl

private lemma twoChartCover_f_false_comp_projMap (R : Type) [CommRing R] (c : R) :
    (twoChartCover R c).f false ≫ projMap R c =
      Spec.map (CommRingCat.ofHom (algRZ R c)) := by
  dsimp only [twoChartCover, projMap]
  rw [Proj.awayι_toSpecZero_assoc, ← Spec.map_comp]
  rfl

private lemma twoChartCover_f_true_comp_projMap (R : Type) [CommRing R] (c : R) :
    (twoChartCover R c).f true ≫ projMap R c =
      Spec.map (CommRingCat.ofHom (algRY R c)) := by
  dsimp only [twoChartCover, projMap]
  rw [Proj.awayι_toSpecZero_assoc, ← Spec.map_comp]
  rfl

private instance instIsProperProjMap (R : Type) [CommRing R] (c : R) :
    IsProper (projMap R c) := by
  have : Algebra.FiniteType (gradF R c 0) (QuotF R c) := finiteType_quotF R c
  have : IsIso (Spec.map (CommRingCat.ofHom (degZeroEquiv R c).toRingHom)) := by
    have : IsIso (CommRingCat.ofHom (degZeroEquiv R c).toRingHom) := by
      refine ⟨CommRingCat.ofHom (degZeroEquiv R c).symm.toRingHom, ?_, ?_⟩
      · ext r; simp
      · ext r; simp
    infer_instance
  dsimp only [projMap]
  infer_instance

private lemma finitePresentation_R0 (R : Type) [CommRing R] (c : R) :
    Algebra.FinitePresentation R (R0 R c) :=
  Algebra.FinitePresentation.quotient (Submodule.fg_span_singleton (polyG0 R c))

private lemma finitePresentation_R1 (R : Type) [CommRing R] (c : R) :
    Algebra.FinitePresentation R (R1 R c) :=
  Algebra.FinitePresentation.quotient (Submodule.fg_span_singleton (polyG1 R c))

private lemma formallySmooth_R0_C : Algebra.FormallySmooth ℂ (R0 ℂ 0) := by
  refine Algebra.FormallySmooth.of_comp_surjective fun B _ _ I hI g => ?_
  let qmk : B →ₐ[ℂ] B ⧸ I := Ideal.Quotient.mkₐ ℂ I
  have hsurj : Function.Surjective qmk := Ideal.Quotient.mk_surjective
  obtain ⟨a, ha⟩ := hsurj (g (Ideal.Quotient.mk _ (X 0)))
  obtain ⟨b, hb⟩ := hsurj (g (Ideal.Quotient.mk _ (X 1)))
  let r : B := b ^ 2 - a ^ 3 + a
  have hr : r ∈ I := by
    rw [← Ideal.Quotient.eq_zero_iff_mem]
    change qmk r = 0
    have hrel : Ideal.Quotient.mk (Ideal.span {polyG0 ℂ 0}) (polyG0 ℂ 0) = 0 :=
      Ideal.Quotient.eq_zero_iff_mem.mpr (Ideal.subset_span rfl)
    have hrel' : g (Ideal.Quotient.mk _ (X 1)) ^ 2 - g (Ideal.Quotient.mk _ (X 0)) ^ 3 +
        g (Ideal.Quotient.mk _ (X 0)) = 0 := by
      have h1 : Ideal.Quotient.mk (Ideal.span {polyG0 ℂ 0}) (X 1 ^ 2 - X 0 ^ 3 + X 0 + C 0) = 0 :=
        hrel
      simp only [map_add, map_sub, map_pow, map_zero, add_zero] at h1
      simpa [map_add, map_sub, map_pow] using congr_arg g h1
    simpa [r, ha, hb] using hrel'
  have hr2 : r * r = 0 := by
    have : r * r ∈ I ^ 2 := by rw [sq]; exact Ideal.mul_mem_mul hr hr
    rwa [hI, Ideal.mem_bot] at this
  let c4 : B := algebraMap ℂ B ((1 : ℂ) / 4)
  have hc4 : (4 : B) * c4 = 1 := by
    rw [← map_ofNat (algebraMap ℂ B) 4, ← map_mul]
    norm_num
  let dx : B := -(1 - 6 * c4 * a ^ 2) * r
  let dy : B := (9 * c4 * a * b) * r
  have hdx : dx ∈ I := Ideal.mul_mem_left I _ hr
  have hdy : dy ∈ I := Ideal.mul_mem_left I _ hr
  let a' : B := a + dx
  let b' : B := b + dy
  have hzero : b' ^ 2 - a' ^ 3 + a' = 0 := by
    have hmul : ∀ u v : B, (u * r) * (v * r) = 0 := fun u v => by
      calc (u * r) * (v * r) = (u * v) * (r * r) := by ring
        _ = 0 := by rw [hr2, mul_zero]
    have hdx2 : dx * dx = 0 := hmul _ _
    have hdy2 : dy * dy = 0 := hmul _ _
    have hlin : 2 * b * dy - (3 * a ^ 2 - 1) * dx + r = 0 := by
      have hbez : 2 * b * (9 * c4 * a * b) +
          (3 * a ^ 2 - 1) * (1 - 6 * c4 * a ^ 2) + 1 =
          18 * c4 * a * (b ^ 2 - a ^ 3 + a) := by
        linear_combination -3 * a ^ 2 * hc4
      calc 2 * b * dy - (3 * a ^ 2 - 1) * dx + r
          = (2 * b * (9 * c4 * a * b) +
              (3 * a ^ 2 - 1) * (1 - 6 * c4 * a ^ 2) + 1) * r := by
            simp only [dx, dy]; ring
        _ = (18 * c4 * a * r) * r := by rw [hbez]
        _ = (18 * c4 * a) * (r * r) := by ring
        _ = 0 := by rw [hr2, mul_zero]
    calc b' ^ 2 - a' ^ 3 + a'
        = (b ^ 2 - a ^ 3 + a) + (2 * b * dy - (3 * a ^ 2 - 1) * dx) +
            dy * dy - 3 * a * (dx * dx) - dx * (dx * dx) := by
          simp only [a', b']; ring
      _ = (2 * b * dy - (3 * a ^ 2 - 1) * dx + r) +
            dy * dy - 3 * a * (dx * dx) - dx * (dx * dx) := by
          simp only [r]; ring
      _ = 0 := by rw [hlin, hdy2, hdx2]; ring
  let liftPoly : MvPolynomial (Fin 2) ℂ →ₐ[ℂ] B :=
    MvPolynomial.aeval (fun i : Fin 2 => match i with | 0 => a' | 1 => b')
  refine ⟨Ideal.Quotient.liftₐ (Ideal.span {polyG0 ℂ 0}) liftPoly ?_, ?_⟩
  · intro p hp
    rw [Ideal.mem_span_singleton] at hp
    rcases hp with ⟨q, rfl⟩
    rw [map_mul]
    have h0 : liftPoly (polyG0 ℂ 0) = 0 := by
      simpa [liftPoly, polyG0] using hzero
    rw [h0, zero_mul]
  · apply AlgHom.ext
    intro x
    refine Quotient.inductionOn' x fun p => ?_
    change qmk (liftPoly p) = g (Ideal.Quotient.mk _ p)
    refine MvPolynomial.induction_on (motive := fun q =>
      qmk (liftPoly q) = g (Ideal.Quotient.mk _ q)) p ?_ ?_ ?_
    · intro c
      simp only [liftPoly, qmk, aeval_C, AlgHom.commutes]
      exact (g.commutes c).symm
    · intro p₁ p₂ h₁ h₂
      simp [map_add, h₁, h₂]
    · intro p₁ i h₁
      simp only [map_mul, h₁]
      congr 1
      fin_cases i
      · have : qmk dx = 0 := Ideal.Quotient.eq_zero_iff_mem.mpr hdx
        simp [liftPoly, a', ha, this]
      · have : qmk dy = 0 := Ideal.Quotient.eq_zero_iff_mem.mpr hdy
        simp [liftPoly, b', hb, this]

private lemma formallySmooth_R1_C : Algebra.FormallySmooth ℂ (R1 ℂ 0) := by
  refine Algebra.FormallySmooth.of_comp_surjective fun B _ _ I hI g => ?_
  let qmk : B →ₐ[ℂ] B ⧸ I := Ideal.Quotient.mkₐ ℂ I
  have hsurj : Function.Surjective qmk := Ideal.Quotient.mk_surjective
  obtain ⟨u, hu⟩ := hsurj (g (Ideal.Quotient.mk _ (X 0)))
  obtain ⟨w, hw⟩ := hsurj (g (Ideal.Quotient.mk _ (X 1)))
  let r : B := w - u ^ 3 + u * w ^ 2
  have hr : r ∈ I := by
    rw [← Ideal.Quotient.eq_zero_iff_mem]
    change qmk r = 0
    have hrel : Ideal.Quotient.mk (Ideal.span {polyG1 ℂ 0}) (polyG1 ℂ 0) = 0 :=
      Ideal.Quotient.eq_zero_iff_mem.mpr (Ideal.subset_span rfl)
    have hrel' : g (Ideal.Quotient.mk _ (X 1)) - g (Ideal.Quotient.mk _ (X 0)) ^ 3 +
        g (Ideal.Quotient.mk _ (X 0)) * g (Ideal.Quotient.mk _ (X 1)) ^ 2 = 0 := by
      have h1 : Ideal.Quotient.mk (Ideal.span {polyG1 ℂ 0})
          (X 1 - X 0 ^ 3 + X 0 * X 1 ^ 2 + C 0 * X 1 ^ 3) = 0 := hrel
      simp only [map_add, map_sub, map_mul, map_pow, map_zero, zero_mul, add_zero] at h1
      simpa [map_add, map_sub, map_mul, map_pow] using congr_arg g h1
    simpa [r, hu, hw] using hrel'
  have hr2 : r * r = 0 := by
    have : r * r ∈ I ^ 2 := by rw [sq]; exact Ideal.mul_mem_mul hr hr
    rwa [hI, Ideal.mem_bot] at this
  let c3 : B := algebraMap ℂ B ((1 : ℂ) / 3)
  have hc3 : (3 : B) * c3 = 1 := by
    rw [← map_ofNat (algebraMap ℂ B) 3, ← map_mul]
    norm_num
  let pu : B := -(4 * c3) * w ^ 2 - (2 * c3) * (u * w ^ 3)
  let qw : B := 1 - 2 * u * w - (2 * c3) * w ^ 4
  let du : B := -pu * r
  let dw : B := -qw * r
  have hdu : du ∈ I := Ideal.mul_mem_left I _ hr
  have hdw : dw ∈ I := Ideal.mul_mem_left I _ hr
  let u' : B := u + du
  let w' : B := w + dw
  have hzero : w' - u' ^ 3 + u' * w' ^ 2 = 0 := by
    have hmul : ∀ a b : B, (a * r) * (b * r) = 0 := fun a b => by
      calc (a * r) * (b * r) = (a * b) * (r * r) := by ring
        _ = 0 := by rw [hr2, mul_zero]
    have hdu2 : du * du = 0 := hmul _ _
    have hdw2 : dw * dw = 0 := hmul _ _
    have hdudw : du * dw = 0 := hmul _ _
    have hbez : pu * (-3 * u ^ 2 + w ^ 2) + qw * (1 + 2 * u * w) + 2 * w ^ 3 * r = 1 := by
      dsimp only [pu, qw, r]
      linear_combination (4 * u ^ 2 * w ^ 2 - 2 * w ^ 4 + 2 * u ^ 3 * w ^ 3 - 2 * u * w ^ 5) * hc3
    have hlin : (-3 * u ^ 2 + w ^ 2) * du + (1 + 2 * u * w) * dw + r = 0 := by
      calc (-3 * u ^ 2 + w ^ 2) * du + (1 + 2 * u * w) * dw + r
          = (1 - (pu * (-3 * u ^ 2 + w ^ 2) + qw * (1 + 2 * u * w))) * r := by
            simp only [du, dw]; ring
        _ = (2 * w ^ 3 * r) * r := by
            have h1 : 1 - (pu * (-3 * u ^ 2 + w ^ 2) + qw * (1 + 2 * u * w)) = 2 * w ^ 3 * r := by
              linear_combination -hbez
            rw [h1]
        _ = (2 * w ^ 3) * (r * r) := by ring
        _ = 0 := by rw [hr2, mul_zero]
    calc w' - u' ^ 3 + u' * w' ^ 2
        = ((-3 * u ^ 2 + w ^ 2) * du + (1 + 2 * u * w) * dw + r) -
            3 * u * (du * du) - du * (du * du) +
            2 * w * (du * dw) + u * (dw * dw) + du * (dw * dw) := by
          simp only [u', w', r]; ring
      _ = 0 := by rw [hlin, hdu2, hdw2, hdudw]; ring
  let liftPoly : MvPolynomial (Fin 2) ℂ →ₐ[ℂ] B :=
    MvPolynomial.aeval (fun i : Fin 2 => match i with | 0 => u' | 1 => w')
  refine ⟨Ideal.Quotient.liftₐ (Ideal.span {polyG1 ℂ 0}) liftPoly ?_, ?_⟩
  · intro p hp
    rw [Ideal.mem_span_singleton] at hp
    rcases hp with ⟨q, rfl⟩
    rw [map_mul]
    have h0 : liftPoly (polyG1 ℂ 0) = 0 := by
      simpa [liftPoly, polyG1] using hzero
    rw [h0, zero_mul]
  · apply AlgHom.ext
    intro x
    refine Quotient.inductionOn' x fun p => ?_
    change qmk (liftPoly p) = g (Ideal.Quotient.mk _ p)
    refine MvPolynomial.induction_on (motive := fun q =>
      qmk (liftPoly q) = g (Ideal.Quotient.mk _ q)) p ?_ ?_ ?_
    · intro c
      simp only [liftPoly, qmk, aeval_C, AlgHom.commutes]
      exact (g.commutes c).symm
    · intro p₁ p₂ h₁ h₂
      simp [map_add, h₁, h₂]
    · intro p₁ i h₁
      simp only [map_mul, h₁]
      congr 1
      fin_cases i
      · have : qmk du = 0 := Ideal.Quotient.eq_zero_iff_mem.mpr hdu
        simp [liftPoly, u', hu, this]
      · have : qmk dw = 0 := Ideal.Quotient.eq_zero_iff_mem.mpr hdw
        simp [liftPoly, w', hw, this]

private instance instSmoothProjMapC : Smooth (projMap ℂ 0) := by
  have : ∀ i : (twoChartCover ℂ 0).openCover.I₀, IsAffine ((twoChartCover ℂ 0).openCover.X i) := by
    intro i
    cases i <;> dsimp [twoChartCover] <;> infer_instance
  refine HasRingHomProperty.of_source_openCover (P := @Smooth.{0}) (twoChartCover ℂ 0).openCover
    fun b => ?_
  rw [← HasRingHomProperty.iff_of_isAffine (P := @Smooth.{0})]
  change Smooth ((twoChartCover ℂ 0).f b ≫ projMap ℂ 0)
  cases b
  · rw [twoChartCover_f_false_comp_projMap]
    refine (HasRingHomProperty.Spec_iff (P := @Smooth.{0})).mpr ?_
    have hsm : Algebra.Smooth ℂ (R0 ℂ 0) :=
      { formallySmooth := formallySmooth_R0_C
        finitePresentation := finitePresentation_R0 ℂ 0 }
    let : Algebra ℂ (HomogeneousLocalization.Away (gradF ℂ 0) (zBar ℂ 0)) :=
      (algRZ ℂ 0).toAlgebra
    exact Algebra.Smooth.of_equiv (AlgEquiv.ofRingEquiv (f := (awayZEquiv ℂ 0).symm) (by
      intro r
      have := RingHom.congr_fun (awayZToR0_comp_algRZ ℂ 0) r
      change (awayZEquiv ℂ 0).symm (algebraMap ℂ (R0 ℂ 0) r) = algRZ ℂ 0 r
      rw [← this]
      exact (awayZEquiv ℂ 0).symm_apply_apply (algRZ ℂ 0 r)))
  · rw [twoChartCover_f_true_comp_projMap]
    refine (HasRingHomProperty.Spec_iff (P := @Smooth.{0})).mpr ?_
    have hsm : Algebra.Smooth ℂ (R1 ℂ 0) :=
      { formallySmooth := formallySmooth_R1_C
        finitePresentation := finitePresentation_R1 ℂ 0 }
    let : Algebra ℂ (HomogeneousLocalization.Away (gradF ℂ 0) (yBar ℂ 0)) :=
      (algRY ℂ 0).toAlgebra
    exact Algebra.Smooth.of_equiv (AlgEquiv.ofRingEquiv (f := (awayYEquiv ℂ 0).symm) (by
      intro r
      have := RingHom.congr_fun (awayYToR1_comp_algRY ℂ 0) r
      change (awayYEquiv ℂ 0).symm (algebraMap ℂ (R1 ℂ 0) r) = algRY ℂ 0 r
      rw [← this]
      exact (awayYEquiv ℂ 0).symm_apply_apply (algRY ℂ 0 r)))

/-! ### Normal form `QuadRing = ℂ[x] × ℂ[x]` for `R0 ℂ 0`, proving `IsDomain` and `IsIntegral` -/

private def cubicP : Polynomial ℂ := Polynomial.X ^ 3 - Polynomial.X

private lemma cubicP_natDegree : cubicP.natDegree = 3 := by
  unfold cubicP
  have h1 : (Polynomial.X ^ 3 : Polynomial ℂ).natDegree = 3 := Polynomial.natDegree_X_pow 3
  have h2 : (Polynomial.X : Polynomial ℂ).natDegree = 1 := Polynomial.natDegree_X
  rw [Polynomial.natDegree_sub_eq_left_of_natDegree_lt (by omega)]
  exact h1

private lemma cubicP_ne_zero : cubicP ≠ 0 := by
  intro h
  have := cubicP_natDegree
  rw [h, Polynomial.natDegree_zero] at this
  omega

private structure QuadPoly where
  re : Polynomial ℂ
  im : Polynomial ℂ

private lemma QuadPoly.ext_iff {a b : QuadPoly} : a = b ↔ a.re = b.re ∧ a.im = b.im := by
  cases a; cases b; simp

private instance : Zero QuadPoly := ⟨⟨0, 0⟩⟩
private instance : One QuadPoly := ⟨⟨1, 0⟩⟩
private instance : Add QuadPoly := ⟨fun a b => ⟨a.re + b.re, a.im + b.im⟩⟩
private instance : Neg QuadPoly := ⟨fun a => ⟨-a.re, -a.im⟩⟩
private instance : Sub QuadPoly := ⟨fun a b => ⟨a.re - b.re, a.im - b.im⟩⟩
private instance : Mul QuadPoly :=
  ⟨fun a b => ⟨a.re * b.re + cubicP * a.im * b.im, a.re * b.im + a.im * b.re⟩⟩

@[simp] private lemma QuadPoly.re_zero : (0 : QuadPoly).re = 0 := rfl
@[simp] private lemma QuadPoly.im_zero : (0 : QuadPoly).im = 0 := rfl
@[simp] private lemma QuadPoly.re_one : (1 : QuadPoly).re = 1 := rfl
@[simp] private lemma QuadPoly.im_one : (1 : QuadPoly).im = 0 := rfl
@[simp] private lemma QuadPoly.re_add (a b : QuadPoly) : (a + b).re = a.re + b.re := rfl
@[simp] private lemma QuadPoly.im_add (a b : QuadPoly) : (a + b).im = a.im + b.im := rfl
@[simp] private lemma QuadPoly.re_neg (a : QuadPoly) : (-a).re = -a.re := rfl
@[simp] private lemma QuadPoly.im_neg (a : QuadPoly) : (-a).im = -a.im := rfl
@[simp] private lemma QuadPoly.re_sub (a b : QuadPoly) : (a - b).re = a.re - b.re := rfl
@[simp] private lemma QuadPoly.im_sub (a b : QuadPoly) : (a - b).im = a.im - b.im := rfl
@[simp] private lemma QuadPoly.re_mul (a b : QuadPoly) :
    (a * b).re = a.re * b.re + cubicP * a.im * b.im := rfl
@[simp] private lemma QuadPoly.im_mul (a b : QuadPoly) :
    (a * b).im = a.re * b.im + a.im * b.re := rfl

private instance : CommRing QuadPoly where
  add_assoc a b c := by simp [QuadPoly.ext_iff, add_assoc]
  zero_add a := by simp [QuadPoly.ext_iff]
  add_zero a := by simp [QuadPoly.ext_iff]
  nsmul := nsmulRec
  zsmul := zsmulRec
  neg_add_cancel a := by simp [QuadPoly.ext_iff]
  add_comm a b := by simp [QuadPoly.ext_iff, add_comm]
  left_distrib a b c := by
    simp only [QuadPoly.ext_iff, QuadPoly.re_mul, QuadPoly.im_mul, QuadPoly.re_add, QuadPoly.im_add]
    constructor <;> ring
  right_distrib a b c := by
    simp only [QuadPoly.ext_iff, QuadPoly.re_mul, QuadPoly.im_mul, QuadPoly.re_add, QuadPoly.im_add]
    constructor <;> ring
  zero_mul a := by simp [QuadPoly.ext_iff]
  mul_zero a := by simp [QuadPoly.ext_iff]
  mul_assoc a b c := by
    simp only [QuadPoly.ext_iff, QuadPoly.re_mul, QuadPoly.im_mul]
    constructor <;> ring
  one_mul a := by simp [QuadPoly.ext_iff]
  mul_one a := by simp [QuadPoly.ext_iff]
  mul_comm a b := by
    simp only [QuadPoly.ext_iff, QuadPoly.re_mul, QuadPoly.im_mul]
    constructor <;> ring

private lemma quadPoly_norm_eq_zero {a : QuadPoly}
    (h : a.re ^ 2 - cubicP * a.im ^ 2 = 0) : a = 0 := by
  have heq : a.re ^ 2 = cubicP * a.im ^ 2 := sub_eq_zero.mp h
  have him : a.im = 0 := by
    by_contra hne
    have hre : a.re ≠ 0 := by
      intro h0
      rw [h0, zero_pow (by norm_num)] at heq
      have hmul := mul_eq_zero.mp heq.symm
      exact hmul.elim cubicP_ne_zero (pow_ne_zero 2 hne)
    have hd1 : (a.re ^ 2).natDegree = 2 * a.re.natDegree := by
      rw [Polynomial.natDegree_pow]
    have hd2 : (cubicP * a.im ^ 2).natDegree = 3 + 2 * a.im.natDegree := by
      rw [Polynomial.natDegree_mul cubicP_ne_zero (pow_ne_zero 2 hne),
        cubicP_natDegree, Polynomial.natDegree_pow]
    rw [heq] at hd1
    omega
  rw [him, zero_pow (by norm_num), mul_zero, sq_eq_zero_iff] at heq
  exact QuadPoly.ext_iff.mpr ⟨heq, him⟩

private instance instIsDomainQuadPoly : IsDomain QuadPoly := by
  have : Nontrivial QuadPoly := ⟨⟨0, 1, fun h => zero_ne_one (QuadPoly.ext_iff.mp h).1⟩⟩
  have : NoZeroDivisors QuadPoly := ⟨fun {a b} hab => by
    by_cases ha : a = 0
    · exact Or.inl ha
    · right
      let aconj : QuadPoly := ⟨a.re, -a.im⟩
      have hprod : aconj * (a * b) = 0 := by rw [hab, mul_zero]
      have hca : aconj * a = ⟨a.re ^ 2 - cubicP * a.im ^ 2, 0⟩ := by
        simp only [aconj, QuadPoly.ext_iff, QuadPoly.re_mul, QuadPoly.im_mul]
        constructor <;> ring
      rw [← mul_assoc, hca] at hprod
      have hnorm : a.re ^ 2 - cubicP * a.im ^ 2 ≠ 0 := fun h0 => ha (quadPoly_norm_eq_zero h0)
      have h1 := (QuadPoly.ext_iff.mp hprod).1
      have h2 := (QuadPoly.ext_iff.mp hprod).2
      simp only [QuadPoly.re_mul, QuadPoly.im_mul, QuadPoly.re_zero, QuadPoly.im_zero,
        zero_mul, add_zero, mul_zero] at h1 h2
      exact QuadPoly.ext_iff.mpr
        ⟨(mul_eq_zero.mp h1).resolve_left hnorm, (mul_eq_zero.mp h2).resolve_left hnorm⟩⟩
  exact NoZeroDivisors.to_isDomain QuadPoly

private def quadC : ℂ →+* QuadPoly where
  toFun c := ⟨Polynomial.C c, 0⟩
  map_one' := by simp [QuadPoly.ext_iff]
  map_mul' a b := by simp [QuadPoly.ext_iff]
  map_zero' := by simp [QuadPoly.ext_iff]
  map_add' a b := by simp [QuadPoly.ext_iff]

private def r0ToQuad : R0 ℂ 0 →+* QuadPoly :=
  let ev : MvPolynomial (Fin 2) ℂ →+* QuadPoly :=
    MvPolynomial.eval₂Hom quadC
      (fun i : Fin 2 => match i with | 0 => ⟨Polynomial.X, 0⟩ | 1 => ⟨0, 1⟩)
  Ideal.Quotient.lift (Ideal.span {polyG0 ℂ 0}) ev (by
    intro p hp
    rw [Ideal.mem_span_singleton] at hp
    rcases hp with ⟨q, rfl⟩
    rw [map_mul]
    have h0 : ev (polyG0 ℂ 0) = 0 := by
      simp only [ev, polyG0, map_add, map_sub, map_pow, eval₂Hom_X', map_zero, add_zero]
      simp only [QuadPoly.ext_iff, QuadPoly.re_add, QuadPoly.im_add, QuadPoly.re_sub,
        QuadPoly.im_sub, QuadPoly.re_mul, QuadPoly.im_mul, QuadPoly.re_zero, QuadPoly.im_zero,
        pow_succ, pow_zero, QuadPoly.re_one, QuadPoly.im_one, cubicP]
      constructor <;> ring
    rw [h0, zero_mul])

private def polyToR0 : Polynomial ℂ →+* R0 ℂ 0 :=
  Polynomial.eval₂RingHom ((Ideal.Quotient.mk (Ideal.span {polyG0 ℂ 0})).comp MvPolynomial.C)
    (Ideal.Quotient.mk (Ideal.span {polyG0 ℂ 0}) (X 0))

private def quadToR0 (a : QuadPoly) : R0 ℂ 0 :=
  polyToR0 a.re + Ideal.Quotient.mk (Ideal.span {polyG0 ℂ 0}) (X 1) * polyToR0 a.im

private lemma r0ToQuad_polyToR0 (p : Polynomial ℂ) :
    r0ToQuad (polyToR0 p) = ⟨p, 0⟩ := by
  refine Polynomial.induction_on p ?_ ?_ ?_
  · intro c
    simp [polyToR0, r0ToQuad, quadC]
  · intro p₁ p₂ h₁ h₂
    simp [map_add, h₁, h₂, QuadPoly.ext_iff]
  · intro n c _
    simp only [polyToR0, map_mul, map_pow, Polynomial.coe_eval₂RingHom, Polynomial.eval₂_C,
      Polynomial.eval₂_X, r0ToQuad, RingHom.coe_comp, Function.comp_apply, Ideal.Quotient.lift_mk,
      eval₂Hom_C, eval₂Hom_X', quadC]
    have hpow : (⟨Polynomial.X, 0⟩ : QuadPoly) ^ (n + 1) = ⟨Polynomial.X ^ (n + 1), 0⟩ := by
      induction n + 1 with
      | zero => rfl
      | succ k ih =>
        rw [pow_succ, ih, pow_succ]
        simp [QuadPoly.ext_iff]
    rw [hpow]
    simp [QuadPoly.ext_iff]

private lemma r0ToQuad_quadToR0 (a : QuadPoly) : r0ToQuad (quadToR0 a) = a := by
  unfold quadToR0
  rw [map_add, map_mul, r0ToQuad_polyToR0, r0ToQuad_polyToR0]
  have hy : r0ToQuad (Ideal.Quotient.mk (Ideal.span {polyG0 ℂ 0}) (X 1)) = ⟨0, 1⟩ := by
    simp [r0ToQuad]
  rw [hy]
  simp [QuadPoly.ext_iff]

private lemma quadToR0_r0ToQuad (x : R0 ℂ 0) : quadToR0 (r0ToQuad x) = x := by
  refine Quotient.inductionOn' x fun p => ?_
  refine MvPolynomial.induction_on (motive := fun q =>
    quadToR0 (r0ToQuad (Ideal.Quotient.mk _ q)) = Ideal.Quotient.mk _ q) p ?_ ?_ ?_
  · intro c
    simp [r0ToQuad, quadToR0, polyToR0, quadC]
  · intro p₁ p₂ h₁ h₂
    have hadd : ∀ u v : QuadPoly, quadToR0 (u + v) = quadToR0 u + quadToR0 v := by
      intro u v
      simp only [quadToR0, QuadPoly.re_add, QuadPoly.im_add, map_add]
      ring
    rw [map_add, map_add, hadd, h₁, h₂]
  · intro p₁ i h₁
    have hmul : ∀ u v : QuadPoly, quadToR0 (u * v) = quadToR0 u * quadToR0 v := by
      intro u v
      simp only [quadToR0, QuadPoly.re_mul, QuadPoly.im_mul, map_add, map_mul]
      have hy2 : (Ideal.Quotient.mk (Ideal.span {polyG0 ℂ 0}) (X 1)) ^ 2 =
          polyToR0 cubicP := by
        have hrel :
            Ideal.Quotient.mk (Ideal.span {polyG0 ℂ 0}) (X 1 ^ 2 - X 0 ^ 3 + X 0 + C 0) = 0 :=
          Ideal.Quotient.eq_zero_iff_mem.mpr (Ideal.subset_span rfl)
        have hcubic : polyToR0 cubicP =
            Ideal.Quotient.mk (Ideal.span {polyG0 ℂ 0}) (X 0) ^ 3 -
              Ideal.Quotient.mk (Ideal.span {polyG0 ℂ 0}) (X 0) := by
          simp [polyToR0, cubicP]
        rw [hcubic]
        simp only [map_add, map_sub, map_pow, map_zero, add_zero] at hrel
        linear_combination hrel
      linear_combination (polyToR0 u.im * polyToR0 v.im) * (-hy2)
    rw [map_mul, map_mul, hmul, h₁]
    congr 1
    fin_cases i
    · simp [r0ToQuad, quadToR0, polyToR0]
    · simp [r0ToQuad, quadToR0, polyToR0]

private def r0EquivQuad : R0 ℂ 0 ≃+* QuadPoly :=
  RingEquiv.ofBijective r0ToQuad
    ⟨fun a b h => by rw [← quadToR0_r0ToQuad a, ← quadToR0_r0ToQuad b, h],
     fun a => ⟨quadToR0 a, r0ToQuad_quadToR0 a⟩⟩

private instance instIsDomainR0C : IsDomain (R0 ℂ 0) :=
  r0EquivQuad.toMulEquiv.isDomain QuadPoly

private def y0C : R0 ℂ 0 := Ideal.Quotient.mk (Ideal.span {polyG0 ℂ 0}) (X 1)
private def x0C : R0 ℂ 0 := Ideal.Quotient.mk (Ideal.span {polyG0 ℂ 0}) (X 0)
private def u1C : R1 ℂ 0 := Ideal.Quotient.mk (Ideal.span {polyG1 ℂ 0}) (X 0)
private def w1C : R1 ℂ 0 := Ideal.Quotient.mk (Ideal.span {polyG1 ℂ 0}) (X 1)

private lemma y0C_ne_zero : y0C ≠ 0 := by
  intro h
  have := congr_arg r0ToQuad h
  simp [y0C, r0ToQuad, QuadPoly.ext_iff] at this

private instance instIsDomainLocR0C : IsDomain (Localization.Away y0C) :=
  IsLocalization.isDomain_localization
    (Submonoid.powers_le.mpr (mem_nonZeroDivisors_of_ne_zero y0C_ne_zero))

private def r1ToLocR0 : R1 ℂ 0 →+* Localization.Away y0C :=
  let uy : Localization.Away y0C :=
    Localization.mk x0C (⟨y0C, ⟨1, pow_one _⟩⟩ : Submonoid.powers y0C)
  let wy : Localization.Away y0C :=
    Localization.mk 1 (⟨y0C, ⟨1, pow_one _⟩⟩ : Submonoid.powers y0C)
  let ev : MvPolynomial (Fin 2) ℂ →+* Localization.Away y0C :=
    MvPolynomial.eval₂Hom
      ((algebraMap (R0 ℂ 0) (Localization.Away y0C)).comp (algebraMap ℂ (R0 ℂ 0)))
      (fun i : Fin 2 => match i with | 0 => uy | 1 => wy)
  Ideal.Quotient.lift (Ideal.span {polyG1 ℂ 0}) ev (by
    intro p hp
    rw [Ideal.mem_span_singleton] at hp
    rcases hp with ⟨q, rfl⟩
    rw [map_mul]
    have h0 : ev (polyG1 ℂ 0) = 0 := by
      simp only [ev, polyG1, map_add, map_sub, map_mul, map_pow, eval₂Hom_X',
        map_zero, zero_mul, add_zero, uy, wy]
      have hrel : y0C ^ 2 - x0C ^ 3 + x0C = 0 := by
        have h1 : Ideal.Quotient.mk (Ideal.span {polyG0 ℂ 0})
            (X 1 ^ 2 - X 0 ^ 3 + X 0 + C 0) = 0 :=
          Ideal.Quotient.eq_zero_iff_mem.mpr (Ideal.subset_span rfl)
        simpa [x0C, y0C, map_add, map_sub, map_pow] using h1
      rw [Localization.mk_pow, Localization.mk_pow, Localization.mk_mul,
        Localization.sub_mk, Localization.add_mk,
        ← Localization.mk_zero (1 : Submonoid.powers y0C),
        Localization.mk_eq_mk_iff, Localization.r_iff_exists]
      refine ⟨1, ?_⟩
      simp only [submonoid_coe_one, submonoid_coe_mul, submonoid_coe_pow, one_mul, mul_zero]
      linear_combination y0C ^ 4 * hrel
    rw [h0, zero_mul])

private def r0ToLocR1 : R0 ℂ 0 →+* Localization.Away w1C :=
  let xw : Localization.Away w1C :=
    Localization.mk u1C (⟨w1C, Submonoid.mem_powers w1C⟩ : Submonoid.powers w1C)
  let yw : Localization.Away w1C :=
    Localization.mk 1 (⟨w1C, Submonoid.mem_powers w1C⟩ : Submonoid.powers w1C)
  let ev : MvPolynomial (Fin 2) ℂ →+* Localization.Away w1C :=
    MvPolynomial.eval₂Hom
      ((algebraMap (R1 ℂ 0) (Localization.Away w1C)).comp (algebraMap ℂ (R1 ℂ 0)))
      (fun i : Fin 2 => match i with | 0 => xw | 1 => yw)
  Ideal.Quotient.lift (Ideal.span {polyG0 ℂ 0}) ev (by
    intro r hr
    rw [Ideal.mem_span_singleton] at hr
    rcases hr with ⟨s, rfl⟩
    rw [map_mul]
    have h0 : ev (polyG0 ℂ 0) = 0 := by
      simp only [ev, polyG0, map_add, map_sub, map_pow, eval₂Hom_X', map_zero, add_zero,
        xw, yw]
      have hrel : w1C - u1C ^ 3 + u1C * w1C ^ 2 = 0 := by
        have h1 : Ideal.Quotient.mk (Ideal.span {polyG1 ℂ 0})
            (X 1 - X 0 ^ 3 + X 0 * X 1 ^ 2 + C 0 * X 1 ^ 3) = 0 :=
          Ideal.Quotient.eq_zero_iff_mem.mpr (Ideal.subset_span rfl)
        simpa [u1C, w1C, map_add, map_sub, map_mul, map_pow] using h1
      rw [Localization.mk_pow, Localization.mk_pow, Localization.sub_mk, Localization.add_mk,
        ← Localization.mk_zero (1 : Submonoid.powers w1C),
        Localization.mk_eq_mk_iff, Localization.r_iff_exists]
      refine ⟨1, ?_⟩
      simp only [submonoid_coe_one, submonoid_coe_mul, submonoid_coe_pow, one_mul, mul_zero]
      linear_combination w1C ^ 3 * hrel
    rw [h0, zero_mul])

private def locR0ToLocR1 : Localization.Away y0C →+* Localization.Away w1C :=
  IsLocalization.lift (M := Submonoid.powers y0C) (g := r0ToLocR1) (by
    rintro ⟨_, k, rfl⟩
    rw [map_pow]
    have hu : r0ToLocR1 y0C =
        Localization.mk 1 (⟨w1C, Submonoid.mem_powers w1C⟩ : Submonoid.powers w1C) := by
      simp [r0ToLocR1, y0C]
    rw [hu, Localization.mk_pow]
    refine isUnit_iff_exists_inv.mpr ⟨Localization.mk (w1C ^ k) 1, ?_⟩
    rw [Localization.mk_mul, ← Localization.mk_one,
      Localization.mk_eq_mk_iff, Localization.r_iff_exists]
    refine ⟨1, ?_⟩
    simp)

private lemma w_nzd_R1 (q : MvPolynomial (Fin 2) ℂ)
    (hq : X 1 * q ∈ Ideal.span {polyG1 ℂ 0}) : q ∈ Ideal.span {polyG1 ℂ 0} := by
  rw [Ideal.mem_span_singleton] at hq ⊢
  rcases hq with ⟨h, hh⟩
  have hev0 : MvPolynomial.aeval (fun i : Fin 2 => match i with
      | 0 => (Polynomial.X : Polynomial ℂ) | 1 => 0) (X 1 * q) = 0 := by
    simp
  rw [hh, map_mul] at hev0
  have hg0 : MvPolynomial.aeval (fun i : Fin 2 => match i with
      | 0 => (Polynomial.X : Polynomial ℂ) | 1 => 0) (polyG1 ℂ 0) = -Polynomial.X ^ 3 := by
    simp [polyG1]
  rw [hg0] at hev0
  have hh0 : MvPolynomial.aeval (fun i : Fin 2 => match i with
      | 0 => (Polynomial.X : Polynomial ℂ) | 1 => 0) h = 0 :=
    (mul_eq_zero.mp hev0).resolve_left (neg_ne_zero.mpr (pow_ne_zero 3 Polynomial.X_ne_zero))
  have hdiv : (X 1 : MvPolynomial (Fin 2) ℂ) ∣ h := by
    have hcoeff0 : ∀ d : Fin 2 →₀ ℕ, d 1 = 0 → coeff d h = 0 := by
      intro d hd
      have hc := congr_arg (Polynomial.coeff · (d 0)) hh0
      simp only [Polynomial.coeff_zero] at hc
      rw [h.as_sum, map_sum, Polynomial.finsetSum_coeff] at hc
      have hsum : ∑ m ∈ h.support,
          (MvPolynomial.aeval (fun i : Fin 2 => match i with
            | 0 => (Polynomial.X : Polynomial ℂ) | 1 => 0) (monomial m (coeff m h))).coeff (d 0) =
          coeff d h := by
        rw [Finset.sum_eq_single d]
        · rw [MvPolynomial.monomial_eq, Finsupp.prod_fintype _ _ (fun _ => pow_zero _),
            Fin.prod_univ_two, hd, pow_zero, mul_one]
          simp
        · intro m _ hmd
          rw [MvPolynomial.monomial_eq, Finsupp.prod_fintype _ _ (fun _ => pow_zero _),
            Fin.prod_univ_two]
          by_cases hm1 : m 1 = 0
          · rw [hm1, pow_zero, mul_one]
            have hm0 : m 0 ≠ d 0 := fun he => hmd (by
              ext i; fin_cases i <;> [exact he; exact hm1.trans hd.symm])
            simp [Polynomial.coeff_C_mul, Polynomial.coeff_X_pow, hm0.symm]
          · simp [zero_pow hm1]
        · intro hdn
          have hc0 : coeff d h = 0 := Finsupp.notMem_support_iff.mp hdn
          rw [hc0, map_zero, map_zero, Polynomial.coeff_zero]
      rw [hsum] at hc
      exact hc
    refine ⟨∑ d ∈ h.support, monomial (d - Finsupp.single 1 1) (coeff d h), ?_⟩
    conv_lhs => rw [h.as_sum]
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun d hd => ?_
    have hd1 : 0 < d 1 := Nat.pos_of_ne_zero fun h0 =>
      Finsupp.mem_support_iff.mp hd (hcoeff0 d h0)
    rw [X, monomial_mul, one_mul]
    refine congr_arg (fun e => monomial e (coeff d h)) ?_
    ext i
    fin_cases i
    · simp
    · have h1 : (Finsupp.single (1 : Fin 2) 1 + (d - Finsupp.single 1 1) : Fin 2 →₀ ℕ) 1 = d 1 := by
        simp only [Finsupp.add_apply, Finsupp.tsub_apply, Finsupp.single_eq_same]
        omega
      exact h1.symm
  rcases hdiv with ⟨h', rfl⟩
  have hcancel : X 1 * q = X 1 * (polyG1 ℂ 0 * h') := by
    rw [hh]; ring
  exact ⟨h', mul_left_cancel₀ (MvPolynomial.X_ne_zero 1) hcancel⟩

private lemma r1ToLocR0_injective : Function.Injective r1ToLocR0 := by
  have hcomp : locR0ToLocR1.comp r1ToLocR0 = algebraMap (R1 ℂ 0) (Localization.Away w1C) := by
    apply Ideal.Quotient.ringHom_ext
    apply MvPolynomial.ringHom_ext
    · intro c
      simp only [RingHom.coe_comp, Function.comp_apply, r1ToLocR0, Ideal.Quotient.lift_mk,
        eval₂Hom_C, locR0ToLocR1, IsLocalization.lift_eq]
      change r0ToLocR1 (Ideal.Quotient.mk _ (C c)) = _
      simp [r0ToLocR1]
      rfl
    · intro i
      fin_cases i
      · simp only [RingHom.coe_comp, Function.comp_apply, r1ToLocR0, Ideal.Quotient.lift_mk,
          eval₂Hom_X']
        change locR0ToLocR1 (Localization.mk x0C
          (⟨y0C, ⟨1, pow_one _⟩⟩ : Submonoid.powers y0C)) =
          algebraMap (R1 ℂ 0) (Localization.Away w1C) u1C
        rw [Localization.mk_eq_mk', locR0ToLocR1, IsLocalization.lift_mk'_spec]
        change r0ToLocR1 x0C = r0ToLocR1 y0C * Localization.mk u1C 1
        have hx : r0ToLocR1 x0C =
            Localization.mk u1C (⟨w1C, Submonoid.mem_powers w1C⟩ : Submonoid.powers w1C) := by
          simp [r0ToLocR1, x0C]
        have hy : r0ToLocR1 y0C =
            Localization.mk 1 (⟨w1C, Submonoid.mem_powers w1C⟩ : Submonoid.powers w1C) := by
          simp [r0ToLocR1, y0C]
        rw [hx, hy, Localization.mk_mul, one_mul, mul_one]
      · simp only [RingHom.coe_comp, Function.comp_apply, r1ToLocR0, Ideal.Quotient.lift_mk,
          eval₂Hom_X']
        change locR0ToLocR1 (Localization.mk 1
          (⟨y0C, ⟨1, pow_one _⟩⟩ : Submonoid.powers y0C)) =
          algebraMap (R1 ℂ 0) (Localization.Away w1C) w1C
        rw [Localization.mk_eq_mk', locR0ToLocR1, IsLocalization.lift_mk'_spec]
        change r0ToLocR1 1 = r0ToLocR1 y0C * Localization.mk w1C 1
        have hy : r0ToLocR1 y0C =
            Localization.mk 1 (⟨w1C, ⟨1, pow_one _⟩⟩ : Submonoid.powers w1C) := by
          simp [r0ToLocR1, y0C]
        rw [map_one, hy, Localization.mk_mul, one_mul, mul_one, ← Localization.mk_one,
          Localization.mk_eq_mk_iff, Localization.r_iff_exists]
        exact ⟨1, by simp⟩
  intro a b hab
  have hsub : r1ToLocR0 (a - b) = 0 := by rw [map_sub, hab, sub_self]
  refine sub_eq_zero.mp ?_
  revert hsub
  refine Quotient.inductionOn' (a - b) fun p hp => ?_
  change r1ToLocR0 (Ideal.Quotient.mk (Ideal.span {polyG1 ℂ 0}) p) = 0 at hp
  change Ideal.Quotient.mk (Ideal.span {polyG1 ℂ 0}) p = 0
  rw [Ideal.Quotient.eq_zero_iff_mem]
  have hloc0 : algebraMap (R1 ℂ 0) (Localization.Away w1C) (Ideal.Quotient.mk _ p) = 0 := by
    rw [← hcomp, RingHom.comp_apply, hp, map_zero]
  rw [IsLocalization.map_eq_zero_iff (Submonoid.powers w1C)] at hloc0
  rcases hloc0 with ⟨⟨_, k, rfl⟩, hk⟩
  have hpow : X 1 ^ k * p ∈ Ideal.span {polyG1 ℂ 0} := by
    rw [← Ideal.Quotient.eq_zero_iff_mem, map_mul, map_pow]
    exact hk
  clear hp hk
  induction k generalizing p with
  | zero => simpa using hpow
  | succ k ih =>
    have hpow' : X 1 ^ k * (X 1 * p) ∈ Ideal.span {polyG1 ℂ 0} := by
      convert hpow using 1
      ring
    exact w_nzd_R1 p (ih (X 1 * p) hpow')

private instance instIsDomainR1C : IsDomain (R1 ℂ 0) :=
  r1ToLocR0_injective.isDomain r1ToLocR0

private instance instIsIntegralProjC : IsIntegral (Proj (gradF ℂ 0)) := by
  have hred : IsReduced (Proj (gradF ℂ 0)) := by
    have : ∀ b : (twoChartCover ℂ 0).openCover.I₀,
        IsReduced ((twoChartCover ℂ 0).openCover.X b) := by
      intro b
      cases b
      · have : IsDomain (HomogeneousLocalization.Away (gradF ℂ 0) (zBar ℂ 0)) :=
          (awayZEquiv ℂ 0).toMulEquiv.isDomain (R0 ℂ 0)
        change IsReduced (Spec (CommRingCat.of
          (HomogeneousLocalization.Away (gradF ℂ 0) (zBar ℂ 0))))
        infer_instance
      · have : IsDomain (HomogeneousLocalization.Away (gradF ℂ 0) (yBar ℂ 0)) :=
          (awayYEquiv ℂ 0).toMulEquiv.isDomain (R1 ℂ 0)
        change IsReduced (Spec (CommRingCat.of
          (HomogeneousLocalization.Away (gradF ℂ 0) (yBar ℂ 0))))
        infer_instance
    exact IsReduced.of_openCover (Proj (gradF ℂ 0)) (twoChartCover ℂ 0).openCover
  have hirr : IrreducibleSpace (Proj (gradF ℂ 0)) := by
    have hdomZ : IsDomain (HomogeneousLocalization.Away (gradF ℂ 0) (zBar ℂ 0)) :=
      (awayZEquiv ℂ 0).toMulEquiv.isDomain (R0 ℂ 0)
    have hdomY : IsDomain (HomogeneousLocalization.Away (gradF ℂ 0) (yBar ℂ 0)) :=
      (awayYEquiv ℂ 0).toMulEquiv.isDomain (R1 ℂ 0)
    have hirrZ :
        IsIrreducible (Proj.basicOpen (gradF ℂ 0) (zBar ℂ 0) : Set (Proj (gradF ℂ 0))) := by
      rw [← Proj.opensRange_awayι (gradF ℂ 0) (zBar ℂ 0) (zBar_mem ℂ 0) Nat.one_pos]
      simpa [Set.image_univ] using
        (IrreducibleSpace.isIrreducible_univ (Spec (CommRingCat.of
          (HomogeneousLocalization.Away (gradF ℂ 0) (zBar ℂ 0))))).image _
          (Proj.awayι (gradF ℂ 0) (zBar ℂ 0) (zBar_mem ℂ 0) Nat.one_pos).continuous.continuousOn
    have hirrY :
        IsIrreducible (Proj.basicOpen (gradF ℂ 0) (yBar ℂ 0) : Set (Proj (gradF ℂ 0))) := by
      rw [← Proj.opensRange_awayι (gradF ℂ 0) (yBar ℂ 0) (yBar_mem ℂ 0) Nat.one_pos]
      simpa [Set.image_univ] using
        (IrreducibleSpace.isIrreducible_univ (Spec (CommRingCat.of
          (HomogeneousLocalization.Away (gradF ℂ 0) (yBar ℂ 0))))).image _
          (Proj.awayι (gradF ℂ 0) (yBar ℂ 0) (yBar_mem ℂ 0) Nat.one_pos).continuous.continuousOn
    have hinter : ((Proj.basicOpen (gradF ℂ 0) (zBar ℂ 0) : Set (Proj (gradF ℂ 0))) ∩
        (Proj.basicOpen (gradF ℂ 0) (yBar ℂ 0) : Set (Proj (gradF ℂ 0)))).Nonempty := by
      let pBot : Spec (CommRingCat.of (HomogeneousLocalization.Away (gradF ℂ 0) (zBar ℂ 0))) :=
        ⟨⊥, Ideal.isPrime_bot⟩
      let x0 : Proj (gradF ℂ 0) :=
        Proj.awayι (gradF ℂ 0) (zBar ℂ 0) (zBar_mem ℂ 0) Nat.one_pos pBot
      refine ⟨x0, ?_, ?_⟩
      · have hx0 : x0 ∈ (Proj.awayι (gradF ℂ 0) (zBar ℂ 0) (zBar_mem ℂ 0) Nat.one_pos).opensRange :=
          ⟨pBot, rfl⟩
        rwa [Proj.opensRange_awayι] at hx0
      · have hyne : yzElem ℂ 0 ≠ 0 := by
          intro h
          have h1 := congr_arg (awayZToR0 ℂ 0) h
          rw [awayZToR0_apply ℂ 0 _ (yBar ℂ 0) 1 (by rw [val_yzElem]; simp), map_zero] at h1
          have h2 := congr_arg r0ToQuad h1
          simp [evalZHom, evalZMap, yBar, r0ToQuad, QuadPoly.ext_iff] at h2
        have hpre := Proj.awayι_preimage_basicOpen (𝒜 := gradF ℂ 0)
          (zBar_mem ℂ 0) Nat.one_pos (yBar_mem ℂ 0) Nat.one_pos
        change pBot ∈ Proj.awayι (gradF ℂ 0) (zBar ℂ 0) (zBar_mem ℂ 0) Nat.one_pos ⁻¹ᵁ
          Proj.basicOpen (gradF ℂ 0) (yBar ℂ 0)
        rw [hpre]
        have hloc_eq :
            HomogeneousLocalization.Away.isLocalizationElem (zBar_mem ℂ 0) (yBar_mem ℂ 0) =
            yzElem ℂ 0 := by
          apply HomogeneousLocalization.val_injective
          simp [HomogeneousLocalization.Away.isLocalizationElem, HomogeneousLocalization.Away.mk,
            yzElem]
        rw [hloc_eq]
        change yzElem ℂ 0 ∉ (⊥ : Ideal _)
        simpa using hyne
    refine { isPreirreducible_univ := ?_, toNonempty := ⟨hinter.some⟩ }
    intro U V hU hV hUn hVn
    have hit_inter : ∀ W : Set (Proj (gradF ℂ 0)), IsOpen W → W.Nonempty →
        (W ∩ ((Proj.basicOpen (gradF ℂ 0) (zBar ℂ 0) : Set (Proj (gradF ℂ 0))) ∩
          (Proj.basicOpen (gradF ℂ 0) (yBar ℂ 0) : Set (Proj (gradF ℂ 0))))).Nonempty := by
      intro W hW ⟨w, hw⟩
      rcases proj_mem_basicOpen_z_or_y ℂ 0 w with hz | hy
      · have h1 := hirrZ.isPreirreducible W
          (Proj.basicOpen (gradF ℂ 0) (yBar ℂ 0) : Set (Proj (gradF ℂ 0)))
          hW (Proj.basicOpen (gradF ℂ 0) (yBar ℂ 0)).isOpen ⟨w, hz, hw⟩ hinter
        rcases h1 with ⟨p, hpZ, hpW, hpY⟩
        exact ⟨p, hpW, hpZ, hpY⟩
      · have h1 := hirrY.isPreirreducible W
          (Proj.basicOpen (gradF ℂ 0) (zBar ℂ 0) : Set (Proj (gradF ℂ 0)))
          hW (Proj.basicOpen (gradF ℂ 0) (zBar ℂ 0)).isOpen ⟨w, hy, hw⟩
          (by rwa [Set.inter_comm])
        rcases h1 with ⟨p, hpY, hpW, hpZ⟩
        exact ⟨p, hpW, hpZ, hpY⟩
    have hU' := hit_inter U hU (by simpa using hUn)
    have hV' := hit_inter V hV (by simpa using hVn)
    rcases hU' with ⟨u, huU, huZ, _⟩
    rcases hV' with ⟨v, hvV, hvZ, _⟩
    rcases hirrZ.isPreirreducible U V hU hV ⟨u, huZ, huU⟩ ⟨v, hvZ, hvV⟩ with ⟨p, _, hpU, hpV⟩
    exact ⟨p, Set.mem_univ p, hpU, hpV⟩
  exact isIntegral_of_irreducibleSpace_of_isReduced (Proj (gradF ℂ 0))

/-! ### Part E: Flatness over `Dualℂ`, closed fiber `jMap c`, and `mkDeformation c` -/

private lemma loc_algebraMap_eq {R : Type*} [CommRing R] {S : Submonoid R} (r : R) :
    algebraMap R (Localization S) r = Localization.mk r 1 := rfl

private def inlDual : ℂ →+* Dualℂ where
  toFun := TrivSqZeroExt.inl
  map_one' := TrivSqZeroExt.inl_one _
  map_mul' a b := TrivSqZeroExt.inl_mul _ a b
  map_zero' := TrivSqZeroExt.inl_zero _
  map_add' := TrivSqZeroExt.inl_add _

private lemma dual_eq_inl_add_eps (a : Dualℂ) :
    a = inlDual a.fst + dualEps * inlDual a.snd := by
  apply TrivSqZeroExt.ext
  · simp [inlDual, dualEps, DualNumber.eps, -DualNumber.inr_eq_smul_eps]
  · simp [inlDual, dualEps, DualNumber.eps, -DualNumber.inr_eq_smul_eps,
      smul_eq_mul, MulOpposite.smul_eq_mul_unop]

private lemma dualEps_mul_self : dualEps * dualEps = 0 := by
  apply TrivSqZeroExt.ext <;>
    simp [dualEps, DualNumber.eps, -DualNumber.inr_eq_smul_eps]

private lemma smul_dualEps_eq (c : ℂ) : c • dualEps = dualEps * inlDual c := by
  apply TrivSqZeroExt.ext <;>
    simp [inlDual, dualEps, DualNumber.eps, -DualNumber.inr_eq_smul_eps,
      smul_eq_mul, MulOpposite.smul_eq_mul_unop]

private lemma dualAug_inlDual (c : ℂ) : dualAug (inlDual c) = c := rfl

private lemma dualAug_dualEps : dualAug dualEps = 0 := rfl

private lemma dualAug_smul_dualEps (c : ℂ) : dualAug (c • dualEps) = 0 := by
  rw [smul_dualEps_eq, map_mul, dualAug_dualEps, zero_mul]

private def mapInl2 : MvPolynomial (Fin 2) ℂ →+* MvPolynomial (Fin 2) Dualℂ :=
  MvPolynomial.map inlDual

private def mapAug2 : MvPolynomial (Fin 2) Dualℂ →+* MvPolynomial (Fin 2) ℂ :=
  MvPolynomial.map dualAug.toRingHom

private def sndPoly2 (P : MvPolynomial (Fin 2) Dualℂ) : MvPolynomial (Fin 2) ℂ :=
  ∑ m ∈ P.support, monomial m (coeff m P).snd

private lemma coeff_sndPoly2 (P : MvPolynomial (Fin 2) Dualℂ) (m : Fin 2 →₀ ℕ) :
    coeff m (sndPoly2 P) = (coeff m P).snd := by
  unfold sndPoly2
  rw [MvPolynomial.coeff_sum]
  by_cases hm : m ∈ P.support
  · rw [Finset.sum_eq_single m]
    · simp
    · intro b _ hbm
      simp [MvPolynomial.coeff_monomial, hbm]
    · intro h
      exact (h hm).elim
  · rw [Finset.sum_eq_zero]
    · have h0 : coeff m P = 0 := Finsupp.notMem_support_iff.mp hm
      simp [h0]
    · intro b hb
      have hbm : b ≠ m := fun he => hm (he ▸ hb)
      simp [MvPolynomial.coeff_monomial, hbm]

private lemma mapAug2_mapInl2 (p : MvPolynomial (Fin 2) ℂ) :
    mapAug2 (mapInl2 p) = p := by
  refine MvPolynomial.ext _ _ fun m => ?_
  simp [mapAug2, mapInl2, MvPolynomial.coeff_map, dualAug_inlDual]

private lemma poly2_decomp (P : MvPolynomial (Fin 2) Dualℂ) :
    P = mapInl2 (mapAug2 P) + C dualEps * mapInl2 (sndPoly2 P) := by
  refine MvPolynomial.ext _ _ fun m => ?_
  rw [MvPolynomial.coeff_add, MvPolynomial.coeff_C_mul]
  simp only [mapInl2, mapAug2, MvPolynomial.coeff_map, coeff_sndPoly2]
  exact dual_eq_inl_add_eps (coeff m P)

private lemma mapAug2_decomp (p q : MvPolynomial (Fin 2) ℂ) :
    mapAug2 (mapInl2 p + C dualEps * mapInl2 q) = p := by
  rw [map_add, map_mul, mapAug2_mapInl2]
  have h0 : mapAug2 (C dualEps) = 0 := by
    simp [mapAug2, MvPolynomial.map_C, dualAug_dualEps]
  rw [h0, zero_mul, add_zero]

private lemma sndPoly2_decomp (p q : MvPolynomial (Fin 2) ℂ) :
    sndPoly2 (mapInl2 p + C dualEps * mapInl2 q) = q := by
  refine MvPolynomial.ext _ _ fun m => ?_
  rw [coeff_sndPoly2, MvPolynomial.coeff_add, MvPolynomial.coeff_C_mul]
  simp [mapInl2, MvPolynomial.coeff_map, inlDual, dualEps, DualNumber.eps,
    -DualNumber.inr_eq_smul_eps, smul_eq_mul, MulOpposite.smul_eq_mul_unop]

private abbrev dualIdeal (f₀ g : MvPolynomial (Fin 2) ℂ) : Ideal (MvPolynomial (Fin 2) Dualℂ) :=
  Ideal.span {mapInl2 f₀ + C dualEps * mapInl2 g}

private abbrev DualQuot (f₀ g : MvPolynomial (Fin 2) ℂ) : Type :=
  MvPolynomial (Fin 2) Dualℂ ⧸ dualIdeal f₀ g

private lemma dual_quot_eps_mul_iff (f₀ g : MvPolynomial (Fin 2) ℂ) (hf₀ : f₀ ≠ 0)
    (p : MvPolynomial (Fin 2) ℂ) :
    C dualEps * mapInl2 p ∈ dualIdeal f₀ g ↔ p ∈ Ideal.span {f₀} := by
  rw [Ideal.mem_span_singleton, Ideal.mem_span_singleton]
  constructor
  · rintro ⟨H, hH⟩
    rw [poly2_decomp H] at hH
    have hmul : (mapInl2 f₀ + C dualEps * mapInl2 g) *
        (mapInl2 (mapAug2 H) + C dualEps * mapInl2 (sndPoly2 H)) =
        mapInl2 (f₀ * mapAug2 H) + C dualEps * mapInl2 (f₀ * sndPoly2 H + g * mapAug2 H) := by
      have he2 : (C dualEps : MvPolynomial (Fin 2) Dualℂ) * C dualEps = 0 := by
        rw [← map_mul, dualEps_mul_self, map_zero]
      simp only [map_add, map_mul]
      linear_combination (mapInl2 g * mapInl2 (sndPoly2 H)) * he2
    rw [hmul] at hH
    have hfst := congr_arg mapAug2 hH
    rw [mapAug2_decomp, show mapAug2 (C dualEps * mapInl2 p) = 0 by
      simp [mapAug2, MvPolynomial.map_C, dualAug_dualEps]] at hfst
    have hh0 : mapAug2 H = 0 := (mul_eq_zero.mp hfst.symm).resolve_left hf₀
    have hsnd := congr_arg sndPoly2 hH
    rw [sndPoly2_decomp, show C dualEps * mapInl2 p = mapInl2 0 + C dualEps * mapInl2 p by
      simp, sndPoly2_decomp, hh0, mul_zero, add_zero] at hsnd
    exact ⟨sndPoly2 H, hsnd⟩
  · rintro ⟨q, rfl⟩
    refine ⟨C dualEps * mapInl2 q, ?_⟩
    have he2 : (C dualEps : MvPolynomial (Fin 2) Dualℂ) * C dualEps = 0 := by
      rw [← map_mul, dualEps_mul_self, map_zero]
    simp only [map_mul]
    linear_combination -(mapInl2 g * mapInl2 q) * he2

private lemma dual_quot_aug_ker (f₀ g : MvPolynomial (Fin 2) ℂ)
    (P : MvPolynomial (Fin 2) Dualℂ) :
    mapAug2 P ∈ Ideal.span {f₀} ↔
      ∃ q : MvPolynomial (Fin 2) ℂ,
        Ideal.Quotient.mk (dualIdeal f₀ g) P =
          Ideal.Quotient.mk (dualIdeal f₀ g) (C dualEps * mapInl2 q) := by
  constructor
  · intro hP
    rw [Ideal.mem_span_singleton] at hP
    rcases hP with ⟨h, hh⟩
    refine ⟨sndPoly2 P - g * h, ?_⟩
    rw [Ideal.Quotient.eq, Ideal.mem_span_singleton]
    refine ⟨mapInl2 h, ?_⟩
    have hdec := poly2_decomp P
    rw [hh] at hdec
    calc P - C dualEps * mapInl2 (sndPoly2 P - g * h)
        = (mapInl2 (f₀ * h) + C dualEps * mapInl2 (sndPoly2 P)) -
            C dualEps * mapInl2 (sndPoly2 P - g * h) := by rw [← hdec]
      _ = (mapInl2 f₀ + C dualEps * mapInl2 g) * mapInl2 h := by
            simp only [map_sub, map_mul]; ring
  · rintro ⟨q, hq⟩
    rw [Ideal.Quotient.eq, Ideal.mem_span_singleton] at hq
    rcases hq with ⟨H, hH⟩
    have h1 := congr_arg mapAug2 hH
    have he0 : mapAug2 (C dualEps) = 0 := by
      simp [mapAug2, MvPolynomial.map_C, dualAug_dualEps]
    simp only [map_sub, map_mul, map_add, mapAug2_mapInl2, he0, zero_mul, sub_zero, add_zero] at h1
    rw [Ideal.mem_span_singleton]
    exact ⟨mapAug2 H, h1⟩

private def augQuot2 (f₀ g : MvPolynomial (Fin 2) ℂ) :
    DualQuot f₀ g →+* (MvPolynomial (Fin 2) ℂ ⧸ Ideal.span {f₀}) :=
  Ideal.Quotient.lift (dualIdeal f₀ g)
    ((Ideal.Quotient.mk (Ideal.span {f₀})).comp mapAug2) (by
      intro P hP
      rw [Ideal.mem_span_singleton] at hP
      rcases hP with ⟨H, rfl⟩
      simp only [RingHom.coe_comp, Function.comp_apply, map_mul, map_add, mapAug2_mapInl2]
      have h0 : mapAug2 (C dualEps) = 0 := by
        simp [mapAug2, MvPolynomial.map_C, dualAug_dualEps]
      have hf : Ideal.Quotient.mk (Ideal.span {f₀}) f₀ = 0 :=
        Ideal.Quotient.eq_zero_iff_mem.mpr (Ideal.subset_span rfl)
      rw [h0, map_zero, zero_mul, add_zero, hf, zero_mul])

private lemma dual_quot_free (f₀ g : MvPolynomial (Fin 2) ℂ) (hf₀ : f₀ ≠ 0) :
    Module.Free Dualℂ (DualQuot f₀ g) := by
  let Q₀ := MvPolynomial (Fin 2) ℂ ⧸ Ideal.span {f₀}
  let B := Module.Basis.ofVectorSpace ℂ Q₀
  let rep : Module.Basis.ofVectorSpaceIndex ℂ Q₀ → MvPolynomial (Fin 2) ℂ :=
    fun i => (Ideal.Quotient.mk_surjective (B i)).choose
  have hrep : ∀ i, Ideal.Quotient.mk (Ideal.span {f₀}) (rep i) = B i :=
    fun i => (Ideal.Quotient.mk_surjective (B i)).choose_spec
  let v : Module.Basis.ofVectorSpaceIndex ℂ Q₀ → DualQuot f₀ g :=
    fun i => Ideal.Quotient.mk (dualIdeal f₀ g) (mapInl2 (rep i))
  let e : (Module.Basis.ofVectorSpaceIndex ℂ Q₀ →₀ Dualℂ) →ₗ[Dualℂ] DualQuot f₀ g :=
    Finsupp.linearCombination Dualℂ v
  have hsmul_mk : ∀ (r : Dualℂ) (p : MvPolynomial (Fin 2) Dualℂ),
      r • (Ideal.Quotient.mk (dualIdeal f₀ g) p : DualQuot f₀ g) =
        Ideal.Quotient.mk (dualIdeal f₀ g) (C r * p) := fun r p => by
    change Ideal.Quotient.mk (dualIdeal f₀ g) (r • p) = _
    rw [MvPolynomial.smul_eq_C_mul]
  have hsmul0 : ∀ (z : ℂ) (q : Q₀),
      z • q = Ideal.Quotient.mk (Ideal.span {f₀}) (C z) * q := fun z q =>
    Quotient.inductionOn' q fun p => by
      change Ideal.Quotient.mk (Ideal.span {f₀}) (z • p) =
        Ideal.Quotient.mk (Ideal.span {f₀}) (C z) * Ideal.Quotient.mk (Ideal.span {f₀}) p
      rw [← map_mul, MvPolynomial.smul_eq_C_mul]
  have haug_v : ∀ c : Module.Basis.ofVectorSpaceIndex ℂ Q₀ →₀ Dualℂ,
      augQuot2 f₀ g (e c) =
        Finsupp.linearCombination ℂ B (c.mapRange dualAug (map_zero _)) := by
    intro c
    simp only [e, Finsupp.linearCombination_apply, Finsupp.sum, map_sum]
    rw [Finset.sum_subset (Finsupp.support_mapRange)]
    · refine Finset.sum_congr rfl fun i _ => ?_
      rw [Finsupp.mapRange_apply]
      dsimp only [v]
      rw [hsmul_mk]
      simp only [augQuot2, Ideal.Quotient.lift_mk, RingHom.coe_comp, Function.comp_apply,
        map_mul, mapAug2_mapInl2, hrep]
      rw [mapAug2, MvPolynomial.map_C, hsmul0]
      rfl
    · intro i _ hi
      have h0 : dualAug (c i) = 0 := by
        simpa [Finsupp.mem_support_iff] using hi
      simp [h0]
  have hinj : Function.Injective e := by
    rw [injective_iff_map_eq_zero]
    intro c hc
    have hfst : c.mapRange dualAug (map_zero _) = 0 := by
      have h1 := congr_arg (augQuot2 f₀ g) hc
      rw [haug_v, map_zero] at h1
      exact B.repr.symm.injective (by simpa [Module.Basis.repr_symm_apply] using h1)
    have hci_fst : ∀ i, (c i).fst = 0 := fun i => by
      have := DFunLike.congr_fun hfst i
      exact this
    let c₁ : Module.Basis.ofVectorSpaceIndex ℂ Q₀ →₀ ℂ :=
      c.mapRange TrivSqZeroExt.snd TrivSqZeroExt.snd_zero
    have hec : e c = Ideal.Quotient.mk (dualIdeal f₀ g)
        (C dualEps * mapInl2 (∑ i ∈ c.support, C (c i).snd * rep i)) := by
      simp only [e, Finsupp.linearCombination_apply, Finsupp.sum, map_sum, Finset.mul_sum]
      refine Finset.sum_congr rfl fun i _ => ?_
      dsimp only [v]
      rw [hsmul_mk]
      have hci : c i = dualEps * inlDual (c i).snd := by
        have := dual_eq_inl_add_eps (c i)
        rw [hci_fst i, map_zero, zero_add] at this
        exact this
      conv_lhs => rw [hci]
      congr 1
      simp only [map_mul, mapInl2, MvPolynomial.map_C]
      ring
    rw [hec, Ideal.Quotient.eq_zero_iff_mem, dual_quot_eps_mul_iff f₀ g hf₀] at hc
    have hsum0 : Finsupp.linearCombination ℂ B c₁ = 0 := by
      simp only [Finsupp.linearCombination_apply, Finsupp.sum]
      have hsub : c₁.support ⊆ c.support := Finsupp.support_mapRange
      rw [Finset.sum_subset hsub]
      · have hmk0 : Ideal.Quotient.mk (Ideal.span {f₀})
            (∑ i ∈ c.support, C (c i).snd * rep i) = 0 :=
          Ideal.Quotient.eq_zero_iff_mem.mpr hc
        rw [map_sum] at hmk0
        rw [← hmk0]
        refine Finset.sum_congr rfl fun i _ => ?_
        rw [map_mul, hrep, hsmul0, Finsupp.mapRange_apply]
      · intro i _ hi
        have h0 : c₁ i = 0 := by simpa [Finsupp.mem_support_iff] using hi
        rw [h0, zero_smul]
    have hc1_0 : c₁ = 0 :=
      B.repr.symm.injective (by simpa [Module.Basis.repr_symm_apply] using hsum0)
    ext i
    · exact hci_fst i
    · have h0 := DFunLike.congr_fun hc1_0 i
      simpa [c₁, Finsupp.mapRange_apply] using h0
  have hsurj : Function.Surjective e := by
    intro x
    let c₀ : Module.Basis.ofVectorSpaceIndex ℂ Q₀ →₀ ℂ := B.repr (augQuot2 f₀ g x)
    let c₀D : Module.Basis.ofVectorSpaceIndex ℂ Q₀ →₀ Dualℂ :=
      c₀.mapRange inlDual (map_zero _)
    have haug0 : augQuot2 f₀ g (x - e c₀D) = 0 := by
      rw [map_sub, haug_v]
      have hmap : c₀D.mapRange dualAug (map_zero _) = c₀ := by
        ext i; simp [c₀D, dualAug_inlDual]
      rw [hmap, Module.Basis.linearCombination_repr, sub_self]
    obtain ⟨P, hP⟩ := Ideal.Quotient.mk_surjective (x - e c₀D)
    rw [← hP] at haug0
    have hmem : mapAug2 P ∈ Ideal.span {f₀} :=
      Ideal.Quotient.eq_zero_iff_mem.mp haug0
    obtain ⟨q, hq⟩ := (dual_quot_aug_ker f₀ g P).mp hmem
    let c₁ : Module.Basis.ofVectorSpaceIndex ℂ Q₀ →₀ ℂ :=
      B.repr (Ideal.Quotient.mk (Ideal.span {f₀}) q)
    let c₁D : Module.Basis.ofVectorSpaceIndex ℂ Q₀ →₀ Dualℂ :=
      c₁.mapRange (fun z => dualEps * inlDual z) (by simp)
    refine ⟨c₀D + c₁D, ?_⟩
    rw [map_add]
    have hdiff : x - e c₀D = e c₁D := by
      rw [← hP, hq]
      have hlin : Ideal.Quotient.mk (Ideal.span {f₀}) q =
          Ideal.Quotient.mk (Ideal.span {f₀}) (∑ i ∈ c₁.support, C (c₁ i) * rep i) := by
        rw [← Module.Basis.linearCombination_repr B (Ideal.Quotient.mk (Ideal.span {f₀}) q)]
        simp only [c₁, Finsupp.linearCombination_apply, Finsupp.sum, map_sum]
        refine Finset.sum_congr rfl fun i _ => ?_
        rw [map_mul, hrep, hsmul0]
      have hsub_mem : q - ∑ i ∈ c₁.support, C (c₁ i) * rep i ∈ Ideal.span {f₀} :=
        Ideal.Quotient.eq.mp hlin
      have heps_eq : Ideal.Quotient.mk (dualIdeal f₀ g) (C dualEps * mapInl2 q) =
          Ideal.Quotient.mk (dualIdeal f₀ g)
            (C dualEps * mapInl2 (∑ i ∈ c₁.support, C (c₁ i) * rep i)) := by
        rw [Ideal.Quotient.eq, ← mul_sub, ← map_sub, dual_quot_eps_mul_iff f₀ g hf₀]
        exact hsub_mem
      rw [heps_eq]
      simp only [e, Finsupp.linearCombination_apply, Finsupp.sum, map_sum, Finset.mul_sum]
      change _ = ∑ i ∈ (c₁.mapRange (fun z => dualEps * inlDual z) (by simp)).support,
        c₁D i • v i
      rw [Finset.sum_subset (Finsupp.support_mapRange)]
      · refine Finset.sum_congr rfl fun i _ => ?_
        dsimp only [v]
        rw [hsmul_mk]
        congr 1
        simp only [c₁D, Finsupp.mapRange_apply, map_mul, mapInl2, MvPolynomial.map_C]
        ring
      · intro i _ hi
        have h0 : dualEps * inlDual (c₁ i) = 0 := by
          simpa [c₁D, Finsupp.mem_support_iff] using hi
        dsimp only [v]
        rw [hsmul_mk]
        simp only [c₁D, Finsupp.mapRange_apply, h0, map_zero, zero_mul]
    rw [← hdiff]
    abel
  exact Module.Free.of_equiv (LinearEquiv.ofBijective e ⟨hinj, hsurj⟩)

private lemma dual_quot_isPushout_gen (f₀ g : MvPolynomial (Fin 2) ℂ)
    (p : MvPolynomial (Fin 2) Dualℂ) (hp : p = mapInl2 f₀ + C dualEps * mapInl2 g)
    {B D : Type} [CommRing B] [CommRing D]
    (eB : B ≃+* (MvPolynomial (Fin 2) Dualℂ ⧸ Ideal.span {p}))
    (eD : D ≃+* (MvPolynomial (Fin 2) ℂ ⧸ Ideal.span {f₀}))
    (f : Dualℂ →+* B) (h : B →+* D) (k : ℂ →+* D)
    (hf : ∀ r, eB (f r) = Ideal.Quotient.mk (Ideal.span {p}) (C r))
    (hh : ∀ (b : B) (P : MvPolynomial (Fin 2) Dualℂ),
      eB b = Ideal.Quotient.mk (Ideal.span {p}) P →
        eD (h b) = Ideal.Quotient.mk (Ideal.span {f₀}) (mapAug2 P))
    (hk : ∀ z, eD (k z) = Ideal.Quotient.mk (Ideal.span {f₀}) (C z)) :
    IsPushout (CommRingCat.ofHom f) (CommRingCat.ofHom dualAug.toRingHom)
      (CommRingCat.ofHom h) (CommRingCat.ofHom k) := by
  subst hp
  have hw : CommRingCat.ofHom f ≫ CommRingCat.ofHom h =
      CommRingCat.ofHom dualAug.toRingHom ≫ CommRingCat.ofHom k := by
    apply CommRingCat.hom_ext
    apply RingHom.ext
    intro r
    simp only [CommRingCat.hom_comp, CommRingCat.hom_ofHom, RingHom.coe_comp, Function.comp_apply]
    apply eD.injective
    rw [hh (f r) (C r) (hf r), hk]
    simp [mapAug2, MvPolynomial.map_C]
  have hf_symm : ∀ r : Dualℂ, eB.symm (Ideal.Quotient.mk (dualIdeal f₀ g) (C r)) = f r :=
    fun r => eB.injective (by rw [eB.apply_symm_apply, hf])
  let liftQ (s : PushoutCocone (CommRingCat.ofHom f) (CommRingCat.ofHom dualAug.toRingHom)) :
      (MvPolynomial (Fin 2) ℂ ⧸ Ideal.span {f₀}) →+* s.pt :=
    Ideal.Quotient.lift (Ideal.span {f₀})
      ((s.inl.hom.comp eB.symm.toRingHom).comp
        ((Ideal.Quotient.mk (dualIdeal f₀ g)).comp mapInl2))
      (by
        have huv : ∀ r : Dualℂ, s.inl.hom (f r) = s.inr.hom (dualAug r) := fun r => by
          have hc := congr_arg (fun m => m.hom r) s.condition
          simpa [CommRingCat.hom_comp, CommRingCat.hom_ofHom] using hc
        have heps0 : s.inl.hom (f dualEps) = 0 := by rw [huv, dualAug_dualEps, map_zero]
        intro p hp
        rw [Ideal.mem_span_singleton] at hp
        rcases hp with ⟨q, rfl⟩
        simp only [RingHom.coe_comp, Function.comp_apply, map_mul]
        have h0 : Ideal.Quotient.mk (dualIdeal f₀ g) (mapInl2 f₀ + C dualEps * mapInl2 g) = 0 :=
          Ideal.Quotient.eq_zero_iff_mem.mpr (Ideal.subset_span rfl)
        have h0' := congr_arg (fun x => s.inl.hom (eB.symm x)) h0
        simp only [map_add, map_mul, map_zero, hf_symm, heps0, zero_mul, add_zero] at h0'
        change s.inl.hom (eB.symm (Ideal.Quotient.mk (dualIdeal f₀ g) (mapInl2 f₀))) * _ = 0
        rw [h0', zero_mul])
  let desc (s : PushoutCocone (CommRingCat.ofHom f) (CommRingCat.ofHom dualAug.toRingHom)) :
      CommRingCat.of D ⟶ s.pt :=
    CommRingCat.ofHom ((liftQ s).comp eD.toRingHom)
  have hdesc_mk : ∀ (s : PushoutCocone (CommRingCat.ofHom f) (CommRingCat.ofHom dualAug.toRingHom))
      (d : D) (p : MvPolynomial (Fin 2) ℂ),
      eD d = Ideal.Quotient.mk (Ideal.span {f₀}) p →
        (desc s).hom d = s.inl.hom (eB.symm (Ideal.Quotient.mk (dualIdeal f₀ g) (mapInl2 p))) := by
    intro s d p hp
    change liftQ s (eD d) = _
    rw [hp]
    rfl
  refine ⟨⟨hw⟩, ⟨PushoutCocone.IsColimit.mk hw desc ?_ ?_ ?_⟩⟩
  · intro s
    apply CommRingCat.hom_ext
    apply RingHom.ext
    intro b
    simp only [CommRingCat.hom_comp, CommRingCat.hom_ofHom, RingHom.coe_comp, Function.comp_apply]
    have huv : ∀ r : Dualℂ, s.inl.hom (f r) = s.inr.hom (dualAug r) := fun r => by
      have hc := congr_arg (fun m => m.hom r) s.condition
      simpa [CommRingCat.hom_comp, CommRingCat.hom_ofHom] using hc
    have heps0 : s.inl.hom (f dualEps) = 0 := by rw [huv, dualAug_dualEps, map_zero]
    obtain ⟨P, hP⟩ := Ideal.Quotient.mk_surjective (eB b)
    have hb_eq : b = eB.symm (Ideal.Quotient.mk (dualIdeal f₀ g) P) :=
      eB.injective (by rw [eB.apply_symm_apply, hP])
    have hed : eD (h b) = Ideal.Quotient.mk (Ideal.span {f₀}) (mapAug2 P) :=
      hh b P hP.symm
    rw [hdesc_mk s (h b) (mapAug2 P) hed, hb_eq]
    conv_rhs => rw [poly2_decomp P]
    simp only [map_add, map_mul, hf_symm, heps0, zero_mul, add_zero]
  · intro s
    apply CommRingCat.hom_ext
    apply RingHom.ext
    intro z
    simp only [CommRingCat.hom_comp, CommRingCat.hom_ofHom, RingHom.coe_comp, Function.comp_apply]
    have huv : ∀ r : Dualℂ, s.inl.hom (f r) = s.inr.hom (dualAug r) := fun r => by
      have hc := congr_arg (fun m => m.hom r) s.condition
      simpa [CommRingCat.hom_comp, CommRingCat.hom_ofHom] using hc
    rw [hdesc_mk s (k z) (C z) (hk z)]
    have hC : mapInl2 (C z) = C (inlDual z) := MvPolynomial.map_C inlDual z
    rw [hC, hf_symm, huv, dualAug_inlDual]
  · intro s m hml _
    apply CommRingCat.hom_ext
    apply RingHom.ext
    intro d
    obtain ⟨p, hp⟩ := Ideal.Quotient.mk_surjective (eD d)
    let b : B := eB.symm (Ideal.Quotient.mk (dualIdeal f₀ g) (mapInl2 p))
    have hhb : h b = d := by
      apply eD.injective
      rw [hh b (mapInl2 p) (eB.apply_symm_apply _), ← hp, mapAug2_mapInl2]
    have hml' := congr_arg (fun q => q.hom b) hml
    simp only [CommRingCat.hom_comp, CommRingCat.hom_ofHom, RingHom.coe_comp,
      Function.comp_apply, hhb] at hml'
    rw [hml', hdesc_mk s d p hp.symm]

private lemma polyG0_dual_eq (c : ℂ) :
    polyG0 Dualℂ (c • dualEps) = mapInl2 (polyG0 ℂ 0) + C dualEps * mapInl2 (C c) := by
  simp only [polyG0, mapInl2, map_add, map_sub, map_pow, MvPolynomial.map_X, MvPolynomial.map_C,
    map_zero, add_zero, smul_dualEps_eq, map_mul]

private lemma polyG1_dual_eq (c : ℂ) :
    polyG1 Dualℂ (c • dualEps) =
      mapInl2 (polyG1 ℂ 0) + C dualEps * mapInl2 (C c * X 1 ^ 3) := by
  simp only [polyG1, mapInl2, map_add, map_sub, map_mul, map_pow, MvPolynomial.map_X,
    MvPolynomial.map_C, map_zero, zero_mul, add_zero, smul_dualEps_eq]
  ring

private lemma polyG0_C_ne_zero : polyG0 ℂ 0 ≠ 0 := by
  intro h
  have hv := congr_arg (MvPolynomial.aeval (fun i : Fin 2 =>
    match i with | 0 => (0 : ℂ) | 1 => 1)) h
  simp [polyG0] at hv

private lemma polyG1_C_ne_zero : polyG1 ℂ 0 ≠ 0 := by
  intro h
  have hv := congr_arg (MvPolynomial.aeval (fun i : Fin 2 =>
    match i with | 0 => (0 : ℂ) | 1 => 1)) h
  simp [polyG1] at hv

private instance instFlatProjMapDual (c : ℂ) : Flat (projMap Dualℂ (c • dualEps)) := by
  have : ∀ i : (twoChartCover Dualℂ (c • dualEps)).openCover.I₀,
      IsAffine ((twoChartCover Dualℂ (c • dualEps)).openCover.X i) := by
    intro i
    cases i <;> dsimp [twoChartCover] <;> infer_instance
  refine HasRingHomProperty.of_source_openCover (P := @Flat.{0})
    (twoChartCover Dualℂ (c • dualEps)).openCover fun b => ?_
  rw [← HasRingHomProperty.iff_of_isAffine (P := @Flat.{0})]
  change Flat ((twoChartCover Dualℂ (c • dualEps)).f b ≫ projMap Dualℂ (c • dualEps))
  cases b
  · rw [twoChartCover_f_false_comp_projMap]
    refine (HasRingHomProperty.Spec_iff (P := @Flat.{0})).mpr ?_
    let : Algebra Dualℂ (HomogeneousLocalization.Away (gradF Dualℂ (c • dualEps))
        (zBar Dualℂ (c • dualEps))) := (algRZ Dualℂ (c • dualEps)).toAlgebra
    have hfree : Module.Free Dualℂ (R0 Dualℂ (c • dualEps)) := by
      change Module.Free Dualℂ (MvPolynomial (Fin 2) Dualℂ ⧸
        Ideal.span {polyG0 Dualℂ (c • dualEps)})
      rw [polyG0_dual_eq c]
      exact dual_quot_free (polyG0 ℂ 0) (C c) polyG0_C_ne_zero
    let eqv : R0 Dualℂ (c • dualEps) ≃ₐ[Dualℂ]
        HomogeneousLocalization.Away (gradF Dualℂ (c • dualEps)) (zBar Dualℂ (c • dualEps)) :=
      AlgEquiv.ofRingEquiv (f := (awayZEquiv Dualℂ (c • dualEps)).symm) (by
        intro r
        have := RingHom.congr_fun (awayZToR0_comp_algRZ Dualℂ (c • dualEps)) r
        change (awayZEquiv Dualℂ (c • dualEps)).symm (algebraMap Dualℂ (R0 Dualℂ _) r) =
          algRZ Dualℂ _ r
        rw [← this]
        exact (awayZEquiv Dualℂ _).symm_apply_apply (algRZ Dualℂ _ r))
    have : Module.Free Dualℂ (HomogeneousLocalization.Away (gradF Dualℂ (c • dualEps))
        (zBar Dualℂ (c • dualEps))) := Module.Free.of_equiv eqv.toLinearEquiv
    exact (inferInstance : Module.Flat Dualℂ (HomogeneousLocalization.Away
      (gradF Dualℂ (c • dualEps)) (zBar Dualℂ (c • dualEps))))
  · rw [twoChartCover_f_true_comp_projMap]
    refine (HasRingHomProperty.Spec_iff (P := @Flat.{0})).mpr ?_
    let : Algebra Dualℂ (HomogeneousLocalization.Away (gradF Dualℂ (c • dualEps))
        (yBar Dualℂ (c • dualEps))) := (algRY Dualℂ (c • dualEps)).toAlgebra
    have hfree : Module.Free Dualℂ (R1 Dualℂ (c • dualEps)) := by
      change Module.Free Dualℂ (MvPolynomial (Fin 2) Dualℂ ⧸
        Ideal.span {polyG1 Dualℂ (c • dualEps)})
      rw [polyG1_dual_eq c]
      exact dual_quot_free (polyG1 ℂ 0) (C c * X 1 ^ 3) polyG1_C_ne_zero
    let eqv : R1 Dualℂ (c • dualEps) ≃ₐ[Dualℂ]
        HomogeneousLocalization.Away (gradF Dualℂ (c • dualEps)) (yBar Dualℂ (c • dualEps)) :=
      AlgEquiv.ofRingEquiv (f := (awayYEquiv Dualℂ (c • dualEps)).symm) (by
        intro r
        have := RingHom.congr_fun (awayYToR1_comp_algRY Dualℂ (c • dualEps)) r
        change (awayYEquiv Dualℂ (c • dualEps)).symm (algebraMap Dualℂ (R1 Dualℂ _) r) =
          algRY Dualℂ _ r
        rw [← this]
        exact (awayYEquiv Dualℂ _).symm_apply_apply (algRY Dualℂ _ r))
    have : Module.Free Dualℂ (HomogeneousLocalization.Away (gradF Dualℂ (c • dualEps))
        (yBar Dualℂ (c • dualEps))) := Module.Free.of_equiv eqv.toLinearEquiv
    exact (inferInstance : Module.Flat Dualℂ (HomogeneousLocalization.Away
      (gradF Dualℂ (c • dualEps)) (yBar Dualℂ (c • dualEps))))

private def augQuotF (c : ℂ) : QuotF Dualℂ (c • dualEps) →+* QuotF ℂ 0 :=
  Ideal.Quotient.lift (idealF Dualℂ (c • dualEps))
    ((Ideal.Quotient.mk (idealF ℂ 0)).comp (MvPolynomial.map dualAug.toRingHom)) (by
      intro p hp
      rw [Ideal.mem_span_singleton] at hp
      rcases hp with ⟨q, rfl⟩
      simp only [RingHom.coe_comp, Function.comp_apply, map_mul]
      have h0 : MvPolynomial.map dualAug.toRingHom (polyF Dualℂ (c • dualEps)) = polyF ℂ 0 := by
        simp [polyF, MvPolynomial.map_C, MvPolynomial.map_X, dualAug_dualEps]
      rw [h0]
      have hmem : Ideal.Quotient.mk (idealF ℂ 0) (polyF ℂ 0) = 0 :=
        Ideal.Quotient.eq_zero_iff_mem.mpr (Ideal.subset_span rfl)
      rw [hmem, zero_mul])

private def augGraded (c : ℂ) : gradF Dualℂ (c • dualEps) →+*ᵍ gradF ℂ 0 where
  __ := augQuotF c
  map_mem := by
    rintro n _ ⟨p, hp, rfl⟩
    refine ⟨MvPolynomial.map dualAug.toRingHom p, ?_, rfl⟩
    intro d hd
    rw [MvPolynomial.coeff_map] at hd
    exact hp fun h0 => hd (by rw [h0, map_zero])

private lemma augGraded_irrel (c : ℂ) :
    HomogeneousIdeal.irrelevant (gradF ℂ 0) ≤
      (HomogeneousIdeal.irrelevant (gradF Dualℂ (c • dualEps))).map (augGraded c) := by
  change (HomogeneousIdeal.irrelevant (gradF ℂ 0)).toIdeal ≤
    ((HomogeneousIdeal.irrelevant (gradF Dualℂ (c • dualEps))).map (augGraded c)).toIdeal
  rw [HomogeneousIdeal.toIdeal_irrelevant_le]
  intro i hi x hx
  rcases hx with ⟨p, hp, rfl⟩
  let y : QuotF Dualℂ (c • dualEps) := Ideal.Quotient.mk _ (MvPolynomial.map inlDual p)
  have hy_mem : y ∈ gradF Dualℂ (c • dualEps) i := by
    refine ⟨MvPolynomial.map inlDual p, ?_, rfl⟩
    intro d hd
    rw [MvPolynomial.coeff_map] at hd
    exact hp fun h0 => hd (by rw [h0, map_zero])
  have hy_irrel : y ∈ (HomogeneousIdeal.irrelevant (gradF Dualℂ (c • dualEps))).toIdeal :=
    HomogeneousIdeal.mem_irrelevant_of_mem _ hi hy_mem
  have hmap : augGraded c y = Ideal.Quotient.mk (idealF ℂ 0) p := by
    change Ideal.Quotient.mk (idealF ℂ 0)
      (MvPolynomial.map dualAug.toRingHom (MvPolynomial.map inlDual p)) = _
    congr 1
    refine MvPolynomial.ext _ _ fun m => ?_
    simp [MvPolynomial.coeff_map, dualAug_inlDual]
  change Ideal.Quotient.mk (idealF ℂ 0) p ∈
    ((HomogeneousIdeal.irrelevant (gradF Dualℂ (c • dualEps))).map (augGraded c)).toIdeal
  rw [← hmap]
  exact Ideal.mem_map_of_mem _ hy_irrel

private def jMap (c : ℂ) : Proj (gradF ℂ 0) ⟶ Proj (gradF Dualℂ (c • dualEps)) :=
  Proj.map (augGraded c) (augGraded_irrel c)

private lemma augGraded_zBar (c : ℂ) :
    augGraded c (zBar Dualℂ (c • dualEps)) = zBar ℂ 0 := by
  change Ideal.Quotient.mk _ (MvPolynomial.map dualAug.toRingHom (X 2)) = _
  simp [zBar]

private lemma augGraded_yBar (c : ℂ) :
    augGraded c (yBar Dualℂ (c • dualEps)) = yBar ℂ 0 := by
  change Ideal.Quotient.mk _ (MvPolynomial.map dualAug.toRingHom (X 1)) = _
  simp [yBar]

private def augR0 (c : ℂ) : R0 Dualℂ (c • dualEps) →+* R0 ℂ 0 :=
  Ideal.Quotient.lift (Ideal.span {polyG0 Dualℂ (c • dualEps)})
    ((Ideal.Quotient.mk (Ideal.span {polyG0 ℂ 0})).comp mapAug2) (by
      intro P hP
      rw [Ideal.mem_span_singleton] at hP
      rcases hP with ⟨H, rfl⟩
      simp only [RingHom.coe_comp, Function.comp_apply, map_mul]
      have h0 : mapAug2 (polyG0 Dualℂ (c • dualEps)) = polyG0 ℂ 0 := by
        rw [polyG0_dual_eq, mapAug2_decomp]
      have hq0 : Ideal.Quotient.mk (Ideal.span {polyG0 ℂ 0}) (polyG0 ℂ 0) = 0 :=
        Ideal.Quotient.eq_zero_iff_mem.mpr (Ideal.subset_span rfl)
      rw [h0, hq0, zero_mul])

private def augR1 (c : ℂ) : R1 Dualℂ (c • dualEps) →+* R1 ℂ 0 :=
  Ideal.Quotient.lift (Ideal.span {polyG1 Dualℂ (c • dualEps)})
    ((Ideal.Quotient.mk (Ideal.span {polyG1 ℂ 0})).comp mapAug2) (by
      intro P hP
      rw [Ideal.mem_span_singleton] at hP
      rcases hP with ⟨H, rfl⟩
      simp only [RingHom.coe_comp, Function.comp_apply, map_mul]
      have h0 : mapAug2 (polyG1 Dualℂ (c • dualEps)) = polyG1 ℂ 0 := by
        rw [polyG1_dual_eq, mapAug2_decomp]
      have hq0 : Ideal.Quotient.mk (Ideal.span {polyG1 ℂ 0}) (polyG1 ℂ 0) = 0 :=
        Ideal.Quotient.eq_zero_iff_mem.mpr (Ideal.subset_span rfl)
      rw [h0, hq0, zero_mul])

private def awayCastC {s t : QuotF ℂ 0} (h : s = t) :
    HomogeneousLocalization.Away (gradF ℂ 0) s ≃+*
      HomogeneousLocalization.Away (gradF ℂ 0) t := by
  subst h
  exact RingEquiv.refl _

private lemma val_awayCastC {s t : QuotF ℂ 0} (hst : s = t)
    (x : HomogeneousLocalization.Away (gradF ℂ 0) s) (num : QuotF ℂ 0) (k : ℕ)
    (hx : x.val = Localization.mk num (⟨s ^ k, ⟨k, rfl⟩⟩ : Submonoid.powers s)) :
    (awayCastC hst x).val =
      Localization.mk num (⟨t ^ k, ⟨k, rfl⟩⟩ : Submonoid.powers t) := by
  subst hst
  exact hx

private lemma awayMap_augGraded_z_comm (c : ℂ) :
    ((awayZToR0 ℂ 0).comp (awayCastC (augGraded_zBar c)).toRingHom).comp
      ((HomogeneousLocalization.Away.map (augGraded c) (zBar Dualℂ (c • dualEps))).comp
        (r0ToAwayZ Dualℂ (c • dualEps))) = augR0 c := by
  apply Ideal.Quotient.ringHom_ext
  apply MvPolynomial.ringHom_ext
  · intro r
    simp only [RingHom.coe_comp, Function.comp_apply, augR0, Ideal.Quotient.lift_mk,
      r0ToAwayZ_mk_C, mapAug2, MvPolynomial.map_C]
    rw [awayZToR0_apply ℂ 0 _ (Ideal.Quotient.mk (idealF ℂ 0) (C (dualAug r))) 0]
    · simp [evalZHom, evalZMap]
    · refine val_awayCastC (augGraded_zBar c) _ _ 0 ?_
      change Localization.mk (augGraded c (Ideal.Quotient.mk _ (C r))) _ = _
      congr 1
      · change Ideal.Quotient.mk (idealF ℂ 0) (MvPolynomial.map dualAug.toRingHom (C r)) = _
        simp [MvPolynomial.map_C]
      · ext; simp
  · intro i
    fin_cases i
    · simp only [RingHom.coe_comp, Function.comp_apply, augR0, Ideal.Quotient.lift_mk,
        mapAug2, MvPolynomial.map_X]
      change awayZToR0 ℂ 0 (awayCastC _ (HomogeneousLocalization.Away.map (augGraded c) _
        (r0ToAwayZ Dualℂ _ (Ideal.Quotient.mk _ (X 0))))) = Ideal.Quotient.mk _ (X 0)
      rw [r0ToAwayZ_mk_X0, awayZToR0_apply ℂ 0 _ (xBar ℂ 0) 1]
      · simp [evalZHom, evalZMap, xBar]
      · refine val_awayCastC (augGraded_zBar c) _ _ 1 ?_
        have hx : augGraded c (xBar Dualℂ (c • dualEps)) = xBar ℂ 0 := by
          change Ideal.Quotient.mk _ (MvPolynomial.map dualAug.toRingHom (X 0)) = _; simp [xBar]
        change Localization.mk (augGraded c (xBar Dualℂ _)) _ = _
        rw [hx]; simp
    · simp only [RingHom.coe_comp, Function.comp_apply, augR0, Ideal.Quotient.lift_mk,
        mapAug2, MvPolynomial.map_X]
      change awayZToR0 ℂ 0 (awayCastC _ (HomogeneousLocalization.Away.map (augGraded c) _
        (r0ToAwayZ Dualℂ _ (Ideal.Quotient.mk _ (X 1))))) = Ideal.Quotient.mk _ (X 1)
      rw [r0ToAwayZ_mk_X1, awayZToR0_apply ℂ 0 _ (yBar ℂ 0) 1]
      · simp [evalZHom, evalZMap, yBar]
      · refine val_awayCastC (augGraded_zBar c) _ _ 1 ?_
        change Localization.mk (augGraded c (yBar Dualℂ _)) _ = _
        rw [augGraded_yBar]; simp

private lemma awayMap_augGraded_y_comm (c : ℂ) :
    ((awayYToR1 ℂ 0).comp (awayCastC (augGraded_yBar c)).toRingHom).comp
      ((HomogeneousLocalization.Away.map (augGraded c) (yBar Dualℂ (c • dualEps))).comp
        (r1ToAwayY Dualℂ (c • dualEps))) = augR1 c := by
  apply Ideal.Quotient.ringHom_ext
  apply MvPolynomial.ringHom_ext
  · intro r
    simp only [RingHom.coe_comp, Function.comp_apply, augR1, Ideal.Quotient.lift_mk,
      r1ToAwayY_mk_C, mapAug2, MvPolynomial.map_C]
    rw [awayYToR1_apply ℂ 0 _ (Ideal.Quotient.mk (idealF ℂ 0) (C (dualAug r))) 0]
    · simp [evalYHom, evalYMap]
    · refine val_awayCastC (augGraded_yBar c) _ _ 0 ?_
      change Localization.mk (augGraded c (Ideal.Quotient.mk _ (C r))) _ = _
      congr 1
      · change Ideal.Quotient.mk (idealF ℂ 0) (MvPolynomial.map dualAug.toRingHom (C r)) = _
        simp [MvPolynomial.map_C]
      · ext; simp
  · intro i
    fin_cases i
    · simp only [RingHom.coe_comp, Function.comp_apply, augR1, Ideal.Quotient.lift_mk,
        mapAug2, MvPolynomial.map_X]
      change awayYToR1 ℂ 0 (awayCastC _ (HomogeneousLocalization.Away.map (augGraded c) _
        (r1ToAwayY Dualℂ _ (Ideal.Quotient.mk _ (X 0))))) = Ideal.Quotient.mk _ (X 0)
      rw [r1ToAwayY_mk_X0, awayYToR1_apply ℂ 0 _ (xBar ℂ 0) 1]
      · simp [evalYHom, evalYMap, xBar]
      · refine val_awayCastC (augGraded_yBar c) _ _ 1 ?_
        have hx : augGraded c (xBar Dualℂ (c • dualEps)) = xBar ℂ 0 := by
          change Ideal.Quotient.mk _ (MvPolynomial.map dualAug.toRingHom (X 0)) = _; simp [xBar]
        change Localization.mk (augGraded c (xBar Dualℂ _)) _ = _
        rw [hx]; simp
    · simp only [RingHom.coe_comp, Function.comp_apply, augR1, Ideal.Quotient.lift_mk,
        mapAug2, MvPolynomial.map_X]
      change awayYToR1 ℂ 0 (awayCastC _ (HomogeneousLocalization.Away.map (augGraded c) _
        (r1ToAwayY Dualℂ _ (Ideal.Quotient.mk _ (X 1))))) = Ideal.Quotient.mk _ (X 1)
      rw [r1ToAwayY_mk_X1, awayYToR1_apply ℂ 0 _ (zBar ℂ 0) 1]
      · simp [evalYHom, evalYMap, zBar]
      · refine val_awayCastC (augGraded_yBar c) _ _ 1 ?_
        change Localization.mk (augGraded c (zBar Dualℂ _)) _ = _
        rw [augGraded_zBar]; simp

private lemma isPullback_proj_chart {A B σ τ : Type} [CommRing A] [CommRing B]
    [SetLike σ A] [AddSubgroupClass σ A] [SetLike τ B] [AddSubgroupClass τ B]
    {𝒜 : ℕ → σ} {ℬ : ℕ → τ} [GradedRing 𝒜] [GradedRing ℬ]
    (φ : GradedRingHom 𝒜 ℬ)
    (hφ : HomogeneousIdeal.irrelevant ℬ ≤ (HomogeneousIdeal.irrelevant 𝒜).map φ)
    {R₀ R₁ : Type} [CommRing R₀] [CommRing R₁]
    (e₀ : R₀ →+* ℬ 0) (e₁ : R₁ →+* 𝒜 0) (α : R₁ →+* R₀)
    (x : A) {d : ℕ} (hx : x ∈ 𝒜 d) (hd : 0 < d)
    (hpb : IsPushout
      (CommRingCat.ofHom
        ((HomogeneousLocalization.fromZeroRingHom 𝒜 (Submonoid.powers x)).comp e₁))
      (CommRingCat.ofHom α)
      (CommRingCat.ofHom (HomogeneousLocalization.Away.map φ x))
      (CommRingCat.ofHom
        ((HomogeneousLocalization.fromZeroRingHom ℬ (Submonoid.powers (φ x))).comp e₀))) :
    IsPullback
      (pullback.snd (Proj.map φ hφ) (Proj.awayι 𝒜 x hx hd))
      (pullback.fst (Proj.map φ hφ) (Proj.awayι 𝒜 x hx hd) ≫
        (Proj.toSpecZero ℬ ≫ Spec.map (CommRingCat.ofHom e₀)))
      (Proj.awayι 𝒜 x hx hd ≫
        (Proj.toSpecZero 𝒜 ≫ Spec.map (CommRingCat.ofHom e₁)))
      (Spec.map (CommRingCat.ofHom α)) := by
  let i₁ := Proj.awayι 𝒜 x hx hd
  let i₀ := Proj.awayι ℬ (φ x) (φ.map_mem hx) hd
  let m : Spec (CommRingCat.of (HomogeneousLocalization.Away ℬ (φ x))) ⟶
      Spec (CommRingCat.of (HomogeneousLocalization.Away 𝒜 x)) :=
    Spec.map (CommRingCat.ofHom (HomogeneousLocalization.Away.map φ x))
  have hsq : i₀ ≫ Proj.map φ hφ = m ≫ i₁ :=
    Proj.awayι_comp_map φ hφ hd x hx
  have hrange : Set.range (pullback.fst (Proj.map φ hφ) i₁) = Set.range i₀ := by
    rw [IsOpenImmersion.range_pullbackFst i₁ (Proj.map φ hφ), Proj.opensRange_awayι,
      Proj.map_preimage_basicOpen, ← Scheme.Hom.coe_opensRange i₀, Proj.opensRange_awayι]
  let isoChart := IsOpenImmersion.isoOfRangeEq (pullback.fst (Proj.map φ hφ) i₁) i₀ hrange
  have hiso_fst : isoChart.hom ≫ i₀ = pullback.fst (Proj.map φ hφ) i₁ :=
    IsOpenImmersion.isoOfRangeEq_hom_fac _ _ hrange
  have hiso_snd : isoChart.hom ≫ m = pullback.snd (Proj.map φ hφ) i₁ := by
    rw [← cancel_mono i₁, Category.assoc, ← hsq, ← Category.assoc, hiso_fst]
    exact pullback.condition
  have hi₀_proj : i₀ ≫ (Proj.toSpecZero ℬ ≫ Spec.map (CommRingCat.ofHom e₀)) =
      Spec.map (CommRingCat.ofHom
        ((HomogeneousLocalization.fromZeroRingHom ℬ (Submonoid.powers (φ x))).comp e₀)) := by
    dsimp only [i₀]
    rw [Proj.awayι_toSpecZero_assoc, ← Spec.map_comp]
    rfl
  have hi₁_proj : i₁ ≫ (Proj.toSpecZero 𝒜 ≫ Spec.map (CommRingCat.ofHom e₁)) =
      Spec.map (CommRingCat.ofHom
        ((HomogeneousLocalization.fromZeroRingHom 𝒜 (Submonoid.powers x)).comp e₁)) := by
    dsimp only [i₁]
    rw [Proj.awayι_toSpecZero_assoc, ← Spec.map_comp]
    rfl
  have hpb_spec : IsPullback m
      (i₀ ≫ (Proj.toSpecZero ℬ ≫ Spec.map (CommRingCat.ofHom e₀)))
      (i₁ ≫ (Proj.toSpecZero 𝒜 ≫ Spec.map (CommRingCat.ofHom e₁)))
      (Spec.map (CommRingCat.ofHom α)) := by
    rw [hi₀_proj, hi₁_proj]
    exact isPullback_SpecMap_of_isPushout _ _ _ _ hpb
  exact hpb_spec.of_iso isoChart.symm (Iso.refl _) (Iso.refl _) (Iso.refl _)
    (by
      dsimp only [Iso.symm_hom, Iso.refl_hom]
      rw [Category.comp_id, ← hiso_snd, Iso.inv_hom_id_assoc])
    (by
      dsimp only [Iso.symm_hom, Iso.refl_hom]
      rw [Category.comp_id, ← hiso_fst, Category.assoc, Iso.inv_hom_id_assoc])
    (by simp [i₁]) (by simp)

private lemma isPushout_chart_Z (c : ℂ) :
    IsPushout
      (CommRingCat.ofHom ((HomogeneousLocalization.fromZeroRingHom
        (gradF Dualℂ (c • dualEps)) (Submonoid.powers (zBar Dualℂ (c • dualEps)))).comp
        (degZeroEquiv Dualℂ (c • dualEps)).toRingHom))
      (CommRingCat.ofHom dualAug.toRingHom)
      (CommRingCat.ofHom
        (HomogeneousLocalization.Away.map (augGraded c) (zBar Dualℂ (c • dualEps))))
      (CommRingCat.ofHom ((HomogeneousLocalization.fromZeroRingHom
        (gradF ℂ 0) (Submonoid.powers (augGraded c (zBar Dualℂ (c • dualEps))))).comp
        (degZeroEquiv ℂ 0).toRingHom)) := by
  let eZ0 : HomogeneousLocalization.Away (gradF ℂ 0)
      (augGraded c (zBar Dualℂ (c • dualEps))) ≃+* R0 ℂ 0 :=
    (awayCastC (augGraded_zBar c)).trans (awayZEquiv ℂ 0)
  refine dual_quot_isPushout_gen (polyG0 ℂ 0) (C c) (polyG0 Dualℂ (c • dualEps))
    (polyG0_dual_eq c) (awayZEquiv Dualℂ (c • dualEps)) eZ0 _ _ _ ?_ ?_ ?_
  · intro r
    exact RingHom.congr_fun (awayZToR0_comp_algRZ Dualℂ (c • dualEps)) r
  · intro a P hP
    have h1 := RingHom.congr_fun (awayMap_augGraded_z_comm c)
      (awayZEquiv Dualℂ (c • dualEps) a)
    simp only [RingHom.coe_comp, Function.comp_apply] at h1
    have ha : r0ToAwayZ Dualℂ (c • dualEps) (awayZEquiv Dualℂ (c • dualEps) a) = a :=
      (awayZEquiv Dualℂ (c • dualEps)).symm_apply_apply a
    rw [ha] at h1
    change (awayZToR0 ℂ 0) ((awayCastC _).toRingHom
      (HomogeneousLocalization.Away.map (augGraded c) _ a)) = _
    rw [h1, hP]
    simp only [augR0, Ideal.Quotient.lift_mk, RingHom.coe_comp, Function.comp_apply]
  · intro z
    change awayZToR0 ℂ 0 (awayCastC _
      (HomogeneousLocalization.fromZeroRingHom (gradF ℂ 0) _ (degZeroHom ℂ 0 z))) =
      Ideal.Quotient.mk (Ideal.span {polyG0 ℂ 0}) (C z)
    rw [awayZToR0_apply ℂ 0 _ (Ideal.Quotient.mk (idealF ℂ 0) (C z)) 0]
    · simp [evalZHom, evalZMap]
    · exact val_awayCastC (augGraded_zBar c) _ _ 0 rfl

private lemma isPushout_chart_Y (c : ℂ) :
    IsPushout
      (CommRingCat.ofHom ((HomogeneousLocalization.fromZeroRingHom
        (gradF Dualℂ (c • dualEps)) (Submonoid.powers (yBar Dualℂ (c • dualEps)))).comp
        (degZeroEquiv Dualℂ (c • dualEps)).toRingHom))
      (CommRingCat.ofHom dualAug.toRingHom)
      (CommRingCat.ofHom
        (HomogeneousLocalization.Away.map (augGraded c) (yBar Dualℂ (c • dualEps))))
      (CommRingCat.ofHom ((HomogeneousLocalization.fromZeroRingHom
        (gradF ℂ 0) (Submonoid.powers (augGraded c (yBar Dualℂ (c • dualEps))))).comp
        (degZeroEquiv ℂ 0).toRingHom)) := by
  let eY0 : HomogeneousLocalization.Away (gradF ℂ 0)
      (augGraded c (yBar Dualℂ (c • dualEps))) ≃+* R1 ℂ 0 :=
    (awayCastC (augGraded_yBar c)).trans (awayYEquiv ℂ 0)
  refine dual_quot_isPushout_gen (polyG1 ℂ 0) (C c * X 1 ^ 3) (polyG1 Dualℂ (c • dualEps))
    (polyG1_dual_eq c) (awayYEquiv Dualℂ (c • dualEps)) eY0 _ _ _ ?_ ?_ ?_
  · intro r
    exact RingHom.congr_fun (awayYToR1_comp_algRY Dualℂ (c • dualEps)) r
  · intro a P hP
    have h1 := RingHom.congr_fun (awayMap_augGraded_y_comm c)
      (awayYEquiv Dualℂ (c • dualEps) a)
    simp only [RingHom.coe_comp, Function.comp_apply] at h1
    have ha : r1ToAwayY Dualℂ (c • dualEps) (awayYEquiv Dualℂ (c • dualEps) a) = a :=
      (awayYEquiv Dualℂ (c • dualEps)).symm_apply_apply a
    rw [ha] at h1
    change (awayYToR1 ℂ 0) ((awayCastC _).toRingHom
      (HomogeneousLocalization.Away.map (augGraded c) _ a)) = _
    rw [h1, hP]
    simp only [augR1, Ideal.Quotient.lift_mk, RingHom.coe_comp, Function.comp_apply]
  · intro z
    change awayYToR1 ℂ 0 (awayCastC _
      (HomogeneousLocalization.fromZeroRingHom (gradF ℂ 0) _ (degZeroHom ℂ 0 z))) =
      Ideal.Quotient.mk (Ideal.span {polyG1 ℂ 0}) (C z)
    rw [awayYToR1_apply ℂ 0 _ (Ideal.Quotient.mk (idealF ℂ 0) (C z)) 0]
    · simp [evalYHom, evalYMap]
    · exact val_awayCastC (augGraded_yBar c) _ _ 0 rfl

private lemma isPullback_jMap_Z (c : ℂ) :
    IsPullback (pullback.snd (jMap c) ((twoChartCover Dualℂ (c • dualEps)).openCover.f false))
      (pullback.fst (jMap c) ((twoChartCover Dualℂ (c • dualEps)).openCover.f false) ≫
        projMap ℂ 0)
      ((twoChartCover Dualℂ (c • dualEps)).openCover.f false ≫
        projMap Dualℂ (c • dualEps)) (specAug dualAug) :=
  isPullback_proj_chart (augGraded c) (augGraded_irrel c)
    (degZeroEquiv ℂ 0).toRingHom (degZeroEquiv Dualℂ (c • dualEps)).toRingHom
    dualAug.toRingHom (zBar Dualℂ (c • dualEps)) (zBar_mem Dualℂ (c • dualEps)) Nat.one_pos
    (isPushout_chart_Z c)

private lemma isPullback_jMap_Y (c : ℂ) :
    IsPullback (pullback.snd (jMap c) ((twoChartCover Dualℂ (c • dualEps)).openCover.f true))
      (pullback.fst (jMap c) ((twoChartCover Dualℂ (c • dualEps)).openCover.f true) ≫
        projMap ℂ 0)
      ((twoChartCover Dualℂ (c • dualEps)).openCover.f true ≫
        projMap Dualℂ (c • dualEps)) (specAug dualAug) :=
  isPullback_proj_chart (augGraded c) (augGraded_irrel c)
    (degZeroEquiv ℂ 0).toRingHom (degZeroEquiv Dualℂ (c • dualEps)).toRingHom
    dualAug.toRingHom (yBar Dualℂ (c • dualEps)) (yBar_mem Dualℂ (c • dualEps)) Nat.one_pos
    (isPushout_chart_Y c)

private lemma isPullback_jMap (c : ℂ) :
    IsPullback (jMap c) (projMap ℂ 0) (projMap Dualℂ (c • dualEps)) (specAug dualAug) := by
  refine Scheme.isPullback_of_openCover (jMap c) (projMap ℂ 0)
    (projMap Dualℂ (c • dualEps)) (specAug dualAug)
    (twoChartCover Dualℂ (c • dualEps)).openCover fun b => ?_
  cases b
  · exact isPullback_jMap_Z c
  · exact isPullback_jMap_Y c

private def mkDeformation (c : ℂ) : Deformation (projMap ℂ 0) dualAug where
  total := Proj (gradF Dualℂ (c • dualEps))
  proj := projMap Dualℂ (c • dualEps)
  flat := instFlatProjMapDual c
  fiberIso :=
    { iso := (isPullback_jMap c).isoPullback.symm
      w := by
        change (isPullback_jMap c).isoPullback.inv ≫ projMap ℂ 0 = _
        rw [Iso.inv_comp_eq]
        exact (isPullback_jMap c).isoPullback_hom_snd.symm }

/-! ### Part F: `FamilyIso (mkDeformation 1).toFamily (mkDeformation (-1)).toFamily` -/

private def twistPoly (s : ℂ) : MvPolynomial (Fin 3) Dualℂ →+* MvPolynomial (Fin 3) Dualℂ :=
  MvPolynomial.eval₂Hom MvPolynomial.C (fun i : Fin 3 =>
    match i with
    | 0 => -X 0
    | 1 => C (inlDual s) * X 1
    | 2 => X 2)

private lemma twistPoly_isHomogeneous (s : ℂ) {p : MvPolynomial (Fin 3) Dualℂ} {n : ℕ}
    (hp : p.IsHomogeneous n) : (twistPoly s p).IsHomogeneous n := by
  rw [p.as_sum, map_sum]
  refine Submodule.sum_mem (MvPolynomial.homogeneousSubmodule (Fin 3) Dualℂ n) fun m hm => ?_
  have hdeg : m 0 + m 1 + m 2 = n := by
    have h1 := hp (Finsupp.mem_support_iff.mp hm)
    rwa [weight_one_eq_sum] at h1
  have hmon : monomial m (coeff m p) =
      C (coeff m p) * X 0 ^ m 0 * X 1 ^ m 1 * X 2 ^ m 2 := by
    rw [MvPolynomial.monomial_eq, Finsupp.prod_fintype _ _ (fun _ => pow_zero _),
      Fin.prod_univ_three]
    ring
  rw [hmon]
  simp only [twistPoly, map_mul, map_pow, eval₂Hom_C, eval₂Hom_X']
  have hc : (C (coeff m p) : MvPolynomial (Fin 3) Dualℂ).IsHomogeneous 0 := isHomogeneous_C _ _
  have h0 : ((-X 0 : MvPolynomial (Fin 3) Dualℂ) ^ m 0).IsHomogeneous (m 0) := by
    simpa using (isHomogeneous_X Dualℂ (0 : Fin 3)).neg.pow (m 0)
  have h1 : ((C (inlDual s) * X 1 : MvPolynomial (Fin 3) Dualℂ) ^ m 1).IsHomogeneous (m 1) := by
    have ha : (C (inlDual s) * X 1 : MvPolynomial (Fin 3) Dualℂ).IsHomogeneous 1 := by
      simpa using (isHomogeneous_C (Fin 3) (inlDual s)).mul (isHomogeneous_X Dualℂ (1 : Fin 3))
    simpa using ha.pow (m 1)
  have h2 : ((X 2 : MvPolynomial (Fin 3) Dualℂ) ^ m 2).IsHomogeneous (m 2) := by
    simpa using (isHomogeneous_X Dualℂ (2 : Fin 3)).pow (m 2)
  have hprod := ((hc.mul h0).mul h1).mul h2
  simpa [zero_add, hdeg] using hprod

private lemma twistPoly_polyF (s : ℂ) (hs : s ^ 2 = -1) (c₁ c₂ : ℂ) (hc : c₂ = -c₁) :
    twistPoly s (polyF Dualℂ (c₁ • dualEps)) = -polyF Dualℂ (c₂ • dualEps) := by
  subst hc
  simp only [twistPoly, polyF, map_add, map_sub, map_mul, map_pow, eval₂Hom_C, eval₂Hom_X',
    neg_smul]
  have hs2 : (C (inlDual s) : MvPolynomial (Fin 3) Dualℂ) ^ 2 = -1 := by
    rw [← map_pow, ← map_pow, hs, map_neg, map_one, map_neg, map_one]
  have hCneg : (C (-(c₁ • dualEps)) : MvPolynomial (Fin 3) Dualℂ) = -C (c₁ • dualEps) :=
    map_neg C _
  linear_combination (X 1 ^ 2 * X 2) * hs2 + X 2 ^ 3 * hCneg

private def twistGraded (s : ℂ) (hs : s ^ 2 = -1) (c₁ c₂ : ℂ) (hc : c₂ = -c₁) :
    gradF Dualℂ (c₁ • dualEps) →+*ᵍ gradF Dualℂ (c₂ • dualEps) where
  __ := Ideal.Quotient.lift (idealF Dualℂ (c₁ • dualEps))
    ((Ideal.Quotient.mk (idealF Dualℂ (c₂ • dualEps))).comp (twistPoly s)) (by
      intro p hp
      rw [Ideal.mem_span_singleton] at hp
      rcases hp with ⟨q, rfl⟩
      simp only [RingHom.coe_comp, Function.comp_apply, map_mul, twistPoly_polyF s hs c₁ c₂ hc,
        map_neg]
      have h0 : Ideal.Quotient.mk (idealF Dualℂ (c₂ • dualEps))
          (polyF Dualℂ (c₂ • dualEps)) = 0 :=
        Ideal.Quotient.eq_zero_iff_mem.mpr (Ideal.subset_span rfl)
      rw [h0, neg_zero, zero_mul])
  map_mem := by
    rintro n _ ⟨p, hp, rfl⟩
    exact ⟨twistPoly s p, twistPoly_isHomogeneous s hp, rfl⟩

private def twistPlus :
    gradF Dualℂ ((1 : ℂ) • dualEps) →+*ᵍ gradF Dualℂ ((-1 : ℂ) • dualEps) :=
  twistGraded Complex.I (by simp) 1 (-1) rfl

private def twistMinus :
    gradF Dualℂ ((-1 : ℂ) • dualEps) →+*ᵍ gradF Dualℂ ((1 : ℂ) • dualEps) :=
  twistGraded (-Complex.I) (by simp) (-1) 1 (by norm_num)

private lemma twistMinus_comp_twistPlus :
    twistMinus.comp twistPlus = GradedRingHom.id (gradF Dualℂ ((1 : ℂ) • dualEps)) := by
  apply DFunLike.coe_injective
  funext x
  refine Quotient.inductionOn' x fun p => ?_
  change Ideal.Quotient.mk (idealF Dualℂ ((1 : ℂ) • dualEps))
      (twistPoly (-Complex.I) (twistPoly Complex.I p)) = Ideal.Quotient.mk _ p
  congr 1
  have hcomp : (twistPoly (-Complex.I)).comp (twistPoly Complex.I) = RingHom.id _ := by
    apply MvPolynomial.ringHom_ext
    · intro r; simp [twistPoly]
    · intro i
      fin_cases i
      · simp [twistPoly]
      · simp only [RingHom.coe_comp, Function.comp_apply, RingHom.id_apply, twistPoly,
          map_mul, eval₂Hom_C, eval₂Hom_X']
        have hI : (C (inlDual Complex.I) : MvPolynomial (Fin 3) Dualℂ) *
            C (inlDual (-Complex.I)) = 1 := by
          rw [← map_mul, ← map_mul, mul_neg, Complex.I_mul_I, neg_neg, map_one, map_one]
        change (C (inlDual Complex.I) : MvPolynomial (Fin 3) Dualℂ) *
          (C (inlDual (-Complex.I)) * X 1) = X 1
        linear_combination X 1 * hI
      · simp [twistPoly]
  exact RingHom.congr_fun hcomp p

private lemma twistPlus_comp_twistMinus :
    twistPlus.comp twistMinus = GradedRingHom.id (gradF Dualℂ ((-1 : ℂ) • dualEps)) := by
  apply DFunLike.coe_injective
  funext x
  refine Quotient.inductionOn' x fun p => ?_
  change Ideal.Quotient.mk (idealF Dualℂ ((-1 : ℂ) • dualEps))
      (twistPoly Complex.I (twistPoly (-Complex.I) p)) = Ideal.Quotient.mk _ p
  congr 1
  have hcomp : (twistPoly Complex.I).comp (twistPoly (-Complex.I)) = RingHom.id _ := by
    apply MvPolynomial.ringHom_ext
    · intro r; simp [twistPoly]
    · intro i
      fin_cases i
      · simp [twistPoly]
      · simp only [RingHom.coe_comp, Function.comp_apply, RingHom.id_apply, twistPoly,
          map_mul, eval₂Hom_C, eval₂Hom_X']
        have hI : (C (inlDual (-Complex.I)) : MvPolynomial (Fin 3) Dualℂ) *
            C (inlDual Complex.I) = 1 := by
          rw [← map_mul, ← map_mul, neg_mul, Complex.I_mul_I, neg_neg, map_one, map_one]
        change (C (inlDual (-Complex.I)) : MvPolynomial (Fin 3) Dualℂ) *
          (C (inlDual Complex.I) * X 1) = X 1
        linear_combination X 1 * hI
      · simp [twistPoly]
  exact RingHom.congr_fun hcomp p

private lemma twistPlus_irrel :
    HomogeneousIdeal.irrelevant (gradF Dualℂ ((-1 : ℂ) • dualEps)) ≤
      (HomogeneousIdeal.irrelevant (gradF Dualℂ ((1 : ℂ) • dualEps))).map twistPlus := by
  intro x hx
  have h1 : x = twistPlus (twistMinus x) :=
    (DFunLike.congr_fun twistPlus_comp_twistMinus x).symm
  rw [h1]
  refine Ideal.mem_map_of_mem _ ?_
  change twistMinus x ∈ HomogeneousIdeal.irrelevant (gradF Dualℂ ((1 : ℂ) • dualEps))
  rw [HomogeneousIdeal.mem_irrelevant_iff, GradedRing.proj_apply] at hx ⊢
  rw [← twistMinus.map_directSumDecompose, hx, map_zero]

private lemma twistMinus_irrel :
    HomogeneousIdeal.irrelevant (gradF Dualℂ ((1 : ℂ) • dualEps)) ≤
      (HomogeneousIdeal.irrelevant (gradF Dualℂ ((-1 : ℂ) • dualEps))).map twistMinus := by
  intro x hx
  have h1 : x = twistMinus (twistPlus x) :=
    (DFunLike.congr_fun twistMinus_comp_twistPlus x).symm
  rw [h1]
  refine Ideal.mem_map_of_mem _ ?_
  change twistPlus x ∈ HomogeneousIdeal.irrelevant (gradF Dualℂ ((-1 : ℂ) • dualEps))
  rw [HomogeneousIdeal.mem_irrelevant_iff, GradedRing.proj_apply] at hx ⊢
  rw [← twistPlus.map_directSumDecompose, hx, map_zero]

private lemma familyIso_plus_minus :
    FamilyIso (mkDeformation 1).toFamily (mkDeformation (-1)).toFamily := by
  let hom : Proj (gradF Dualℂ ((1 : ℂ) • dualEps)) ⟶
      Proj (gradF Dualℂ ((-1 : ℂ) • dualEps)) :=
    Proj.map twistMinus twistMinus_irrel
  let inv : Proj (gradF Dualℂ ((-1 : ℂ) • dualEps)) ⟶
      Proj (gradF Dualℂ ((1 : ℂ) • dualEps)) :=
    Proj.map twistPlus twistPlus_irrel
  have hhi : hom ≫ inv = 𝟙 _ := by
    rw [← Proj.map_comp twistPlus twistMinus twistPlus_irrel twistMinus_irrel]
    have hfg : twistMinus.comp twistPlus = GradedRingHom.id _ := twistMinus_comp_twistPlus
    have h := Proj.map_id (𝒜 := gradF Dualℂ ((1 : ℂ) • dualEps))
    rw [← h]
    congr 1
  have hih : inv ≫ hom = 𝟙 _ := by
    rw [← Proj.map_comp twistMinus twistPlus twistMinus_irrel twistPlus_irrel]
    have hfg : twistPlus.comp twistMinus = GradedRingHom.id _ := twistPlus_comp_twistMinus
    have h := Proj.map_id (𝒜 := gradF Dualℂ ((-1 : ℂ) • dualEps))
    rw [← h]
    congr 1
  refine ⟨⟨⟨hom, inv, hhi, hih⟩, ?_⟩⟩
  change Proj.map twistMinus twistMinus_irrel ≫ projMap Dualℂ ((-1 : ℂ) • dualEps) =
    projMap Dualℂ ((1 : ℂ) • dualEps)
  refine (Proj.mapAffineOpenCover twistMinus twistMinus_irrel).openCover.hom_ext _ _
    fun ⟨i, ⟨x, hx⟩⟩ => ?_
  change Proj.awayι (gradF Dualℂ ((1 : ℂ) • dualEps)) (twistMinus x)
      (twistMinus.map_mem hx) i.pos ≫
      (Proj.map twistMinus twistMinus_irrel ≫ projMap Dualℂ ((-1 : ℂ) • dualEps)) =
    Proj.awayι (gradF Dualℂ ((1 : ℂ) • dualEps)) (twistMinus x)
      (twistMinus.map_mem hx) i.pos ≫ projMap Dualℂ ((1 : ℂ) • dualEps)
  rw [Proj.awayι_comp_map_assoc twistMinus twistMinus_irrel i.pos x hx]
  dsimp only [projMap]
  rw [Proj.awayι_toSpecZero_assoc, Proj.awayι_toSpecZero_assoc, ← Spec.map_comp, ← Spec.map_comp,
    ← Spec.map_comp]
  congr 1
  apply CommRingCat.hom_ext
  apply RingHom.ext
  intro r
  apply HomogeneousLocalization.val_injective
  simp only [CommRingCat.hom_comp, CommRingCat.hom_ofHom, RingHom.coe_comp, Function.comp_apply,
    degZeroEquiv]
  change Localization.mk (twistMinus (Ideal.Quotient.mk
      (idealF Dualℂ ((-1 : ℂ) • dualEps)) (C r)))
    ⟨twistMinus 1, _⟩ =
    Localization.mk (Ideal.Quotient.mk (idealF Dualℂ ((1 : ℂ) • dualEps)) (C r)) 1
  congr 1
  · simp [twistMinus, twistGraded, twistPoly]
  · ext; exact map_one twistMinus

/-! ### Part G: Non-isomorphism as deformations via Catalan `PowerSeries ℂ` & `OMA.disproof` -/

private def catalan : ℕ → ℂ
  | 0 => 1
  | n + 1 => ∑ i : Fin (n + 1), catalan i.1 * catalan (n - i.1)

private def uSeries : PowerSeries ℂ :=
  PowerSeries.mk fun n => if n % 4 = 0 then (-1 : ℂ) ^ (n / 4) * catalan (n / 4) else 0

private def wSeries : PowerSeries ℂ := PowerSeries.X ^ 3 * uSeries

private lemma coeff_uSeries_zero : PowerSeries.coeff 0 uSeries = 1 := by
  simp [uSeries, catalan]

private lemma coeff_uSeries_odd (n : ℕ) (hn : n % 2 = 1) :
    PowerSeries.coeff n uSeries = 0 := by
  have h4 : n % 4 ≠ 0 := by omega
  simp [uSeries, h4]

private lemma coeff_uSeries_pow_zero (j : ℕ) :
    PowerSeries.coeff 0 (uSeries ^ j) = 1 := by
  rw [PowerSeries.coeff_zero_eq_constantCoeff, map_pow, ← PowerSeries.coeff_zero_eq_constantCoeff,
    coeff_uSeries_zero, one_pow]

private lemma coeff_uSeries_pow_odd (j n : ℕ) (hn : n % 2 = 1) :
    PowerSeries.coeff n (uSeries ^ j) = 0 := by
  induction j generalizing n with
  | zero =>
    rw [pow_zero, PowerSeries.coeff_one, if_neg (by omega)]
  | succ j ih =>
    rw [pow_succ, PowerSeries.coeff_mul]
    refine Finset.sum_eq_zero fun p hp => ?_
    rw [Finset.HasAntidiagonal.mem_antidiagonal] at hp
    by_cases hp1 : p.1 % 2 = 1
    · rw [ih p.1 hp1, zero_mul]
    · have hp2 : p.2 % 2 = 1 := by omega
      rw [coeff_uSeries_odd p.2 hp2, mul_zero]

private lemma uSeries_rel :
    uSeries - 1 + PowerSeries.X ^ 4 * uSeries ^ 2 = 0 := by
  ext n
  rw [map_add, map_sub, map_zero, PowerSeries.coeff_X_pow_mul']
  by_cases hn0 : n = 0
  · subst hn0
    simp [coeff_uSeries_zero]
  · simp only [PowerSeries.coeff_one, if_neg hn0, sub_zero]
    by_cases h4 : n % 4 = 0
    · have hge : 4 ≤ n := by omega
      rw [if_pos hge]
      obtain ⟨k, hk⟩ : ∃ k, n = 4 * (k + 1) := ⟨n / 4 - 1, by omega⟩
      subst hk
      rw [show 4 * (k + 1) - 4 = 4 * k by omega, sq, PowerSeries.coeff_mul]
      have hLHS : PowerSeries.coeff (4 * (k + 1)) uSeries =
          (-1 : ℂ) ^ (k + 1) * catalan (k + 1) := by
        simp [uSeries, show 4 * (k + 1) % 4 = 0 by omega, show 4 * (k + 1) / 4 = k + 1 by omega]
      rw [hLHS]
      have hsum : ∑ p ∈ Finset.HasAntidiagonal.antidiagonal (4 * k),
          PowerSeries.coeff p.1 uSeries * PowerSeries.coeff p.2 uSeries =
          (-1 : ℂ) ^ k * catalan (k + 1) := by
        rw [← Finset.sum_filter_of_ne (p := fun p : ℕ × ℕ => p.1 % 4 = 0)]
        · rw [catalan, Finset.mul_sum]
          refine Finset.sum_bij'
            (fun p hp => ⟨p.1 / 4, by
              have h1 := Finset.HasAntidiagonal.mem_antidiagonal.mp (Finset.mem_filter.mp hp).1
              omega⟩)
            (fun i _ => (4 * i.1, 4 * (k - i.1))) ?_ ?_ ?_ ?_ ?_
          · intro _ _; exact Finset.mem_univ _
          · intro i _
            rw [Finset.mem_filter, Finset.HasAntidiagonal.mem_antidiagonal]
            exact ⟨by omega, by omega⟩
          · intro p hp
            have h1 := Finset.HasAntidiagonal.mem_antidiagonal.mp (Finset.mem_filter.mp hp).1
            have h2 := (Finset.mem_filter.mp hp).2
            ext <;> dsimp <;> omega
          · intro i _
            ext; dsimp; omega
          · intro p hp
            have h1 := Finset.HasAntidiagonal.mem_antidiagonal.mp (Finset.mem_filter.mp hp).1
            have h2 := (Finset.mem_filter.mp hp).2
            have h3 : p.2 % 4 = 0 := by omega
            have h4 : p.2 / 4 = k - p.1 / 4 := by omega
            simp only [uSeries, PowerSeries.coeff_mk, if_pos h2, if_pos h3, h4]
            have hpow : (-1 : ℂ) ^ (p.1 / 4) * (-1 : ℂ) ^ (k - p.1 / 4) = (-1 : ℂ) ^ k := by
              rw [← pow_add]; congr 1; omega
            linear_combination (catalan (p.1 / 4) * catalan (k - p.1 / 4)) * hpow
        · intro p _ hne
          by_contra h4'
          exact hne (by simp [uSeries, h4'])
      rw [hsum]
      ring
    · have hu0 : PowerSeries.coeff n uSeries = 0 := by simp [uSeries, h4]
      rw [hu0, zero_add]
      split_ifs with hge
      · rw [sq, PowerSeries.coeff_mul]
        refine Finset.sum_eq_zero fun p hp => ?_
        rw [Finset.HasAntidiagonal.mem_antidiagonal] at hp
        by_cases hp1 : p.1 % 4 = 0
        · have hp2 : p.2 % 4 ≠ 0 := by omega
          simp [uSeries, hp2]
        · simp [uSeries, hp1]
      · rfl

private lemma wSeries_rel :
    wSeries - PowerSeries.X ^ 3 + PowerSeries.X * wSeries ^ 2 = 0 := by
  calc wSeries - PowerSeries.X ^ 3 + PowerSeries.X * wSeries ^ 2
      = PowerSeries.X ^ 3 * (uSeries - 1 + PowerSeries.X ^ 4 * uSeries ^ 2) := by
        simp only [wSeries]; ring
    _ = 0 := by rw [uSeries_rel, mul_zero]

private def r1ToPS : R1 ℂ 0 →+* PowerSeries ℂ :=
  let ev : MvPolynomial (Fin 2) ℂ →+* PowerSeries ℂ :=
    MvPolynomial.eval₂Hom PowerSeries.C (fun i : Fin 2 =>
      match i with | 0 => PowerSeries.X | 1 => wSeries)
  Ideal.Quotient.lift (Ideal.span {polyG1 ℂ 0}) ev (by
    intro p hp
    rw [Ideal.mem_span_singleton] at hp
    rcases hp with ⟨q, rfl⟩
    rw [map_mul]
    have h0 : ev (polyG1 ℂ 0) = 0 := by
      simp only [ev, polyG1, map_add, map_sub, map_mul, map_pow, eval₂Hom_X', map_zero, zero_mul,
        add_zero]
      exact wSeries_rel
    rw [h0, zero_mul])

private lemma r1ToPS_u1C : r1ToPS u1C = PowerSeries.X := by
  simp [r1ToPS, u1C]

private lemma r1ToPS_w1C : r1ToPS w1C = wSeries := by
  simp [r1ToPS, w1C]

private lemma r1ToPS_C (z : ℂ) : r1ToPS (algebraMap ℂ (R1 ℂ 0) z) = PowerSeries.C z := by
  change r1ToPS (Ideal.Quotient.mk _ (C z)) = _
  simp [r1ToPS]

private lemma w1C_ne_zero : w1C ≠ 0 := by
  intro h
  have h1 := congr_arg (fun f => PowerSeries.coeff 3 (r1ToPS f)) h
  rw [r1ToPS_w1C, map_zero, map_zero, wSeries, PowerSeries.coeff_X_pow_mul'] at h1
  simp [coeff_uSeries_zero] at h1

private lemma clearR0_eq (N : ℕ) (a : R0 ℂ 0)
    (hA : (r0ToQuad a).re.natDegree ≤ N) (hB : (r0ToQuad a).im.natDegree ≤ N) :
    let A := (r0ToQuad a).re
    let B := (r0ToQuad a).im
    algebraMap (R1 ℂ 0) (Localization.Away w1C)
      (∑ k ∈ Finset.range (N + 1),
          algebraMap ℂ (R1 ℂ 0) (A.coeff k) * u1C ^ k * w1C ^ (N + 2 - k) +
        ∑ k ∈ Finset.range (N + 1),
          algebraMap ℂ (R1 ℂ 0) (B.coeff k) * u1C ^ k * w1C ^ (N + 1 - k)) =
      algebraMap (R1 ℂ 0) (Localization.Away w1C) (w1C ^ (N + 2)) *
        locR0ToLocR1 (algebraMap (R0 ℂ 0) (Localization.Away y0C) a) := by
  intro A B
  rw [← quadToR0_r0ToQuad a]
  change _ = _ * locR0ToLocR1 (algebraMap (R0 ℂ 0) (Localization.Away y0C)
    (polyToR0 A + y0C * polyToR0 B))
  rw [locR0ToLocR1, IsLocalization.lift_eq, RingHom.map_add r0ToLocR1, RingHom.map_mul r0ToLocR1,
    mul_add]
  have hpoly : ∀ (p : Polynomial ℂ) (hp : p.natDegree ≤ N) (m : ℕ),
      algebraMap (R1 ℂ 0) (Localization.Away w1C)
        (∑ k ∈ Finset.range (N + 1),
          algebraMap ℂ (R1 ℂ 0) (p.coeff k) * u1C ^ k * w1C ^ (N + m - k)) =
        algebraMap (R1 ℂ 0) (Localization.Away w1C) (w1C ^ (N + m)) * r0ToLocR1 (polyToR0 p) := by
    intro p hp m
    conv_rhs => rw [Polynomial.as_sum_range_C_mul_X_pow' p (Nat.lt_succ_of_le hp)]
    rw [map_sum, map_sum, map_sum, Finset.mul_sum]
    refine Finset.sum_congr rfl fun k hk => ?_
    have hkN : k ≤ N := Nat.lt_succ_iff.mp (Finset.mem_range.mp hk)
    simp only [map_mul, map_pow, polyToR0, Polynomial.coe_eval₂RingHom, Polynomial.eval₂_C,
      Polynomial.eval₂_X, RingHom.coe_comp, Function.comp_apply]
    have hx : r0ToLocR1 (Ideal.Quotient.mk (Ideal.span {polyG0 ℂ 0}) (X 0)) =
        Localization.mk u1C (⟨w1C, Submonoid.mem_powers w1C⟩ : Submonoid.powers w1C) := by
      simp [r0ToLocR1]
    have hc : r0ToLocR1 (Ideal.Quotient.mk (Ideal.span {polyG0 ℂ 0}) (C (p.coeff k))) =
        algebraMap (R1 ℂ 0) (Localization.Away w1C) (algebraMap ℂ (R1 ℂ 0) (p.coeff k)) := by
      simp [r0ToLocR1]
    have hmul_xw : algebraMap (R1 ℂ 0) (Localization.Away w1C) w1C *
        Localization.mk u1C (⟨w1C, Submonoid.mem_powers w1C⟩ : Submonoid.powers w1C) =
        algebraMap (R1 ℂ 0) (Localization.Away w1C) u1C := by
      rw [loc_algebraMap_eq, loc_algebraMap_eq, Localization.mk_mul,
        Localization.mk_eq_mk_iff, Localization.r_iff_exists]
      exact ⟨1, by simp⟩
    have hpow : algebraMap (R1 ℂ 0) (Localization.Away w1C) w1C ^ (N + m) =
        algebraMap (R1 ℂ 0) (Localization.Away w1C) w1C ^ (N + m - k) *
        algebraMap (R1 ℂ 0) (Localization.Away w1C) w1C ^ k := by
      rw [← pow_add]; congr 1; omega
    rw [hx, hc, hpow]
    calc algebraMap (R1 ℂ 0) (Localization.Away w1C) (algebraMap ℂ (R1 ℂ 0) (p.coeff k)) *
          algebraMap (R1 ℂ 0) (Localization.Away w1C) u1C ^ k *
          algebraMap (R1 ℂ 0) (Localization.Away w1C) w1C ^ (N + m - k)
        = algebraMap (R1 ℂ 0) (Localization.Away w1C) (algebraMap ℂ (R1 ℂ 0) (p.coeff k)) *
          (algebraMap (R1 ℂ 0) (Localization.Away w1C) w1C *
            Localization.mk u1C (⟨w1C, Submonoid.mem_powers w1C⟩ : Submonoid.powers w1C)) ^ k *
          algebraMap (R1 ℂ 0) (Localization.Away w1C) w1C ^ (N + m - k) := by rw [hmul_xw]
      _ = algebraMap (R1 ℂ 0) (Localization.Away w1C) w1C ^ (N + m - k) *
          algebraMap (R1 ℂ 0) (Localization.Away w1C) w1C ^ k *
          (algebraMap (R1 ℂ 0) (Localization.Away w1C) (algebraMap ℂ (R1 ℂ 0) (p.coeff k)) *
            Localization.mk u1C (⟨w1C, Submonoid.mem_powers w1C⟩ : Submonoid.powers w1C) ^ k) := by
          ring
  rw [map_add, hpoly A hA 2]
  congr 1
  have hB' := hpoly B hB 1
  have hy : r0ToLocR1 y0C =
      Localization.mk 1 (⟨w1C, Submonoid.mem_powers w1C⟩ : Submonoid.powers w1C) := by
    simp [r0ToLocR1, y0C]
  rw [hB', hy]
  have hw : algebraMap (R1 ℂ 0) (Localization.Away w1C) (w1C ^ (N + 2)) *
      Localization.mk 1 (⟨w1C, Submonoid.mem_powers w1C⟩ : Submonoid.powers w1C) =
      algebraMap (R1 ℂ 0) (Localization.Away w1C) (w1C ^ (N + 1)) := by
    rw [loc_algebraMap_eq, loc_algebraMap_eq, Localization.mk_mul, Localization.mk_eq_mk_iff,
      Localization.r_iff_exists]
    refine ⟨1, ?_⟩
    simp only [submonoid_coe_one, one_mul, mul_one]
    rw [show N + 2 = (N + 1) + 1 by omega, pow_succ]
    ring
  rw [← mul_assoc, hw]

private lemma im_natDegree_le_one_of_overlap (a : R0 ℂ 0) (R : R1 ℂ 0)
    (h : algebraMap (R0 ℂ 0) (Localization.Away y0C) y0C ^ 2 * r1ToLocR0 R =
      algebraMap (R0 ℂ 0) (Localization.Away y0C) a) :
    (r0ToQuad a).im.natDegree ≤ 1 := by
  let A := (r0ToQuad a).re
  let B := (r0ToQuad a).im
  by_contra hgt
  push Not at hgt
  have hBne : B ≠ 0 := by
    intro h0; rw [show (r0ToQuad a).im = B from rfl, h0, Polynomial.natDegree_zero] at hgt; omega
  let dB := B.natDegree
  have hdB : 2 ≤ dB := hgt
  let N := max 2 (max A.natDegree (dB + 1))
  have hAN : A.natDegree ≤ N := le_trans (le_max_left _ _) (le_max_right _ _)
  have hBN : dB ≤ N := le_trans (Nat.le_succ _) (le_trans (le_max_right _ _) (le_max_right _ _))
  have hcomp : locR0ToLocR1.comp r1ToLocR0 = algebraMap (R1 ℂ 0) (Localization.Away w1C) := by
    apply Ideal.Quotient.ringHom_ext
    apply MvPolynomial.ringHom_ext
    · intro c
      simp only [RingHom.coe_comp, Function.comp_apply, r1ToLocR0, Ideal.Quotient.lift_mk,
        eval₂Hom_C, locR0ToLocR1, IsLocalization.lift_eq]
      change r0ToLocR1 (Ideal.Quotient.mk _ (C c)) = _
      simp [r0ToLocR1]; rfl
    · intro i
      fin_cases i
      · simp only [RingHom.coe_comp, Function.comp_apply, r1ToLocR0, Ideal.Quotient.lift_mk,
          eval₂Hom_X']
        change locR0ToLocR1 (Localization.mk x0C
          (⟨y0C, ⟨1, pow_one _⟩⟩ : Submonoid.powers y0C)) =
          algebraMap (R1 ℂ 0) (Localization.Away w1C) u1C
        rw [Localization.mk_eq_mk', locR0ToLocR1, IsLocalization.lift_mk'_spec]
        change r0ToLocR1 x0C = r0ToLocR1 y0C * Localization.mk u1C 1
        have hx : r0ToLocR1 x0C =
            Localization.mk u1C (⟨w1C, Submonoid.mem_powers w1C⟩ : Submonoid.powers w1C) := by
          simp [r0ToLocR1, x0C]
        have hy : r0ToLocR1 y0C =
            Localization.mk 1 (⟨w1C, Submonoid.mem_powers w1C⟩ : Submonoid.powers w1C) := by
          simp [r0ToLocR1, y0C]
        rw [hx, hy, Localization.mk_mul, one_mul, mul_one]
      · simp only [RingHom.coe_comp, Function.comp_apply, r1ToLocR0, Ideal.Quotient.lift_mk,
          eval₂Hom_X']
        change locR0ToLocR1 (Localization.mk 1
          (⟨y0C, ⟨1, pow_one _⟩⟩ : Submonoid.powers y0C)) =
          algebraMap (R1 ℂ 0) (Localization.Away w1C) w1C
        rw [Localization.mk_eq_mk', locR0ToLocR1, IsLocalization.lift_mk'_spec]
        change r0ToLocR1 1 = r0ToLocR1 y0C * Localization.mk w1C 1
        have hy : r0ToLocR1 y0C =
            Localization.mk 1 (⟨w1C, ⟨1, pow_one _⟩⟩ : Submonoid.powers w1C) := by
          simp [r0ToLocR1, y0C]
        rw [map_one, hy, Localization.mk_mul, one_mul, mul_one, ← Localization.mk_one,
          Localization.mk_eq_mk_iff, Localization.r_iff_exists]
        exact ⟨1, by simp⟩
  have hloc := congr_arg locR0ToLocR1 h
  rw [map_mul, map_pow] at hloc
  have hrR : locR0ToLocR1 (r1ToLocR0 R) = algebraMap (R1 ℂ 0) (Localization.Away w1C) R :=
    RingHom.congr_fun hcomp R
  rw [hrR] at hloc
  have hy1 : locR0ToLocR1 (algebraMap (R0 ℂ 0) (Localization.Away y0C) y0C) =
      Localization.mk 1 (⟨w1C, ⟨1, pow_one _⟩⟩ : Submonoid.powers w1C) := by
    rw [locR0ToLocR1, IsLocalization.lift_eq]; simp [r0ToLocR1, y0C]
  rw [hy1] at hloc
  have hmul_w : algebraMap (R1 ℂ 0) (Localization.Away w1C) (w1C ^ (N + 2)) *
      (Localization.mk 1 (⟨w1C, ⟨1, pow_one _⟩⟩ : Submonoid.powers w1C) ^ 2 *
        algebraMap (R1 ℂ 0) (Localization.Away w1C) R) =
      algebraMap (R1 ℂ 0) (Localization.Away w1C) (w1C ^ N * R) := by
    rw [Localization.mk_pow, loc_algebraMap_eq, loc_algebraMap_eq,
      loc_algebraMap_eq, Localization.mk_mul, Localization.mk_mul,
      Localization.mk_eq_mk_iff, Localization.r_iff_exists]
    refine ⟨1, ?_⟩
    simp only [submonoid_coe_one, submonoid_coe_pow, one_mul, mul_one]
    rw [pow_add]
    ring
  have hclear := clearR0_eq N a hAN hBN
  have heq_loc : algebraMap (R1 ℂ 0) (Localization.Away w1C) (w1C ^ N * R) =
      algebraMap (R1 ℂ 0) (Localization.Away w1C)
        (∑ k ∈ Finset.range (N + 1),
            algebraMap ℂ (R1 ℂ 0) (A.coeff k) * u1C ^ k * w1C ^ (N + 2 - k) +
          ∑ k ∈ Finset.range (N + 1),
            algebraMap ℂ (R1 ℂ 0) (B.coeff k) * u1C ^ k * w1C ^ (N + 1 - k)) := by
    rw [← hmul_w, hloc, ← hclear]
  have hinj_loc : Function.Injective (algebraMap (R1 ℂ 0) (Localization.Away w1C)) :=
    IsLocalization.injective _
      (Submonoid.powers_le.mpr (mem_nonZeroDivisors_of_ne_zero w1C_ne_zero))
  have heq_R1 := hinj_loc heq_loc
  let m := 3 * N + 3 - 2 * dB
  have hm_lt : m < 3 * N := by omega
  have hps := congr_arg (fun f => PowerSeries.coeff m (r1ToPS f)) heq_R1
  have hLHS : PowerSeries.coeff m (r1ToPS (w1C ^ N * R)) = 0 := by
    rw [RingHom.map_mul r1ToPS, RingHom.map_pow r1ToPS, r1ToPS_w1C, wSeries, mul_pow, ← pow_mul,
      mul_assoc, PowerSeries.coeff_X_pow_mul', if_neg (by omega)]
  rw [hLHS, map_add, map_sum, map_sum, map_add, map_sum, map_sum] at hps
  have hA_zero : ∑ k ∈ Finset.range (N + 1),
      PowerSeries.coeff m (r1ToPS (algebraMap ℂ (R1 ℂ 0) (A.coeff k) * u1C ^ k *
        w1C ^ (N + 2 - k))) = 0 := by
    refine Finset.sum_eq_zero fun k hk => ?_
    have hkN : k ≤ N := Nat.lt_succ_iff.mp (Finset.mem_range.mp hk)
    rw [RingHom.map_mul r1ToPS, RingHom.map_mul r1ToPS, RingHom.map_pow r1ToPS,
      RingHom.map_pow r1ToPS, r1ToPS_C, r1ToPS_u1C, r1ToPS_w1C, wSeries, mul_pow, ← pow_mul]
    have hrearr : PowerSeries.C (A.coeff k) * PowerSeries.X ^ k *
        (PowerSeries.X ^ (3 * (N + 2 - k)) * uSeries ^ (N + 2 - k)) =
        PowerSeries.X ^ (3 * N + 6 - 2 * k) *
          (PowerSeries.C (A.coeff k) * uSeries ^ (N + 2 - k)) := by
      have hexp : k + 3 * (N + 2 - k) = 3 * N + 6 - 2 * k := by omega
      rw [← hexp, pow_add]; ring
    rw [hrearr, PowerSeries.coeff_X_pow_mul']
    split_ifs with hge
    · rw [PowerSeries.coeff_C_mul, coeff_uSeries_pow_odd _ _ (by omega), mul_zero]
    · rfl
  have hB_single : ∑ k ∈ Finset.range (N + 1),
      PowerSeries.coeff m (r1ToPS (algebraMap ℂ (R1 ℂ 0) (B.coeff k) * u1C ^ k *
        w1C ^ (N + 1 - k))) = B.coeff dB := by
    rw [Finset.sum_eq_single dB]
    · rw [RingHom.map_mul r1ToPS, RingHom.map_mul r1ToPS, RingHom.map_pow r1ToPS,
        RingHom.map_pow r1ToPS, r1ToPS_C, r1ToPS_u1C, r1ToPS_w1C, wSeries, mul_pow, ← pow_mul]
      have hrearr : PowerSeries.C (B.coeff dB) * PowerSeries.X ^ dB *
          (PowerSeries.X ^ (3 * (N + 1 - dB)) * uSeries ^ (N + 1 - dB)) =
          PowerSeries.X ^ m * (PowerSeries.C (B.coeff dB) * uSeries ^ (N + 1 - dB)) := by
        have hexp : dB + 3 * (N + 1 - dB) = m := by omega
        rw [← hexp, pow_add]; ring
      rw [hrearr, PowerSeries.coeff_X_pow_mul', if_pos le_rfl, Nat.sub_self,
        PowerSeries.coeff_C_mul, coeff_uSeries_pow_zero, mul_one]
    · intro k hk hkd
      have hkN : k ≤ N := Nat.lt_succ_iff.mp (Finset.mem_range.mp hk)
      by_cases hgt_k : dB < k
      · rw [Polynomial.coeff_eq_zero_of_natDegree_lt hgt_k, map_zero, zero_mul, zero_mul,
          map_zero, map_zero]
      · have hlt_k : k < dB := lt_of_le_of_ne (not_lt.mp hgt_k) hkd
        rw [RingHom.map_mul r1ToPS, RingHom.map_mul r1ToPS, RingHom.map_pow r1ToPS,
          RingHom.map_pow r1ToPS, r1ToPS_C, r1ToPS_u1C, r1ToPS_w1C, wSeries, mul_pow, ← pow_mul]
        have hrearr : PowerSeries.C (B.coeff k) * PowerSeries.X ^ k *
            (PowerSeries.X ^ (3 * (N + 1 - k)) * uSeries ^ (N + 1 - k)) =
            PowerSeries.X ^ (3 * N + 3 - 2 * k) *
              (PowerSeries.C (B.coeff k) * uSeries ^ (N + 1 - k)) := by
          have hexp : k + 3 * (N + 1 - k) = 3 * N + 3 - 2 * k := by omega
          rw [← hexp, pow_add]; ring
        rw [hrearr, PowerSeries.coeff_X_pow_mul', if_neg (by omega)]
    · intro hnot
      exact (hnot (Finset.mem_range.mpr (Nat.lt_succ_of_le hBN))).elim
  rw [hA_zero, zero_add, hB_single] at hps
  exact Polynomial.leadingCoeff_ne_zero.mpr hBne hps.symm

private lemma augQuotF_ker (c : ℂ) (x : QuotF Dualℂ (c • dualEps))
    (hx : augQuotF c x = 0) :
    x ∈ Ideal.span {Ideal.Quotient.mk (idealF Dualℂ (c • dualEps)) (C dualEps)} := by
  refine Quotient.inductionOn' x (fun P hP => ?_) hx
  change Ideal.Quotient.mk (idealF ℂ 0) (MvPolynomial.map dualAug.toRingHom P) = 0 at hP
  rw [Ideal.Quotient.eq_zero_iff_mem, Ideal.mem_span_singleton] at hP
  rcases hP with ⟨H, hH⟩
  let P₀ := MvPolynomial.map dualAug.toRingHom P
  let P₁ : MvPolynomial (Fin 3) ℂ := ∑ m ∈ P.support, monomial m (coeff m P).snd
  have hP_dec : P = MvPolynomial.map inlDual P₀ + C dualEps * MvPolynomial.map inlDual P₁ := by
    refine MvPolynomial.ext _ _ fun m => ?_
    rw [MvPolynomial.coeff_add, MvPolynomial.coeff_C_mul]
    simp only [MvPolynomial.coeff_map, P₀, P₁]
    have hsnd : coeff m (∑ b ∈ P.support, monomial b (coeff b P).snd) = (coeff m P).snd := by
      rw [MvPolynomial.coeff_sum]
      by_cases hm : m ∈ P.support
      · rw [Finset.sum_eq_single m]
        · simp
        · intro b _ hbm; simp [MvPolynomial.coeff_monomial, hbm]
        · intro h; exact (h hm).elim
      · rw [Finset.sum_eq_zero]
        · have hc0 : coeff m P = 0 := Finsupp.notMem_support_iff.mp hm
          simp [hc0]
        · intro b hb; simp [MvPolynomial.coeff_monomial, show b ≠ m from fun he => hm (he ▸ hb)]
    rw [hsnd]
    exact dual_eq_inl_add_eps (coeff m P)
  have hF_dec : polyF Dualℂ (c • dualEps) =
      MvPolynomial.map inlDual (polyF ℂ 0) +
        C dualEps * MvPolynomial.map inlDual (C c * X 2 ^ 3) := by
    simp only [polyF, map_add, map_sub, map_mul, map_pow, MvPolynomial.map_X, MvPolynomial.map_C,
      map_zero, zero_mul, add_zero, smul_dualEps_eq]
    ring
  rw [Ideal.mem_span_singleton]
  refine ⟨Ideal.Quotient.mk _ (MvPolynomial.map inlDual (P₁ - C c * X 2 ^ 3 * H)), ?_⟩
  change Ideal.Quotient.mk (idealF Dualℂ (c • dualEps)) P =
    Ideal.Quotient.mk _ (C dualEps * MvPolynomial.map inlDual (P₁ - C c * X 2 ^ 3 * H))
  rw [Ideal.Quotient.eq, Ideal.mem_span_singleton]
  refine ⟨MvPolynomial.map inlDual H, ?_⟩
  conv_lhs => rw [hP_dec, show P₀ = polyF ℂ 0 * H from hH]
  rw [hF_dec]
  simp only [map_sub, map_mul]
  ring

private lemma jMap_surjective (c : ℂ) : Function.Surjective (jMap c) := by
  intro p0
  let p : ProjectiveSpectrum (gradF Dualℂ (c • dualEps)) := p0
  have heps_mem : Ideal.Quotient.mk (idealF Dualℂ (c • dualEps)) (C dualEps) ∈
      p.asHomogeneousIdeal.toIdeal := by
    have hsq : (Ideal.Quotient.mk (idealF Dualℂ (c • dualEps)) (C dualEps)) ^ 2 = 0 := by
      rw [sq, ← map_mul, ← map_mul, dualEps_mul_self, map_zero, map_zero]
    exact p.isPrime.mem_of_pow_mem 2 (hsq.symm ▸ p.asHomogeneousIdeal.toIdeal.zero_mem)
  have hker_le : RingHom.ker (augGraded c).toRingHom ≤ p.asHomogeneousIdeal.toIdeal := by
    intro x hx
    have hsp := augQuotF_ker c x hx
    rw [Ideal.mem_span_singleton] at hsp
    rcases hsp with ⟨y, rfl⟩
    exact Ideal.mul_mem_right y _ heps_mem
  have hsurj : Function.Surjective (augGraded c).toRingHom := by
    intro y
    obtain ⟨q, rfl⟩ := Ideal.Quotient.mk_surjective y
    refine ⟨Ideal.Quotient.mk _ (MvPolynomial.map inlDual q), ?_⟩
    change Ideal.Quotient.mk (idealF ℂ 0)
      (MvPolynomial.map dualAug.toRingHom (MvPolynomial.map inlDual q)) = _
    congr 1
    refine MvPolynomial.ext _ _ fun m => ?_
    simp [MvPolynomial.coeff_map, dualAug_inlDual]
  let J : HomogeneousIdeal (gradF ℂ 0) := p.asHomogeneousIdeal.map (augGraded c)
  have hcomap : J.toIdeal.comap (augGraded c).toRingHom = p.asHomogeneousIdeal.toIdeal := by
    apply le_antisymm
    · intro x hx
      rw [Ideal.mem_comap] at hx
      change (augGraded c).toRingHom x ∈
        Ideal.map (augGraded c).toRingHom p.asHomogeneousIdeal.toIdeal at hx
      rw [Ideal.mem_map_iff_of_surjective _ hsurj] at hx
      rcases hx with ⟨y, hy, hxy⟩
      have hsub : x - y ∈ RingHom.ker (augGraded c).toRingHom := by
        rw [RingHom.mem_ker, map_sub, hxy, sub_self]
      simpa using Ideal.add_mem _ hy (hker_le hsub)
    · exact Ideal.le_comap_map
  have hprime : J.toIdeal.IsPrime := by
    refine ⟨?_, ?_⟩
    · intro htop
      have h1 : (1 : QuotF Dualℂ (c • dualEps)) ∈ J.toIdeal.comap (augGraded c).toRingHom := by
        rw [Ideal.mem_comap, map_one, htop]; trivial
      rw [hcomap] at h1
      exact p.isPrime.ne_top (Ideal.eq_top_of_isUnit_mem _ h1 isUnit_one)
    · intro a b hab
      obtain ⟨x, rfl⟩ := hsurj a
      obtain ⟨y, rfl⟩ := hsurj b
      have hxy : x * y ∈ p.asHomogeneousIdeal.toIdeal := by
        rw [← hcomap, Ideal.mem_comap, map_mul]
        exact hab
      rcases p.isPrime.mem_or_mem hxy with hx | hy
      · left; exact Ideal.mem_map_of_mem _ hx
      · right; exact Ideal.mem_map_of_mem _ hy
  have hnot_irrel : ¬ HomogeneousIdeal.irrelevant (gradF ℂ 0) ≤ J := by
    intro hle
    have h1 : HomogeneousIdeal.irrelevant (gradF Dualℂ (c • dualEps)) ≤ p.asHomogeneousIdeal := by
      change (HomogeneousIdeal.irrelevant (gradF Dualℂ (c • dualEps))).toIdeal ≤
        p.asHomogeneousIdeal.toIdeal
      rw [← hcomap]
      intro x hx
      rw [Ideal.mem_comap]
      have hx' : (augGraded c) x ∈ HomogeneousIdeal.irrelevant (gradF ℂ 0) := by
        have hx0 : (DirectSum.decompose (gradF Dualℂ (c • dualEps)) x 0 :
            QuotF Dualℂ (c • dualEps)) = 0 := by
          have hmem : x ∈ HomogeneousIdeal.irrelevant (gradF Dualℂ (c • dualEps)) := hx
          rwa [HomogeneousIdeal.mem_irrelevant_iff, GradedRing.proj_apply] at hmem
        rw [HomogeneousIdeal.mem_irrelevant_iff, GradedRing.proj_apply,
          ← (augGraded c).map_directSumDecompose, hx0, map_zero]
      exact hle hx'
    exact p.not_irrelevant_le h1
  refine ⟨⟨J, hprime, hnot_irrel⟩, ?_⟩
  exact ProjectiveSpectrum.ext (HomogeneousIdeal.ext hcomap)

private def y0Dual : R0 Dualℂ ((1 : ℂ) • dualEps) :=
  Ideal.Quotient.mk (Ideal.span {polyG0 Dualℂ ((1 : ℂ) • dualEps)}) (X 1)

private def x0Dual : R0 Dualℂ ((1 : ℂ) • dualEps) :=
  Ideal.Quotient.mk (Ideal.span {polyG0 Dualℂ ((1 : ℂ) • dualEps)}) (X 0)

private def awayZYToLocR0Dual :
    HomogeneousLocalization.Away (gradF Dualℂ ((1 : ℂ) • dualEps))
      (zBar Dualℂ ((1 : ℂ) • dualEps) * yBar Dualℂ ((1 : ℂ) • dualEps)) →+*
      Localization.Away y0Dual :=
  (IsLocalization.lift
    (M := Submonoid.powers (zBar Dualℂ ((1 : ℂ) • dualEps) * yBar Dualℂ ((1 : ℂ) • dualEps)))
    (S := Localization.Away (zBar Dualℂ ((1 : ℂ) • dualEps) * yBar Dualℂ ((1 : ℂ) • dualEps)))
    (g := (algebraMap (R0 Dualℂ ((1 : ℂ) • dualEps)) (Localization.Away y0Dual)).comp
      (evalZHom Dualℂ ((1 : ℂ) • dualEps))) (by
      rintro ⟨_, k, rfl⟩
      simp only [RingHom.coe_comp, Function.comp_apply, map_pow, map_mul, evalZHom_zBar,
        map_one, one_mul]
      have hy : evalZHom Dualℂ ((1 : ℂ) • dualEps) (yBar Dualℂ ((1 : ℂ) • dualEps)) = y0Dual := by
        simp [evalZHom, evalZMap, yBar, y0Dual]
      rw [hy, ← map_pow]
      exact IsLocalization.map_units (Localization.Away y0Dual)
        (⟨y0Dual ^ k, ⟨k, rfl⟩⟩ : Submonoid.powers y0Dual))).comp
    (awayValHom Dualℂ ((1 : ℂ) • dualEps) _)

private lemma val_awayMap_uy (R : Type) [CommRing R] (c : R) :
    (HomogeneousLocalization.awayMap (gradF R c) (zBar_mem R c) (mul_comm _ _)
      (uyElem R c)).val =
      Localization.mk (xBar R c * zBar R c ^ 1)
        (⟨(zBar R c * yBar R c) ^ 1,
          (Submonoid.mem_powers_iff _ _).mpr ⟨1, rfl⟩⟩ : Submonoid.powers _) := by
  have huy : uyElem R c = HomogeneousLocalization.mk
      ⟨1, ⟨xBar R c, xBar_mem R c⟩, ⟨yBar R c ^ 1, by simpa using yBar_mem R c⟩,
        (Submonoid.mem_powers_iff _ _).mpr ⟨1, rfl⟩⟩ := by
    apply HomogeneousLocalization.val_injective; simp [uyElem]
  rw [huy]
  exact HomogeneousLocalization.val_awayMap_mk (gradF R c) (zBar_mem R c) (mul_comm _ _) _ _ 1 _

private lemma val_awayMap_wy (R : Type) [CommRing R] (c : R) :
    (HomogeneousLocalization.awayMap (gradF R c) (zBar_mem R c) (mul_comm _ _)
      (wyElem R c)).val =
      Localization.mk (zBar R c * zBar R c ^ 1)
        (⟨(zBar R c * yBar R c) ^ 1,
          (Submonoid.mem_powers_iff _ _).mpr ⟨1, rfl⟩⟩ : Submonoid.powers _) := by
  have hwy : wyElem R c = HomogeneousLocalization.mk
      ⟨1, ⟨zBar R c, zBar_mem R c⟩, ⟨yBar R c ^ 1, by simpa using yBar_mem R c⟩,
        (Submonoid.mem_powers_iff _ _).mpr ⟨1, rfl⟩⟩ := by
    apply HomogeneousLocalization.val_injective; simp [wyElem]
  rw [hwy]
  exact HomogeneousLocalization.val_awayMap_mk (gradF R c) (zBar_mem R c) (mul_comm _ _) _ _ 1 _

private lemma val_awayMap_xz (R : Type) [CommRing R] (c : R) :
    (HomogeneousLocalization.awayMap (gradF R c) (yBar_mem R c) rfl
      (xzElem R c)).val =
      Localization.mk (xBar R c * yBar R c ^ 1)
        (⟨(zBar R c * yBar R c) ^ 1,
          (Submonoid.mem_powers_iff _ _).mpr ⟨1, rfl⟩⟩ : Submonoid.powers _) := by
  have hxz : xzElem R c = HomogeneousLocalization.mk
      ⟨1, ⟨xBar R c, xBar_mem R c⟩, ⟨zBar R c ^ 1, by simpa using zBar_mem R c⟩,
        (Submonoid.mem_powers_iff _ _).mpr ⟨1, rfl⟩⟩ := by
    apply HomogeneousLocalization.val_injective; simp [xzElem]
  rw [hxz]
  exact HomogeneousLocalization.val_awayMap_mk (gradF R c) (yBar_mem R c) rfl _ _ 1 _

private lemma val_awayMap_yz (R : Type) [CommRing R] (c : R) :
    (HomogeneousLocalization.awayMap (gradF R c) (yBar_mem R c) rfl
      (yzElem R c)).val =
      Localization.mk (yBar R c * yBar R c ^ 1)
        (⟨(zBar R c * yBar R c) ^ 1,
          (Submonoid.mem_powers_iff _ _).mpr ⟨1, rfl⟩⟩ : Submonoid.powers _) := by
  have hyz : yzElem R c = HomogeneousLocalization.mk
      ⟨1, ⟨yBar R c, yBar_mem R c⟩, ⟨zBar R c ^ 1, by simpa using zBar_mem R c⟩,
        (Submonoid.mem_powers_iff _ _).mpr ⟨1, rfl⟩⟩ := by
    apply HomogeneousLocalization.val_injective; simp [yzElem]
  rw [hyz]
  exact HomogeneousLocalization.val_awayMap_mk (gradF R c) (yBar_mem R c) rfl _ _ 1 _

private lemma awayZYToLocR0Dual_comp_awayMap_y :
    awayZYToLocR0Dual.comp
      (HomogeneousLocalization.awayMap (gradF Dualℂ ((1 : ℂ) • dualEps))
        (yBar_mem Dualℂ ((1 : ℂ) • dualEps)) rfl) =
      (algebraMap (R0 Dualℂ ((1 : ℂ) • dualEps)) (Localization.Away y0Dual)).comp
        (awayZToR0 Dualℂ ((1 : ℂ) • dualEps)) := by
  ext a
  obtain ⟨⟨d, ⟨num, hnum⟩, ⟨den, hden⟩, ⟨k, hk⟩⟩, rfl⟩ := HomogeneousLocalization.mk_surjective a
  have hk' : den = zBar Dualℂ ((1 : ℂ) • dualEps) ^ k := hk.symm
  subst hk'
  simp only [RingHom.coe_comp, Function.comp_apply]
  rw [awayZToR0_apply Dualℂ ((1 : ℂ) • dualEps) _ num k rfl]
  change IsLocalization.lift _ (HomogeneousLocalization.awayMap (gradF Dualℂ ((1 : ℂ) • dualEps))
    (yBar_mem _ _) rfl _).val = _
  rw [HomogeneousLocalization.val_awayMap_mk, Localization.mk_eq_mk', IsLocalization.lift_mk'_spec]
  simp only [RingHom.coe_comp, Function.comp_apply, map_mul, map_pow, evalZHom_zBar, map_one,
    one_mul]
  ring

private lemma awayZYToLocR0Dual_awayMap_z_r1 (p : MvPolynomial (Fin 2) ℂ) :
    awayZYToLocR0Dual
      (HomogeneousLocalization.awayMap (gradF Dualℂ ((1 : ℂ) • dualEps))
        (zBar_mem Dualℂ ((1 : ℂ) • dualEps)) (mul_comm _ _)
        (r1ToAwayY Dualℂ ((1 : ℂ) • dualEps) (Ideal.Quotient.mk _ (mapInl2 p)))) =
      MvPolynomial.eval₂Hom
        ((algebraMap (R0 Dualℂ ((1 : ℂ) • dualEps)) (Localization.Away y0Dual)).comp
          ((Ideal.Quotient.mk _).comp MvPolynomial.C))
        (fun i : Fin 2 => match i with
          | 0 => Localization.mk x0Dual (⟨y0Dual, Submonoid.mem_powers y0Dual⟩ : Submonoid.powers _)
          | 1 => Localization.mk 1 (⟨y0Dual, Submonoid.mem_powers y0Dual⟩ : Submonoid.powers _))
        (mapInl2 p) := by
  have hhom : ((awayZYToLocR0Dual.comp
      (HomogeneousLocalization.awayMap (gradF Dualℂ ((1 : ℂ) • dualEps))
        (zBar_mem Dualℂ ((1 : ℂ) • dualEps)) (mul_comm _ _))).comp
      (r1ToAwayY Dualℂ ((1 : ℂ) • dualEps))).comp
      (Ideal.Quotient.mk (Ideal.span {polyG1 Dualℂ ((1 : ℂ) • dualEps)})) =
      MvPolynomial.eval₂Hom
        ((algebraMap (R0 Dualℂ ((1 : ℂ) • dualEps)) (Localization.Away y0Dual)).comp
          ((Ideal.Quotient.mk _).comp MvPolynomial.C))
        (fun i : Fin 2 => match i with
          | 0 => Localization.mk x0Dual
              (⟨y0Dual, Submonoid.mem_powers y0Dual⟩ : Submonoid.powers _)
          | 1 => Localization.mk 1
              (⟨y0Dual, Submonoid.mem_powers y0Dual⟩ : Submonoid.powers _)) := by
    apply MvPolynomial.ringHom_ext
    · intro r
      simp only [RingHom.coe_comp, Function.comp_apply, r1ToAwayY_mk_C, eval₂Hom_C, algRY,
        HomogeneousLocalization.awayMap_fromZeroRingHom]
      change IsLocalization.lift _
        (Localization.mk (Ideal.Quotient.mk (idealF Dualℂ ((1 : ℂ) • dualEps)) (C r)) 1) = _
      rw [Localization.mk_eq_mk', IsLocalization.lift_mk'_spec]
      simp [evalZHom, evalZMap]
    · intro i
      fin_cases i
      · simp only [RingHom.coe_comp, Function.comp_apply, eval₂Hom_X']
        change awayZYToLocR0Dual (HomogeneousLocalization.awayMap (gradF Dualℂ ((1 : ℂ) • dualEps))
          (zBar_mem _ _) (mul_comm _ _) (r1ToAwayY Dualℂ _ (Ideal.Quotient.mk _ (X 0)))) =
          Localization.mk x0Dual (⟨y0Dual, Submonoid.mem_powers y0Dual⟩ : Submonoid.powers y0Dual)
        rw [r1ToAwayY_mk_X0]
        change IsLocalization.lift _ (HomogeneousLocalization.awayMap _ _ _ (uyElem _ _)).val = _
        rw [val_awayMap_uy, Localization.mk_eq_mk', IsLocalization.lift_mk'_spec]
        simp only [RingHom.coe_comp, Function.comp_apply, pow_one, map_mul, evalZHom_zBar,
          map_one, mul_one, one_mul, loc_algebraMap_eq, Localization.mk_mul,
          Localization.mk_eq_mk_iff, Localization.r_iff_exists]
        have hx : evalZHom Dualℂ ((1 : ℂ) • dualEps) (xBar Dualℂ ((1 : ℂ) • dualEps)) = x0Dual := by
          simp [evalZHom, evalZMap, xBar, x0Dual]
        have hy : evalZHom Dualℂ ((1 : ℂ) • dualEps) (yBar Dualℂ ((1 : ℂ) • dualEps)) = y0Dual := by
          simp [evalZHom, evalZMap, yBar, y0Dual]
        rw [hx, hy]
        exact ⟨1, by simp⟩
      · simp only [RingHom.coe_comp, Function.comp_apply, eval₂Hom_X']
        change awayZYToLocR0Dual (HomogeneousLocalization.awayMap (gradF Dualℂ ((1 : ℂ) • dualEps))
          (zBar_mem _ _) (mul_comm _ _) (r1ToAwayY Dualℂ _ (Ideal.Quotient.mk _ (X 1)))) =
          Localization.mk 1 (⟨y0Dual, Submonoid.mem_powers y0Dual⟩ : Submonoid.powers y0Dual)
        rw [r1ToAwayY_mk_X1]
        change IsLocalization.lift _ (HomogeneousLocalization.awayMap _ _ _ (wyElem _ _)).val = _
        rw [val_awayMap_wy, Localization.mk_eq_mk', IsLocalization.lift_mk'_spec]
        simp only [RingHom.coe_comp, Function.comp_apply, pow_one, map_mul, evalZHom_zBar,
          map_one, mul_one, one_mul, loc_algebraMap_eq, Localization.mk_mul]
        have hy : evalZHom Dualℂ ((1 : ℂ) • dualEps) (yBar Dualℂ ((1 : ℂ) • dualEps)) = y0Dual := by
          simp [evalZHom, evalZMap, yBar, y0Dual]
        rw [hy, ← Localization.mk_one, Localization.mk_eq_mk_iff, Localization.r_iff_exists]
        exact ⟨1, by simp⟩
  exact RingHom.congr_fun hhom (mapInl2 p)

private lemma clearD_eq (rPoly : MvPolynomial (Fin 2) ℂ) :
    let K := rPoly.totalDegree + 2
    let clearedPoly : MvPolynomial (Fin 2) ℂ :=
      ∑ m ∈ rPoly.support, C (coeff m rPoly) * X 0 ^ m 0 * X 1 ^ (K - m 0 - m 1)
    algebraMap (R0 Dualℂ ((1 : ℂ) • dualEps)) (Localization.Away y0Dual) (y0Dual ^ K) *
      awayZYToLocR0Dual (HomogeneousLocalization.awayMap (gradF Dualℂ ((1 : ℂ) • dualEps))
        (zBar_mem _ _) (mul_comm _ _)
        (r1ToAwayY Dualℂ ((1 : ℂ) • dualEps) (Ideal.Quotient.mk _ (mapInl2 rPoly)))) =
      algebraMap (R0 Dualℂ ((1 : ℂ) • dualEps)) (Localization.Away y0Dual)
        (Ideal.Quotient.mk _ (mapInl2 clearedPoly)) := by
  intro K clearedPoly
  have hmul_y : algebraMap (R0 Dualℂ ((1 : ℂ) • dualEps)) (Localization.Away y0Dual) y0Dual *
      Localization.mk 1 (⟨y0Dual, Submonoid.mem_powers y0Dual⟩ : Submonoid.powers y0Dual) = 1 := by
    rw [loc_algebraMap_eq, Localization.mk_mul, ← Localization.mk_one,
      Localization.mk_eq_mk_iff, Localization.r_iff_exists]
    exact ⟨1, by simp⟩
  have hmul_xy : algebraMap (R0 Dualℂ ((1 : ℂ) • dualEps)) (Localization.Away y0Dual) y0Dual *
      Localization.mk x0Dual (⟨y0Dual, Submonoid.mem_powers y0Dual⟩ : Submonoid.powers y0Dual) =
      algebraMap (R0 Dualℂ ((1 : ℂ) • dualEps)) (Localization.Away y0Dual) x0Dual := by
    rw [loc_algebraMap_eq, loc_algebraMap_eq, Localization.mk_mul,
      Localization.mk_eq_mk_iff, Localization.r_iff_exists]
    exact ⟨1, by simp⟩
  rw [awayZYToLocR0Dual_awayMap_z_r1, rPoly.as_sum, map_sum, map_sum, Finset.mul_sum]
  simp only [clearedPoly, map_sum]
  refine Finset.sum_congr rfl fun m hm => ?_
  have hdeg : m 0 + m 1 ≤ K := by
    have h1 : m 0 + m 1 ≤ rPoly.totalDegree := by
      have := MvPolynomial.le_totalDegree hm
      simpa [Finsupp.sum_fintype, Fin.sum_univ_two] using this
    omega
  have hmon : monomial m (coeff m rPoly) = C (coeff m rPoly) * X 0 ^ m 0 * X 1 ^ m 1 := by
    rw [MvPolynomial.monomial_eq, Finsupp.prod_fintype _ _ (fun _ => pow_zero _),
      Fin.prod_univ_two]; ring
  rw [hmon]
  simp only [map_mul, map_pow, mapInl2, MvPolynomial.map_C, MvPolynomial.map_X,
    eval₂Hom_C, eval₂Hom_X', RingHom.coe_comp, Function.comp_apply]
  have hpowK : algebraMap (R0 Dualℂ ((1 : ℂ) • dualEps)) (Localization.Away y0Dual) y0Dual ^ K =
      algebraMap (R0 Dualℂ ((1 : ℂ) • dualEps)) (Localization.Away y0Dual) y0Dual ^
        (K - m 0 - m 1) *
      algebraMap (R0 Dualℂ ((1 : ℂ) • dualEps)) (Localization.Away y0Dual) y0Dual ^ m 0 *
      algebraMap (R0 Dualℂ ((1 : ℂ) • dualEps)) (Localization.Away y0Dual) y0Dual ^ m 1 := by
    rw [← pow_add, ← pow_add]; congr 1; omega
  have hx0 : (Ideal.Quotient.mk (Ideal.span {polyG0 Dualℂ ((1 : ℂ) • dualEps)}) (X 0) :
      R0 Dualℂ _) = x0Dual := rfl
  have hy0 : (Ideal.Quotient.mk (Ideal.span {polyG0 Dualℂ ((1 : ℂ) • dualEps)}) (X 1) :
      R0 Dualℂ _) = y0Dual := rfl
  rw [hx0, hy0, hpowK]
  calc (algebraMap (R0 Dualℂ ((1 : ℂ) • dualEps)) (Localization.Away y0Dual) y0Dual ^
            (K - m 0 - m 1) *
          algebraMap (R0 Dualℂ ((1 : ℂ) • dualEps)) (Localization.Away y0Dual) y0Dual ^ m 0 *
          algebraMap (R0 Dualℂ ((1 : ℂ) • dualEps)) (Localization.Away y0Dual) y0Dual ^ m 1) *
        (algebraMap (R0 Dualℂ ((1 : ℂ) • dualEps)) (Localization.Away y0Dual)
            (Ideal.Quotient.mk _ (C (inlDual (coeff m rPoly)))) *
          Localization.mk x0Dual ⟨y0Dual, Submonoid.mem_powers y0Dual⟩ ^ m 0 *
          Localization.mk 1 ⟨y0Dual, Submonoid.mem_powers y0Dual⟩ ^ m 1)
      = algebraMap (R0 Dualℂ ((1 : ℂ) • dualEps)) (Localization.Away y0Dual)
            (Ideal.Quotient.mk _ (C (inlDual (coeff m rPoly)))) *
          (algebraMap (R0 Dualℂ ((1 : ℂ) • dualEps)) (Localization.Away y0Dual) y0Dual *
            Localization.mk x0Dual ⟨y0Dual, Submonoid.mem_powers y0Dual⟩) ^ m 0 *
          (algebraMap (R0 Dualℂ ((1 : ℂ) • dualEps)) (Localization.Away y0Dual) y0Dual *
            Localization.mk 1 ⟨y0Dual, Submonoid.mem_powers y0Dual⟩) ^ m 1 *
          algebraMap (R0 Dualℂ ((1 : ℂ) • dualEps)) (Localization.Away y0Dual) y0Dual ^
            (K - m 0 - m 1) := by ring
    _ = algebraMap (R0 Dualℂ ((1 : ℂ) • dualEps)) (Localization.Away y0Dual)
            (Ideal.Quotient.mk _ (C (inlDual (coeff m rPoly)))) *
          algebraMap (R0 Dualℂ ((1 : ℂ) • dualEps)) (Localization.Away y0Dual) x0Dual ^ m 0 *
          algebraMap (R0 Dualℂ ((1 : ℂ) • dualEps)) (Localization.Away y0Dual) y0Dual ^
            (K - m 0 - m 1) := by rw [hmul_xy, hmul_y, one_pow, mul_one]

private lemma clearC_eq (rPoly : MvPolynomial (Fin 2) ℂ) :
    let K := rPoly.totalDegree + 2
    let clearedPoly : MvPolynomial (Fin 2) ℂ :=
      ∑ m ∈ rPoly.support, C (coeff m rPoly) * X 0 ^ m 0 * X 1 ^ (K - m 0 - m 1)
    algebraMap (R0 ℂ 0) (Localization.Away y0C) (y0C ^ K) *
      r1ToLocR0 (Ideal.Quotient.mk _ rPoly) =
      algebraMap (R0 ℂ 0) (Localization.Away y0C) (Ideal.Quotient.mk _ clearedPoly) := by
  intro K clearedPoly
  have hmul_y : algebraMap (R0 ℂ 0) (Localization.Away y0C) y0C *
      r1ToLocR0 (Ideal.Quotient.mk _ (X 1)) = 1 := by
    simp only [r1ToLocR0, Ideal.Quotient.lift_mk, eval₂Hom_X']
    rw [loc_algebraMap_eq, Localization.mk_mul, ← Localization.mk_one,
      Localization.mk_eq_mk_iff, Localization.r_iff_exists]
    exact ⟨1, by simp⟩
  have hmul_xy : algebraMap (R0 ℂ 0) (Localization.Away y0C) y0C *
      r1ToLocR0 (Ideal.Quotient.mk _ (X 0)) =
      algebraMap (R0 ℂ 0) (Localization.Away y0C) x0C := by
    simp only [r1ToLocR0, Ideal.Quotient.lift_mk, eval₂Hom_X']
    rw [loc_algebraMap_eq, loc_algebraMap_eq, Localization.mk_mul,
      Localization.mk_eq_mk_iff, Localization.r_iff_exists]
    exact ⟨1, by simp⟩
  rw [rPoly.as_sum, map_sum, map_sum, Finset.mul_sum]
  simp only [clearedPoly, map_sum]
  refine Finset.sum_congr rfl fun m hm => ?_
  have hdeg : m 0 + m 1 ≤ K := by
    have h1 : m 0 + m 1 ≤ rPoly.totalDegree := by
      have := MvPolynomial.le_totalDegree hm
      simpa [Finsupp.sum_fintype, Fin.sum_univ_two] using this
    omega
  have hmon : monomial m (coeff m rPoly) = C (coeff m rPoly) * X 0 ^ m 0 * X 1 ^ m 1 := by
    rw [MvPolynomial.monomial_eq, Finsupp.prod_fintype _ _ (fun _ => pow_zero _),
      Fin.prod_univ_two]; ring
  rw [hmon]
  simp only [map_mul, map_pow]
  have hC : r1ToLocR0 (Ideal.Quotient.mk (Ideal.span {polyG1 ℂ 0}) (C (coeff m rPoly))) =
      algebraMap (R0 ℂ 0) (Localization.Away y0C)
        (Ideal.Quotient.mk (Ideal.span {polyG0 ℂ 0}) (C (coeff m rPoly))) := by
    simp [r1ToLocR0]
    rfl
  have hpowK : algebraMap (R0 ℂ 0) (Localization.Away y0C) y0C ^ K =
      algebraMap (R0 ℂ 0) (Localization.Away y0C) y0C ^ (K - m 0 - m 1) *
      algebraMap (R0 ℂ 0) (Localization.Away y0C) y0C ^ m 0 *
      algebraMap (R0 ℂ 0) (Localization.Away y0C) y0C ^ m 1 := by
    rw [← pow_add, ← pow_add]; congr 1; omega
  have hx0 : (Ideal.Quotient.mk (Ideal.span {polyG0 ℂ 0}) (X 0) : R0 ℂ 0) = x0C := rfl
  have hy0 : (Ideal.Quotient.mk (Ideal.span {polyG0 ℂ 0}) (X 1) : R0 ℂ 0) = y0C := rfl
  rw [hC, hx0, hy0, hpowK]
  calc (algebraMap (R0 ℂ 0) (Localization.Away y0C) y0C ^ (K - m 0 - m 1) *
          algebraMap (R0 ℂ 0) (Localization.Away y0C) y0C ^ m 0 *
          algebraMap (R0 ℂ 0) (Localization.Away y0C) y0C ^ m 1) *
        (algebraMap (R0 ℂ 0) (Localization.Away y0C)
            (Ideal.Quotient.mk (Ideal.span {polyG0 ℂ 0}) (C (coeff m rPoly))) *
          r1ToLocR0 (Ideal.Quotient.mk _ (X 0)) ^ m 0 *
          r1ToLocR0 (Ideal.Quotient.mk _ (X 1)) ^ m 1)
      = algebraMap (R0 ℂ 0) (Localization.Away y0C)
            (Ideal.Quotient.mk (Ideal.span {polyG0 ℂ 0}) (C (coeff m rPoly))) *
          (algebraMap (R0 ℂ 0) (Localization.Away y0C) y0C *
            r1ToLocR0 (Ideal.Quotient.mk _ (X 0))) ^ m 0 *
          (algebraMap (R0 ℂ 0) (Localization.Away y0C) y0C *
            r1ToLocR0 (Ideal.Quotient.mk _ (X 1))) ^ m 1 *
          algebraMap (R0 ℂ 0) (Localization.Away y0C) y0C ^ (K - m 0 - m 1) := by ring
    _ = algebraMap (R0 ℂ 0) (Localization.Away y0C)
            (Ideal.Quotient.mk (Ideal.span {polyG0 ℂ 0}) (C (coeff m rPoly))) *
          algebraMap (R0 ℂ 0) (Localization.Away y0C) x0C ^ m 0 *
          algebraMap (R0 ℂ 0) (Localization.Away y0C) y0C ^ (K - m 0 - m 1) := by
          rw [hmul_xy, hmul_y, one_pow, mul_one]

private lemma overlap_eps_loc_eq (rPoly aPoly : MvPolynomial (Fin 2) ℂ)
    (hlocD : algebraMap (R0 Dualℂ ((1 : ℂ) • dualEps)) (Localization.Away y0Dual) (y0Dual ^ 2) *
        (algebraMap (R0 Dualℂ ((1 : ℂ) • dualEps)) (Localization.Away y0Dual)
          (Ideal.Quotient.mk _ (C dualEps)) *
          awayZYToLocR0Dual (HomogeneousLocalization.awayMap (gradF Dualℂ ((1 : ℂ) • dualEps))
            (zBar_mem _ _) (mul_comm _ _)
            (r1ToAwayY Dualℂ ((1 : ℂ) • dualEps) (Ideal.Quotient.mk _ (mapInl2 rPoly))))) =
      algebraMap (R0 Dualℂ ((1 : ℂ) • dualEps)) (Localization.Away y0Dual)
        (Ideal.Quotient.mk _ (C dualEps * mapInl2 aPoly))) :
    algebraMap (R0 ℂ 0) (Localization.Away y0C) y0C ^ 2 * r1ToLocR0 (Ideal.Quotient.mk _ rPoly) =
      algebraMap (R0 ℂ 0) (Localization.Away y0C) (Ideal.Quotient.mk _ aPoly) := by
  let K := rPoly.totalDegree + 2
  let clearedPoly : MvPolynomial (Fin 2) ℂ :=
    ∑ m ∈ rPoly.support, C (coeff m rPoly) * X 0 ^ m 0 * X 1 ^ (K - m 0 - m 1)
  have hclearD := clearD_eq rPoly
  have hclearC := clearC_eq rPoly
  dsimp only at hclearD hclearC
  have hmulK := congr_arg (fun z =>
    algebraMap (R0 Dualℂ ((1 : ℂ) • dualEps)) (Localization.Away y0Dual) (y0Dual ^ K) * z) hlocD
  have hLHS_K : algebraMap (R0 Dualℂ ((1 : ℂ) • dualEps)) (Localization.Away y0Dual) (y0Dual ^ K) *
      (algebraMap (R0 Dualℂ ((1 : ℂ) • dualEps)) (Localization.Away y0Dual) (y0Dual ^ 2) *
        (algebraMap (R0 Dualℂ ((1 : ℂ) • dualEps)) (Localization.Away y0Dual)
          (Ideal.Quotient.mk _ (C dualEps)) *
          awayZYToLocR0Dual (HomogeneousLocalization.awayMap (gradF Dualℂ ((1 : ℂ) • dualEps))
            (zBar_mem _ _) (mul_comm _ _)
            (r1ToAwayY Dualℂ ((1 : ℂ) • dualEps) (Ideal.Quotient.mk _ (mapInl2 rPoly)))))) =
      algebraMap (R0 Dualℂ ((1 : ℂ) • dualEps)) (Localization.Away y0Dual)
        (Ideal.Quotient.mk _ (C dualEps * mapInl2 (X 1 ^ 2 * clearedPoly))) := by
    have hr1 : algebraMap (R0 Dualℂ ((1 : ℂ) • dualEps)) (Localization.Away y0Dual) (y0Dual ^ K) *
        (algebraMap (R0 Dualℂ ((1 : ℂ) • dualEps)) (Localization.Away y0Dual) (y0Dual ^ 2) *
          (algebraMap (R0 Dualℂ ((1 : ℂ) • dualEps)) (Localization.Away y0Dual)
            (Ideal.Quotient.mk _ (C dualEps)) *
            awayZYToLocR0Dual (HomogeneousLocalization.awayMap (gradF Dualℂ ((1 : ℂ) • dualEps))
              (zBar_mem _ _) (mul_comm _ _)
              (r1ToAwayY Dualℂ ((1 : ℂ) • dualEps) (Ideal.Quotient.mk _ (mapInl2 rPoly)))))) =
        algebraMap (R0 Dualℂ ((1 : ℂ) • dualEps)) (Localization.Away y0Dual) (y0Dual ^ 2) *
          algebraMap (R0 Dualℂ ((1 : ℂ) • dualEps)) (Localization.Away y0Dual)
            (Ideal.Quotient.mk _ (C dualEps)) *
          (algebraMap (R0 Dualℂ ((1 : ℂ) • dualEps)) (Localization.Away y0Dual) (y0Dual ^ K) *
            awayZYToLocR0Dual (HomogeneousLocalization.awayMap (gradF Dualℂ ((1 : ℂ) • dualEps))
              (zBar_mem _ _) (mul_comm _ _)
              (r1ToAwayY Dualℂ ((1 : ℂ) • dualEps) (Ideal.Quotient.mk _ (mapInl2 rPoly))))) := by
      ring
    rw [hr1, hclearD, ← map_mul, ← map_mul]
    congr 1
    simp only [y0Dual, mapInl2, map_mul, map_pow, MvPolynomial.map_X]
    ring
  rw [hLHS_K, ← map_mul] at hmulK
  have hzeroD : algebraMap (R0 Dualℂ ((1 : ℂ) • dualEps)) (Localization.Away y0Dual)
      (Ideal.Quotient.mk _
        (C dualEps * mapInl2 (X 1 ^ 2 * clearedPoly - X 1 ^ K * aPoly))) = 0 := by
    have hsub := sub_eq_zero.mpr hmulK
    rw [← map_sub] at hsub
    convert hsub using 2
    simp only [y0Dual, mapInl2, map_sub, map_mul, map_pow, MvPolynomial.map_X]
    ring
  rw [IsLocalization.map_eq_zero_iff (Submonoid.powers y0Dual)] at hzeroD
  rcases hzeroD with ⟨⟨_, j, rfl⟩, hj0⟩
  have hj_mem : C dualEps * mapInl2 (X 1 ^ j * (X 1 ^ 2 * clearedPoly - X 1 ^ K * aPoly)) ∈
      Ideal.span {polyG0 Dualℂ ((1 : ℂ) • dualEps)} := by
    rw [← Ideal.Quotient.eq_zero_iff_mem]
    convert hj0 using 1
    simp only [y0Dual, mapInl2, map_sub, map_mul, map_pow, MvPolynomial.map_X]
    ring
  rw [polyG0_dual_eq 1, dual_quot_eps_mul_iff (polyG0 ℂ 0) (C 1) polyG0_C_ne_zero,
    ← Ideal.Quotient.eq_zero_iff_mem] at hj_mem
  have hR0C : y0C ^ j * (y0C ^ 2 * Ideal.Quotient.mk _ clearedPoly -
      y0C ^ K * Ideal.Quotient.mk (Ideal.span {polyG0 ℂ 0}) aPoly) = 0 := by
    simpa [y0C, map_sub, map_mul, map_pow] using hj_mem
  have hR0C' : y0C ^ 2 * Ideal.Quotient.mk _ clearedPoly =
      y0C ^ K * Ideal.Quotient.mk (Ideal.span {polyG0 ℂ 0}) aPoly :=
    sub_eq_zero.mp ((mul_eq_zero.mp hR0C).resolve_left (pow_ne_zero j y0C_ne_zero))
  have hmulKC : algebraMap (R0 ℂ 0) (Localization.Away y0C) (y0C ^ K) *
      (algebraMap (R0 ℂ 0) (Localization.Away y0C) y0C ^ 2 *
        r1ToLocR0 (Ideal.Quotient.mk _ rPoly)) =
      algebraMap (R0 ℂ 0) (Localization.Away y0C) (y0C ^ K) *
        algebraMap (R0 ℂ 0) (Localization.Away y0C) (Ideal.Quotient.mk _ aPoly) := by
    calc algebraMap (R0 ℂ 0) (Localization.Away y0C) (y0C ^ K) *
          (algebraMap (R0 ℂ 0) (Localization.Away y0C) y0C ^ 2 *
            r1ToLocR0 (Ideal.Quotient.mk _ rPoly))
        = algebraMap (R0 ℂ 0) (Localization.Away y0C) (y0C ^ 2) *
            (algebraMap (R0 ℂ 0) (Localization.Away y0C) (y0C ^ K) *
              r1ToLocR0 (Ideal.Quotient.mk _ rPoly)) := by rw [map_pow, map_pow]; ring
      _ = algebraMap (R0 ℂ 0) (Localization.Away y0C)
            (y0C ^ 2 * Ideal.Quotient.mk _ clearedPoly) := by
          rw [hclearC, map_mul]
      _ = algebraMap (R0 ℂ 0) (Localization.Away y0C) (y0C ^ K) *
            algebraMap (R0 ℂ 0) (Localization.Away y0C) (Ideal.Quotient.mk _ aPoly) := by
          rw [hR0C', map_mul]
  have hneK : algebraMap (R0 ℂ 0) (Localization.Away y0C) (y0C ^ K) ≠ 0 := by
    intro h0
    have hinj := IsLocalization.injective (Localization.Away y0C)
      (Submonoid.powers_le.mpr (mem_nonZeroDivisors_of_ne_zero y0C_ne_zero))
    exact pow_ne_zero K y0C_ne_zero (hinj (by simpa using h0))
  exact mul_left_cancel₀ hneK hmulKC

private lemma openImmersion_spec_lift {X Y : Scheme.{0}} {R₁ R₂ : Type}
    [CommRing R₁] [CommRing R₂]
    (e : X ⟶ Y) (ι₁ : Spec (CommRingCat.of R₁) ⟶ X) (ι₂ : Spec (CommRingCat.of R₂) ⟶ Y)
    [IsOpenImmersion ι₁] [IsOpenImmersion ι₂]
    (h : e ⁻¹ᵁ ι₂.opensRange = ι₁.opensRange) :
    ∃ φ : R₂ →+* R₁, Spec.map (CommRingCat.ofHom φ) ≫ ι₂ = ι₁ ≫ e := by
  have hrange : Set.range (ι₁ ≫ e) ⊆ Set.range ι₂ := by
    rintro _ ⟨x, rfl⟩
    have hx : ι₁ x ∈ ι₁.opensRange := ⟨x, rfl⟩
    rw [← h] at hx
    exact hx
  let g := IsOpenImmersion.lift ι₂ (ι₁ ≫ e) hrange
  let φ : R₂ →+* R₁ := (Scheme.Spec.preimage g).unop.hom
  have hg : Spec.map (CommRingCat.ofHom φ) = g := Scheme.Spec.map_preimage g
  refine ⟨φ, ?_⟩
  rw [hg]
  exact IsOpenImmersion.lift_fac ι₂ (ι₁ ≫ e) hrange

private lemma opens_preimage_eq_of_surj {X₀ X₁ X₂ : Scheme.{0}}
    (j₁ : X₀ ⟶ X₁) (j₂ : X₀ ⟶ X₂) (e : X₁ ⟶ X₂)
    (hj : j₁ ≫ e = j₂) (hsurj : Function.Surjective j₁)
    (U₁ : X₁.Opens) (U₂ : X₂.Opens) (hU : j₂ ⁻¹ᵁ U₂ = j₁ ⁻¹ᵁ U₁) :
    e ⁻¹ᵁ U₂ = U₁ := by
  ext p
  obtain ⟨q, rfl⟩ := hsurj p
  have hq : q ∈ j₂ ⁻¹ᵁ U₂ ↔ q ∈ j₁ ⁻¹ᵁ U₁ := by rw [hU]
  simpa [← hj, Scheme.Hom.comp_apply] using hq

private lemma eHom_lift_basicOpen
    (eHom : Proj (gradF Dualℂ ((1 : ℂ) • dualEps)) ⟶ Proj (gradF Dualℂ ((-1 : ℂ) • dualEps)))
    (hj : jMap 1 ≫ eHom = jMap (-1))
    {d : ℕ} (hd : 0 < d)
    (s1 : QuotF Dualℂ ((1 : ℂ) • dualEps)) (hs1 : s1 ∈ gradF Dualℂ ((1 : ℂ) • dualEps) d)
    (sm1 : QuotF Dualℂ ((-1 : ℂ) • dualEps)) (hsm1 : sm1 ∈ gradF Dualℂ ((-1 : ℂ) • dualEps) d)
    (haug : augGraded 1 s1 = augGraded (-1) sm1) :
    ∃ φ : HomogeneousLocalization.Away (gradF Dualℂ ((-1 : ℂ) • dualEps)) sm1 →+*
        HomogeneousLocalization.Away (gradF Dualℂ ((1 : ℂ) • dualEps)) s1,
      Spec.map (CommRingCat.ofHom φ) ≫ Proj.awayι _ sm1 hsm1 hd =
        Proj.awayι _ s1 hs1 hd ≫ eHom := by
  refine openImmersion_spec_lift eHom (Proj.awayι _ s1 hs1 hd) (Proj.awayι _ sm1 hsm1 hd) ?_
  rw [Proj.opensRange_awayι, Proj.opensRange_awayι]
  refine opens_preimage_eq_of_surj (jMap 1) (jMap (-1)) eHom hj (jMap_surjective 1) _ _ ?_
  rw [jMap, jMap, Proj.map_preimage_basicOpen, Proj.map_preimage_basicOpen, haug]

private lemma eHom_chart_aug_eq
    (eHom : Proj (gradF Dualℂ ((1 : ℂ) • dualEps)) ⟶ Proj (gradF Dualℂ ((-1 : ℂ) • dualEps)))
    (hj : jMap 1 ≫ eHom = jMap (-1))
    (s1 : QuotF Dualℂ ((1 : ℂ) • dualEps)) (hs1 : s1 ∈ gradF Dualℂ ((1 : ℂ) • dualEps) 1)
    (sm1 : QuotF Dualℂ ((-1 : ℂ) • dualEps)) (hsm1 : sm1 ∈ gradF Dualℂ ((-1 : ℂ) • dualEps) 1)
    (haug : augGraded (-1) sm1 = augGraded 1 s1)
    (φ : HomogeneousLocalization.Away (gradF Dualℂ ((-1 : ℂ) • dualEps)) sm1 →+*
      HomogeneousLocalization.Away (gradF Dualℂ ((1 : ℂ) • dualEps)) s1)
    (hφ : Spec.map (CommRingCat.ofHom φ) ≫ Proj.awayι _ sm1 hsm1 Nat.one_pos =
      Proj.awayι _ s1 hs1 Nat.one_pos ≫ eHom) :
    (HomogeneousLocalization.Away.map (augGraded 1) s1).comp φ =
      (awayCastC haug).toRingHom.comp
        (HomogeneousLocalization.Away.map (augGraded (-1)) sm1) := by
  have hcast : ∀ (s t : QuotF ℂ 0) (hs : s ∈ gradF ℂ 0 1) (ht : t ∈ gradF ℂ 0 1) (hst : t = s),
      Proj.awayι (gradF ℂ 0) s hs Nat.one_pos =
        Spec.map (CommRingCat.ofHom (awayCastC hst).toRingHom) ≫
          Proj.awayι (gradF ℂ 0) t ht Nat.one_pos := by
    rintro s _ hs _ rfl
    simp [awayCastC]
  have hsp : Spec.map (CommRingCat.ofHom
      ((HomogeneousLocalization.Away.map (augGraded 1) s1).comp φ)) =
      Spec.map (CommRingCat.ofHom
        ((awayCastC haug).toRingHom.comp
          (HomogeneousLocalization.Away.map (augGraded (-1)) sm1))) := by
    rw [← cancel_mono (Proj.awayι _ sm1 hsm1 Nat.one_pos), CommRingCat.ofHom_comp, Spec.map_comp,
      Category.assoc, hφ, ← Category.assoc,
      ← Proj.awayι_comp_map (augGraded 1) (augGraded_irrel 1) Nat.one_pos s1 hs1,
      Category.assoc]
    change _ ≫ jMap 1 ≫ eHom = _
    rw [hj]
    have h2 := Proj.awayι_comp_map (augGraded (-1)) (augGraded_irrel (-1)) Nat.one_pos sm1 hsm1
    rw [hcast ((augGraded 1) s1) ((augGraded (-1)) sm1)
      ((augGraded 1).map_mem hs1) ((augGraded (-1)).map_mem hsm1) haug, Category.assoc]
    dsimp only [jMap]
    rw [h2, ← Spec.map_comp_assoc, ← CommRingCat.ofHom_comp]
  exact congr_arg CommRingCat.Hom.hom (Quiver.Hom.op_inj (Scheme.Spec.map_injective hsp))

private lemma eHom_chart_algZ
    (eHom : Proj (gradF Dualℂ ((1 : ℂ) • dualEps)) ⟶ Proj (gradF Dualℂ ((-1 : ℂ) • dualEps)))
    (hw : eHom ≫ projMap Dualℂ ((-1 : ℂ) • dualEps) = projMap Dualℂ ((1 : ℂ) • dualEps))
    (φZ : HomogeneousLocalization.Away (gradF Dualℂ ((-1 : ℂ) • dualEps)) (zBar _ _) →+*
      HomogeneousLocalization.Away (gradF Dualℂ ((1 : ℂ) • dualEps)) (zBar _ _))
    (hφZ : Spec.map (CommRingCat.ofHom φZ) ≫ Proj.awayι _ (zBar _ _) (zBar_mem _ _) Nat.one_pos =
      Proj.awayι _ (zBar _ _) (zBar_mem _ _) Nat.one_pos ≫ eHom) :
    φZ.comp (algRZ Dualℂ ((-1 : ℂ) • dualEps)) = algRZ Dualℂ ((1 : ℂ) • dualEps) := by
  have hsp : Spec.map (CommRingCat.ofHom (φZ.comp (algRZ Dualℂ ((-1 : ℂ) • dualEps)))) =
      Spec.map (CommRingCat.ofHom (algRZ Dualℂ ((1 : ℂ) • dualEps))) := by
    rw [CommRingCat.ofHom_comp, Spec.map_comp]
    rw [← twoChartCover_f_false_comp_projMap Dualℂ ((-1 : ℂ) • dualEps),
      ← twoChartCover_f_false_comp_projMap Dualℂ ((1 : ℂ) • dualEps)]
    change Spec.map (CommRingCat.ofHom φZ) ≫
        Proj.awayι _ (zBar _ _) (zBar_mem _ _) Nat.one_pos ≫
        projMap Dualℂ ((-1 : ℂ) • dualEps) =
      Proj.awayι _ (zBar _ _) (zBar_mem _ _) Nat.one_pos ≫
        projMap Dualℂ ((1 : ℂ) • dualEps)
    rw [← Category.assoc, hφZ, Category.assoc, hw]
  exact congr_arg CommRingCat.Hom.hom (Quiver.Hom.op_inj (Scheme.Spec.map_injective hsp))

private lemma spec_map_sq_eq {X Y : Scheme.{0}} {R₁ R₂ S₁ S₂ : Type}
    [CommRing R₁] [CommRing R₂] [CommRing S₁] [CommRing S₂]
    (e : X ⟶ Y)
    (ιf₁ : Spec (CommRingCat.of S₁) ⟶ X) (ιf₂ : Spec (CommRingCat.of R₁) ⟶ Y)
    [Mono ιf₂]
    (ιx₁ : Spec (CommRingCat.of S₂) ⟶ X) (ιx₂ : Spec (CommRingCat.of R₂) ⟶ Y)
    (m₁ : S₁ →+* S₂) (m₂ : R₁ →+* R₂)
    (φf : R₁ →+* S₁) (φx : R₂ →+* S₂)
    (hφf : Spec.map (CommRingCat.ofHom φf) ≫ ιf₂ = ιf₁ ≫ e)
    (hφx : Spec.map (CommRingCat.ofHom φx) ≫ ιx₂ = ιx₁ ≫ e)
    (hm₁ : Spec.map (CommRingCat.ofHom m₁) ≫ ιf₁ = ιx₁)
    (hm₂ : Spec.map (CommRingCat.ofHom m₂) ≫ ιf₂ = ιx₂) :
    φx.comp m₂ = m₁.comp φf := by
  have hsp : Spec.map (CommRingCat.ofHom (φx.comp m₂)) =
      Spec.map (CommRingCat.ofHom (m₁.comp φf)) := by
    rw [← cancel_mono ιf₂, CommRingCat.ofHom_comp, CommRingCat.ofHom_comp,
      Spec.map_comp, Spec.map_comp, Category.assoc, Category.assoc, hφf, hm₂, hφx,
      ← Category.assoc, hm₁]
  exact congr_arg CommRingCat.Hom.hom (Quiver.Hom.op_inj (Scheme.Spec.map_injective hsp))

private lemma proj_awayMap_overlap {A B σ τ : Type} [CommRing A] [CommRing B]
    [SetLike σ A] [AddSubgroupClass σ A] [SetLike τ B] [AddSubgroupClass τ B]
    {𝒜 : ℕ → σ} {ℬ : ℕ → τ} [GradedRing 𝒜] [GradedRing ℬ]
    {f₁ g₁ x₁ : A} {f₂ g₂ x₂ : B} {m₁ n₁ m₂ n₂ : ℕ}
    (hf₁ : f₁ ∈ 𝒜 m₁) (hg₁ : g₁ ∈ 𝒜 n₁) (hm₁ : 0 < m₁) (hx₁ : x₁ = f₁ * g₁)
    (hf₂ : f₂ ∈ ℬ m₂) (hg₂ : g₂ ∈ ℬ n₂) (hm₂ : 0 < m₂) (hx₂ : x₂ = f₂ * g₂)
    {hx₁' : x₁ ∈ 𝒜 (m₁ + n₁)} {hm₁' : 0 < m₁ + n₁}
    {hx₂' : x₂ ∈ ℬ (m₂ + n₂)} {hm₂' : 0 < m₂ + n₂}
    (e : Proj 𝒜 ⟶ Proj ℬ)
    (φf : HomogeneousLocalization.Away ℬ f₂ →+* HomogeneousLocalization.Away 𝒜 f₁)
    (φx : HomogeneousLocalization.Away ℬ x₂ →+* HomogeneousLocalization.Away 𝒜 x₁)
    (hφf : Spec.map (CommRingCat.ofHom φf) ≫ Proj.awayι ℬ f₂ hf₂ hm₂ =
      Proj.awayι 𝒜 f₁ hf₁ hm₁ ≫ e)
    (hφx : Spec.map (CommRingCat.ofHom φx) ≫ Proj.awayι ℬ x₂ hx₂' hm₂' =
      Proj.awayι 𝒜 x₁ hx₁' hm₁' ≫ e) :
    φx.comp (HomogeneousLocalization.awayMap ℬ hg₂ hx₂) =
      (HomogeneousLocalization.awayMap 𝒜 hg₁ hx₁).comp φf :=
  spec_map_sq_eq e
    (Proj.awayι 𝒜 f₁ hf₁ hm₁) (Proj.awayι ℬ f₂ hf₂ hm₂)
    (Proj.awayι 𝒜 x₁ hx₁' hm₁') (Proj.awayι ℬ x₂ hx₂' hm₂')
    (HomogeneousLocalization.awayMap 𝒜 hg₁ hx₁)
    (HomogeneousLocalization.awayMap ℬ hg₂ hx₂)
    φf φx hφf hφx
    (Proj.SpecMap_awayMap_awayι (𝒜 := 𝒜) hf₁ hm₁ hg₁ hx₁)
    (Proj.SpecMap_awayMap_awayι (𝒜 := ℬ) hf₂ hm₂ hg₂ hx₂)

private lemma eHom_chart_overlap_Z
    (eHom : Proj (gradF Dualℂ ((1 : ℂ) • dualEps)) ⟶ Proj (gradF Dualℂ ((-1 : ℂ) • dualEps)))
    (φZ : HomogeneousLocalization.Away (gradF Dualℂ ((-1 : ℂ) • dualEps)) (zBar _ _) →+*
      HomogeneousLocalization.Away (gradF Dualℂ ((1 : ℂ) • dualEps)) (zBar _ _))
    (φZY : HomogeneousLocalization.Away (gradF Dualℂ ((-1 : ℂ) • dualEps))
      (zBar _ _ * yBar _ _) →+*
      HomogeneousLocalization.Away (gradF Dualℂ ((1 : ℂ) • dualEps)) (zBar _ _ * yBar _ _))
    (hφZ : Spec.map (CommRingCat.ofHom φZ) ≫ Proj.awayι _ (zBar _ _) (zBar_mem _ _) Nat.one_pos =
      Proj.awayι _ (zBar _ _) (zBar_mem _ _) Nat.one_pos ≫ eHom)
    (hφZY : Spec.map (CommRingCat.ofHom φZY) ≫
        Proj.awayι _ (zBar _ _ * yBar _ _)
          (SetLike.mul_mem_graded (zBar_mem _ _) (yBar_mem _ _)) (by omega) =
      Proj.awayι _ (zBar _ _ * yBar _ _)
        (SetLike.mul_mem_graded (zBar_mem _ _) (yBar_mem _ _)) (by omega) ≫ eHom) :
    φZY.comp (HomogeneousLocalization.awayMap (gradF Dualℂ ((-1 : ℂ) • dualEps))
      (yBar_mem _ _) rfl) =
      (HomogeneousLocalization.awayMap (gradF Dualℂ ((1 : ℂ) • dualEps))
        (yBar_mem _ _) rfl).comp φZ :=
  proj_awayMap_overlap (zBar_mem _ _) (yBar_mem _ _) Nat.one_pos rfl
    (zBar_mem _ _) (yBar_mem _ _) Nat.one_pos rfl eHom φZ φZY hφZ hφZY

private lemma eHom_chart_overlap_Y
    (eHom : Proj (gradF Dualℂ ((1 : ℂ) • dualEps)) ⟶ Proj (gradF Dualℂ ((-1 : ℂ) • dualEps)))
    (φY : HomogeneousLocalization.Away (gradF Dualℂ ((-1 : ℂ) • dualEps)) (yBar _ _) →+*
      HomogeneousLocalization.Away (gradF Dualℂ ((1 : ℂ) • dualEps)) (yBar _ _))
    (φZY : HomogeneousLocalization.Away (gradF Dualℂ ((-1 : ℂ) • dualEps))
      (zBar _ _ * yBar _ _) →+*
      HomogeneousLocalization.Away (gradF Dualℂ ((1 : ℂ) • dualEps)) (zBar _ _ * yBar _ _))
    (hφY : Spec.map (CommRingCat.ofHom φY) ≫ Proj.awayι _ (yBar _ _) (yBar_mem _ _) Nat.one_pos =
      Proj.awayι _ (yBar _ _) (yBar_mem _ _) Nat.one_pos ≫ eHom)
    (hφZY : Spec.map (CommRingCat.ofHom φZY) ≫
        Proj.awayι _ (zBar _ _ * yBar _ _)
          (SetLike.mul_mem_graded (zBar_mem _ _) (yBar_mem _ _)) (by omega) =
      Proj.awayι _ (zBar _ _ * yBar _ _)
        (SetLike.mul_mem_graded (zBar_mem _ _) (yBar_mem _ _)) (by omega) ≫ eHom) :
    φZY.comp (HomogeneousLocalization.awayMap (gradF Dualℂ ((-1 : ℂ) • dualEps))
      (zBar_mem _ _) (mul_comm _ _)) =
      (HomogeneousLocalization.awayMap (gradF Dualℂ ((1 : ℂ) • dualEps))
        (zBar_mem _ _) (mul_comm _ _)).comp φY :=
  proj_awayMap_overlap (yBar_mem _ _) (zBar_mem _ _) Nat.one_pos (mul_comm _ _)
    (yBar_mem _ _) (zBar_mem _ _) Nat.one_pos (mul_comm _ _) eHom φY φZY hφY hφZY

private lemma eHom_chart_homomorphisms
    (eHom : Proj (gradF Dualℂ ((1 : ℂ) • dualEps)) ⟶ Proj (gradF Dualℂ ((-1 : ℂ) • dualEps)))
    (hw : eHom ≫ projMap Dualℂ ((-1 : ℂ) • dualEps) = projMap Dualℂ ((1 : ℂ) • dualEps))
    (hj : jMap 1 ≫ eHom = jMap (-1)) :
    ∃ (φZ : HomogeneousLocalization.Away (gradF Dualℂ ((-1 : ℂ) • dualEps)) (zBar _ _) →+*
        HomogeneousLocalization.Away (gradF Dualℂ ((1 : ℂ) • dualEps)) (zBar _ _))
      (φY : HomogeneousLocalization.Away (gradF Dualℂ ((-1 : ℂ) • dualEps)) (yBar _ _) →+*
        HomogeneousLocalization.Away (gradF Dualℂ ((1 : ℂ) • dualEps)) (yBar _ _))
      (φZY : HomogeneousLocalization.Away (gradF Dualℂ ((-1 : ℂ) • dualEps))
        (zBar _ _ * yBar _ _) →+*
        HomogeneousLocalization.Away (gradF Dualℂ ((1 : ℂ) • dualEps)) (zBar _ _ * yBar _ _)),
      φZ.comp (algRZ Dualℂ ((-1 : ℂ) • dualEps)) = algRZ Dualℂ ((1 : ℂ) • dualEps) ∧
      (HomogeneousLocalization.Away.map (augGraded 1) (zBar _ _)).comp φZ =
        (awayCastC ((augGraded_zBar (-1)).trans (augGraded_zBar 1).symm)).toRingHom.comp
          (HomogeneousLocalization.Away.map (augGraded (-1)) (zBar _ _)) ∧
      (HomogeneousLocalization.Away.map (augGraded 1) (yBar _ _)).comp φY =
        (awayCastC ((augGraded_yBar (-1)).trans (augGraded_yBar 1).symm)).toRingHom.comp
          (HomogeneousLocalization.Away.map (augGraded (-1)) (yBar _ _)) ∧
      φZY.comp (HomogeneousLocalization.awayMap (gradF Dualℂ ((-1 : ℂ) • dualEps))
        (yBar_mem _ _) rfl) =
        (HomogeneousLocalization.awayMap (gradF Dualℂ ((1 : ℂ) • dualEps))
          (yBar_mem _ _) rfl).comp φZ ∧
      φZY.comp (HomogeneousLocalization.awayMap (gradF Dualℂ ((-1 : ℂ) • dualEps))
        (zBar_mem _ _) (mul_comm _ _)) =
        (HomogeneousLocalization.awayMap (gradF Dualℂ ((1 : ℂ) • dualEps))
          (zBar_mem _ _) (mul_comm _ _)).comp φY := by
  obtain ⟨φZ, hφZ⟩ := eHom_lift_basicOpen eHom hj Nat.one_pos
    (zBar _ _) (zBar_mem _ _) (zBar _ _) (zBar_mem _ _) (by rw [augGraded_zBar, augGraded_zBar])
  obtain ⟨φY, hφY⟩ := eHom_lift_basicOpen eHom hj Nat.one_pos
    (yBar _ _) (yBar_mem _ _) (yBar _ _) (yBar_mem _ _) (by rw [augGraded_yBar, augGraded_yBar])
  obtain ⟨φZY, hφZY⟩ := eHom_lift_basicOpen eHom hj (by omega)
    (zBar _ _ * yBar _ _) (SetLike.mul_mem_graded (zBar_mem _ _) (yBar_mem _ _))
    (zBar _ _ * yBar _ _) (SetLike.mul_mem_graded (zBar_mem _ _) (yBar_mem _ _))
    (by rw [map_mul, map_mul, augGraded_zBar, augGraded_zBar, augGraded_yBar, augGraded_yBar])
  exact ⟨φZ, φY, φZY,
    eHom_chart_algZ eHom hw φZ hφZ,
    eHom_chart_aug_eq eHom hj (zBar _ _) (zBar_mem _ _) (zBar _ _) (zBar_mem _ _)
      ((augGraded_zBar (-1)).trans (augGraded_zBar 1).symm) φZ hφZ,
    eHom_chart_aug_eq eHom hj (yBar _ _) (yBar_mem _ _) (yBar _ _) (yBar_mem _ _)
      ((augGraded_yBar (-1)).trans (augGraded_yBar 1).symm) φY hφY,
    eHom_chart_overlap_Z eHom φZ φZY hφZ hφZY,
    eHom_chart_overlap_Y eHom φY φZY hφY hφZY⟩

private lemma awayCastC_comp {D : Type} [Semiring D] {s t u : QuotF ℂ 0}
    (hst : s = t) (htu : t = u)
    (f : HomogeneousLocalization.Away (gradF ℂ 0) u →+* D) :
    (f.comp (awayCastC htu).toRingHom).comp (awayCastC hst).toRingHom =
      f.comp (awayCastC (hst.trans htu)).toRingHom := by
  subst hst; subst htu; rfl

private lemma ringHom_square_conj {A₁ A₂ B₁ B₂ C₁ C₂ D : Type}
    [Semiring A₁] [Semiring A₂] [Semiring B₁] [Semiring B₂]
    [Semiring C₁] [Semiring C₂] [Semiring D]
    (r₁ : A₁ →+* B₁) (r₂ : A₂ →+* B₂) (s₂ : B₂ →+* A₂)
    (hrs₂ : ∀ x, r₂ (s₂ x) = x)
    (φ : B₁ →+* B₂) (m₁ : B₁ →+* C₁) (m₂ : B₂ →+* C₂)
    (c₁ : C₁ →+* D) (c₂ : C₂ →+* D) (c₁₂ : C₁ →+* C₂)
    (aug₁ : A₁ →+* D) (aug₂ : A₂ →+* D)
    (hcomm₁ : c₁.comp (m₁.comp r₁) = aug₁)
    (hcomm₂ : c₂.comp (m₂.comp r₂) = aug₂)
    (hφ : m₂.comp φ = c₁₂.comp m₁)
    (hc : c₂.comp c₁₂ = c₁) (x : A₁) :
    aug₁ x = aug₂ (s₂ (φ (r₁ x))) := by
  have h1 := RingHom.congr_fun hcomm₁ x
  have h2 := RingHom.congr_fun hcomm₂ (s₂ (φ (r₁ x)))
  have h3 := RingHom.congr_fun hφ (r₁ x)
  have h4 := RingHom.congr_fun hc (m₁ (r₁ x))
  simp only [RingHom.coe_comp, Function.comp_apply] at h1 h2 h3 h4
  rw [← h1, ← h2, hrs₂, h3, h4]

private lemma r0ToAwayZ_awayZToR0 (R : Type) [CommRing R] (c : R)
    (x : HomogeneousLocalization.Away (gradF R c) (zBar R c)) :
    r0ToAwayZ R c (awayZToR0 R c x) = x :=
  (awayZEquiv R c).symm_apply_apply x

private lemma r1ToAwayY_awayYToR1 (R : Type) [CommRing R] (c : R)
    (x : HomogeneousLocalization.Away (gradF R c) (yBar R c)) :
    r1ToAwayY R c (awayYToR1 R c x) = x :=
  (awayYEquiv R c).symm_apply_apply x

private lemma extract_diff_eq
    (ψ0 : R0 Dualℂ ((-1 : ℂ) • dualEps) →+* R0 Dualℂ ((1 : ℂ) • dualEps))
    (hψ0_C : ∀ r : Dualℂ, ψ0 (Ideal.Quotient.mk _ (C r)) = Ideal.Quotient.mk _ (C r))
    (pPoly qPoly : MvPolynomial (Fin 2) ℂ)
    (hpPoly : ψ0 (Ideal.Quotient.mk _ (X 0)) =
      Ideal.Quotient.mk _ (X 0 + C dualEps * mapInl2 pPoly))
    (hqPoly : ψ0 (Ideal.Quotient.mk _ (X 1)) =
      Ideal.Quotient.mk _ (X 1 + C dualEps * mapInl2 qPoly)) :
    2 * y0C * (Ideal.Quotient.mk _ qPoly : R0 ℂ 0) -
      (3 * x0C ^ 2 - 1) * (Ideal.Quotient.mk _ pPoly : R0 ℂ 0) - 2 = 0 := by
  have h1 : Ideal.Quotient.mk (Ideal.span {polyG0 Dualℂ ((-1 : ℂ) • dualEps)})
      (X 1 ^ 2 - X 0 ^ 3 + X 0 + C ((-1 : ℂ) • dualEps)) = 0 :=
    Ideal.Quotient.eq_zero_iff_mem.mpr (Ideal.subset_span rfl)
  have h2 := congr_arg ψ0 h1
  simp only [map_add, map_sub, map_pow, map_zero, hpPoly, hqPoly, hψ0_C] at h2
  have hrel : Ideal.Quotient.mk (Ideal.span {polyG0 Dualℂ ((1 : ℂ) • dualEps)})
      (X 1 ^ 2 - X 0 ^ 3 + X 0 + C ((1 : ℂ) • dualEps)) = 0 :=
    Ideal.Quotient.eq_zero_iff_mem.mpr (Ideal.subset_span rfl)
  have heps2 : (C dualEps : MvPolynomial (Fin 2) Dualℂ) * C dualEps = 0 := by
    rw [← map_mul, dualEps_mul_self, map_zero]
  have hcomb : Ideal.Quotient.mk (Ideal.span {polyG0 Dualℂ ((1 : ℂ) • dualEps)})
      (C dualEps * mapInl2 (2 * X 1 * qPoly - (3 * X 0 ^ 2 - 1) * pPoly - 2)) = 0 := by
    have hsub := congr_arg₂ (· - ·) h2 hrel
    rw [sub_self] at hsub
    rw [← hsub]
    simp only [← map_pow, ← map_add, ← map_sub]
    congr 1
    have hX0 : mapInl2 (X 0) = X 0 := by simp [mapInl2]
    have hX1 : mapInl2 (X 1) = X 1 := by simp [mapInl2]
    simp only [one_smul, neg_smul, map_sub, map_mul, map_pow, map_ofNat, map_one, map_neg,
      hX0, hX1]
    linear_combination -(mapInl2 qPoly ^ 2) * heps2 +
      (3 * X 0 * mapInl2 pPoly ^ 2 + C dualEps * mapInl2 pPoly ^ 3) * heps2
  rw [Ideal.Quotient.eq_zero_iff_mem, polyG0_dual_eq 1,
    dual_quot_eps_mul_iff (polyG0 ℂ 0) (C 1) polyG0_C_ne_zero,
    ← Ideal.Quotient.eq_zero_iff_mem] at hcomb
  simpa [x0C, y0C, map_sub, map_add, map_mul, map_pow, map_ofNat] using hcomb

private lemma psi0_aug_eq
    (φZ : HomogeneousLocalization.Away (gradF Dualℂ ((-1 : ℂ) • dualEps)) (zBar _ _) →+*
      HomogeneousLocalization.Away (gradF Dualℂ ((1 : ℂ) • dualEps)) (zBar _ _))
    (hφZ_aug : (HomogeneousLocalization.Away.map (augGraded 1) (zBar _ _)).comp φZ =
      (awayCastC ((augGraded_zBar (-1)).trans (augGraded_zBar 1).symm)).toRingHom.comp
        (HomogeneousLocalization.Away.map (augGraded (-1)) (zBar _ _)))
    (a : MvPolynomial (Fin 2) Dualℂ) :
    Ideal.Quotient.mk (Ideal.span {polyG0 ℂ 0}) (mapAug2 a) =
      augR0 1 (((awayZToR0 Dualℂ ((1 : ℂ) • dualEps)).comp
        (φZ.comp (r0ToAwayZ Dualℂ ((-1 : ℂ) • dualEps)))) (Ideal.Quotient.mk _ a)) :=
  ringHom_square_conj
    (r0ToAwayZ Dualℂ ((-1 : ℂ) • dualEps)) (r0ToAwayZ Dualℂ ((1 : ℂ) • dualEps))
    (awayZToR0 Dualℂ ((1 : ℂ) • dualEps)) (r0ToAwayZ_awayZToR0 Dualℂ ((1 : ℂ) • dualEps))
    φZ
    (HomogeneousLocalization.Away.map (augGraded (-1)) (zBar _ _))
    (HomogeneousLocalization.Away.map (augGraded 1) (zBar _ _))
    ((awayZToR0 ℂ 0).comp (awayCastC (augGraded_zBar (-1))).toRingHom)
    ((awayZToR0 ℂ 0).comp (awayCastC (augGraded_zBar 1)).toRingHom)
    (awayCastC ((augGraded_zBar (-1)).trans (augGraded_zBar 1).symm)).toRingHom
    (augR0 (-1)) (augR0 1)
    (awayMap_augGraded_z_comm (-1)) (awayMap_augGraded_z_comm 1)
    hφZ_aug
    (awayCastC_comp ((augGraded_zBar (-1)).trans (augGraded_zBar 1).symm) (augGraded_zBar 1)
      (awayZToR0 ℂ 0))
    (Ideal.Quotient.mk _ a)

private lemma psi1_aug_eq
    (φY : HomogeneousLocalization.Away (gradF Dualℂ ((-1 : ℂ) • dualEps)) (yBar _ _) →+*
      HomogeneousLocalization.Away (gradF Dualℂ ((1 : ℂ) • dualEps)) (yBar _ _))
    (hφY_aug : (HomogeneousLocalization.Away.map (augGraded 1) (yBar _ _)).comp φY =
      (awayCastC ((augGraded_yBar (-1)).trans (augGraded_yBar 1).symm)).toRingHom.comp
        (HomogeneousLocalization.Away.map (augGraded (-1)) (yBar _ _)))
    (a : MvPolynomial (Fin 2) Dualℂ) :
    Ideal.Quotient.mk (Ideal.span {polyG1 ℂ 0}) (mapAug2 a) =
      augR1 1 (((awayYToR1 Dualℂ ((1 : ℂ) • dualEps)).comp
        (φY.comp (r1ToAwayY Dualℂ ((-1 : ℂ) • dualEps)))) (Ideal.Quotient.mk _ a)) :=
  ringHom_square_conj
    (r1ToAwayY Dualℂ ((-1 : ℂ) • dualEps)) (r1ToAwayY Dualℂ ((1 : ℂ) • dualEps))
    (awayYToR1 Dualℂ ((1 : ℂ) • dualEps)) (r1ToAwayY_awayYToR1 Dualℂ ((1 : ℂ) • dualEps))
    φY
    (HomogeneousLocalization.Away.map (augGraded (-1)) (yBar _ _))
    (HomogeneousLocalization.Away.map (augGraded 1) (yBar _ _))
    ((awayYToR1 ℂ 0).comp (awayCastC (augGraded_yBar (-1))).toRingHom)
    ((awayYToR1 ℂ 0).comp (awayCastC (augGraded_yBar 1)).toRingHom)
    (awayCastC ((augGraded_yBar (-1)).trans (augGraded_yBar 1).symm)).toRingHom
    (augR1 (-1)) (augR1 1)
    (awayMap_augGraded_y_comm (-1)) (awayMap_augGraded_y_comm 1)
    hφY_aug
    (awayCastC_comp ((augGraded_yBar (-1)).trans (augGraded_yBar 1).symm) (augGraded_yBar 1)
      (awayYToR1 ℂ 0))
    (Ideal.Quotient.mk _ a)

private lemma extract_eps_R0
    (ψ0 : R0 Dualℂ ((-1 : ℂ) • dualEps) →+* R0 Dualℂ ((1 : ℂ) • dualEps))
    (hψ0_aug : ∀ a : MvPolynomial (Fin 2) Dualℂ,
      Ideal.Quotient.mk (Ideal.span {polyG0 ℂ 0}) (mapAug2 a) =
        augR0 1 (ψ0 (Ideal.Quotient.mk _ a))) (i : Fin 2) :
    ∃ r : MvPolynomial (Fin 2) ℂ,
      ψ0 (Ideal.Quotient.mk _ (X i)) = Ideal.Quotient.mk _ (X i + C dualEps * mapInl2 r) := by
  obtain ⟨A, hA⟩ := Ideal.Quotient.mk_surjective (ψ0 (Ideal.Quotient.mk _ (X i)))
  have haug := hψ0_aug (X i)
  rw [← hA] at haug
  simp only [augR0, Ideal.Quotient.lift_mk, RingHom.coe_comp, Function.comp_apply] at haug
  have hmem : mapAug2 (A - X i) ∈ Ideal.span {polyG0 ℂ 0} := by
    rw [map_sub, ← Ideal.Quotient.eq_zero_iff_mem, map_sub, ← haug, sub_self]
  rcases (dual_quot_aug_ker (polyG0 ℂ 0) (C 1) (A - X i)).mp hmem with ⟨r, hr⟩
  refine ⟨r, ?_⟩
  rw [← hA]
  have hr' : Ideal.Quotient.mk (Ideal.span {polyG0 Dualℂ ((1 : ℂ) • dualEps)}) (A - X i) =
      Ideal.Quotient.mk _ (C dualEps * mapInl2 r) := by
    rw [polyG0_dual_eq 1]; exact hr
  rw [map_sub] at hr'
  rw [map_add]
  linear_combination hr'

private lemma extract_eps_R1
    (ψ1 : R1 Dualℂ ((-1 : ℂ) • dualEps) →+* R1 Dualℂ ((1 : ℂ) • dualEps))
    (hψ1_aug : ∀ a : MvPolynomial (Fin 2) Dualℂ,
      Ideal.Quotient.mk (Ideal.span {polyG1 ℂ 0}) (mapAug2 a) =
        augR1 1 (ψ1 (Ideal.Quotient.mk _ a))) (i : Fin 2) :
    ∃ r : MvPolynomial (Fin 2) ℂ,
      ψ1 (Ideal.Quotient.mk _ (X i)) = Ideal.Quotient.mk _ (X i + C dualEps * mapInl2 r) := by
  obtain ⟨A, hA⟩ := Ideal.Quotient.mk_surjective (ψ1 (Ideal.Quotient.mk _ (X i)))
  have haug := hψ1_aug (X i)
  rw [← hA] at haug
  simp only [augR1, Ideal.Quotient.lift_mk, RingHom.coe_comp, Function.comp_apply] at haug
  have hmem : mapAug2 (A - X i) ∈ Ideal.span {polyG1 ℂ 0} := by
    rw [map_sub, ← Ideal.Quotient.eq_zero_iff_mem, map_sub, ← haug, sub_self]
  rcases (dual_quot_aug_ker (polyG1 ℂ 0) (C 1 * X 1 ^ 3) (A - X i)).mp hmem with ⟨r, hr⟩
  refine ⟨r, ?_⟩
  rw [← hA]
  have hr' : Ideal.Quotient.mk (Ideal.span {polyG1 Dualℂ ((1 : ℂ) • dualEps)}) (A - X i) =
      Ideal.Quotient.mk _ (C dualEps * mapInl2 r) := by
    rw [polyG1_dual_eq 1]; exact hr
  rw [map_sub] at hr'
  rw [map_add]
  linear_combination hr'

private lemma extract_eps_poly_Z
    (φZ : HomogeneousLocalization.Away (gradF Dualℂ ((-1 : ℂ) • dualEps)) (zBar _ _) →+*
      HomogeneousLocalization.Away (gradF Dualℂ ((1 : ℂ) • dualEps)) (zBar _ _))
    (hφZ_alg : φZ.comp (algRZ Dualℂ ((-1 : ℂ) • dualEps)) = algRZ Dualℂ ((1 : ℂ) • dualEps))
    (hφZ_aug : (HomogeneousLocalization.Away.map (augGraded 1) (zBar _ _)).comp φZ =
      (awayCastC ((augGraded_zBar (-1)).trans (augGraded_zBar 1).symm)).toRingHom.comp
        (HomogeneousLocalization.Away.map (augGraded (-1)) (zBar _ _))) :
    ∃ pPoly qPoly : MvPolynomial (Fin 2) ℂ,
      φZ (xzElem Dualℂ ((-1 : ℂ) • dualEps)) =
        r0ToAwayZ Dualℂ ((1 : ℂ) • dualEps)
          (Ideal.Quotient.mk _ (X 0 + C dualEps * mapInl2 pPoly)) ∧
      φZ (yzElem Dualℂ ((-1 : ℂ) • dualEps)) =
        r0ToAwayZ Dualℂ ((1 : ℂ) • dualEps)
          (Ideal.Quotient.mk _ (X 1 + C dualEps * mapInl2 qPoly)) ∧
      2 * y0C * (Ideal.Quotient.mk _ qPoly : R0 ℂ 0) -
        (3 * x0C ^ 2 - 1) * (Ideal.Quotient.mk _ pPoly : R0 ℂ 0) - 2 = 0 := by
  let ψ0 : R0 Dualℂ ((-1 : ℂ) • dualEps) →+* R0 Dualℂ ((1 : ℂ) • dualEps) :=
    (awayZToR0 Dualℂ ((1 : ℂ) • dualEps)).comp (φZ.comp (r0ToAwayZ Dualℂ ((-1 : ℂ) • dualEps)))
  have hψ0_C : ∀ r : Dualℂ, ψ0 (Ideal.Quotient.mk _ (C r)) = Ideal.Quotient.mk _ (C r) := by
    intro r
    simp only [ψ0, RingHom.coe_comp, Function.comp_apply, r0ToAwayZ_mk_C]
    have h1 := RingHom.congr_fun hφZ_alg r
    simp only [RingHom.coe_comp, Function.comp_apply] at h1
    rw [h1]
    exact RingHom.congr_fun (awayZToR0_comp_algRZ Dualℂ ((1 : ℂ) • dualEps)) r
  obtain ⟨pPoly, hpPoly⟩ := extract_eps_R0 ψ0 (psi0_aug_eq φZ hφZ_aug) 0
  obtain ⟨qPoly, hqPoly⟩ := extract_eps_R0 ψ0 (psi0_aug_eq φZ hφZ_aug) 1
  refine ⟨pPoly, qPoly, ?_, ?_, extract_diff_eq ψ0 hψ0_C pPoly qPoly hpPoly hqPoly⟩
  · rw [← hpPoly, ← r0ToAwayZ_mk_X0]
    exact (r0ToAwayZ_awayZToR0 Dualℂ ((1 : ℂ) • dualEps) _).symm
  · rw [← hqPoly, ← r0ToAwayZ_mk_X1]
    exact (r0ToAwayZ_awayZToR0 Dualℂ ((1 : ℂ) • dualEps) _).symm

private lemma extract_eps_poly_Y
    (φY : HomogeneousLocalization.Away (gradF Dualℂ ((-1 : ℂ) • dualEps)) (yBar _ _) →+*
      HomogeneousLocalization.Away (gradF Dualℂ ((1 : ℂ) • dualEps)) (yBar _ _))
    (hφY_aug : (HomogeneousLocalization.Away.map (augGraded 1) (yBar _ _)).comp φY =
      (awayCastC ((augGraded_yBar (-1)).trans (augGraded_yBar 1).symm)).toRingHom.comp
        (HomogeneousLocalization.Away.map (augGraded (-1)) (yBar _ _))) :
    ∃ ruPoly rwPoly : MvPolynomial (Fin 2) ℂ,
      φY (uyElem Dualℂ ((-1 : ℂ) • dualEps)) =
        r1ToAwayY Dualℂ ((1 : ℂ) • dualEps)
          (Ideal.Quotient.mk _ (X 0 + C dualEps * mapInl2 ruPoly)) ∧
      φY (wyElem Dualℂ ((-1 : ℂ) • dualEps)) =
        r1ToAwayY Dualℂ ((1 : ℂ) • dualEps)
          (Ideal.Quotient.mk _ (X 1 + C dualEps * mapInl2 rwPoly)) := by
  let ψ1 : R1 Dualℂ ((-1 : ℂ) • dualEps) →+* R1 Dualℂ ((1 : ℂ) • dualEps) :=
    (awayYToR1 Dualℂ ((1 : ℂ) • dualEps)).comp (φY.comp (r1ToAwayY Dualℂ ((-1 : ℂ) • dualEps)))
  obtain ⟨ruPoly, hruPoly⟩ := extract_eps_R1 ψ1 (psi1_aug_eq φY hφY_aug) 0
  obtain ⟨rwPoly, hrwPoly⟩ := extract_eps_R1 ψ1 (psi1_aug_eq φY hφY_aug) 1
  refine ⟨ruPoly, rwPoly, ?_, ?_⟩
  · rw [← hruPoly, ← r1ToAwayY_mk_X0]
    exact (r1ToAwayY_awayYToR1 Dualℂ ((1 : ℂ) • dualEps) _).symm
  · rw [← hrwPoly, ← r1ToAwayY_mk_X1]
    exact (r1ToAwayY_awayYToR1 Dualℂ ((1 : ℂ) • dualEps) _).symm

private lemma awayZYToLocR0Dual_r1_Ceps :
    awayZYToLocR0Dual (HomogeneousLocalization.awayMap (gradF Dualℂ ((1 : ℂ) • dualEps))
      (zBar_mem _ _) (mul_comm _ _) (r1ToAwayY Dualℂ ((1 : ℂ) • dualEps)
        (Ideal.Quotient.mk _ (C dualEps)))) =
      algebraMap (R0 Dualℂ ((1 : ℂ) • dualEps)) (Localization.Away y0Dual)
        (Ideal.Quotient.mk _ (C dualEps)) := by
  rw [r1ToAwayY_mk_C, algRY, RingHom.comp_apply, HomogeneousLocalization.awayMap_fromZeroRingHom]
  change IsLocalization.lift _
    (Localization.mk (Ideal.Quotient.mk (idealF Dualℂ ((1 : ℂ) • dualEps)) (C dualEps)) 1) = _
  rw [Localization.mk_eq_mk', IsLocalization.lift_mk'_spec]
  simp [evalZHom, evalZMap]

private lemma extract_rw_eq
    (φZ : HomogeneousLocalization.Away (gradF Dualℂ ((-1 : ℂ) • dualEps)) (zBar _ _) →+*
      HomogeneousLocalization.Away (gradF Dualℂ ((1 : ℂ) • dualEps)) (zBar _ _))
    (φY : HomogeneousLocalization.Away (gradF Dualℂ ((-1 : ℂ) • dualEps)) (yBar _ _) →+*
      HomogeneousLocalization.Away (gradF Dualℂ ((1 : ℂ) • dualEps)) (yBar _ _))
    (φZY : HomogeneousLocalization.Away (gradF Dualℂ ((-1 : ℂ) • dualEps))
      (zBar _ _ * yBar _ _) →+*
      HomogeneousLocalization.Away (gradF Dualℂ ((1 : ℂ) • dualEps)) (zBar _ _ * yBar _ _))
    (hφZY_Z : φZY.comp (HomogeneousLocalization.awayMap (gradF Dualℂ ((-1 : ℂ) • dualEps))
      (yBar_mem _ _) rfl) =
      (HomogeneousLocalization.awayMap (gradF Dualℂ ((1 : ℂ) • dualEps))
        (yBar_mem _ _) rfl).comp φZ)
    (hφZY_Y : φZY.comp (HomogeneousLocalization.awayMap (gradF Dualℂ ((-1 : ℂ) • dualEps))
      (zBar_mem _ _) (mul_comm _ _)) =
      (HomogeneousLocalization.awayMap (gradF Dualℂ ((1 : ℂ) • dualEps))
        (zBar_mem _ _) (mul_comm _ _)).comp φY)
    (qPoly rwPoly : MvPolynomial (Fin 2) ℂ)
    (hφZ_yz : φZ (yzElem Dualℂ ((-1 : ℂ) • dualEps)) =
      r0ToAwayZ Dualℂ ((1 : ℂ) • dualEps)
        (Ideal.Quotient.mk _ (X 1 + C dualEps * mapInl2 qPoly)))
    (hφY_wy : φY (wyElem Dualℂ ((-1 : ℂ) • dualEps)) =
      r1ToAwayY Dualℂ ((1 : ℂ) • dualEps)
        (Ideal.Quotient.mk _ (X 1 + C dualEps * mapInl2 rwPoly))) :
    algebraMap (R0 ℂ 0) (Localization.Away y0C) y0C ^ 2 *
      r1ToLocR0 (Ideal.Quotient.mk _ rwPoly) =
      algebraMap (R0 ℂ 0) (Localization.Away y0C) (-(Ideal.Quotient.mk _ qPoly : R0 ℂ 0)) := by
  refine overlap_eps_loc_eq rwPoly (-qPoly) ?_
  have hrelZY1 : HomogeneousLocalization.awayMap (gradF Dualℂ ((-1 : ℂ) • dualEps))
        (zBar_mem _ _) (mul_comm _ _) (wyElem Dualℂ ((-1 : ℂ) • dualEps)) *
      HomogeneousLocalization.awayMap (gradF Dualℂ ((-1 : ℂ) • dualEps))
        (yBar_mem _ _) rfl (yzElem Dualℂ ((-1 : ℂ) • dualEps)) = 1 := by
    apply HomogeneousLocalization.val_injective
    rw [HomogeneousLocalization.val_mul, HomogeneousLocalization.val_one, val_awayMap_wy,
      val_awayMap_yz, Localization.mk_mul, ← Localization.mk_one, Localization.mk_eq_mk_iff,
      Localization.r_iff_exists]
    exact ⟨1, by simp; ring⟩
  let locMap := algebraMap (R0 Dualℂ ((1 : ℂ) • dualEps)) (Localization.Away y0Dual)
  let eL := locMap (Ideal.Quotient.mk _ (C dualEps))
  let yL := locMap y0Dual
  let qL := locMap (Ideal.Quotient.mk _ (mapInl2 qPoly))
  let rwL := awayZYToLocR0Dual (HomogeneousLocalization.awayMap (gradF Dualℂ ((1 : ℂ) • dualEps))
    (zBar_mem _ _) (mul_comm _ _)
    (r1ToAwayY Dualℂ ((1 : ℂ) • dualEps) (Ideal.Quotient.mk _ (mapInl2 rwPoly))))
  let invY : Localization.Away y0Dual :=
    Localization.mk 1 (⟨y0Dual, Submonoid.mem_powers y0Dual⟩ : Submonoid.powers y0Dual)
  have he2 : eL * eL = 0 := by
    change locMap _ * locMap _ = 0
    rw [← map_mul, ← map_mul, ← map_mul, dualEps_mul_self, map_zero, map_zero, map_zero]
  have hy0 : (Ideal.Quotient.mk (Ideal.span {polyG0 Dualℂ ((1 : ℂ) • dualEps)}) (X 1) :
      R0 Dualℂ _) = y0Dual := rfl
  have h1 := congr_arg (fun z => awayZYToLocR0Dual (φZY z)) hrelZY1
  rw [map_mul, map_one, map_mul, map_one] at h1
  have hY := RingHom.congr_fun hφZY_Y (wyElem Dualℂ ((-1 : ℂ) • dualEps))
  have hZ := RingHom.congr_fun hφZY_Z (yzElem Dualℂ ((-1 : ℂ) • dualEps))
  simp only [RingHom.coe_comp, Function.comp_apply] at hY hZ
  rw [hY, hZ, hφY_wy, hφZ_yz] at h1
  have hZeval := RingHom.congr_fun awayZYToLocR0Dual_comp_awayMap_y
    (r0ToAwayZ Dualℂ ((1 : ℂ) • dualEps)
      (Ideal.Quotient.mk _ (X 1 + C dualEps * mapInl2 qPoly)))
  simp only [RingHom.coe_comp, Function.comp_apply] at hZeval
  rw [show awayZToR0 Dualℂ ((1 : ℂ) • dualEps) (r0ToAwayZ Dualℂ ((1 : ℂ) • dualEps) _) = _ from
    (awayZEquiv Dualℂ ((1 : ℂ) • dualEps)).apply_symm_apply _] at hZeval
  rw [hZeval] at h1
  have hYsplit : awayZYToLocR0Dual
      (HomogeneousLocalization.awayMap (gradF Dualℂ ((1 : ℂ) • dualEps))
        (zBar_mem _ _) (mul_comm _ _) (r1ToAwayY Dualℂ ((1 : ℂ) • dualEps)
          (Ideal.Quotient.mk _ (X 1 + C dualEps * mapInl2 rwPoly)))) =
      invY + eL * rwL := by
    have hX1 : awayZYToLocR0Dual
        (HomogeneousLocalization.awayMap (gradF Dualℂ ((1 : ℂ) • dualEps))
          (zBar_mem _ _) (mul_comm _ _) (r1ToAwayY Dualℂ ((1 : ℂ) • dualEps)
            (Ideal.Quotient.mk _ (mapInl2 (X 1))))) = invY := by
      rw [awayZYToLocR0Dual_awayMap_z_r1]; simp [mapInl2, invY]
    rw [map_add, map_add, map_add, map_add, map_mul, map_mul, map_mul, map_mul,
      awayZYToLocR0Dual_r1_Ceps]
    congr 1
    simpa [mapInl2] using hX1
  rw [hYsplit] at h1
  have hmul_y : yL * invY = 1 := by
    change locMap y0Dual * invY = 1
    rw [loc_algebraMap_eq, Localization.mk_mul, ← Localization.mk_one,
      Localization.mk_eq_mk_iff, Localization.r_iff_exists]
    exact ⟨1, by simp⟩
  have h1' : (invY + eL * rwL) * (yL + eL * qL) = 1 := by
    simpa only [map_add, map_mul, hy0] using h1
  have hgoal : yL ^ 2 * (eL * rwL) = -(eL * qL) := by
    have hmul_eq := congr_arg (fun z => yL * z) h1'
    linear_combination hmul_eq - (yL * qL * rwL) * he2 - (yL + eL * qL) * hmul_y
  change locMap (y0Dual ^ 2) * (eL * rwL) =
    locMap (Ideal.Quotient.mk _ (C dualEps * mapInl2 (-qPoly)))
  rw [map_pow, map_neg, map_mul, map_neg, map_mul, map_neg, mul_neg]
  exact hgoal

private lemma extract_ru_eq
    (φZ : HomogeneousLocalization.Away (gradF Dualℂ ((-1 : ℂ) • dualEps)) (zBar _ _) →+*
      HomogeneousLocalization.Away (gradF Dualℂ ((1 : ℂ) • dualEps)) (zBar _ _))
    (φY : HomogeneousLocalization.Away (gradF Dualℂ ((-1 : ℂ) • dualEps)) (yBar _ _) →+*
      HomogeneousLocalization.Away (gradF Dualℂ ((1 : ℂ) • dualEps)) (yBar _ _))
    (φZY : HomogeneousLocalization.Away (gradF Dualℂ ((-1 : ℂ) • dualEps))
      (zBar _ _ * yBar _ _) →+*
      HomogeneousLocalization.Away (gradF Dualℂ ((1 : ℂ) • dualEps)) (zBar _ _ * yBar _ _))
    (hφZY_Z : φZY.comp (HomogeneousLocalization.awayMap (gradF Dualℂ ((-1 : ℂ) • dualEps))
      (yBar_mem _ _) rfl) =
      (HomogeneousLocalization.awayMap (gradF Dualℂ ((1 : ℂ) • dualEps))
        (yBar_mem _ _) rfl).comp φZ)
    (hφZY_Y : φZY.comp (HomogeneousLocalization.awayMap (gradF Dualℂ ((-1 : ℂ) • dualEps))
      (zBar_mem _ _) (mul_comm _ _)) =
      (HomogeneousLocalization.awayMap (gradF Dualℂ ((1 : ℂ) • dualEps))
        (zBar_mem _ _) (mul_comm _ _)).comp φY)
    (pPoly qPoly ruPoly : MvPolynomial (Fin 2) ℂ)
    (hφZ_xz : φZ (xzElem Dualℂ ((-1 : ℂ) • dualEps)) =
      r0ToAwayZ Dualℂ ((1 : ℂ) • dualEps)
        (Ideal.Quotient.mk _ (X 0 + C dualEps * mapInl2 pPoly)))
    (hφZ_yz : φZ (yzElem Dualℂ ((-1 : ℂ) • dualEps)) =
      r0ToAwayZ Dualℂ ((1 : ℂ) • dualEps)
        (Ideal.Quotient.mk _ (X 1 + C dualEps * mapInl2 qPoly)))
    (hφY_uy : φY (uyElem Dualℂ ((-1 : ℂ) • dualEps)) =
      r1ToAwayY Dualℂ ((1 : ℂ) • dualEps)
        (Ideal.Quotient.mk _ (X 0 + C dualEps * mapInl2 ruPoly))) :
    algebraMap (R0 ℂ 0) (Localization.Away y0C) y0C ^ 2 *
      r1ToLocR0 (Ideal.Quotient.mk _ ruPoly) =
      algebraMap (R0 ℂ 0) (Localization.Away y0C)
        (y0C * (Ideal.Quotient.mk _ pPoly : R0 ℂ 0) -
          x0C * (Ideal.Quotient.mk _ qPoly : R0 ℂ 0)) := by
  have haux := overlap_eps_loc_eq ruPoly (X 1 * pPoly - X 0 * qPoly) (by
    have hrelZY2 : HomogeneousLocalization.awayMap (gradF Dualℂ ((-1 : ℂ) • dualEps))
          (zBar_mem _ _) (mul_comm _ _) (uyElem Dualℂ ((-1 : ℂ) • dualEps)) *
        HomogeneousLocalization.awayMap (gradF Dualℂ ((-1 : ℂ) • dualEps))
          (yBar_mem _ _) rfl (yzElem Dualℂ ((-1 : ℂ) • dualEps)) =
        HomogeneousLocalization.awayMap (gradF Dualℂ ((-1 : ℂ) • dualEps))
          (yBar_mem _ _) rfl (xzElem Dualℂ ((-1 : ℂ) • dualEps)) := by
      apply HomogeneousLocalization.val_injective
      rw [HomogeneousLocalization.val_mul, val_awayMap_uy, val_awayMap_yz, val_awayMap_xz,
        Localization.mk_mul, Localization.mk_eq_mk_iff, Localization.r_iff_exists]
      exact ⟨1, by simp; ring⟩
    let locMap := algebraMap (R0 Dualℂ ((1 : ℂ) • dualEps)) (Localization.Away y0Dual)
    let eL := locMap (Ideal.Quotient.mk _ (C dualEps))
    let yL := locMap y0Dual
    let xL := locMap x0Dual
    let pL := locMap (Ideal.Quotient.mk _ (mapInl2 pPoly))
    let qL := locMap (Ideal.Quotient.mk _ (mapInl2 qPoly))
    let ruL := awayZYToLocR0Dual (HomogeneousLocalization.awayMap (gradF Dualℂ ((1 : ℂ) • dualEps))
      (zBar_mem _ _) (mul_comm _ _)
      (r1ToAwayY Dualℂ ((1 : ℂ) • dualEps) (Ideal.Quotient.mk _ (mapInl2 ruPoly))))
    let xDivY : Localization.Away y0Dual :=
      Localization.mk x0Dual (⟨y0Dual, Submonoid.mem_powers y0Dual⟩ : Submonoid.powers y0Dual)
    have he2 : eL * eL = 0 := by
      change locMap _ * locMap _ = 0
      rw [← map_mul, ← map_mul, ← map_mul, dualEps_mul_self, map_zero, map_zero, map_zero]
    have hy0 : (Ideal.Quotient.mk (Ideal.span {polyG0 Dualℂ ((1 : ℂ) • dualEps)}) (X 1) :
        R0 Dualℂ _) = y0Dual := rfl
    have hx0 : (Ideal.Quotient.mk (Ideal.span {polyG0 Dualℂ ((1 : ℂ) • dualEps)}) (X 0) :
        R0 Dualℂ _) = x0Dual := rfl
    have h2 := congr_arg (fun z => awayZYToLocR0Dual (φZY z)) hrelZY2
    rw [map_mul, map_mul] at h2
    have hY := RingHom.congr_fun hφZY_Y (uyElem Dualℂ ((-1 : ℂ) • dualEps))
    have hZ1 := RingHom.congr_fun hφZY_Z (yzElem Dualℂ ((-1 : ℂ) • dualEps))
    have hZ2 := RingHom.congr_fun hφZY_Z (xzElem Dualℂ ((-1 : ℂ) • dualEps))
    simp only [RingHom.coe_comp, Function.comp_apply] at hY hZ1 hZ2
    rw [hY, hZ1, hZ2, hφY_uy, hφZ_yz, hφZ_xz] at h2
    have hZeval1 := RingHom.congr_fun awayZYToLocR0Dual_comp_awayMap_y
      (r0ToAwayZ Dualℂ ((1 : ℂ) • dualEps)
        (Ideal.Quotient.mk _ (X 1 + C dualEps * mapInl2 qPoly)))
    have hZeval2 := RingHom.congr_fun awayZYToLocR0Dual_comp_awayMap_y
      (r0ToAwayZ Dualℂ ((1 : ℂ) • dualEps)
        (Ideal.Quotient.mk _ (X 0 + C dualEps * mapInl2 pPoly)))
    simp only [RingHom.coe_comp, Function.comp_apply] at hZeval1 hZeval2
    rw [show awayZToR0 Dualℂ ((1 : ℂ) • dualEps) (r0ToAwayZ Dualℂ ((1 : ℂ) • dualEps) _) = _ from
      (awayZEquiv Dualℂ ((1 : ℂ) • dualEps)).apply_symm_apply _] at hZeval1 hZeval2
    rw [hZeval1, hZeval2] at h2
    have hYsplit : awayZYToLocR0Dual
        (HomogeneousLocalization.awayMap (gradF Dualℂ ((1 : ℂ) • dualEps))
          (zBar_mem _ _) (mul_comm _ _) (r1ToAwayY Dualℂ ((1 : ℂ) • dualEps)
            (Ideal.Quotient.mk _ (X 0 + C dualEps * mapInl2 ruPoly)))) =
        xDivY + eL * ruL := by
      have hX0 : awayZYToLocR0Dual
          (HomogeneousLocalization.awayMap (gradF Dualℂ ((1 : ℂ) • dualEps))
            (zBar_mem _ _) (mul_comm _ _) (r1ToAwayY Dualℂ ((1 : ℂ) • dualEps)
              (Ideal.Quotient.mk _ (mapInl2 (X 0))))) = xDivY := by
        rw [awayZYToLocR0Dual_awayMap_z_r1]; simp [mapInl2, xDivY]
      rw [map_add, map_add, map_add, map_add, map_mul, map_mul, map_mul, map_mul,
        awayZYToLocR0Dual_r1_Ceps]
      congr 1
      simpa [mapInl2] using hX0
    rw [hYsplit] at h2
    have hmul_xy : yL * xDivY = xL := by
      change locMap y0Dual * xDivY = locMap x0Dual
      rw [loc_algebraMap_eq, loc_algebraMap_eq, Localization.mk_mul,
        Localization.mk_eq_mk_iff, Localization.r_iff_exists]
      exact ⟨1, by simp⟩
    have h2' : (xDivY + eL * ruL) * (yL + eL * qL) = xL + eL * pL := by
      simpa only [map_add, map_mul, hx0, hy0] using h2
    have hgoal : yL ^ 2 * (eL * ruL) = eL * (yL * pL - xL * qL) := by
      have hmul_eq := congr_arg (fun z => yL * z) h2'
      linear_combination hmul_eq - (yL * qL * ruL) * he2 - (yL + eL * qL) * hmul_xy
    change locMap (y0Dual ^ 2) * (eL * ruL) =
      locMap (Ideal.Quotient.mk _ (C dualEps * mapInl2 (X 1 * pPoly - X 0 * qPoly)))
    have hX0 : mapInl2 (X 0) = X 0 := by simp [mapInl2]
    have hX1 : mapInl2 (X 1) = X 1 := by simp [mapInl2]
    simp only [map_pow, map_sub, map_mul, hX0, hX1, hx0, hy0]
    exact hgoal)
  simpa [x0C, y0C, map_sub, map_mul] using haux

private lemma extract_deformation_equations
    (eHom : Proj (gradF Dualℂ ((1 : ℂ) • dualEps)) ⟶ Proj (gradF Dualℂ ((-1 : ℂ) • dualEps)))
    (hw : eHom ≫ projMap Dualℂ ((-1 : ℂ) • dualEps) = projMap Dualℂ ((1 : ℂ) • dualEps))
    (hj : jMap 1 ≫ eHom = jMap (-1)) :
    ∃ (P Q : R0 ℂ 0) (Ru Rw : R1 ℂ 0),
      2 * y0C * Q - (3 * x0C ^ 2 - 1) * P - 2 = 0 ∧
      algebraMap (R0 ℂ 0) (Localization.Away y0C) y0C ^ 2 * r1ToLocR0 Rw =
        algebraMap (R0 ℂ 0) (Localization.Away y0C) (-Q) ∧
      algebraMap (R0 ℂ 0) (Localization.Away y0C) y0C ^ 2 * r1ToLocR0 Ru =
        algebraMap (R0 ℂ 0) (Localization.Away y0C) (y0C * P - x0C * Q) := by
  obtain ⟨φZ, φY, φZY, hφZ_alg, hφZ_aug, hφY_aug, hφZY_Z, hφZY_Y⟩ :=
    eHom_chart_homomorphisms eHom hw hj
  obtain ⟨pPoly, qPoly, hφZ_xz, hφZ_yz, hdiff⟩ :=
    extract_eps_poly_Z φZ hφZ_alg hφZ_aug
  obtain ⟨ruPoly, rwPoly, hφY_uy, hφY_wy⟩ :=
    extract_eps_poly_Y φY hφY_aug
  exact ⟨Ideal.Quotient.mk _ pPoly, Ideal.Quotient.mk _ qPoly,
    Ideal.Quotient.mk _ ruPoly, Ideal.Quotient.mk _ rwPoly,
    hdiff,
    extract_rw_eq φZ φY φZY hφZY_Z hφZY_Y qPoly rwPoly hφZ_yz hφY_wy,
    extract_ru_eq φZ φY φZY hφZY_Z hφZY_Y pPoly qPoly ruPoly hφZ_xz hφZ_yz hφY_uy⟩

private lemma not_deformationIso :
    ¬ DeformationIso (mkDeformation 1) (mkDeformation (-1)) := by
  rintro ⟨e, he⟩
  let eHom : Proj (gradF Dualℂ ((1 : ℂ) • dualEps)) ⟶ Proj (gradF Dualℂ ((-1 : ℂ) • dualEps)) :=
    e.iso.hom
  have hw : eHom ≫ projMap Dualℂ ((-1 : ℂ) • dualEps) = projMap Dualℂ ((1 : ℂ) • dualEps) := e.w
  have hj : jMap 1 ≫ eHom = jMap (-1) := by
    have he' : pullback.map (projMap Dualℂ ((1 : ℂ) • dualEps)) (specAug dualAug)
        (projMap Dualℂ ((-1 : ℂ) • dualEps)) (specAug dualAug) eHom (𝟙 _) (𝟙 _)
        ((Category.comp_id _).trans hw.symm)
        ((Category.comp_id _).trans (Category.id_comp _).symm) ≫
        (isPullback_jMap (-1)).isoPullback.inv = (isPullback_jMap 1).isoPullback.inv := he
    have h1 := congr_arg (fun f => (isPullback_jMap 1).isoPullback.hom ≫ f ≫
      (isPullback_jMap (-1)).isoPullback.hom ≫ pullback.fst _ _) he'
    simp only [Category.assoc, Iso.inv_hom_id_assoc, Iso.hom_inv_id_assoc] at h1
    rw [pullback.lift_fst, ← Category.assoc, IsPullback.isoPullback_hom_fst,
      IsPullback.isoPullback_hom_fst] at h1
    exact h1
  obtain ⟨P, Q, Ru, Rw, hdiff, hrw, hru⟩ := extract_deformation_equations eHom hw hj
  -- Step 3: Apply the Catalan PowerSeries parity degree bound twice!
  let P₀ := (r0ToQuad P).re
  let Q₁ := (r0ToQuad Q).im
  have hdegQ1 : Q₁.natDegree ≤ 1 := by
    have h := im_natDegree_le_one_of_overlap (-Q) Rw hrw
    simpa [Q₁, map_neg] using h
  have hdegP0 : (P₀ - Polynomial.X * Q₁).natDegree ≤ 1 := by
    have h := im_natDegree_le_one_of_overlap (y0C * P - x0C * Q) Ru hru
    have him : (r0ToQuad (y0C * P - x0C * Q)).im = P₀ - Polynomial.X * Q₁ := by
      have hy : r0ToQuad y0C = ⟨0, 1⟩ := by simp [y0C, r0ToQuad]
      have hx : r0ToQuad x0C = ⟨Polynomial.X, 0⟩ := by simp [x0C, r0ToQuad]
      simp [P₀, Q₁, map_sub, map_mul, hy, hx]
    rwa [him] at h
  -- Step 4: Take the `.re` part of `r0ToQuad hdiff` and evaluate coeffs at degrees 4, 2, 0!
  have hre : 2 * cubicP * Q₁ - (3 * Polynomial.X ^ 2 - 1) * P₀ - 2 = 0 := by
    have hq := congr_arg (fun z => (r0ToQuad z).re) hdiff
    have hy : r0ToQuad y0C = ⟨0, 1⟩ := by simp [y0C, r0ToQuad]
    have hx : r0ToQuad x0C = ⟨Polynomial.X, 0⟩ := by simp [x0C, r0ToQuad]
    simp only [map_sub, map_mul, map_ofNat, map_one, map_zero, hy, hx,
      QuadPoly.re_sub, QuadPoly.re_mul, QuadPoly.im_mul, QuadPoly.re_one,
      QuadPoly.re_zero, sq] at hq
    have h2 : (2 : QuadPoly) = ⟨2, 0⟩ := by
      rw [show (2 : QuadPoly) = 1 + 1 by norm_num]
      simp [QuadPoly.ext_iff]; norm_num
    have h3 : (3 : QuadPoly) = ⟨3, 0⟩ := by
      rw [show (3 : QuadPoly) = 1 + 1 + 1 by norm_num]
      simp [QuadPoly.ext_iff]; norm_num
    rw [h2, h3] at hq
    simp only [QuadPoly.re_mul, QuadPoly.im_mul, QuadPoly.im_sub, QuadPoly.im_one] at hq
    linear_combination hq
  -- Write Q₁ = C a₁ * X + C b₁ and P₀ = X * Q₁ + C c₁ * X + C d₁:
  let a₁ := Q₁.coeff 1
  let b₁ := Q₁.coeff 0
  let Rlin := P₀ - Polynomial.X * Q₁
  let c₁ := Rlin.coeff 1
  let d₁ := Rlin.coeff 0
  have hQ1_eq : Q₁ = Polynomial.C a₁ * Polynomial.X + Polynomial.C b₁ := by
    ext k
    by_cases hk0 : k = 0
    · subst hk0; simp [b₁]
    · by_cases hk1 : k = 1
      · subst hk1; simp [a₁]
      · have hgt : 1 < k := by omega
        rw [Polynomial.coeff_eq_zero_of_natDegree_lt (lt_of_le_of_lt hdegQ1 hgt)]
        simp [Polynomial.coeff_C, Polynomial.coeff_X, hk0, Ne.symm hk1]
  have hRlin_eq : Rlin = Polynomial.C c₁ * Polynomial.X + Polynomial.C d₁ := by
    ext k
    by_cases hk0 : k = 0
    · subst hk0; simp [d₁]
    · by_cases hk1 : k = 1
      · subst hk1; simp [c₁]
      · have hgt : 1 < k := by omega
        rw [Polynomial.coeff_eq_zero_of_natDegree_lt (lt_of_le_of_lt hdegP0 hgt)]
        simp [Polynomial.coeff_C, Polynomial.coeff_X, hk0, Ne.symm hk1]
  have hP0_eq : P₀ = Polynomial.C a₁ * Polynomial.X ^ 2 + Polynomial.C (b₁ + c₁) * Polynomial.X +
      Polynomial.C d₁ := by
    have : P₀ = Polynomial.X * Q₁ + Rlin := by simp [Rlin]
    rw [this, hQ1_eq, hRlin_eq, map_add]
    ring
  rw [hQ1_eq, hP0_eq, cubicP] at hre
  have hpoly_exp : 2 * (Polynomial.X ^ 3 - Polynomial.X) *
        (Polynomial.C a₁ * Polynomial.X + Polynomial.C b₁) -
      (3 * Polynomial.X ^ 2 - 1) *
        (Polynomial.C a₁ * Polynomial.X ^ 2 + Polynomial.C (b₁ + c₁) * Polynomial.X +
          Polynomial.C d₁) - 2 =
      Polynomial.C (-a₁) * Polynomial.X ^ 4 +
      Polynomial.C (-b₁ - 3 * c₁) * Polynomial.X ^ 3 +
      Polynomial.C (-a₁ - 3 * d₁) * Polynomial.X ^ 2 +
      Polynomial.C (-b₁ + c₁) * Polynomial.X +
      Polynomial.C (d₁ - 2) := by
    simp only [map_sub, map_add, map_neg, map_mul, map_ofNat]
    ring
  rw [hpoly_exp] at hre
  have hc4 := congr_arg (fun p => p.coeff 4) hre
  have hc2 := congr_arg (fun p => p.coeff 2) hre
  have hc0 := congr_arg (fun p => p.coeff 0) hre
  simp only [Polynomial.coeff_add, Polynomial.coeff_C_mul, Polynomial.coeff_X_pow,
    Polynomial.coeff_X, Polynomial.coeff_C, Polynomial.coeff_zero] at hc4 hc2 hc0
  norm_num at hc4 hc2 hc0
  have hd1 : d₁ = 0 := by
    rw [hc4] at hc2
    linear_combination -(1 / 3 : ℂ) * hc2
  rw [hd1] at hc0
  norm_num at hc0

end

private lemma disproof_aux :
    ¬ (∀ (k : Type) [Field k] [IsAlgClosed k] [CharZero k]
        (X : Scheme.{0}) (fX : X ⟶ Spec (CommRingCat.of k))
        [Smooth fX] [IsProper fX] [IsIntegral X]
        (A : Type) [CommRing A] [Algebra k A]
        [IsLocalRing A] [IsArtinianRing A] [Module.Finite k A]
        (aug : A →ₐ[k] k),
        (∀ a : A, aug a = 0 ↔ a ∈ IsLocalRing.maximalIdeal A) →
        HasNontrivialDeformation fX aug →
        ∀ (D₁ D₂ : Deformation fX aug),
          FamilyIso D₁.toFamily D₂.toFamily → DeformationIso D₁ D₂) := by
  intro H
  have hnt : HasNontrivialDeformation (projMap ℂ 0) dualAug :=
    ⟨mkDeformation 1, mkDeformation (-1), not_deformationIso⟩
  exact not_deformationIso (H ℂ (Proj (gradF ℂ 0)) (projMap ℂ 0) Dualℂ dualAug
    dualAug_eq_zero_iff hnt (mkDeformation 1) (mkDeformation (-1)) familyIso_plus_minus)

end OMA.P_mo_334882

theorem OMA.disproof : ¬ (type_of% @OMA.S_mo_334882.main) :=
  OMA.P_mo_334882.disproof_aux
