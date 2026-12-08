import OMAStatements.S_mo_471756
import Mathlib.Algebra.Polynomial.Roots
import Mathlib.Data.Fintype.BigOperators
import Mathlib.Data.Nat.Factorial.Basic
import Mathlib.Data.ZMod.QuotientRing
import Mathlib.FieldTheory.Finite.Basic
import Mathlib.LinearAlgebra.Dimension.Finrank
import Mathlib.LinearAlgebra.Dimension.Free
import Mathlib.LinearAlgebra.Dual.Lemmas
import Mathlib.LinearAlgebra.Matrix.ToLin
import Mathlib.NumberTheory.LegendreSymbol.Basic
import Mathlib.SetTheory.Cardinal.Finite
import Mathlib.Tactic.Abel
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Disproof of Koszul-Duality Preservation for Polynomial-Count Quadratic Algebras (MO 471756)

We refute the first part of Question 2 of Alexander Chervov
(https://mathoverflow.net/questions/471756) by exhibiting the 4-generator, 7-dimensional
commutative homogeneous quadratic Koszul algebra
`A = Z<x_0, x_1, x_2, x_3> / (x_i x_j (i != j), x_2^2 + x_0^2 + x_1^2, x_3^2 + x_0^2 - x_1^2)`.

1. `A` is split over `Z` (`IsSplitQuadratic`) and genuinely Koszul over `C` (`IsKoszulOver A C`),
   proved via an explicit recursive contracting right inverse on the Koszul coalgebra `C_d(A_C)`.
2. Its Koszul dual `A^! = Z<u_0, u_1, u_2, u_3> / (u_0^2 - u_2^2 - u_3^2, u_1^2 - u_2^2 + u_3^2)`
   has `1 x 1` representation variety equal to the affine cone over the smooth genus-`1` elliptic
   curve `{u_2^2 + u_3^2 = u_0^2, u_2^2 - u_3^2 = u_1^2}` in `P^3`, with exact `F_p`-point count
   `p^2 + (p - 1) * chi_p(2) * sum_{x in F_p} chi_p(x^3 + x)` for all primes `p >= 3`: equal to
   `p^2` for all primes `p = 3 (mod 4)` and strictly different from `p^2` (since the cubic
   character sum is `2 (mod 4)`) for all primes `p = 1 (mod 4)`, so `A^!` is not polynomial count.
3. For every `n >= 1`, there exists an integral polynomial `P_n in Z[X]` such that
   `|Rep_n(A)(F)| = P_n(|F|)` for every finite field `F` of odd characteristic (in particular for
   every prime `F_p` with `p >= 3`), proved via image/radical subspace stratification, subspace
   inclusion-exclusion, Kronecker block reduction of matrix pairs, and generalized-eigenspace
   decomposition at `{0, -1, 1}`.
-/

namespace Mo471756

open OMA.S_mo_471756

/-! ## Section 1: The Counterexample Quadratic Algebra, Splitness, and Koszulness over `C` -/

private abbrev p4 (ij : Fin 4 × Fin 4) : (Fin 4 × Fin 4 → ℤ) →ₗ[ℤ] ℤ :=
  LinearMap.proj (R := ℤ) (φ := fun _ : Fin 4 × Fin 4 => ℤ) ij

private def relForm0 : (Fin 4 × Fin 4 → ℤ) →ₗ[ℤ] ℤ := p4 (0, 0) - p4 (2, 2) - p4 (3, 3)

private def relForm1 : (Fin 4 × Fin 4 → ℤ) →ₗ[ℤ] ℤ := p4 (1, 1) - p4 (2, 2) + p4 (3, 3)

private abbrev cexAlg : QuadraticAlgebra where
  numGen := 4
  rel := LinearMap.ker relForm0 ⊓ LinearMap.ker relForm1

private lemma mem_cexRel {r : Fin 4 × Fin 4 → ℤ} :
    r ∈ cexAlg.rel ↔
      r (0, 0) = r (2, 2) + r (3, 3) ∧ r (1, 1) = r (2, 2) - r (3, 3) := by
  change relForm0 r = 0 ∧ relForm1 r = 0 ↔ _
  simp only [relForm0, relForm1, p4, LinearMap.sub_apply, LinearMap.add_apply,
    LinearMap.proj_apply]
  omega

private lemma cexAlg_isSplit : IsSplitQuadratic cexAlg := by
  let e0 : Fin 4 × Fin 4 → ℤ := Pi.single ((0 : Fin 4), (0 : Fin 4)) 1
  let e1 : Fin 4 × Fin 4 → ℤ := Pi.single ((1 : Fin 4), (1 : Fin 4)) 1
  refine ⟨Submodule.span ℤ {e0, e1}, Submodule.disjoint_def.mpr ?_,
    codisjoint_iff.mpr (Submodule.eq_top_iff'.mpr ?_)⟩
  · intro r hr hs
    change r ∈ cexAlg.rel at hr
    rw [mem_cexRel] at hr
    rw [Submodule.mem_span_pair] at hs
    rcases hs with ⟨a, b, rfl⟩
    have h2 : (a • e0 + b • e1) ((2 : Fin 4), (2 : Fin 4)) = 0 := by simp [e0, e1]
    have h3 : (a • e0 + b • e1) ((3 : Fin 4), (3 : Fin 4)) = 0 := by simp [e0, e1]
    have h0 : a = 0 := by simpa [e0, e1, h2, h3] using hr.1
    have h1 : b = 0 := by simpa [e0, e1, h2, h3] using hr.2
    simp [h0, h1]
  · intro r
    let a : ℤ := r (0, 0) - r (2, 2) - r (3, 3)
    let b : ℤ := r (1, 1) - r (2, 2) + r (3, 3)
    have h1 : r - (a • e0 + b • e1) ∈ cexAlg.rel := by
      rw [mem_cexRel]
      have h0 : (r - (a • e0 + b • e1)) (0, 0) = r (0, 0) - a := by simp [e0, e1]
      have h1' : (r - (a • e0 + b • e1)) (1, 1) = r (1, 1) - b := by simp [e0, e1]
      have h2 : (r - (a • e0 + b • e1)) (2, 2) = r (2, 2) := by simp [e0, e1]
      have h3 : (r - (a • e0 + b • e1)) (3, 3) = r (3, 3) := by simp [e0, e1]
      rw [h0, h1', h2, h3]; dsimp only [a, b]; omega
    have h2 : a • e0 + b • e1 ∈ Submodule.span ℤ {e0, e1} := Submodule.mem_span_pair.mpr ⟨a, b, rfl⟩
    simpa using Submodule.add_mem_sup h1 h2

/-- Universal property of `QuadraticAlg A K`: algebra homomorphisms out of `QuadraticAlg A K`
correspond bijectively to `numGen`-tuples satisfying the homogeneous degree-`2` relations. -/
private def quadraticAlgHomEquiv (A : QuadraticAlgebra) (K : Type) [CommRing K]
    (B : Type*) [Ring B] [Algebra K B] :
    (QuadraticAlg A K →ₐ[K] B) ≃
      {M : Fin A.numGen → B //
        ∀ r ∈ A.rel, ∑ ij : Fin A.numGen × Fin A.numGen, (r ij : K) • (M ij.1 * M ij.2) = 0} where
  toFun φ :=
    ⟨fun a => φ (quadGen A K a), fun r hr => by
      have h0 : RingQuot.mkAlgHom K (quadRel A K) (quadElem K r) = 0 := by
        simpa using RingQuot.mkAlgHom_rel K (s := quadRel A K) ⟨r, hr, rfl, rfl⟩
      have h1 : φ (RingQuot.mkAlgHom K (quadRel A K) (quadElem K r)) = 0 := by rw [h0, map_zero]
      simpa [quadElem, quadGen, map_sum, map_smul, map_mul] using h1⟩
  invFun M :=
    RingQuot.liftAlgHom K
      ⟨FreeAlgebra.lift K M.1, by
        rintro _ _ ⟨r, hr, rfl, rfl⟩
        simpa [quadElem, map_sum, map_smul, map_mul] using M.2 r hr⟩
  left_inv φ := by
    apply RingQuot.ringQuot_ext'
    apply FreeAlgebra.hom_ext; ext a; simp [quadGen]
  right_inv M := by
    ext a
    simp [quadGen]

private lemma cexRel_offDiag (i j : Fin 4) (h : i ≠ j) :
    Pi.single (i, j) (1 : ℤ) ∈ cexAlg.rel := by
  rw [mem_cexRel]
  have hne : ∀ a : Fin 4, (a, a) ≠ (i, j) := fun a ha =>
    h ((Prod.mk.inj ha).1.symm.trans (Prod.mk.inj ha).2)
  simp [Pi.single_eq_of_ne (hne 0), Pi.single_eq_of_ne (hne 1),
    Pi.single_eq_of_ne (hne 2), Pi.single_eq_of_ne (hne 3)]

private def cexRel2 : Fin 4 × Fin 4 → ℤ :=
  Pi.single ((2 : Fin 4), (2 : Fin 4)) 1 +
    Pi.single ((0 : Fin 4), (0 : Fin 4)) 1 +
    Pi.single ((1 : Fin 4), (1 : Fin 4)) 1

private def cexRel3 : Fin 4 × Fin 4 → ℤ :=
  Pi.single ((3 : Fin 4), (3 : Fin 4)) 1 +
    Pi.single ((0 : Fin 4), (0 : Fin 4)) 1 -
    Pi.single ((1 : Fin 4), (1 : Fin 4)) 1

private lemma cexRel2_mem : cexRel2 ∈ cexAlg.rel := by
  rw [mem_cexRel]; simp [cexRel2]

private lemma cexRel3_mem : cexRel3 ∈ cexAlg.rel := by
  rw [mem_cexRel]; simp [cexRel3]

private lemma cexAlg_sat_iff {K : Type} [CommRing K] {B : Type*} [Ring B] [Algebra K B]
    (M : Fin 4 → B) :
    (∀ r ∈ cexAlg.rel, ∑ ij : Fin 4 × Fin 4, (r ij : K) • (M ij.1 * M ij.2) = 0) ↔
      (∀ i j : Fin 4, i ≠ j → M i * M j = 0) ∧
        M 2 * M 2 = -(M 0 * M 0) - M 1 * M 1 ∧
        M 3 * M 3 = -(M 0 * M 0) + M 1 * M 1 := by
  constructor
  · intro h
    refine ⟨fun i j hij => ?_, ?_, ?_⟩
    · simpa [Pi.single_apply] using h _ (cexRel_offDiag i j hij)
    · have h2 := h cexRel2 cexRel2_mem
      have heq : ∑ ij : Fin 4 × Fin 4, (cexRel2 ij : K) • (M ij.1 * M ij.2) =
          M 2 * M 2 + M 0 * M 0 + M 1 * M 1 := by
        simp [cexRel2, add_smul, Finset.sum_add_distrib, Pi.single_apply]
      rw [heq] at h2
      calc M 2 * M 2 = (M 2 * M 2 + M 0 * M 0 + M 1 * M 1) - M 1 * M 1 - M 0 * M 0 := by abel
        _ = -(M 0 * M 0) - M 1 * M 1 := by rw [h2]; abel
    · have h3 := h cexRel3 cexRel3_mem
      have heq : ∑ ij : Fin 4 × Fin 4, (cexRel3 ij : K) • (M ij.1 * M ij.2) =
          M 3 * M 3 + M 0 * M 0 - M 1 * M 1 := by
        simp [cexRel3, add_smul, sub_smul, Finset.sum_add_distrib, Finset.sum_sub_distrib,
          Pi.single_apply]
      rw [heq] at h3
      calc M 3 * M 3 = (M 3 * M 3 + M 0 * M 0 - M 1 * M 1) + M 1 * M 1 - M 0 * M 0 := by abel
        _ = -(M 0 * M 0) + M 1 * M 1 := by rw [h3]; abel
  · rintro ⟨hoff, h2, h3⟩ r hr
    rw [mem_cexRel] at hr
    rw [Fintype.sum_prod_type]
    have hrow : ∀ i : Fin 4,
        ∑ j : Fin 4, (r (i, j) : K) • (M i * M j) = (r (i, i) : K) • (M i * M i) := by
      intro i
      refine Finset.sum_eq_single i (fun j _ hji => by rw [hoff i j hji.symm, smul_zero])
        (fun hi => absurd (Finset.mem_univ i) hi)
    simp_rw [hrow, Fin.sum_univ_four]
    change (r (0, 0) : K) • (M 0 * M 0) + (r (1, 1) : K) • (M 1 * M 1) +
      (r (2, 2) : K) • (M 2 * M 2) + (r (3, 3) : K) • (M 3 * M 3) = 0
    rw [hr.1, hr.2, h2, h3]
    push_cast
    simp only [add_smul, sub_smul, smul_add, smul_sub, smul_neg]
    abel

private noncomputable abbrev cGen (K : Type) [CommRing K] (a : Fin 4) : QuadraticAlg cexAlg K :=
  quadGen cexAlg K a

private lemma cexGen_mul_ne (K : Type) [CommRing K] (i j : Fin 4) (h : i ≠ j) :
    quadGen cexAlg K i * quadGen cexAlg K j = 0 :=
  ((cexAlg_sat_iff (fun a => quadGen cexAlg K a)).mp
    ((quadraticAlgHomEquiv cexAlg K (QuadraticAlg cexAlg K)) (AlgHom.id K _)).2).1 i j h

private lemma cexGen_sq2 (K : Type) [CommRing K] :
    cGen K 2 * cGen K 2 =
      -(cGen K 0 * cGen K 0) - cGen K 1 * cGen K 1 :=
  ((cexAlg_sat_iff (fun a => quadGen cexAlg K a)).mp
    ((quadraticAlgHomEquiv cexAlg K (QuadraticAlg cexAlg K)) (AlgHom.id K _)).2).2.1

private lemma cexGen_sq3 (K : Type) [CommRing K] :
    cGen K 3 * cGen K 3 =
      -(cGen K 0 * cGen K 0) + cGen K 1 * cGen K 1 :=
  ((cexAlg_sat_iff (fun a => quadGen cexAlg K a)).mp
    ((quadraticAlgHomEquiv cexAlg K (QuadraticAlg cexAlg K)) (AlgHom.id K _)).2).2.2

private lemma cexGen_cube (K : Type) [CommRing K] (s : Fin 2) (a : Fin 4) :
    (cGen K (Fin.castAdd 2 s) * cGen K (Fin.castAdd 2 s)) * cGen K a = 0 := by
  have h00 : cGen K 0 * cGen K 0 = -(cGen K 2 * cGen K 2) - cGen K 1 * cGen K 1 := by
    have := cexGen_sq2 K; calc cGen K 0 * cGen K 0
        = -( -(cGen K 0 * cGen K 0) - cGen K 1 * cGen K 1) - cGen K 1 * cGen K 1 := by abel
      _ = -(cGen K 2 * cGen K 2) - cGen K 1 * cGen K 1 := by rw [← this]
  have h11 : cGen K 1 * cGen K 1 = cGen K 3 * cGen K 3 + cGen K 0 * cGen K 0 := by
    have := cexGen_sq3 K; calc cGen K 1 * cGen K 1
        = (-(cGen K 0 * cGen K 0) + cGen K 1 * cGen K 1) + cGen K 0 * cGen K 0 := by abel
      _ = cGen K 3 * cGen K 3 + cGen K 0 * cGen K 0 := by rw [← this]
  have hne : ∀ i j : Fin 4, i ≠ j → cGen K i * cGen K j = 0 := cexGen_mul_ne K
  fin_cases s
  · change cGen K 0 * cGen K 0 * cGen K a = 0
    by_cases ha : a = 0
    · subst ha
      rw [h00, sub_mul, neg_mul (cGen K 2 * cGen K 2) (cGen K 0), mul_assoc, mul_assoc,
        hne 2 0 (by simp), hne 1 0 (by simp)]
      simp
    · rw [mul_assoc, hne 0 a (Ne.symm ha), mul_zero]
  · change cGen K 1 * cGen K 1 * cGen K a = 0
    by_cases ha : a = 1
    · subst ha; rw [h11, add_mul, mul_assoc, hne 3 1 (by simp),
        mul_assoc, hne 0 1 (by simp)]; simp
    · rw [mul_assoc, hne 1 a (Ne.symm ha), mul_zero]

/-- Explicit `7`-dimensional regular action of the generators of `cexAlg_C` on `Fin 7 -> C`. -/
private def cexAct (a : Fin 4) (v : Fin 7 → ℂ) : Fin 7 → ℂ :=
  match a with
  | 0 => ![0, v 0, 0, 0, 0, v 1, 0]
  | 1 => ![0, 0, v 0, 0, 0, 0, v 2]
  | 2 => ![0, 0, 0, v 0, 0, -v 3, -v 3]
  | 3 => ![0, 0, 0, 0, v 0, -v 4, v 4]

private def cexActLM (a : Fin 4) : Module.End ℂ (Fin 7 → ℂ) where
  toFun := cexAct a
  map_add' x y := by fin_cases a <;> ext i <;> fin_cases i <;> simp [cexAct] <;> ring
  map_smul' c x := by fin_cases a <;> ext i <;> fin_cases i <;> simp [cexAct]

private noncomputable def cexRegHom :
    QuadraticAlg cexAlg ℂ →ₐ[ℂ] (Module.End ℂ (Fin 7 → ℂ))ᵐᵒᵖ :=
  (quadraticAlgHomEquiv cexAlg ℂ ((Module.End ℂ (Fin 7 → ℂ))ᵐᵒᵖ)).symm
    ⟨fun a => MulOpposite.op (cexActLM a), (cexAlg_sat_iff (fun a =>
      MulOpposite.op (cexActLM a))).mpr (by
      refine ⟨fun i j hij => ?_, ?_, ?_⟩
      · apply MulOpposite.unop_injective; ext v k
        fin_cases i <;> fin_cases j <;>
          first | contradiction | (fin_cases k <;> simp [cexActLM, cexAct])
      · apply MulOpposite.unop_injective; ext v k; fin_cases k <;> simp [cexActLM, cexAct]
      · apply MulOpposite.unop_injective; ext v k; fin_cases k <;> simp [cexActLM, cexAct])⟩

private lemma cexRegHom_gen (a : Fin 4) : cexRegHom (cGen ℂ a) = MulOpposite.op (cexActLM a) :=
  congr_fun (Subtype.ext_iff.mp ((quadraticAlgHomEquiv cexAlg ℂ _).apply_symm_apply _)) a

private noncomputable def cexBasisElem : Fin 7 → QuadraticAlg cexAlg ℂ
  | 0 => 1
  | 1 => cGen ℂ 0
  | 2 => cGen ℂ 1
  | 3 => cGen ℂ 2
  | 4 => cGen ℂ 3
  | 5 => cGen ℂ 0 * cGen ℂ 0
  | 6 => cGen ℂ 1 * cGen ℂ 1

private noncomputable def cexCoord (j : Fin 7) : QuadraticAlg cexAlg ℂ →ₗ[ℂ] ℂ where
  toFun x := (cexRegHom x).unop ![1, 0, 0, 0, 0, 0, 0] j
  map_add' x y := by simp
  map_smul' c x := by simp

private lemma cexCoord_apply (x : QuadraticAlg cexAlg ℂ) (j : Fin 7) :
    cexCoord j x = (cexRegHom x).unop ![1, 0, 0, 0, 0, 0, 0] j := rfl

private lemma cexCoord_basis (i j : Fin 7) :
    cexCoord j (cexBasisElem i) = if i = j then 1 else 0 := by
  fin_cases i <;> fin_cases j <;>
    simp [cexCoord_apply, cexBasisElem, cexRegHom_gen, cexActLM, cexAct]

private lemma cexAlg_eq_sum_coords (x : QuadraticAlg cexAlg ℂ) :
    x = ∑ i : Fin 7, cexCoord i x • cexBasisElem i := by
  let S : Submodule ℂ (QuadraticAlg cexAlg ℂ) := Submodule.span ℂ (Set.range cexBasisElem)
  have hmul : ∀ i : Fin 7, ∀ a : Fin 4, cexBasisElem i * quadGen cexAlg ℂ a ∈ S := by
    have hb : ∀ j : Fin 7, cexBasisElem j ∈ S := fun j => Submodule.subset_span ⟨j, rfl⟩
    intro i a
    fin_cases i
    · fin_cases a
      · simpa [cexBasisElem] using hb 1
      · simpa [cexBasisElem] using hb 2
      · simpa [cexBasisElem] using hb 3
      · simpa [cexBasisElem] using hb 4
    · fin_cases a
      · exact hb 5
      · simp [cexBasisElem, cexGen_mul_ne ℂ 0 1 (by simp)]
      · simp [cexBasisElem, cexGen_mul_ne ℂ 0 2 (by simp)]
      · simp [cexBasisElem, cexGen_mul_ne ℂ 0 3 (by simp)]
    · fin_cases a
      · simp [cexBasisElem, cexGen_mul_ne ℂ 1 0 (by simp)]
      · exact hb 6
      · simp [cexBasisElem, cexGen_mul_ne ℂ 1 2 (by simp)]
      · simp [cexBasisElem, cexGen_mul_ne ℂ 1 3 (by simp)]
    · fin_cases a
      · simp [cexBasisElem, cexGen_mul_ne ℂ 2 0 (by simp)]
      · simp [cexBasisElem, cexGen_mul_ne ℂ 2 1 (by simp)]
      · change cGen ℂ 2 * cGen ℂ 2 ∈ S
        exact (cexGen_sq2 ℂ) ▸ S.sub_mem (S.neg_mem (hb 5)) (hb 6)
      · simp [cexBasisElem, cexGen_mul_ne ℂ 2 3 (by simp)]
    · fin_cases a
      · simp [cexBasisElem, cexGen_mul_ne ℂ 3 0 (by simp)]
      · simp [cexBasisElem, cexGen_mul_ne ℂ 3 1 (by simp)]
      · simp [cexBasisElem, cexGen_mul_ne ℂ 3 2 (by simp)]
      · change cGen ℂ 3 * cGen ℂ 3 ∈ S
        exact (cexGen_sq3 ℂ) ▸ S.add_mem (S.neg_mem (hb 5)) (hb 6)
    · exact (cexGen_cube ℂ 0 a).symm ▸ S.zero_mem
    · exact (cexGen_cube ℂ 1 a).symm ▸ S.zero_mem
  have hmem : x ∈ S := by
    obtain ⟨f, rfl⟩ := RingQuot.mkAlgHom_surjective ℂ (quadRel cexAlg ℂ) x
    induction f using FreeAlgebra.induction with
    | grade0 c =>
        rw [AlgHom.commutes, Algebra.algebraMap_eq_smul_one];
          exact S.smul_mem c (Submodule.subset_span ⟨0, rfl⟩)
    | grade1 a =>
        have ha : a.1 < 4 := a.2
        exact Submodule.subset_span ⟨⟨a.1 + 1, by omega⟩, by fin_cases a <;> rfl⟩
    | add y z hy hz => rw [map_add]; exact S.add_mem hy hz
    | mul y z hy hz =>
        have hright : ∀ u ∈ S, u * (RingQuot.mkAlgHom ℂ (quadRel cexAlg ℂ)) z ∈ S := by
          clear hy hz y
          induction z using FreeAlgebra.induction with
          | grade0 c =>
              intro u hu
              rw [AlgHom.commutes, Algebra.algebraMap_eq_smul_one, mul_smul_comm, mul_one]
              exact S.smul_mem c hu
          | grade1 a =>
              intro u hu
              refine Submodule.span_induction ?_ (by simp)
                (fun p q _ _ hp hq => by rw [add_mul]; exact S.add_mem hp hq)
                (fun c p _ hp => by rw [smul_mul_assoc]; exact S.smul_mem c hp) hu
              rintro _ ⟨i, rfl⟩
              exact hmul i a
          | add p q hp hq =>
              intro u hu; rw [map_add, mul_add]; exact S.add_mem (hp u hu) (hq u hu)
          | mul p q hp hq =>
              intro u hu; rw [map_mul, ← mul_assoc]; exact hq _ (hp u hu)
        rw [map_mul]; exact hright _ hy
  rw [Submodule.mem_span_range_iff_exists_fun] at hmem
  rcases hmem with ⟨c, rfl⟩
  congr 1; ext i
  simp [map_sum, map_smul, cexCoord_basis]

private lemma mem_cexRelSubspace {t : Fin 4 × Fin 4 → ℂ} :
    t ∈ relSubspace cexAlg ℂ ↔
      t (0, 0) = t (2, 2) + t (3, 3) ∧ t (1, 1) = t (2, 2) - t (3, 3) := by
  constructor
  · intro ht
    refine Submodule.span_induction (p := fun (t : Fin 4 × Fin 4 → ℂ) _ =>
        t (0, 0) = t (2, 2) + t (3, 3) ∧ t (1, 1) = t (2, 2) - t (3, 3))
      ?_ (by simp)
      (fun x y _ _ hx hy => ⟨by dsimp; rw [hx.1, hy.1]; ring, by dsimp; rw [hx.2, hy.2]; ring⟩)
      (fun c x _ hx => ⟨by dsimp; rw [hx.1]; ring, by dsimp; rw [hx.2]; ring⟩) ht
    rintro _ ⟨r, hr, rfl⟩
    change r ∈ cexAlg.rel at hr
    rw [mem_cexRel] at hr
    dsimp only
    exact ⟨by exact_mod_cast hr.1, by exact_mod_cast hr.2⟩
  · rintro ⟨h0, h1⟩
    let S := relSubspace cexAlg ℂ
    have hmem : ∀ r ∈ cexAlg.rel, (fun ij : Fin 4 × Fin 4 => (r ij : ℂ)) ∈ S :=
      fun r hr => Submodule.subset_span ⟨r, hr, rfl⟩
    have hoff : ∀ i j : Fin 4, i ≠ j → Pi.single (i, j) (1 : ℂ) ∈ S := by
      intro i j hij
      convert hmem _ (cexRel_offDiag i j hij) using 1
      ext ⟨a, b⟩; simp [Pi.single_apply]
    have hr2 : (fun ij => (cexRel2 ij : ℂ)) ∈ S := hmem cexRel2 cexRel2_mem
    have hr3 : (fun ij => (cexRel3 ij : ℂ)) ∈ S := hmem cexRel3 cexRel3_mem
    have heq : t = t (2, 2) • (fun ij => (cexRel2 ij : ℂ)) +
        t (3, 3) • (fun ij => (cexRel3 ij : ℂ)) +
        ∑ ij ∈ Finset.univ.filter (fun ij : Fin 4 × Fin 4 => ij.1 ≠ ij.2),
          t ij • Pi.single ij (1 : ℂ) := by
      ext ⟨a, b⟩
      by_cases hab : a = b
      · subst hab
        have hsum : (∑ ij ∈ Finset.univ.filter (fun ij : Fin 4 × Fin 4 => ij.1 ≠ ij.2),
            t ij • Pi.single ij (1 : ℂ)) (a, a) = 0 := by
          simp [Finset.sum_apply, Pi.single_apply]
        change t (a, a) = t (2, 2) * (cexRel2 (a, a) : ℂ) + t (3, 3) * (cexRel3 (a, a) : ℂ) +
          (∑ ij ∈ Finset.univ.filter (fun ij : Fin 4 × Fin 4 => ij.1 ≠ ij.2),
            t ij • Pi.single ij (1 : ℂ)) (a, a)
        rw [hsum, add_zero]
        fin_cases a <;> simp [cexRel2, cexRel3, h0, h1, sub_eq_add_neg]
      · have hsum : (∑ ij ∈ Finset.univ.filter (fun ij : Fin 4 × Fin 4 => ij.1 ≠ ij.2),
            t ij • Pi.single ij (1 : ℂ)) (a, b) = t (a, b) := by
          simp [Finset.sum_apply, Pi.single_apply, hab]
        have hne : ∀ c : Fin 4, (a, b) ≠ (c, c) := fun c hc =>
          hab ((Prod.mk.inj hc).1.trans (Prod.mk.inj hc).2.symm)
        change t (a, b) = t (2, 2) * (cexRel2 (a, b) : ℂ) + t (3, 3) * (cexRel3 (a, b) : ℂ) +
          (∑ ij ∈ Finset.univ.filter (fun ij : Fin 4 × Fin 4 => ij.1 ≠ ij.2),
            t ij • Pi.single ij (1 : ℂ)) (a, b)
        rw [hsum]; simp [cexRel2, cexRel3, hne 0, hne 1, hne 2, hne 3]
    rw [heq]
    refine S.add_mem (S.add_mem (S.smul_mem _ hr2) (S.smul_mem _ hr3))
      (S.sum_mem fun ij hij => S.smul_mem _ (hoff ij.1 ij.2 (Finset.mem_filter.mp hij).2))

private lemma mem_cexCoalg {d : ℕ} {t : (Fin d → Fin 4) → ℂ} :
    t ∈ koszulCoalg cexAlg ℂ d ↔
      ∀ (i : ℕ), i + 1 < d → ∀ w : Fin d → Fin 4,
        t (spliceWord i w (0, 0)) = t (spliceWord i w (2, 2)) + t (spliceWord i w (3, 3)) ∧
        t (spliceWord i w (1, 1)) = t (spliceWord i w (2, 2)) - t (spliceWord i w (3, 3)) := by
  simp only [koszulCoalg, Submodule.mem_iInf, Submodule.mem_comap]
  exact forall_congr' fun i => forall_congr' fun _ => forall_congr' fun w => mem_cexRelSubspace

private lemma mem_cexCoalg_succ {d : ℕ} {t : (Fin (d + 1) → Fin 4) → ℂ} :
    t ∈ koszulCoalg cexAlg ℂ (d + 1) ↔
      (∀ a : Fin 4, (fun w => t (Fin.cons a w)) ∈ koszulCoalg cexAlg ℂ d) ∧
      (∀ _ : 0 < d, ∀ w : Fin (d + 1) → Fin 4,
        t (spliceWord 0 w (0, 0)) = t (spliceWord 0 w (2, 2)) + t (spliceWord 0 w (3, 3)) ∧
        t (spliceWord 0 w (1, 1)) = t (spliceWord 0 w (2, 2)) - t (spliceWord 0 w (3, 3))) := by
  simp only [mem_cexCoalg]
  constructor
  · intro ht
    refine ⟨fun a i hi w => ?_, fun hd w => ht 0 (by omega) w⟩
    have hsp : ∀ b : Fin 4,
        Fin.cons a (spliceWord i w (b, b)) = spliceWord (i + 1) (Fin.cons a w) (b, b) := by
      intro b; ext j; refine Fin.cases ?_ (fun k => ?_) j
      · simp [spliceWord]
      · simp [spliceWord]
    simpa [hsp] using ht (i + 1) (by omega) (Fin.cons a w)
  · rintro ⟨htail, h0⟩ i hi w
    cases i with
    | zero => exact h0 (by omega) w
    | succ i =>
        have hsp : ∀ b : Fin 4,
            spliceWord (i + 1) w (b, b) = Fin.cons (w 0) (spliceWord i (Fin.tail w) (b, b)) := by
          intro b; ext j; refine Fin.cases ?_ (fun k => ?_) j
          · simp [spliceWord]
          · simp [spliceWord, Fin.tail]
        simpa [hsp] using htail (w 0) i (by omega) (Fin.tail w)

private lemma mem_cexCoalg_succ_succ {d : ℕ} {t : (Fin (d + 2) → Fin 4) → ℂ} :
    t ∈ koszulCoalg cexAlg ℂ (d + 2) ↔
      (∀ a : Fin 4, (fun w => t (Fin.cons a w)) ∈ koszulCoalg cexAlg ℂ (d + 1)) ∧
      (∀ u : Fin d → Fin 4,
        t (Fin.cons 0 (Fin.cons 0 u)) =
          t (Fin.cons 2 (Fin.cons 2 u)) + t (Fin.cons 3 (Fin.cons 3 u)) ∧
        t (Fin.cons 1 (Fin.cons 1 u)) =
          t (Fin.cons 2 (Fin.cons 2 u)) - t (Fin.cons 3 (Fin.cons 3 u))) := by
  rw [mem_cexCoalg_succ]
  refine and_congr_right fun _ => ?_
  have hsp : ∀ (w : Fin (d + 2) → Fin 4) (b : Fin 4),
      spliceWord 0 w (b, b) = Fin.cons b (Fin.cons b (Fin.tail (Fin.tail w))) := by
    intro w b; ext j; refine Fin.cases rfl (fun k => Fin.cases rfl (fun l => ?_) k) j
    simp [spliceWord, Fin.tail]
  constructor
  · intro h u
    simpa [hsp] using h (Nat.succ_pos d) (Fin.cons 0 (Fin.cons 0 u))
  · intro h _ w
    simpa [hsp] using h (Fin.tail (Fin.tail w))

/-- Recursive right-inverse lifter `C_d -> C_{d+1}` along each of the four generators. -/
private noncomputable def liftCoalg :
    (d : ℕ) → Fin 4 → ((Fin d → Fin 4) → ℂ) → ((Fin (d + 1) → Fin 4) → ℂ)
  | 0, a, s => fun w => if w 0 = a then s Fin.elim0 else 0
  | d + 1, a, s => fun w =>
      let sa : (Fin d → Fin 4) → ℂ := fun u => s (Fin.cons a u)
      match a, w 0 with
      | 0, 0 => s (Fin.tail w)
      | 0, 1 => 0
      | 0, 2 => (2 : ℂ)⁻¹ * liftCoalg d 2 sa (Fin.tail w)
      | 0, 3 => (2 : ℂ)⁻¹ * liftCoalg d 3 sa (Fin.tail w)
      | 1, 0 => 0
      | 1, 1 => s (Fin.tail w)
      | 1, 2 => (2 : ℂ)⁻¹ * liftCoalg d 2 sa (Fin.tail w)
      | 1, 3 => -((2 : ℂ)⁻¹ * liftCoalg d 3 sa (Fin.tail w))
      | 2, 0 => liftCoalg d 0 sa (Fin.tail w)
      | 2, 1 => liftCoalg d 1 sa (Fin.tail w)
      | 2, 2 => s (Fin.tail w)
      | 2, 3 => 0
      | 3, 0 => liftCoalg d 0 sa (Fin.tail w)
      | 3, 1 => -(liftCoalg d 1 sa (Fin.tail w))
      | 3, 2 => 0
      | 3, 3 => s (Fin.tail w)

private lemma liftCoalg_spec :
    ∀ (d : ℕ) (a : Fin 4) (s : (Fin d → Fin 4) → ℂ),
      s ∈ koszulCoalg cexAlg ℂ d →
      liftCoalg d a s ∈ koszulCoalg cexAlg ℂ (d + 1) ∧
      (∀ w : Fin d → Fin 4, liftCoalg d a s (Fin.cons a w) = s w) := by
  intro d
  induction d with
  | zero =>
      intro a s _
      refine ⟨by simp [mem_cexCoalg], fun w => ?_⟩
      simp [liftCoalg, Subsingleton.elim w Fin.elim0]
  | succ d ih =>
      intro a s hs
      have hsa : (fun u => s (Fin.cons a u)) ∈ koszulCoalg cexAlg ℂ d :=
        (mem_cexCoalg_succ.mp hs).1 a
      have hself : ∀ w : Fin (d + 1) → Fin 4, liftCoalg (d + 1) a s (Fin.cons a w) = s w := by
        intro w; fin_cases a <;> rfl
      refine ⟨mem_cexCoalg_succ_succ.mpr ⟨?_, ?_⟩, hself⟩
      · intro b
        have hsm := fun (c : ℂ) (x : Fin 4) =>
          (koszulCoalg cexAlg ℂ (d + 1)).smul_mem c (ih x _ hsa).1
        have hng := fun (x : Fin 4) => (koszulCoalg cexAlg ℂ (d + 1)).neg_mem (ih x _ hsa).1
        fin_cases a <;> fin_cases b
        · exact hs
        · exact (koszulCoalg cexAlg ℂ (d + 1)).zero_mem
        · exact hsm (2 : ℂ)⁻¹ 2
        · exact hsm (2 : ℂ)⁻¹ 3
        · exact (koszulCoalg cexAlg ℂ (d + 1)).zero_mem
        · exact hs
        · exact hsm (2 : ℂ)⁻¹ 2
        · exact (koszulCoalg cexAlg ℂ (d + 1)).neg_mem (hsm (2 : ℂ)⁻¹ 3)
        · exact (ih 0 _ hsa).1
        · exact (ih 1 _ hsa).1
        · exact hs
        · exact (koszulCoalg cexAlg ℂ (d + 1)).zero_mem
        · exact (ih 0 _ hsa).1
        · exact hng 1
        · exact (koszulCoalg cexAlg ℂ (d + 1)).zero_mem
        · exact hs
      · intro u
        have hchk : ∀ a0 : Fin 4,
            (fun v => s (Fin.cons a0 v)) ∈ koszulCoalg cexAlg ℂ d →
            (a0 = 0 ∨ a0 = 1 ∨ a0 = 2 ∨ a0 = 3) →
            liftCoalg (d + 1) a0 s (Fin.cons 0 (Fin.cons 0 u)) =
              liftCoalg (d + 1) a0 s (Fin.cons 2 (Fin.cons 2 u)) +
                liftCoalg (d + 1) a0 s (Fin.cons 3 (Fin.cons 3 u)) ∧
            liftCoalg (d + 1) a0 s (Fin.cons 1 (Fin.cons 1 u)) =
              liftCoalg (d + 1) a0 s (Fin.cons 2 (Fin.cons 2 u)) -
                liftCoalg (d + 1) a0 s (Fin.cons 3 (Fin.cons 3 u)) := by
          rintro a0 hsa0 (rfl | rfl | rfl | rfl) <;>
            (simp only [liftCoalg, Fin.cons_zero, Fin.tail_cons,
               (ih 0 _ hsa0).2 u, (ih 1 _ hsa0).2 u, (ih 2 _ hsa0).2 u, (ih 3 _ hsa0).2 u]
             constructor <;> ring)
        exact hchk a hsa (by fin_cases a <;> simp)

private lemma mem_cexChain_iff {d : ℕ} {φ : (Fin d → Fin 4) → QuadraticAlg cexAlg ℂ} :
    φ ∈ koszulChain cexAlg ℂ d ↔
      ∀ i : Fin 7, (fun w => cexCoord i (φ w)) ∈ koszulCoalg cexAlg ℂ d := by
  constructor
  · intro hφ i
    rw [koszulChain, Submodule.mem_iInf] at hφ
    exact hφ (cexCoord i)
  · intro hi
    rw [koszulChain, Submodule.mem_iInf]
    intro u
    have heq : (fun w => u (φ w)) =
        ∑ i : Fin 7, u (cexBasisElem i) • (fun w => cexCoord i (φ w)) := by
      ext w
      conv_lhs => rw [cexAlg_eq_sum_coords (φ w)]
      simp [map_sum, map_smul, Finset.sum_apply, mul_comm]
    change (fun w => u (φ w)) ∈ koszulCoalg cexAlg ℂ d
    rw [heq]
    exact (koszulCoalg cexAlg ℂ d).sum_mem fun i _ => (koszulCoalg cexAlg ℂ d).smul_mem _ (hi i)

private lemma cexCoord_mul_gen (x : QuadraticAlg cexAlg ℂ) (a : Fin 4) :
    cexCoord 0 (x * cGen ℂ a) = 0 ∧
    (∀ b : Fin 4, cexCoord ⟨b.1 + 1, by omega⟩ (x * cGen ℂ a) =
      if a = b then cexCoord 0 x else 0) ∧
    cexCoord 5 (x * cGen ℂ a) =
      (match a with
        | 0 => cexCoord 1 x | 1 => 0 | 2 => -cexCoord 3 x | 3 => -cexCoord 4 x) ∧
    cexCoord 6 (x * cGen ℂ a) =
      (match a with
        | 0 => 0 | 1 => cexCoord 2 x | 2 => -cexCoord 3 x | 3 => cexCoord 4 x) := by
  have hmul : ∀ j : Fin 7,
      cexCoord j (x * cGen ℂ a) = cexAct a ((cexRegHom x).unop ![1, 0, 0, 0, 0, 0, 0]) j := by
    intro j; simp [cexCoord_apply, map_mul, cexRegHom_gen, cexActLM]
  simp_rw [hmul]
  refine ⟨?_, fun b => ?_, ?_, ?_⟩
  · fin_cases a <;> simp [cexAct]
  · fin_cases a <;> fin_cases b <;> simp [cexAct, cexCoord_apply]
  · fin_cases a <;> simp [cexAct, cexCoord_apply]
  · fin_cases a <;> simp [cexAct, cexCoord_apply]

private lemma cexAlg_isKoszul : IsKoszulOver cexAlg ℂ := by
  intro k φ hφ hdiff
  have hc := mem_cexChain_iff.mp hφ
  have hd0 : ∀ (j : Fin 7) (w : Fin k → Fin 4),
      ∑ a : Fin 4, cexCoord j (φ (Fin.cons a w) * quadGen cexAlg ℂ a) = 0 := by
    intro j w
    have := congr_arg (cexCoord j) (congr_fun hdiff w)
    simpa [koszulDiff, map_sum] using this
  have hc0 : ∀ v : Fin (k + 1) → Fin 4, cexCoord 0 (φ v) = 0 := by
    intro v
    have hb := hd0 ⟨(v 0).1 + 1, by have := (v 0).2; omega⟩ (Fin.tail v)
    have h4 : ∀ a : Fin 4, cexCoord ⟨(v 0).1 + 1, by have := (v 0).2; omega⟩
        (φ (Fin.cons a (Fin.tail v)) * cGen ℂ a) =
        if a = v 0 then cexCoord 0 (φ (Fin.cons a (Fin.tail v))) else 0 :=
      fun a => (cexCoord_mul_gen _ a).2.1 (v 0)
    simp_rw [h4] at hb
    simpa [Fin.cons_self_tail] using hb
  have hc5 : ∀ w : Fin k → Fin 4,
      cexCoord 1 (φ (Fin.cons 0 w)) =
        cexCoord 3 (φ (Fin.cons 2 w)) + cexCoord 4 (φ (Fin.cons 3 w)) := by
    intro w
    have h := hd0 5 w
    change ∑ a : Fin 4, cexCoord 5 (φ (Fin.cons a w) * cGen ℂ a) = 0 at h
    rw [Fin.sum_univ_four] at h
    simp only [(cexCoord_mul_gen _ _).2.2.1] at h
    linear_combination h
  have hc6 : ∀ w : Fin k → Fin 4,
      cexCoord 2 (φ (Fin.cons 1 w)) =
        cexCoord 3 (φ (Fin.cons 2 w)) - cexCoord 4 (φ (Fin.cons 3 w)) := by
    intro w
    have h := hd0 6 w
    change ∑ a : Fin 4, cexCoord 6 (φ (Fin.cons a w) * cGen ℂ a) = 0 at h
    rw [Fin.sum_univ_four] at h
    simp only [(cexCoord_mul_gen _ _).2.2.2] at h
    linear_combination h
  let f : Fin 4 → (Fin (k + 1) → Fin 4) → ℂ := fun b v =>
    cexCoord ⟨b.1 + 1, by have := b.2; omega⟩ (φ v)
  let cψ : (Fin (k + 2) → Fin 4) → ℂ := fun u => f (u 0) (Fin.tail u)
  have hcψ : cψ ∈ koszulCoalg cexAlg ℂ (k + 2) := by
    refine mem_cexCoalg_succ_succ.mpr ⟨fun a => ?_, fun w => ⟨hc5 w, hc6 w⟩⟩
    fin_cases a
    · exact hc 1
    · exact hc 2
    · exact hc 3
    · exact hc 4
  let l0 := liftCoalg (k + 1) 0 (fun v => cexCoord 5 (φ v))
  let l1 := liftCoalg (k + 1) 1 (fun v => cexCoord 6 (φ v))
  have hl0 := liftCoalg_spec (k + 1) 0 _ (hc 5)
  have hl1 := liftCoalg_spec (k + 1) 1 _ (hc 6)
  let ψ : (Fin (k + 2) → Fin 4) → QuadraticAlg cexAlg ℂ := fun u =>
    cψ u • cexBasisElem 0 + l0 u • cexBasisElem 1 + l1 u • cexBasisElem 2
  refine ⟨ψ, mem_cexChain_iff.mpr fun i => ?_, ?_⟩
  · have hco : (fun u => cexCoord i (ψ u)) =
        match i with
        | 0 => cψ | 1 => l0 | 2 => l1 | 3 => 0 | 4 => 0 | 5 => 0 | 6 => 0 := by
      ext u; fin_cases i <;> simp [ψ, map_add, map_smul, cexCoord_basis]
    rw [hco]
    fin_cases i
    · exact hcψ
    · exact hl0.1
    · exact hl1.1
    · exact (koszulCoalg cexAlg ℂ (k + 2)).zero_mem
    · exact (koszulCoalg cexAlg ℂ (k + 2)).zero_mem
    · exact (koszulCoalg cexAlg ℂ (k + 2)).zero_mem
    · exact (koszulCoalg cexAlg ℂ (k + 2)).zero_mem
  · ext v
    rw [cexAlg_eq_sum_coords (koszulDiff cexAlg ℂ (k + 1) ψ v), cexAlg_eq_sum_coords (φ v)]
    refine Finset.sum_congr rfl fun i _ => ?_
    congr 1
    simp only [koszulDiff, map_sum]
    have hψc : ∀ u, cexCoord 0 (ψ u) = cψ u ∧ cexCoord 1 (ψ u) = l0 u ∧
        cexCoord 2 (ψ u) = l1 u ∧ cexCoord 3 (ψ u) = 0 ∧ cexCoord 4 (ψ u) = 0 := fun u => by
      simp [ψ, map_add, map_smul, cexCoord_basis]
    have hmid : ∀ b : Fin 4,
        ∑ a : Fin 4, cexCoord ⟨b.1 + 1, by omega⟩ (ψ (Fin.cons a v) * cGen ℂ a) =
          cexCoord ⟨b.1 + 1, by omega⟩ (φ v) := by
      intro b
      simp_rw [(cexCoord_mul_gen _ _).2.1 b]
      simp [(hψc _).1, cψ, f]
    fin_cases i
    · simp [(cexCoord_mul_gen _ _).1, hc0 v]
    · exact hmid 0
    · exact hmid 1
    · exact hmid 2
    · exact hmid 3
    · change ∑ a : Fin 4, cexCoord 5 (ψ (Fin.cons a v) * cGen ℂ a) = _
      rw [Fin.sum_univ_four]
      simp [(cexCoord_mul_gen _ _).2.2.1, (hψc _).2.1, (hψc _).2.2.2.1, (hψc _).2.2.2.2, l0,
        hl0.2 v]
    · change ∑ a : Fin 4, cexCoord 6 (ψ (Fin.cons a v) * cGen ℂ a) = _
      rw [Fin.sum_univ_four]
      simp [(cexCoord_mul_gen _ _).2.2.2, (hψc _).2.2.1, (hψc _).2.2.2.1, (hψc _).2.2.2.2, l1,
        hl1.2 v]

/-! ## Section 2: Non-Polynomial Count of the Koszul Dual `A^!` at Matrix Size `n = 1` -/

private def dualQ0 : Fin 4 × Fin 4 → ℤ :=
  Pi.single ((0 : Fin 4), (0 : Fin 4)) 1 -
    Pi.single ((2 : Fin 4), (2 : Fin 4)) 1 -
    Pi.single ((3 : Fin 4), (3 : Fin 4)) 1

private def dualQ1 : Fin 4 × Fin 4 → ℤ :=
  Pi.single ((1 : Fin 4), (1 : Fin 4)) 1 -
    Pi.single ((2 : Fin 4), (2 : Fin 4)) 1 +
    Pi.single ((3 : Fin 4), (3 : Fin 4)) 1

private lemma mem_dualRel {α : Fin 4 × Fin 4 → ℤ} :
    α ∈ (koszulDual cexAlg).rel ↔ α ∈ Submodule.span ℤ {dualQ0, dualQ1} := by
  have hmem : ∀ β : Fin 4 × Fin 4 → ℤ,
      β ∈ (koszulDual cexAlg).rel ↔ ∀ r ∈ cexAlg.rel, ∑ ij : Fin 4 × Fin 4, r ij * β ij = 0 := by
    intro β
    change β ∈ orthogonalRel cexAlg.rel ↔ _
    simp only [orthogonalRel, Submodule.mem_iInf, LinearMap.mem_ker, LinearMap.sum_apply,
      LinearMap.smul_apply, LinearMap.proj_apply, smul_eq_mul]
  rw [hmem, Submodule.mem_span_pair]
  constructor
  · intro h
    refine ⟨α (0, 0), α (1, 1), ?_⟩
    have hoff : ∀ i j : Fin 4, i ≠ j → α (i, j) = 0 := fun i j hij => by
      simpa [Pi.single_apply] using h _ (cexRel_offDiag i j hij)
    have h2 : α (2, 2) + α (0, 0) + α (1, 1) = 0 := by
      simpa [cexRel2, add_mul, Finset.sum_add_distrib, Pi.single_apply] using
        h cexRel2 cexRel2_mem
    have h3 : α (3, 3) + α (0, 0) - α (1, 1) = 0 := by
      simpa [cexRel3, add_mul, sub_mul, Finset.sum_add_distrib, Finset.sum_sub_distrib,
        Pi.single_apply] using h cexRel3 cexRel3_mem
    ext ⟨i, j⟩
    fin_cases i <;> fin_cases j <;>
      simp [dualQ0, dualQ1, hoff] <;> omega
  · rintro ⟨a, b, rfl⟩ r hr
    rw [mem_cexRel] at hr
    have hq0 : ∑ ij : Fin 4 × Fin 4, r ij * dualQ0 ij = r (0, 0) - r (2, 2) - r (3, 3) := by
      simp [dualQ0, mul_sub, Finset.sum_sub_distrib, Pi.single_apply]
    have hq1 : ∑ ij : Fin 4 × Fin 4, r ij * dualQ1 ij = r (1, 1) - r (2, 2) + r (3, 3) := by
      simp [dualQ1, mul_sub, mul_add, Finset.sum_sub_distrib, Finset.sum_add_distrib,
        Pi.single_apply]
    have hexp : ∑ ij : Fin 4 × Fin 4, r ij * (a • dualQ0 + b • dualQ1) ij =
        a * ∑ ij, r ij * dualQ0 ij + b * ∑ ij, r ij * dualQ1 ij := by
      simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul, Finset.mul_sum, ← Finset.sum_add_distrib]
      exact Finset.sum_congr rfl fun _ _ => by ring
    rw [hexp, hq0, hq1, hr.1, hr.2]; ring

private lemma sum_dualQ0_eq {R : Type} [CommRing R] (f : Fin 4 → R) :
    ∑ ij : Fin 4 × Fin 4, (dualQ0 ij : R) * (f ij.1 * f ij.2) =
      f 0 ^ 2 - f 2 ^ 2 - f 3 ^ 2 := by
  simp only [dualQ0, Pi.sub_apply, Int.cast_sub, sub_mul, Finset.sum_sub_distrib,
    Pi.single_apply, Int.cast_ite, Int.cast_one, Int.cast_zero, ite_mul, one_mul,
    zero_mul, Finset.sum_ite_eq', Finset.mem_univ, ↓reduceIte, ← sq]

private lemma sum_dualQ1_eq {R : Type} [CommRing R] (f : Fin 4 → R) :
    ∑ ij : Fin 4 × Fin 4, (dualQ1 ij : R) * (f ij.1 * f ij.2) =
      f 1 ^ 2 - f 2 ^ 2 + f 3 ^ 2 := by
  simp only [dualQ1, Pi.sub_apply, Pi.add_apply, Int.cast_sub, Int.cast_add, sub_mul,
    add_mul, Finset.sum_sub_distrib, Finset.sum_add_distrib, Pi.single_apply,
    Int.cast_ite, Int.cast_one, Int.cast_zero, ite_mul, one_mul, zero_mul,
    Finset.sum_ite_eq', Finset.mem_univ, ↓reduceIte, ← sq]

private def dualRep1Equiv (p : ℕ) :
    RepSpace (koszulDual cexAlg) (ZMod p) 1 ≃
      {u : Fin 4 → ZMod p //
        u 0 ^ 2 = u 2 ^ 2 + u 3 ^ 2 ∧ u 1 ^ 2 = u 2 ^ 2 - u 3 ^ 2} :=
  (quadraticAlgHomEquiv (koszulDual cexAlg) (ZMod p) (Matrix (Fin 1) (Fin 1) (ZMod p))).trans
    { toFun := fun M =>
        ⟨fun i => M.1 i 0 0, by
          let v : Fin 4 → ZMod p := fun i => M.1 i 0 0
          have hev : ∀ q : Fin 4 × Fin 4 → ℤ, q ∈ (koszulDual cexAlg).rel →
              ∑ ij : Fin 4 × Fin 4, (q ij : ZMod p) * (v ij.1 * v ij.2) = 0 := by
            intro q hq
            have e := congr_fun (congr_fun (M.2 q hq) 0) 0
            simp only [Matrix.sum_apply, Matrix.smul_apply, Matrix.mul_apply,
              Finset.univ_unique, Fin.default_eq_zero, Finset.sum_singleton, smul_eq_mul,
              Matrix.zero_apply] at e
            exact e
          have e0 := hev dualQ0 (mem_dualRel.mpr (Submodule.subset_span (by simp)))
          have e1 := hev dualQ1 (mem_dualRel.mpr (Submodule.subset_span (by simp)))
          simp only [dualQ0, Pi.sub_apply, Int.cast_sub, sub_mul, Finset.sum_sub_distrib,
            Pi.single_apply, Int.cast_ite, Int.cast_one, Int.cast_zero, ite_mul, one_mul,
            zero_mul, Finset.sum_ite_eq', Finset.mem_univ, ↓reduceIte, ← sq] at e0
          simp only [dualQ1, Pi.sub_apply, Pi.add_apply, Int.cast_sub, Int.cast_add, sub_mul,
            add_mul, Finset.sum_sub_distrib, Finset.sum_add_distrib, Pi.single_apply,
            Int.cast_ite, Int.cast_one, Int.cast_zero, ite_mul, one_mul, zero_mul,
            Finset.sum_ite_eq', Finset.mem_univ, ↓reduceIte, ← sq] at e1
          exact ⟨by linear_combination e0, by linear_combination e1⟩⟩
      invFun := fun u =>
        ⟨fun i => Matrix.of fun _ _ => u.1 i, fun α hα => by
          let α0 : Fin 4 × Fin 4 → ℤ := α
          have hα' : α0 ∈ Submodule.span ℤ {dualQ0, dualQ1} := mem_dualRel.mp hα
          rcases Submodule.mem_span_pair.mp hα' with ⟨a, b, hab⟩
          change ∑ ij : Fin 4 × Fin 4,
            (α0 ij : ZMod p) •
              ((Matrix.of fun _ _ : Fin 1 => u.1 ij.1) *
                (Matrix.of fun _ _ : Fin 1 => u.1 ij.2)) = 0
          rw [← hab]
          ext r c
          rw [Subsingleton.elim r 0, Subsingleton.elim c 0]
          have hmul : ∀ ij : Fin 4 × Fin 4,
              ((Matrix.of fun _ _ : Fin 1 => u.1 ij.1) *
                (Matrix.of fun _ _ : Fin 1 => u.1 ij.2)) 0 0 = u.1 ij.1 * u.1 ij.2 := by
            intro ij; simp [Matrix.mul_apply]
          simp only [Matrix.sum_apply, Matrix.smul_apply, smul_eq_mul, hmul, Matrix.zero_apply,
            Pi.add_apply, Pi.smul_apply, Int.cast_add, Int.cast_mul, add_mul,
            Finset.sum_add_distrib, mul_assoc, ← Finset.mul_sum]
          have s0 : ∑ ij : Fin 4 × Fin 4, (dualQ0 ij : ZMod p) * (u.1 ij.1 * u.1 ij.2) = 0 := by
            rw [sum_dualQ0_eq]; linear_combination u.2.1
          have s1 : ∑ ij : Fin 4 × Fin 4, (dualQ1 ij : ZMod p) * (u.1 ij.1 * u.1 ij.2) = 0 := by
            rw [sum_dualQ1_eq]; linear_combination u.2.2
          simp [s0, s1]⟩
      left_inv := fun M => by
        ext i r c; rw [Subsingleton.elim r 0, Subsingleton.elim c 0]; rfl
      right_inv := fun u => by ext i; rfl }

private lemma card_sq_eq (p : ℕ) [Fact p.Prime] (hp : p ≠ 2) (a : ZMod p) :
    ((Finset.univ.filter (fun y : ZMod p => y ^ 2 = a)).card : ℤ) =
      1 + quadraticChar (ZMod p) a := by
  have hring : ringChar (ZMod p) ≠ 2 := by rwa [ZMod.ringChar_zmod_n]
  by_cases ha : a = 0
  · subst ha
    have hf : Finset.univ.filter (fun y : ZMod p => y ^ 2 = 0) = {0} := by
      ext y; simp
    rw [hf, Finset.card_singleton, quadraticChar_zero]; norm_num
  · by_cases hs : IsSquare a
    · rcases hs with ⟨r, hr⟩
      have hr0 : r ≠ 0 := by rintro rfl; simp at hr; exact ha hr
      have hne : r ≠ -r := fun h => hr0
        ((mul_eq_zero.mp (by linear_combination h : (2 : ZMod p) * r = 0)).resolve_left
          (Ring.two_ne_zero hring))
      have hf : Finset.univ.filter (fun y : ZMod p => y ^ 2 = a) = {r, -r} := by
        ext y; simp [hr, ← sq, sq_eq_sq_iff_eq_or_eq_neg]
      rw [hf, Finset.card_pair hne, (quadraticChar_one_iff_isSquare ha).mpr ⟨r, hr⟩]
      norm_num
    · have hf : Finset.univ.filter (fun y : ZMod p => y ^ 2 = a) = ∅ := by
        ext y; simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.notMem_empty,
          iff_false]
        intro hy; exact hs ⟨y, by rw [← hy, sq]⟩
      rw [hf, Finset.card_empty, quadraticChar_neg_one_iff_not_isSquare.mpr hs]
      norm_num

private lemma sum_quadChar_sq_add (p : ℕ) [Fact p.Prime] (hp : p ≠ 2) (c : ZMod p) (hc : c ≠ 0) :
    ∑ t : ZMod p, quadraticChar (ZMod p) (t ^ 2 + c) = -1 := by
  have h2 : (2 : ZMod p) ≠ 0 := Ring.two_ne_zero (by rwa [ZMod.ringChar_zmod_n])
  have htot : (∑ t : ZMod p, (Finset.univ.filter (fun y : ZMod p => y ^ 2 = t ^ 2 + c)).card : ℤ) =
      (p : ℤ) - 1 := by
    rw [← Nat.cast_sum, ← Finset.card_sigma]
    let S := (Finset.univ : Finset (ZMod p)).sigma
      fun t => Finset.univ.filter fun y : ZMod p => y ^ 2 = t ^ 2 + c
    let T := (Finset.univ : Finset (ZMod p)).filter fun u : ZMod p => u ≠ 0
    have hbij : S.card = T.card := Finset.card_bij
      (fun p _ => p.2 - p.1)
      (fun ⟨t, y⟩ h => by
        simp only [S, Finset.mem_sigma, Finset.mem_univ, Finset.mem_filter, true_and] at h
        simp only [T, Finset.mem_filter, Finset.mem_univ, true_and]
        intro h0
        have : y ^ 2 - t ^ 2 = 0 := by rw [sub_eq_zero.mp h0, sub_self]
        exact hc (by linear_combination -h + this))
      (fun ⟨t₁, y₁⟩ h₁ ⟨t₂, y₂⟩ h₂ heq => by
        simp only [S, Finset.mem_sigma, Finset.mem_univ, Finset.mem_filter, true_and] at h₁ h₂
        dsimp at heq
        have hne : y₁ - t₁ ≠ 0 := by
          intro h0; exact hc (by rw [sub_eq_zero.mp h0] at h₁; linear_combination -h₁)
        have hplus : y₁ + t₁ = y₂ + t₂ := mul_left_cancel₀ hne (by
          calc (y₁ - t₁) * (y₁ + t₁) = y₁ ^ 2 - t₁ ^ 2 := by ring
            _ = c := by linear_combination h₁
            _ = y₂ ^ 2 - t₂ ^ 2 := by linear_combination -h₂
            _ = (y₁ - t₁) * (y₂ + t₂) := by rw [heq]; ring)
        have ht : t₁ = t₂ := mul_left_cancel₀ h2 (by linear_combination hplus - heq)
        have hy : y₁ = y₂ := mul_left_cancel₀ h2 (by linear_combination hplus + heq)
        cases ht; cases hy; rfl)
      (fun u hu => by
        have hu0 : u ≠ 0 := (Finset.mem_filter.mp hu).2
        let t := (c * u⁻¹ - u) * (2 : ZMod p)⁻¹
        let y := (c * u⁻¹ + u) * (2 : ZMod p)⁻¹
        refine ⟨⟨t, y⟩, ?_, ?_⟩
        · simp only [S, Finset.mem_sigma, Finset.mem_univ, Finset.mem_filter, true_and, t, y]
          field_simp [h2, hu0]; ring
        · dsimp [t, y]; field_simp [h2]; ring)
    have hTc : T.card = p - 1 := by
      have : T = Finset.univ.erase 0 := by ext u; simp [T]
      rw [this, Finset.card_erase_of_mem (Finset.mem_univ (0 : ZMod p)), Finset.card_univ,
        ZMod.card]
    have hp1 : 1 ≤ p := (Fact.out : p.Prime).one_lt.le
    rw [hbij, hTc, Nat.cast_sub hp1, Nat.cast_one]
  simp_rw [card_sq_eq p hp, Finset.sum_add_distrib, Finset.sum_const, Finset.card_univ,
    ZMod.card] at htot
  simp only [nsmul_eq_mul, mul_one] at htot
  linarith

private lemma sum_quadChar_quartic (p : ℕ) [Fact p.Prime] (hp : p ≠ 2) :
    ∑ t : ZMod p, quadraticChar (ZMod p) (t ^ 4 - 1) =
      -1 + quadraticChar (ZMod p) 2 * ∑ x : ZMod p, quadraticChar (ZMod p) (x ^ 3 + x) := by
  have h2 : (2 : ZMod p) ≠ 0 := Ring.two_ne_zero (by rwa [ZMod.ringChar_zmod_n])
  have hsplitL : ∑ t : ZMod p, quadraticChar (ZMod p) (t ^ 4 - 1) =
      ∑ t ∈ Finset.univ.erase (1 : ZMod p), quadraticChar (ZMod p) (t ^ 4 - 1) := by
    rw [← Finset.add_sum_erase _ _ (Finset.mem_univ (1 : ZMod p))]
    simp
  have hsplitR : ∑ x : ZMod p, quadraticChar (ZMod p) (x ^ 3 + x) =
      quadraticChar (ZMod p) 2 +
        ∑ x ∈ Finset.univ.erase (1 : ZMod p), quadraticChar (ZMod p) (x ^ 3 + x) := by
    rw [← Finset.add_sum_erase _ _ (Finset.mem_univ (1 : ZMod p))]
    norm_num
  have hbij : ∑ t ∈ Finset.univ.erase (1 : ZMod p), quadraticChar (ZMod p) (t ^ 4 - 1) =
      quadraticChar (ZMod p) 2 *
        ∑ x ∈ Finset.univ.erase (1 : ZMod p), quadraticChar (ZMod p) (x ^ 3 + x) := by
    rw [Finset.mul_sum]
    refine Finset.sum_bij (fun t _ => (t + 1) * (t - 1)⁻¹) ?_ ?_ ?_ ?_
    · intro t ht
      have ht1 : t - 1 ≠ 0 := sub_ne_zero.mpr (Finset.mem_erase.mp ht).1
      refine Finset.mem_erase.mpr ⟨fun h => h2 ?_, Finset.mem_univ _⟩
      field_simp [ht1] at h; linear_combination h
    · intro t₁ ht₁ t₂ ht₂ heq
      have h1 : t₁ - 1 ≠ 0 := sub_ne_zero.mpr (Finset.mem_erase.mp ht₁).1
      have h2' : t₂ - 1 ≠ 0 := sub_ne_zero.mpr (Finset.mem_erase.mp ht₂).1
      have : (t₁ + 1) * (t₂ - 1) = (t₁ - 1) * (t₂ + 1) := by
        field_simp [h1, h2'] at heq; exact heq
      exact mul_left_cancel₀ h2 (by linear_combination -this)
    · intro x hx
      have hx1 : x - 1 ≠ 0 := sub_ne_zero.mpr (Finset.mem_erase.mp hx).1
      refine ⟨(x + 1) * (x - 1)⁻¹, Finset.mem_erase.mpr ⟨fun h => h2 ?_, Finset.mem_univ _⟩, ?_⟩
      · field_simp [hx1] at h; linear_combination h
      · have hsub : (x + 1) * (x - 1)⁻¹ - 1 = 2 * (x - 1)⁻¹ := by field_simp [hx1]; ring
        have hadd : (x + 1) * (x - 1)⁻¹ + 1 = 2 * x * (x - 1)⁻¹ := by field_simp [hx1]; ring
        rw [hsub, hadd]; field_simp [h2, hx1]
    · intro t ht
      have ht1 : t - 1 ≠ 0 := sub_ne_zero.mpr (Finset.mem_erase.mp ht).1
      set x : ZMod p := (t + 1) * (t - 1)⁻¹
      have hid : x ^ 3 + x = 2 * (((t - 1)⁻¹) ^ 2) ^ 2 * (t ^ 4 - 1) := by
        simp only [x]; field_simp [ht1]; ring
      have hsq : IsSquare ((((t - 1)⁻¹) ^ 2) ^ 2 : ZMod p) :=
        ⟨((t - 1)⁻¹) ^ 2, sq _⟩
      have hnz : (((t - 1)⁻¹) ^ 2) ^ 2 ≠ 0 :=
        pow_ne_zero 2 (pow_ne_zero 2 (inv_ne_zero ht1))
      have hq1 : quadraticChar (ZMod p) ((((t - 1)⁻¹) ^ 2) ^ 2) = 1 :=
        (quadraticChar_one_iff_isSquare hnz).mpr hsq
      have hq2sq : quadraticChar (ZMod p) 2 * quadraticChar (ZMod p) 2 = 1 := by
        rw [← map_mul, ← sq, (quadraticChar_one_iff_isSquare (pow_ne_zero 2 h2)).mpr ⟨2, sq 2⟩]
      rw [hid, map_mul, map_mul, hq1, mul_one, ← mul_assoc, hq2sq, one_mul]
  have hq2sq : quadraticChar (ZMod p) 2 * quadraticChar (ZMod p) 2 = 1 := by
    rw [← map_mul, ← sq, (quadraticChar_one_iff_isSquare (pow_ne_zero 2 h2)).mpr ⟨2, sq 2⟩]
  rw [hsplitL, hbij, hsplitR, mul_add, hq2sq]
  ring

private lemma card_dualRep1 (p : ℕ) [Fact p.Prime] (hp : p ≠ 2) :
    (Nat.card (RepSpace (koszulDual cexAlg) (ZMod p) 1) : ℤ) =
      (p : ℤ) ^ 2 +
        ((p : ℤ) - 1) * quadraticChar (ZMod p) 2 *
          ∑ x : ZMod p, quadraticChar (ZMod p) (x ^ 3 + x) := by
  rw [Nat.card_congr (dualRep1Equiv p), Nat.card_eq_fintype_card, Fintype.card_subtype]
  let P : (Fin 4 → ZMod p) → Prop :=
    fun u => u 0 ^ 2 = u 2 ^ 2 + u 3 ^ 2 ∧ u 1 ^ 2 = u 2 ^ 2 - u 3 ^ 2
  have hcount : ((Finset.univ.filter P).card : ℤ) =
      ∑ u3 : ZMod p, ∑ u2 : ZMod p,
        (1 + quadraticChar (ZMod p) (u2 ^ 2 + u3 ^ 2)) *
          (1 + quadraticChar (ZMod p) (u2 ^ 2 - u3 ^ 2)) := by
    have hf : ∀ u3 u2 : ZMod p,
        ((Finset.univ.filter fun u : Fin 4 → ZMod p => u 3 = u3 ∧ u 2 = u2 ∧ P u).card : ℤ) =
          ((Finset.univ.filter fun y : ZMod p => y ^ 2 = u2 ^ 2 + u3 ^ 2).card : ℤ) *
            ((Finset.univ.filter fun y : ZMod p => y ^ 2 = u2 ^ 2 - u3 ^ 2).card : ℤ) := by
      intro u3 u2
      rw [← Nat.cast_mul, ← Finset.card_product]
      congr 1
      refine Finset.card_bij (fun u _ => (u 0, u 1))
        (fun u hu => by
          rcases (Finset.mem_filter.mp hu).2 with ⟨rfl, rfl, h0, h1⟩
          simp [h0, h1])
        (fun u hu v hv heq => by
          rcases (Finset.mem_filter.mp hu).2 with ⟨hu3, hu2, _⟩
          rcases (Finset.mem_filter.mp hv).2 with ⟨hv3, hv2, _⟩
          ext i; fin_cases i
          · exact (Prod.mk.inj heq).1
          · exact (Prod.mk.inj heq).2
          · exact hu2.trans hv2.symm
          · exact hu3.trans hv3.symm)
        (fun ⟨y0, y1⟩ hy => by
          simp only [Finset.mem_product, Finset.mem_filter, Finset.mem_univ, true_and] at hy
          let u : Fin 4 → ZMod p := ![y0, y1, u2, u3]
          exact ⟨u, Finset.mem_filter.mpr ⟨Finset.mem_univ _, rfl, rfl, hy.1, hy.2⟩, rfl⟩)
    simp_rw [← card_sq_eq p hp, ← hf, ← Nat.cast_sum]
    congr 1
    have hinner : ∀ x : ZMod p,
        ∑ y : ZMod p, (Finset.univ.filter fun u : Fin 4 → ZMod p => u 3 = x ∧ u 2 = y ∧ P u).card =
          (Finset.univ.filter fun u : Fin 4 → ZMod p => u 3 = x ∧ P u).card := by
      intro x
      rw [← Finset.card_biUnion]
      · congr 1; ext u; simp
      · intro a _ b _ hab s ha hb u hu
        exact absurd ((Finset.mem_filter.mp (ha hu)).2.2.1.symm.trans
          (Finset.mem_filter.mp (hb hu)).2.2.1) hab
    simp_rw [hinner]
    rw [← Finset.card_biUnion]
    · congr 1; ext u; simp
    · intro a _ b _ hab s ha hb u hu
      exact absurd ((Finset.mem_filter.mp (ha hu)).2.1.symm.trans
        (Finset.mem_filter.mp (hb hu)).2.1) hab
  change ((Finset.univ.filter P).card : ℤ) = _
  rw [hcount, ← Finset.add_sum_erase _ _ (Finset.mem_univ (0 : ZMod p))]
  have h0 : ∑ u2 : ZMod p,
      (1 + quadraticChar (ZMod p) (u2 ^ 2 + 0 ^ 2)) *
        (1 + quadraticChar (ZMod p) (u2 ^ 2 - 0 ^ 2)) = 4 * (p : ℤ) - 3 := by
    rw [← Finset.add_sum_erase _ _ (Finset.mem_univ (0 : ZMod p))]
    have hnz : ∀ u2 ∈ Finset.univ.erase (0 : ZMod p),
        (1 + quadraticChar (ZMod p) (u2 ^ 2 + 0 ^ 2)) *
          (1 + quadraticChar (ZMod p) (u2 ^ 2 - 0 ^ 2)) = 4 := by
      intro u2 hu2
      have hsq : quadraticChar (ZMod p) (u2 ^ 2) = 1 :=
        (quadraticChar_one_iff_isSquare (pow_ne_zero 2 (Finset.mem_erase.mp hu2).1)).mpr ⟨u2, sq u2⟩
      simp [hsq]
    rw [Finset.sum_congr rfl hnz]
    simp only [zero_pow (by norm_num : 2 ≠ 0), add_zero, sub_zero, quadraticChar_zero,
      one_mul, Finset.sum_const, Finset.card_erase_of_mem (Finset.mem_univ (0 : ZMod p)),
      Finset.card_univ, ZMod.card, nsmul_eq_mul]
    have hp1 : 1 ≤ p := (Fact.out : p.Prime).one_lt.le
    rw [Nat.cast_sub hp1, Nat.cast_one]; ring
  have hnz : ∀ u3 ∈ Finset.univ.erase (0 : ZMod p),
      ∑ u2 : ZMod p,
        (1 + quadraticChar (ZMod p) (u2 ^ 2 + u3 ^ 2)) *
          (1 + quadraticChar (ZMod p) (u2 ^ 2 - u3 ^ 2)) =
        (p : ℤ) - 3 +
          quadraticChar (ZMod p) 2 * ∑ x : ZMod p, quadraticChar (ZMod p) (x ^ 3 + x) := by
    intro u3 hu3
    have hu30 : u3 ≠ 0 := (Finset.mem_erase.mp hu3).1
    have hscale : ∑ u2 : ZMod p,
        (1 + quadraticChar (ZMod p) (u2 ^ 2 + u3 ^ 2)) *
          (1 + quadraticChar (ZMod p) (u2 ^ 2 - u3 ^ 2)) =
        ∑ t : ZMod p,
          (1 + quadraticChar (ZMod p) (t ^ 2 + 1)) *
            (1 + quadraticChar (ZMod p) (t ^ 2 - 1)) := by
      refine (Fintype.sum_equiv (Equiv.mulRight₀ u3 hu30) _ _ fun t => ?_).symm
      have hq : quadraticChar (ZMod p) (u3 ^ 2) = 1 :=
        (quadraticChar_one_iff_isSquare (pow_ne_zero 2 hu30)).mpr ⟨u3, sq u3⟩
      have e1 : (t * u3) ^ 2 + u3 ^ 2 = u3 ^ 2 * (t ^ 2 + 1) := by ring
      have e2 : (t * u3) ^ 2 - u3 ^ 2 = u3 ^ 2 * (t ^ 2 - 1) := by ring
      rw [Equiv.mulRight₀_apply, e1, e2, map_mul, map_mul, hq, one_mul, one_mul]
    have hexp : ∀ t : ZMod p,
        (1 + quadraticChar (ZMod p) (t ^ 2 + 1)) *
          (1 + quadraticChar (ZMod p) (t ^ 2 - 1)) =
        1 + quadraticChar (ZMod p) (t ^ 2 + 1) + quadraticChar (ZMod p) (t ^ 2 + (-1)) +
          quadraticChar (ZMod p) (t ^ 4 - 1) := by
      intro t
      have : (t ^ 2 + 1) * (t ^ 2 - 1) = t ^ 4 - 1 := by ring
      rw [← this, map_mul, sub_eq_add_neg]; ring
    rw [hscale]
    simp_rw [hexp, Finset.sum_add_distrib]
    rw [sum_quadChar_sq_add p hp 1 one_ne_zero,
      sum_quadChar_sq_add p hp (-1) (neg_ne_zero.mpr one_ne_zero),
      sum_quadChar_quartic p hp]
    simp only [Finset.sum_const, Finset.card_univ, ZMod.card, nsmul_eq_mul, mul_one]
    ring
  rw [h0, Finset.sum_congr rfl hnz, Finset.sum_const,
    Finset.card_erase_of_mem (Finset.mem_univ (0 : ZMod p)), Finset.card_univ, ZMod.card,
    nsmul_eq_mul]
  have hp1 : 1 ≤ p := (Fact.out : p.Prime).one_lt.le
  rw [Nat.cast_sub hp1, Nat.cast_one]; ring

private lemma cubic_sum_eq_zero_of_mod4_eq_3 (p : ℕ) [Fact p.Prime] (hp : p % 4 = 3) :
    ∑ x : ZMod p, quadraticChar (ZMod p) (x ^ 3 + x) = 0 := by
  have hns : ¬ IsSquare (-1 : ZMod p) := by
    rw [ZMod.exists_sq_eq_neg_one_iff]; omega
  have hqm : quadraticChar (ZMod p) (-1) = -1 := quadraticChar_neg_one_iff_not_isSquare.mpr hns
  have hneg : ∑ x : ZMod p, quadraticChar (ZMod p) (x ^ 3 + x) =
      -(∑ x : ZMod p, quadraticChar (ZMod p) (x ^ 3 + x)) := by
    conv_lhs =>
      rw [← Equiv.sum_comp (Equiv.neg (ZMod p)) (fun x => quadraticChar (ZMod p) (x ^ 3 + x))]
    rw [← Finset.sum_neg_distrib]
    refine Finset.sum_congr rfl fun x _ => ?_
    have h1 : (-x) ^ 3 + -x = (-1) * (x ^ 3 + x) := by ring
    change quadraticChar (ZMod p) ((-x) ^ 3 + -x) = -quadraticChar (ZMod p) (x ^ 3 + x)
    rw [h1, map_mul, hqm]; ring
  linarith

private lemma cubic_sum_ne_zero_of_mod4_eq_1 (p : ℕ) [Fact p.Prime] (hp : p % 4 = 1) :
    ∑ x : ZMod p, quadraticChar (ZMod p) (x ^ 3 + x) ≠ 0 := by
  have hp2 : p ≠ 2 := by omega
  have h2 : (2 : ZMod p) ≠ 0 := Ring.two_ne_zero (by rwa [ZMod.ringChar_zmod_n])
  have hs : IsSquare (-1 : ZMod p) := (ZMod.exists_sq_eq_neg_one_iff).mpr (by omega)
  rcases hs with ⟨I, hI⟩
  have hI0 : I ≠ 0 := by rintro rfl; simp at hI
  have hqm : quadraticChar (ZMod p) (-1) = 1 :=
    (quadraticChar_one_iff_isSquare (neg_ne_zero.mpr one_ne_zero)).mpr ⟨I, hI⟩
  let half : Finset (ZMod p) := Finset.univ.filter fun x : ZMod p => 1 ≤ x.val ∧ 2 * x.val < p
  have hpair : ∑ x : ZMod p, quadraticChar (ZMod p) (x ^ 3 + x) =
      2 * ∑ x ∈ half, quadraticChar (ZMod p) (x ^ 3 + x) := by
    have hdisj : Disjoint half (half.image Neg.neg) := by
      rw [Finset.disjoint_left]
      intro x hx hnx
      rcases Finset.mem_image.mp hnx with ⟨y, hy, rfl⟩
      have hx' := (Finset.mem_filter.mp hx).2
      have hy' := (Finset.mem_filter.mp hy).2
      have hy0 : y ≠ 0 := fun h => by subst h; simp at hy'
      rw [ZMod.neg_val, if_neg hy0] at hx'
      omega
    have hunion : Finset.univ.erase (0 : ZMod p) = half ∪ half.image Neg.neg := by
      ext x
      simp only [Finset.mem_erase, Finset.mem_univ, and_true, true_and, Finset.mem_union, half,
        Finset.mem_filter, Finset.mem_image]
      constructor
      · intro hx0
        have hpos : 1 ≤ x.val := Nat.pos_of_ne_zero fun h => hx0 ((ZMod.val_eq_zero x).mp h)
        have hlt : x.val < p := x.val_lt
        by_cases h : 2 * x.val < p
        · exact Or.inl ⟨hpos, h⟩
        · right
          refine ⟨-x, ?_, neg_neg x⟩
          rw [ZMod.neg_val, if_neg hx0]
          have : 2 * x.val ≠ p := by omega
          omega
      · rintro (⟨h1, _⟩ | ⟨y, ⟨h1, h2'⟩, rfl⟩)
        · intro h0; subst h0; simp at h1
        · intro h0
          have hy0 : y = 0 := neg_eq_zero.mp h0
          rw [hy0] at h1; simp at h1
    have hinj : Set.InjOn (Neg.neg : ZMod p → ZMod p) half := fun a _ b _ h => neg_inj.mp h
    rw [← Finset.add_sum_erase _ _ (Finset.mem_univ (0 : ZMod p))]
    simp only [ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true, zero_pow, add_zero,
      quadraticChar_zero, zero_add]
    rw [hunion, Finset.sum_union hdisj, Finset.sum_image hinj]
    have heven : ∀ x ∈ half,
        quadraticChar (ZMod p) ((-x) ^ 3 + -x) = quadraticChar (ZMod p) (x ^ 3 + x) := by
      intro x _
      have : (-x) ^ 3 + -x = (-1) * (x ^ 3 + x) := by ring
      rw [this, map_mul, hqm, one_mul]
    rw [Finset.sum_congr rfl heven, two_mul]
  let j : ZMod p := if 2 * I.val < p then I else -I
  have hj_mem : j ∈ half := by
    have hpos : 1 ≤ I.val := Nat.pos_of_ne_zero fun h => hI0 ((ZMod.val_eq_zero I).mp h)
    have hlt : I.val < p := I.val_lt
    by_cases h : 2 * I.val < p
    · simp [j, h, half, hpos]
    · simp only [j, h, ↓reduceIte, half, Finset.mem_filter, Finset.mem_univ, true_and,
        ZMod.neg_val, if_neg hI0]
      omega
  have hj_sq : j ^ 2 = -1 := by
    by_cases h : 2 * I.val < p <;> simp [j, h, sq, ← hI]
  have hcard_half : half.card = (p - 1) / 2 := by
    let R := Finset.Ico 1 ((p + 1) / 2)
    have hbij : half.card = R.card := Finset.card_bij (fun x _ => x.val)
      (fun x hx => by
        have h := (Finset.mem_filter.mp hx).2
        exact Finset.mem_Ico.mpr ⟨h.1, by omega⟩)
      (fun a _ b _ h => ZMod.val_injective p h)
      (fun m hm => by
        have h := Finset.mem_Ico.mp hm
        have hlt : m < p := by omega
        refine ⟨(m : ZMod p), ?_, ZMod.val_cast_of_lt hlt⟩
        simp only [half, Finset.mem_filter, Finset.mem_univ, true_and, ZMod.val_cast_of_lt hlt]
        omega)
    rw [hbij, Nat.card_Ico]; omega
  have hmod2 : (∑ x ∈ half, quadraticChar (ZMod p) (x ^ 3 + x)) % 2 = 1 := by
    rw [← Finset.add_sum_erase _ _ hj_mem]
    have hj0 : j ^ 3 + j = 0 := by
      calc j ^ 3 + j = j * (j ^ 2 + 1) := by ring
        _ = 0 := by rw [hj_sq]; simp
    have hrest : ∀ x ∈ half.erase j, quadraticChar (ZMod p) (x ^ 3 + x) % 2 = 1 := by
      intro x hx
      rcases Finset.mem_erase.mp hx with ⟨hxj, hxh⟩
      have hx' := (Finset.mem_filter.mp hxh).2
      have hx0 : x ≠ 0 := fun h => by subst h; simp at hx'
      have hxs : x ^ 2 + 1 ≠ 0 := by
        intro h0
        have : x ^ 2 = j ^ 2 := by rw [hj_sq]; linear_combination h0
        rcases sq_eq_sq_iff_eq_or_eq_neg.mp this with rfl | rfl
        · exact hxj rfl
        · have hj' := (Finset.mem_filter.mp hj_mem).2
          have hj0' : j ≠ 0 := fun h => by rw [h] at hj'; simp at hj'
          rw [ZMod.neg_val, if_neg hj0'] at hx'
          omega
      have hnz : x ^ 3 + x ≠ 0 := by
        have : x ^ 3 + x = x * (x ^ 2 + 1) := by ring
        rw [this]; exact mul_ne_zero hx0 hxs
      have h1 : quadraticChar (ZMod p) (x ^ 3 + x) = 1 ∨ quadraticChar (ZMod p) (x ^ 3 + x) = -1 :=
        by
        by_cases hs' : IsSquare (x ^ 3 + x)
        · exact Or.inl ((quadraticChar_one_iff_isSquare hnz).mpr hs')
        · exact Or.inr (quadraticChar_neg_one_iff_not_isSquare.mpr hs')
      rcases h1 with h1 | h1 <;> rw [h1] <;> omega
    rw [hj0, quadraticChar_zero, zero_add, Finset.sum_int_mod,
      Finset.sum_congr rfl hrest, Finset.sum_const, Finset.card_erase_of_mem hj_mem, hcard_half]
    simp only [nsmul_eq_mul, mul_one]
    have hp5 : 5 ≤ p := by have := (Fact.out : p.Prime).two_le; omega
    omega
  rw [hpair]; omega

private lemma exists_prime_gt_mod4_eq_3 (N : ℕ) : ∃ p : ℕ, p.Prime ∧ N ≤ p ∧ p % 4 = 3 := by
  let M : ℕ := 4 * (N + 3).factorial - 1
  have hfac : 1 ≤ (N + 3).factorial := Nat.factorial_pos _
  have hMmod : M % 4 = 3 := by omega
  have hmod3 : ∀ k : ℕ, k % 4 = 3 → ∃ p : ℕ, p.Prime ∧ p ∣ k ∧ p % 4 = 3 := by
    intro k
    induction k using Nat.strong_induction_on with
    | h k ih =>
        intro hk
        have hk2 : k ≠ 1 := by omega
        obtain ⟨p, hp, hpk⟩ := Nat.exists_prime_and_dvd hk2
        rcases k with _ | k
        · omega
        have hp2 : p ≠ 2 := by
          rintro rfl; omega
        have hpm : p % 4 = 1 ∨ p % 4 = 3 := by
          rcases hp.eq_two_or_odd with rfl | hodd <;> omega
        rcases hpm with h1 | h3
        · rcases hpk with ⟨m, hm⟩
          have hlt : m < k + 1 := by
            have := hp.one_lt
            nlinarith
          have hm3 : m % 4 = 3 := by
            have hmod : (k + 1) % 4 = (p * m) % 4 := by rw [hm]
            rw [Nat.mul_mod, h1] at hmod; omega
          rcases ih m hlt hm3 with ⟨q, hq, hqm, hq3⟩
          exact ⟨q, hq, dvd_trans hqm ⟨p, by linarith⟩, hq3⟩
        · exact ⟨p, hp, hpk, h3⟩
  rcases hmod3 M hMmod with ⟨p, hp, hpM, hp3⟩
  refine ⟨p, hp, ?_, hp3⟩
  by_contra hlt
  have hle : p ≤ N + 3 := by omega
  have hdvd : p ∣ 4 * (N + 3).factorial :=
    dvd_mul_of_dvd_right (Nat.dvd_factorial hp.pos hle) 4
  have h1 : p ∣ 1 := by
    have hsub := Nat.dvd_sub hdvd hpM
    have : 4 * (N + 3).factorial - M = 1 := by omega
    rwa [this] at hsub
  exact hp.not_dvd_one h1

private lemma exists_prime_gt_mod4_eq_1 (N : ℕ) : ∃ p : ℕ, p.Prime ∧ N ≤ p ∧ p % 4 = 1 := by
  let a : ℕ := 2 * (N + 2).factorial
  let M : ℕ := a ^ 2 + 1
  have hfac : 1 ≤ (N + 2).factorial := Nat.factorial_pos _
  have hM1 : M ≠ 1 := by dsimp [M, a]; nlinarith
  obtain ⟨p, hp, hpM⟩ := Nat.exists_prime_and_dvd hM1
  have : Fact p.Prime := ⟨hp⟩
  have hsq : IsSquare (-1 : ZMod p) := by
    refine ⟨(a : ZMod p), ?_⟩
    have h0 : ((M : ℕ) : ZMod p) = 0 := (ZMod.natCast_eq_zero_iff M p).mpr hpM
    dsimp [M] at h0; push_cast at h0
    linear_combination -h0
  have hpmod : p % 4 ≠ 3 := (ZMod.exists_sq_eq_neg_one_iff (p := p)).mp hsq
  have hp2 : p ≠ 2 := by
    rintro rfl
    have : M % 2 = 1 := by
      have he : a ^ 2 = 2 * (2 * (N + 2).factorial ^ 2) := by dsimp [a]; ring
      dsimp [M]; rw [he]; omega
    omega
  have hp1 : p % 4 = 1 := by
    rcases hp.eq_two_or_odd with rfl | hodd <;> omega
  refine ⟨p, hp, ?_, hp1⟩
  by_contra hlt
  have hdvd : p ∣ a ^ 2 := by
    rw [sq]; exact dvd_mul_of_dvd_right
      (dvd_mul_of_dvd_right (Nat.dvd_factorial hp.pos (by omega)) 2) a
  have h1 : p ∣ 1 := by simpa [M] using Nat.dvd_sub hpM hdvd
  exact hp.not_dvd_one h1

private lemma cexAlg_dual_not_polyCount : ¬ HasPolynomialCount (koszulDual cexAlg) := by
  intro h
  rcases h 1 le_rfl with ⟨P, p₀, hP⟩
  let Q : Polynomial ℚ := P - Polynomial.X ^ 2
  have hQ0 : Q = 0 := by
    by_contra hne
    have hinf : ∀ m : ℕ, ∃ S : Finset ℚ, S.card = m ∧ ∀ x ∈ S, Q.IsRoot x := by
      intro m
      induction m with
      | zero => exact ⟨∅, rfl, by simp⟩
      | succ m ih =>
          rcases ih with ⟨S, hSc, hSr⟩
          let B : ℕ := max (p₀ + 3) (S.sup (fun x => x.num.natAbs) + 1)
          rcases exists_prime_gt_mod4_eq_3 B with ⟨p, hp, hpB, hp3⟩
          have : Fact p.Prime := ⟨hp⟩
          have hnot : (p : ℚ) ∉ S := by
            intro hmem
            have hle : ((p : ℚ).num.natAbs) ≤ S.sup (fun x => x.num.natAbs) :=
              Finset.le_sup (f := fun x : ℚ => x.num.natAbs) hmem
            have : (p : ℚ).num.natAbs = p := by simp
            omega
          refine ⟨insert (p : ℚ) S, by rw [Finset.card_insert_of_notMem hnot, hSc], ?_⟩
          intro x hx
          rcases Finset.mem_insert.mp hx with rfl | hx
          · have hev := hP p hp (by omega)
            have hcard : (Nat.card (RepSpace (koszulDual cexAlg) (ZMod p) 1) : ℤ) = (p : ℤ) ^ 2 :=
              by
              rw [card_dualRep1 p (by omega), cubic_sum_eq_zero_of_mod4_eq_3 p hp3]; ring
            have hcardQ : (Nat.card (RepSpace (koszulDual cexAlg) (ZMod p) 1) : ℚ) = (p : ℚ) ^ 2 :=
              by
              exact_mod_cast hcard
            simp [Q, Polynomial.IsRoot, ← hev, hcardQ]
          · exact hSr x hx
    rcases hinf (Q.roots.card + 1) with ⟨S, hSc, hSr⟩
    have hle : S.card ≤ Q.roots.card := by
      have : S.val ≤ Q.roots := (Multiset.le_iff_subset S.nodup).mpr fun x hx =>
        (Polynomial.mem_roots hne).mpr (hSr x hx)
      exact Multiset.card_le_card this
    omega
  have hPX : P = Polynomial.X ^ 2 := sub_eq_zero.mp hQ0
  rcases exists_prime_gt_mod4_eq_1 (max p₀ 5) with ⟨p, hp, hpB, hp1⟩
  have : Fact p.Prime := ⟨hp⟩
  have hev := hP p hp (le_trans (le_max_left _ _) hpB)
  rw [hPX, Polynomial.eval_pow, Polynomial.eval_X] at hev
  have hevZ : (Nat.card (RepSpace (koszulDual cexAlg) (ZMod p) 1) : ℤ) = (p : ℤ) ^ 2 := by
    exact_mod_cast hev
  rw [card_dualRep1 p (by omega)] at hevZ
  have hprod : ((p : ℤ) - 1) * quadraticChar (ZMod p) 2 *
      ∑ x : ZMod p, quadraticChar (ZMod p) (x ^ 3 + x) = 0 := by linarith
  have hp1' : ((p : ℤ) - 1) ≠ 0 := by
    have : 5 ≤ p := le_trans (le_max_right _ _) hpB; omega
  have hq2 : quadraticChar (ZMod p) 2 ≠ 0 := by
    rw [ne_eq, quadraticChar_eq_zero_iff]
    exact Ring.two_ne_zero (by rw [ZMod.ringChar_zmod_n]; omega)
  exact cubic_sum_ne_zero_of_mod4_eq_1 p hp1
    ((mul_eq_zero.mp hprod).resolve_left (mul_ne_zero hp1' hq2))

/-! ## Section 3: Uniform Polynomial Point Count of `Rep_n(cexAlg)(F)` over All Odd Finite Fields -/

private abbrev Vec (F : Type) (n : ℕ) : Type := Fin n → F

private lemma finrank_vec (F : Type) [Field F] (n : ℕ) : Module.finrank F (Vec F n) = n :=
  Module.finrank_fin_fun F

private lemma finrank_sub_le {F : Type} [Field F] {n : ℕ} (S : Submodule F (Vec F n)) :
    @Module.finrank F (↥S) _ _ _ ≤ n :=
  (Submodule.finrank_le S).trans_eq (Module.finrank_fin_fun F)

private instance instFiniteSubmodule {F : Type} [Semiring F] {V : Type*}
    [AddCommMonoid V] [Module F V] [Finite V] : Finite (Submodule F V) :=
  Finite.of_injective (SetLike.coe : Submodule F V → Set V) SetLike.coe_injective

private instance instFiniteLinMap {F : Type} [Semiring F] {U V : Type*}
    [AddCommMonoid U] [Module F U] [Finite U]
    [AddCommMonoid V] [Module F V] [Finite V] : Finite (U →ₗ[F] V) :=
  Finite.of_injective (DFunLike.coe : (U →ₗ[F] V) → U → V) DFunLike.coe_injective

private def IsPoly (f : ∀ (F : Type) [Field F] [Fintype F], (2 : F) ≠ 0 → ℤ) : Prop :=
  ∃ P : Polynomial ℤ, ∀ (F : Type) [Field F] [Fintype F] (h2 : (2 : F) ≠ 0),
    f F h2 = P.eval (Fintype.card F : ℤ)

private def IsPolyNat (f : ∀ (F : Type) [Field F] [Fintype F], (2 : F) ≠ 0 → ℕ) : Prop :=
  IsPoly fun F _ _ h2 => (f F h2 : ℤ)

private lemma isPoly_const (c : ℤ) : IsPoly fun _ _ _ _ => c :=
  ⟨Polynomial.C c, fun _ _ _ _ => by simp⟩

private lemma isPoly_pow_card (e : ℕ) :
    IsPoly fun F _ _ _ => (Fintype.card F : ℤ) ^ e :=
  ⟨Polynomial.X ^ e, fun _ _ _ _ => by simp⟩

private lemma isPoly_add {f g} (hf : IsPoly f) (hg : IsPoly g) :
    IsPoly fun F _ _ h2 => f F h2 + g F h2 := by
  rcases hf with ⟨P, hP⟩; rcases hg with ⟨Q, hQ⟩
  exact ⟨P + Q, fun F _ _ h2 => by simp [hP F h2, hQ F h2]⟩

private lemma isPoly_sub {f g} (hf : IsPoly f) (hg : IsPoly g) :
    IsPoly fun F _ _ h2 => f F h2 - g F h2 := by
  rcases hf with ⟨P, hP⟩; rcases hg with ⟨Q, hQ⟩
  exact ⟨P - Q, fun F _ _ h2 => by simp [hP F h2, hQ F h2]⟩

private lemma isPoly_mul {f g} (hf : IsPoly f) (hg : IsPoly g) :
    IsPoly fun F _ _ h2 => f F h2 * g F h2 := by
  rcases hf with ⟨P, hP⟩; rcases hg with ⟨Q, hQ⟩
  exact ⟨P * Q, fun F _ _ h2 => by simp [hP F h2, hQ F h2]⟩

private lemma isPoly_sum {ι : Type*} (s : Finset ι)
    {f : ι → ∀ (F : Type) [Field F] [Fintype F], (2 : F) ≠ 0 → ℤ}
    (hf : ∀ i ∈ s, IsPoly (f i)) :
    IsPoly fun F _ _ h2 => ∑ i ∈ s, f i F h2 := by
  classical
  induction s using Finset.induction_on with
  | empty => simpa using isPoly_const 0
  | @insert a s ha ih =>
      have h1 := hf a (Finset.mem_insert_self a s)
      have h2 := ih fun i hi => hf i (Finset.mem_insert_of_mem hi)
      rcases isPoly_add h1 h2 with ⟨P, hP⟩
      exact ⟨P, fun F _ _ hF => by dsimp only; rw [Finset.sum_insert ha]; exact hP F hF⟩

private lemma isPolyNat_const (c : ℕ) : IsPolyNat fun _ _ _ _ => c := isPoly_const c

private lemma isPolyNat_pow (e : ℕ) : IsPolyNat fun F _ _ _ => Fintype.card F ^ e := by
  rcases isPoly_pow_card e with ⟨P, hP⟩
  exact ⟨P, fun F _ _ h2 => by simpa using hP F h2⟩

private lemma isPolyNat_mul {f g} (hf : IsPolyNat f) (hg : IsPolyNat g) :
    IsPolyNat fun F _ _ h2 => f F h2 * g F h2 := by
  rcases isPoly_mul hf hg with ⟨P, hP⟩
  exact ⟨P, fun F _ _ h2 => by simpa [Nat.cast_mul] using hP F h2⟩

private lemma isPolyNat_sum {ι : Type*} (s : Finset ι)
    {f : ι → ∀ (F : Type) [Field F] [Fintype F], (2 : F) ≠ 0 → ℕ}
    (hf : ∀ i ∈ s, IsPolyNat (f i)) :
    IsPolyNat fun F _ _ h2 => ∑ i ∈ s, f i F h2 := by
  rcases isPoly_sum s hf with ⟨P, hP⟩
  exact ⟨P, fun F _ _ h2 => by simpa [Nat.cast_sum] using hP F h2⟩

private lemma isPolyNat_congr {f g : ∀ (F : Type) [Field F] [Fintype F], (2 : F) ≠ 0 → ℕ}
    (hf : IsPolyNat f)
    (heq : ∀ (F : Type) [Field F] [Fintype F] (h2 : (2 : F) ≠ 0), f F h2 = g F h2) :
    IsPolyNat g := by
  rcases hf with ⟨P, hP⟩
  exact ⟨P, fun F _ _ h2 => by dsimp only; rw [← heq F h2]; exact hP F h2⟩

/-- Uniform fiber counting over a finite base type. -/
private lemma card_eq_mul_fiber {α β : Type*} [Finite α] [Finite β]
    (π : α → β) (k : ℕ) (hfib : ∀ b : β, Nat.card {a : α // π a = b} = k) :
    Nat.card α = Nat.card β * k := by
  classical
  cases nonempty_fintype α
  cases nonempty_fintype β
  simp_rw [Nat.card_eq_fintype_card] at hfib ⊢
  have hpart : Fintype.card α = ∑ b : β, Fintype.card {a : α // π a = b} := by
    simp_rw [Fintype.card_subtype]
    rw [← Finset.card_biUnion]
    · rw [← Finset.card_univ]; congr 1; ext a; simp
    · intro b₁ _ b₂ _ hne t h₁ h₂ a ha
      exact absurd
        ((Finset.mem_filter.mp (h₁ ha)).2.symm.trans (Finset.mem_filter.mp (h₂ ha)).2) hne
  rw [hpart, Finset.sum_congr rfl (fun b _ => hfib b), Finset.sum_const, Finset.card_univ,
    smul_eq_mul]

/-- Partition counting over a finite base set. -/
private lemma card_eq_sum_fiber {α β : Type*} [Finite α] [DecidableEq β]
    (π : α → β) (s : Finset β) (hmem : ∀ a, π a ∈ s) :
    Nat.card α = ∑ b ∈ s, Nat.card {a : α // π a = b} := by
  classical
  cases nonempty_fintype α
  simp_rw [Nat.card_eq_fintype_card, Fintype.card_subtype]
  rw [← Finset.card_biUnion]
  · rw [← Finset.card_univ]; congr 1; ext a; simp [hmem a]
  · intro b₁ _ b₂ _ hne t h₁ h₂ a ha
    exact absurd
      ((Finset.mem_filter.mp (h₁ ha)).2.symm.trans (Finset.mem_filter.mp (h₂ ha)).2) hne

/-- Combined two-stage partition + uniform-fiber counting with flat fibers. -/
private lemma card_eq_sum_mul_fiber {α β γ : Type*} [Finite α] [DecidableEq β] [Finite γ]
    (π₁ : α → β) (s : Finset β) (hmem : ∀ a, π₁ a ∈ s)
    (π₂ : α → γ) (P : β → γ → Prop) (hP : ∀ a, P (π₁ a) (π₂ a))
    (k : β → ℕ)
    (hfib : ∀ b ∈ s, ∀ c : γ, P b c → Nat.card {a : α // π₁ a = b ∧ π₂ a = c} = k b) :
    Nat.card α = ∑ b ∈ s, Nat.card {c : γ // P b c} * k b := by
  rw [card_eq_sum_fiber π₁ s hmem]
  refine Finset.sum_congr rfl fun b hb => ?_
  refine card_eq_mul_fiber
    (fun ⟨a, ha⟩ => (⟨π₂ a, ha ▸ hP a⟩ : {c : γ // P b c}))
    (k b) fun c => ?_
  rw [← hfib b hb c.1 c.2]
  exact Nat.card_congr
    { toFun := fun ⟨a, ha⟩ => ⟨a.1, a.2, congr_arg Subtype.val ha⟩
      invFun := fun ⟨a, h1, h2⟩ => ⟨⟨a, h1⟩, Subtype.ext h2⟩
      left_inv := fun _ => rfl
      right_inv := fun ⟨_, _, _⟩ => rfl }

private lemma card_vec (F : Type) [Field F] [Fintype F] (n : ℕ) :
    Fintype.card (Vec F n) = Fintype.card F ^ n := by
  simp [Vec]

private lemma card_linMap (F : Type) [Field F] [Fintype F] (m n : ℕ) :
    Nat.card (Vec F m →ₗ[F] Vec F n) = Fintype.card F ^ (m * n) := by
  classical
  have e : (Vec F m →ₗ[F] Vec F n) ≃ (Fin m → Vec F n) :=
    (Module.Basis.constr (Pi.basisFun F (Fin m)) F).toEquiv.symm
  rw [Nat.card_congr e, Nat.card_eq_fintype_card, Fintype.card_fun, card_vec, Fintype.card_fin,
    ← pow_mul, mul_comm]

private lemma card_submodule (F : Type) [Field F] [Fintype F] {V : Type*} [AddCommGroup V]
    [Module F V] [FiniteDimensional F V] (S : Submodule F V) :
    Nat.card S = Fintype.card F ^ Module.finrank F S := by
  have e : S ≃ₗ[F] Vec F (Module.finrank F S) :=
    LinearEquiv.ofFinrankEq S (Vec F (Module.finrank F S)) (by simp [Vec])
  rw [Nat.card_congr e.toEquiv, Nat.card_eq_fintype_card, card_vec]

/-- Splitting equivalence identifying a `k`-dimensional subspace of `V` (with `finrank V = n`) with
the first factor of `Vec F k x Vec F (n - k)`. -/
private lemma exists_split_equiv {F : Type} [Field F] {V : Type*} [AddCommGroup V] [Module F V]
    [FiniteDimensional F V] {n k : ℕ} (hn : Module.finrank F V = n)
    (S : Submodule F V) (hk : Module.finrank F S = k) :
    ∃ e : V ≃ₗ[F] Vec F k × Vec F (n - k),
      ∀ v : V, v ∈ S ↔ (e v).2 = 0 := by
  have hle : k ≤ n := hk ▸ hn ▸ Submodule.finrank_le S
  obtain ⟨C, hC⟩ := Submodule.exists_isCompl S
  have hCf : Module.finrank F C = n - k := by
    have := Submodule.finrank_sup_add_finrank_inf_eq S C
    rw [hC.codisjoint.eq_top, hC.disjoint.eq_bot, finrank_top, finrank_bot, hn, hk,
      add_zero] at this
    omega
  let eS : S ≃ₗ[F] Vec F k := LinearEquiv.ofFinrankEq _ _ (by simp [Vec, hk])
  let eC : C ≃ₗ[F] Vec F (n - k) := LinearEquiv.ofFinrankEq _ _ (by simp [Vec, hCf])
  let e : V ≃ₗ[F] Vec F k × Vec F (n - k) :=
    (Submodule.prodEquivOfIsCompl S C hC).symm.trans (eS.prodCongr eC)
  refine ⟨e, fun v => ?_⟩
  obtain ⟨⟨⟨s, hs⟩, ⟨c, hc⟩⟩, hsc⟩ :=
    (Submodule.prodEquivOfIsCompl S C hC).surjective v
  rw [← hsc]
  have he : e (Submodule.prodEquivOfIsCompl S C hC (⟨s, hs⟩, ⟨c, hc⟩)) =
      (eS ⟨s, hs⟩, eC ⟨c, hc⟩) := by
    change (eS.prodCongr eC)
      ((Submodule.prodEquivOfIsCompl S C hC).symm
        (Submodule.prodEquivOfIsCompl S C hC (⟨s, hs⟩, ⟨c, hc⟩))) = _
    rw [LinearEquiv.symm_apply_apply]; rfl
  rw [he]
  change s + c ∈ S ↔ eC ⟨c, hc⟩ = 0
  rw [Submodule.add_mem_iff_right S hs, EmbeddingLike.map_eq_zero_iff, Submodule.mk_eq_zero]
  exact ⟨fun hcS => Submodule.disjoint_def.mp hC.disjoint c hcS hc, fun h0 => h0 ▸ S.zero_mem⟩

/-! ### `q`-Polynomial Counts of Injective/Surjective Maps and Subspace Configurations -/

private noncomputable def surjPoly (m k : ℕ) : Polynomial ℤ :=
  ∏ i ∈ Finset.range k, (Polynomial.X ^ m - Polynomial.X ^ i)

private noncomputable def injCard (F : Type) [Field F] [Fintype F] (k m : ℕ) : ℕ :=
  Nat.card {g : Vec F k →ₗ[F] Vec F m // Function.Injective g}

private lemma injCard_eq (F : Type) [Field F] [Fintype F] (k m : ℕ) :
    (injCard F k m : ℤ) = (surjPoly m k).eval (Fintype.card F : ℤ) := by
  classical
  unfold injCard surjPoly
  rw [Polynomial.eval_prod]
  induction k with
  | zero =>
      have : Unique {g : Vec F 0 →ₗ[F] Vec F m // Function.Injective g} :=
        { default := ⟨0, fun a b _ => Subsingleton.elim a b⟩
          uniq := fun g => Subtype.ext (LinearMap.ext fun a =>
            Subsingleton.elim a 0 ▸ map_zero g.1) }
      simp
  | succ k ih =>
      by_cases hkm : k ≤ m
      · let base := {g : Vec F k →ₗ[F] Vec F m // Function.Injective g}
        let emb : Vec F k →ₗ[F] Vec F (k + 1) :=
          { toFun := fun u => Fin.snoc u 0
            map_add' := fun u v => by ext i; refine Fin.lastCases (by simp) (fun j => by simp) i
            map_smul' := fun c u => by ext i; refine Fin.lastCases (by simp) (fun j => by simp) i }
        let π : {g : Vec F (k + 1) →ₗ[F] Vec F m // Function.Injective g} → base :=
          fun g => ⟨g.1.comp emb, g.2.comp fun u v h => by
            ext j; simpa [emb] using congr_fun h j.castSucc⟩
        have hfib : ∀ g₀ : base, Nat.card {g // π g = g₀} =
            Fintype.card F ^ m - Fintype.card F ^ k := by
          intro g₀
          let T := {v : Vec F m // v ∉ LinearMap.range g₀.1}
          have heq : {g // π g = g₀} ≃ T :=
            { toFun := fun ⟨g, hg⟩ => ⟨g.1 (Pi.single (Fin.last k) 1), by
                rintro ⟨u, hu⟩
                have hg' : g.1.comp emb = g₀.1 := congr_arg Subtype.val hg
                have : g.1 (emb u) = g.1 (Pi.single (Fin.last k) 1) := by
                  simpa [← hg'] using hu
                have := congr_fun (g.2 this) (Fin.last k)
                simp [emb] at this⟩
              invFun := fun v =>
                ⟨⟨{ toFun := fun w => g₀.1 (Fin.init w) + w (Fin.last k) • v.1
                    map_add' := fun x y => by
                      have : Fin.init (x + y) = Fin.init x + Fin.init y := rfl
                      rw [this, map_add]; simp only [Pi.add_apply, add_smul]; abel
                    map_smul' := fun c x => by
                      have : Fin.init (c • x) = c • Fin.init x := rfl
                      rw [this, map_smul]
                      simp only [Pi.smul_apply, smul_eq_mul, mul_smul, smul_add,
                        RingHom.id_apply] },
                  fun x y hxy => by
                    dsimp at hxy
                    have hlast : x (Fin.last k) = y (Fin.last k) := by
                      by_contra hne
                      have hc : x (Fin.last k) - y (Fin.last k) ≠ 0 := sub_ne_zero.mpr hne
                      have hv : (x (Fin.last k) - y (Fin.last k)) • v.1 =
                          g₀.1 (Fin.init y - Fin.init x) := by
                        rw [sub_smul, map_sub]
                        refine eq_sub_iff_add_eq.mpr ?_
                        calc x (Fin.last k) • v.1 - y (Fin.last k) • v.1 + g₀.1 (Fin.init x)
                            = g₀.1 (Fin.init x) + x (Fin.last k) • v.1 -
                                y (Fin.last k) • v.1 := by abel
                          _ = g₀.1 (Fin.init y) := by rw [hxy, add_sub_cancel_right]
                      exact v.2 ⟨(x (Fin.last k) - y (Fin.last k))⁻¹ • (Fin.init y - Fin.init x),
                        by rw [map_smul, ← hv, inv_smul_smul₀ hc]⟩
                    have hinit : Fin.init x = Fin.init y := g₀.2 (by
                      rw [hlast] at hxy; exact add_right_cancel hxy)
                    ext i; refine Fin.lastCases hlast (fun j => congr_fun hinit j) i⟩,
                by
                  apply Subtype.ext; apply LinearMap.ext; intro u
                  have hi : Fin.init (emb u) = u := by ext j; simp [Fin.init, emb]
                  have hl : emb u (Fin.last k) = 0 := by simp [emb]
                  change g₀.1 (Fin.init (emb u)) + emb u (Fin.last k) • v.1 = g₀.1 u
                  rw [hi, hl, zero_smul, add_zero]⟩
              left_inv := fun ⟨g, hg⟩ => by
                apply Subtype.ext; apply Subtype.ext; apply LinearMap.ext; intro w
                have hg' : g.1.comp emb = g₀.1 := congr_arg Subtype.val hg
                have hw : w = emb (Fin.init w) + w (Fin.last k) • Pi.single (Fin.last k) 1 := by
                  ext i; refine Fin.lastCases (by simp [emb]) (fun j => by
                    simp [emb, Fin.init, j.castSucc_ne_last]) i
                conv_rhs => rw [hw, map_add, map_smul]
                simp [← hg']
              right_inv := fun v => by
                apply Subtype.ext
                have hi : Fin.init (Pi.single (Fin.last k) (1 : F) : Vec F (k + 1)) = 0 := by
                  ext j; simp [Fin.init]
                simp [hi] }
          rw [Nat.card_congr heq, Nat.card_eq_fintype_card, Fintype.card_subtype_compl,
            card_vec, show Fintype.card {v : Vec F m // v ∈ LinearMap.range g₀.1} =
              Nat.card (LinearMap.range g₀.1) from (Nat.card_eq_fintype_card).symm,
            card_submodule, LinearMap.finrank_range_of_inj g₀.2]
          simp [Vec]
        have hmul := card_eq_mul_fiber π (Fintype.card F ^ m - Fintype.card F ^ k) hfib
        have hle : Fintype.card F ^ k ≤ Fintype.card F ^ m :=
          Nat.pow_le_pow_right Fintype.card_pos hkm
        rw [hmul, Nat.cast_mul, ih, Finset.prod_range_succ, Nat.cast_sub hle]
        simp
      · have hlt : m < k := by omega
        have : IsEmpty {g : Vec F (k + 1) →ₗ[F] Vec F m // Function.Injective g} :=
          ⟨fun g => by
            have := LinearMap.finrank_le_finrank_of_injective g.2
            rw [finrank_vec, finrank_vec] at this; omega⟩
        rw [Nat.card_of_isEmpty, Nat.cast_zero,
          eq_comm, Finset.prod_eq_zero (Finset.mem_range.mpr (by omega : m < k + 1))]
        simp

private noncomputable def surjCard (F : Type) [Field F] [Fintype F] (m k : ℕ) : ℕ :=
  Nat.card {g : Vec F m →ₗ[F] Vec F k // Function.Surjective g}

private lemma surjCard_eq_injCard (F : Type) [Field F] [Fintype F] (m k : ℕ) :
    surjCard F m k = injCard F k m := by
  classical
  unfold surjCard injCard
  let dEquiv : ∀ n : ℕ, Module.Dual F (Vec F n) ≃ₗ[F] Vec F n := fun n =>
    { toFun := fun φ i => φ (Pi.single i 1)
      invFun := fun v => ∑ i : Fin n, v i • LinearMap.proj i
      map_add' := fun _ _ => rfl
      map_smul' := fun _ _ => rfl
      left_inv := fun φ => LinearMap.ext fun w => by
        have hw : w = ∑ i : Fin n, w i • Pi.single i 1 := by
          ext j; simp [Finset.sum_apply, Pi.single_apply]
        conv_rhs => rw [hw]
        simp [map_sum, map_smul, mul_comm]
      right_inv := fun v => by ext i; simp [Pi.single_apply] }
  let tr : (Vec F m →ₗ[F] Vec F k) ≃ (Vec F k →ₗ[F] Vec F m) :=
    { toFun := fun g => (dEquiv m).toLinearMap.comp (g.dualMap.comp (dEquiv k).symm.toLinearMap)
      invFun := fun h => (dEquiv k).toLinearMap.comp (h.dualMap.comp (dEquiv m).symm.toLinearMap)
      left_inv := fun g => by
        ext j i
        simp [dEquiv, LinearMap.dualMap_apply, Pi.single_apply]
      right_inv := fun h => by
        ext i j
        simp [dEquiv, LinearMap.dualMap_apply, Pi.single_apply] }
  have hiff : ∀ g : Vec F m →ₗ[F] Vec F k, Function.Surjective g ↔ Function.Injective (tr g) := by
    intro g
    simp only [tr, Equiv.coe_fn_mk, LinearMap.coe_comp, LinearEquiv.coe_coe,
      EquivLike.injective_comp, EquivLike.comp_injective, LinearMap.dualMap_injective_iff]
  exact Nat.card_congr
    { toFun := fun g => ⟨tr g.1, (hiff g.1).mp g.2⟩
      invFun := fun h => ⟨tr.symm h.1, (hiff _).mpr (by simpa using h.2)⟩
      left_inv := fun g => Subtype.ext (tr.left_inv g.1)
      right_inv := fun h => Subtype.ext (tr.right_inv h.1) }

private lemma surjCard_eq (F : Type) [Field F] [Fintype F] (m k : ℕ) :
    (surjCard F m k : ℤ) = (surjPoly m k).eval (Fintype.card F : ℤ) := by
  rw [surjCard_eq_injCard, injCard_eq]

private lemma isPolyNat_inj (k m : ℕ) : IsPolyNat fun F _ _ _ => injCard F k m :=
  ⟨surjPoly m k, fun F _ _ _ => injCard_eq F k m⟩

private lemma isPolyNat_surj (m k : ℕ) : IsPolyNat fun F _ _ _ => surjCard F m k :=
  ⟨surjPoly m k, fun F _ _ _ => surjCard_eq F m k⟩

private lemma injCard_self_pos (F : Type) [Field F] [Fintype F] (k : ℕ) : 0 < injCard F k k := by
  unfold injCard
  have : Nonempty {g : Vec F k →ₗ[F] Vec F k // Function.Injective g} :=
    ⟨⟨LinearMap.id, Function.injective_id⟩⟩
  exact Nat.card_pos

private noncomputable def qBinom : ℕ → ℕ → Polynomial ℤ
  | _, 0 => 1
  | 0, _ + 1 => 0
  | n + 1, k + 1 => Polynomial.X ^ (k + 1) * qBinom n (k + 1) + qBinom n k

private lemma qBinom_mul_gl (n k : ℕ) : qBinom n k * surjPoly k k = surjPoly n k := by
  induction n generalizing k with
  | zero =>
      cases k with
      | zero => simp [qBinom, surjPoly]
      | succ k =>
          simp only [qBinom, zero_mul, surjPoly]
          rw [eq_comm, Finset.prod_eq_zero (Finset.mem_range.mpr (Nat.zero_lt_succ k))]
          simp
  | succ n ih =>
      cases k with
      | zero => simp [qBinom, surjPoly]
      | succ k =>
          have hshift : ∀ m : ℕ, Polynomial.X ^ (k + 1) * surjPoly m (k + 1) =
              ∏ i ∈ Finset.range (k + 1),
                (Polynomial.X ^ (m + 1) - Polynomial.X ^ (i + 1) : Polynomial ℤ) := by
            intro m
            have : (Polynomial.X : Polynomial ℤ) ^ (k + 1) =
                ∏ _i ∈ Finset.range (k + 1), Polynomial.X := by simp
            rw [surjPoly, this, ← Finset.prod_mul_distrib]
            refine Finset.prod_congr rfl fun i _ => by simp [pow_succ']; ring
          have hgl : surjPoly (k + 1) (k + 1) =
              (Polynomial.X ^ (k + 1) - 1) * (Polynomial.X ^ k * surjPoly k k) := by
            have := hshift k
            rw [Finset.prod_range_succ, sub_self, mul_zero] at this
            unfold surjPoly
            rw [Finset.prod_range_succ']
            have h2 : ∏ i ∈ Finset.range k,
                (Polynomial.X ^ (k + 1) - Polynomial.X ^ (i + 1) : Polynomial ℤ) =
                Polynomial.X ^ k * ∏ i ∈ Finset.range k, (Polynomial.X ^ k - Polynomial.X ^ i) := by
              have hx : (Polynomial.X : Polynomial ℤ) ^ k =
                  ∏ _i ∈ Finset.range k, Polynomial.X := by simp
              rw [hx, ← Finset.prod_mul_distrib]
              exact Finset.prod_congr rfl fun i _ => by simp [pow_succ']; ring
            rw [h2]; ring
          have h1 : Polynomial.X ^ (k + 1) * qBinom n (k + 1) * surjPoly (k + 1) (k + 1) =
              (Polynomial.X ^ (n + 1) - Polynomial.X ^ (k + 1)) *
                ∏ i ∈ Finset.range k, (Polynomial.X ^ (n + 1) - Polynomial.X ^ (i + 1)) := by
            rw [mul_assoc, ih (k + 1), hshift n, Finset.prod_range_succ]; ring
          have h2 : qBinom n k * surjPoly (k + 1) (k + 1) =
              (Polynomial.X ^ (k + 1) - 1) *
                ∏ i ∈ Finset.range k, (Polynomial.X ^ (n + 1) - Polynomial.X ^ (i + 1)) := by
            have hstep : qBinom n k * surjPoly (k + 1) (k + 1) =
                (Polynomial.X ^ (k + 1) - 1) *
                  (Polynomial.X ^ k * (qBinom n k * surjPoly k k)) := by rw [hgl]; ring
            rw [hstep, ih k]
            congr 1
            have hx : (Polynomial.X : Polynomial ℤ) ^ k =
                ∏ _i ∈ Finset.range k, Polynomial.X := by simp
            rw [surjPoly, hx, ← Finset.prod_mul_distrib]
            exact Finset.prod_congr rfl fun i _ => by simp [pow_succ']; ring
          have hrhs : surjPoly (n + 1) (k + 1) =
              (Polynomial.X ^ (n + 1) - 1) *
                ∏ i ∈ Finset.range k, (Polynomial.X ^ (n + 1) - Polynomial.X ^ (i + 1)) := by
            unfold surjPoly; rw [Finset.prod_range_succ']; ring
          simp only [qBinom, add_mul, h1, h2, hrhs]; ring

private noncomputable def grassCard (F : Type) [Field F] [Fintype F] (n k : ℕ) : ℕ :=
  Nat.card {S : Submodule F (Vec F n) // Module.finrank F S = k}

private lemma grassCard_eq (F : Type) [Field F] [Fintype F] (n k : ℕ) :
    (grassCard F n k : ℤ) = (qBinom n k).eval (Fintype.card F : ℤ) := by
  have hmul : injCard F k n = grassCard F n k * injCard F k k := by
    unfold injCard grassCard
    refine card_eq_mul_fiber
      (fun (g : {g : Vec F k →ₗ[F] Vec F n // Function.Injective g}) =>
        (⟨LinearMap.range g.1, by simpa [Vec] using LinearMap.finrank_range_of_inj g.2⟩ :
          {S : Submodule F (Vec F n) // Module.finrank F S = k}))
      (Nat.card {h : Vec F k →ₗ[F] Vec F k // Function.Injective h})
      fun S => ?_
    let eS : S.1 ≃ₗ[F] Vec F k := LinearEquiv.ofFinrankEq _ _ (by rw [S.2, finrank_vec])
    refine Nat.card_congr
      { toFun := fun ⟨g, hg⟩ =>
          ⟨eS.toLinearMap.comp (g.1.codRestrict S.1 fun v => by
              have : LinearMap.range g.1 = S.1 := congr_arg Subtype.val hg
              rw [← this]; exact ⟨v, rfl⟩),
            eS.injective.comp fun a b h => g.2 (congr_arg Subtype.val h)⟩
        invFun := fun h =>
          ⟨⟨S.1.subtype.comp (eS.symm.toLinearMap.comp h.1),
            Subtype.val_injective.comp (eS.symm.injective.comp h.2)⟩, by
            apply Subtype.ext
            have hsurj : Function.Surjective h.1 := LinearMap.injective_iff_surjective.mp h.2
            ext x; simp only [LinearMap.mem_range, LinearMap.coe_comp, Submodule.coe_subtype,
              LinearEquiv.coe_coe, Function.comp_apply]
            exact ⟨fun ⟨u, hu⟩ => hu ▸ (eS.symm (h.1 u)).2, fun hx => by
              obtain ⟨u, hu⟩ := hsurj (eS ⟨x, hx⟩)
              exact ⟨u, by simp [hu]⟩⟩⟩
        left_inv := fun ⟨g, hg⟩ => by
          apply Subtype.ext; apply Subtype.ext; apply LinearMap.ext; intro v; simp
        right_inv := fun h => Subtype.ext (LinearMap.ext fun v => eS.apply_symm_apply (h.1 v)) }
  have hmulZ : (grassCard F n k : ℤ) * (injCard F k k : ℤ) =
      (qBinom n k).eval (Fintype.card F : ℤ) * (injCard F k k : ℤ) := by
    rw [← Nat.cast_mul, ← hmul, injCard_eq, injCard_eq, ← Polynomial.eval_mul, qBinom_mul_gl]
  exact mul_right_cancel₀ (Nat.cast_ne_zero.mpr (injCard_self_pos F k).ne') hmulZ

private lemma isPolyNat_grass (n k : ℕ) : IsPolyNat fun F _ _ _ => grassCard F n k :=
  ⟨qBinom n k, fun F _ _ _ => grassCard_eq F n k⟩

/-- Number of `b`-subspaces of a space `V` (dim `m`) disjoint from a fixed `a`-subspace `S_1`. -/
private lemma card_disjoint_sub (F : Type) [Field F] [Fintype F] {V : Type*} [AddCommGroup V]
    [Module F V] [FiniteDimensional F V]
    {m a : ℕ} (hm : Module.finrank F V = m) (S₁ : Submodule F V) (ha : Module.finrank F S₁ = a)
    (b : ℕ) :
    Nat.card {S₂ : Submodule F V // Module.finrank F S₂ = b ∧ Disjoint S₁ S₂} =
      grassCard F (m - a) b * Fintype.card F ^ (b * a) := by
  obtain ⟨e, he⟩ := exists_split_equiv hm S₁ ha
  let fstSub : Submodule F (Vec F a × Vec F (m - a)) := LinearMap.ker (LinearMap.snd F _ _)
  have heq1 : {S₂ : Submodule F V // Module.finrank F S₂ = b ∧ Disjoint S₁ S₂} ≃
      {T : Submodule F (Vec F a × Vec F (m - a)) //
        Module.finrank F T = b ∧ Disjoint fstSub T} :=
    { toFun := fun S => ⟨S.1.map e.toLinearMap,
        (e.ofSubmodules S.1 (S.1.map e.toLinearMap) rfl).finrank_eq.symm.trans S.2.1,
        Submodule.disjoint_def.mpr fun y hy1 hy2 => by
          rcases hy2 with ⟨x, hx, rfl⟩
          have hx1 : x ∈ S₁ := (he x).mpr hy1
          simp [Submodule.disjoint_def.mp S.2.2 x hx1 hx]⟩
      invFun := fun T => ⟨T.1.comap e.toLinearMap, by
          have : T.1.comap e.toLinearMap = T.1.map e.symm.toLinearMap := by ext x; simp
          rw [this]
          exact (e.symm.ofSubmodules T.1 _ rfl).finrank_eq.symm.trans T.2.1,
        Submodule.disjoint_def.mpr fun x hx1 hx2 => e.injective (by
          simpa using Submodule.disjoint_def.mp T.2.2 (e x) ((he x).mp hx1) hx2)⟩
      left_inv := fun S => Subtype.ext (by ext x; simp)
      right_inv := fun T => Subtype.ext (by ext y; simp) }
  rw [Nat.card_congr heq1]
  unfold grassCard
  let sndMap := LinearMap.snd F (Vec F a) (Vec F (m - a))
  let πS : {T : Submodule F (Vec F a × Vec F (m - a)) //
      Module.finrank F T = b ∧ Disjoint fstSub T} →
      {U : Submodule F (Vec F (m - a)) // Module.finrank F U = b} :=
    fun T => ⟨T.1.map sndMap, by
      have hinj : Function.Injective (sndMap.domRestrict T.1) := fun ⟨x, hx⟩ ⟨y, hy⟩ h => by
        apply Subtype.ext
        have : x - y ∈ fstSub := sub_eq_zero.mpr (by simpa [sndMap] using h)
        exact sub_eq_zero.mp (Submodule.disjoint_def.mp T.2.2 _ this (T.1.sub_mem hx hy))
      have : T.1.map sndMap = LinearMap.range (sndMap.domRestrict T.1) := by ext z; simp
      rw [this, LinearMap.finrank_range_of_inj hinj, T.2.1]⟩
  refine card_eq_mul_fiber πS (Fintype.card F ^ (b * a)) fun U => ?_
  have huniq : ∀ (T : {T : Submodule F (Vec F a × Vec F (m - a)) //
      Module.finrank F T = b ∧ Disjoint fstSub T}) {x x' : Vec F a} {y : Vec F (m - a)},
      (x, y) ∈ T.1 → (x', y) ∈ T.1 → x = x' := by
    intro T x x' y hx hx'
    refine sub_eq_zero.mp ?_
    have : (x - x', (0 : Vec F (m - a))) ∈ T.1 := by simpa using T.1.sub_mem hx hx'
    exact (Prod.mk.inj (Submodule.disjoint_def.mp T.2.2 _ rfl this)).1
  have hex : ∀ (T : {T : Submodule F (Vec F a × Vec F (m - a)) //
      Module.finrank F T = b ∧ Disjoint fstSub T}),
      πS T = U → ∀ u : U.1, ∃ x : Vec F a, (x, u.1) ∈ T.1 := fun T hT u => by
    have hmap : T.1.map sndMap = U.1 := congr_arg Subtype.val hT
    have hu : u.1 ∈ T.1.map sndMap := by rw [hmap]; exact u.2
    rcases hu with ⟨⟨x, y⟩, hxy, hy⟩
    change y = u.1 at hy; subst hy; exact ⟨x, hxy⟩
  have heU : {T // πS T = U} ≃ (U.1 →ₗ[F] Vec F a) :=
    { toFun := fun ⟨T, hT⟩ =>
        { toFun := fun u => Classical.choose (hex T hT u)
          map_add' := fun u v => huniq T (Classical.choose_spec (hex T hT (u + v)))
            (by
              have h1 := T.1.add_mem (Classical.choose_spec (hex T hT u))
                (Classical.choose_spec (hex T hT v))
              simpa using h1)
          map_smul' := fun c u => huniq T (Classical.choose_spec (hex T hT (c • u)))
            (by
              have h1 := T.1.smul_mem c (Classical.choose_spec (hex T hT u))
              simpa using h1) }
      invFun := fun f =>
        let graph : U.1 →ₗ[F] Vec F a × Vec F (m - a) :=
          { toFun := fun u => (f u, u.1)
            map_add' := fun _ _ => by simp
            map_smul' := fun _ _ => by simp }
        have hinj : Function.Injective graph := fun _ _ h => Subtype.ext (Prod.mk.inj h).2
        ⟨⟨LinearMap.range graph, (LinearMap.finrank_range_of_inj hinj).trans U.2,
          Submodule.disjoint_def.mpr fun _ h1 h2 => by
            rcases h2 with ⟨u, rfl⟩
            have hu : u = 0 := Subtype.ext h1
            simp [graph, hu]⟩,
          Subtype.ext (by
            ext z; constructor
            · rintro ⟨_, ⟨u, rfl⟩, rfl⟩; exact u.2
            · intro hz; exact ⟨(f ⟨z, hz⟩, z), ⟨⟨z, hz⟩, rfl⟩, rfl⟩)⟩
      left_inv := fun ⟨T, hT⟩ => by
        apply Subtype.ext; apply Subtype.ext; ext ⟨x, y⟩
        have hmap : T.1.map sndMap = U.1 := congr_arg Subtype.val hT
        simp only [LinearMap.mem_range, LinearMap.coe_mk, AddHom.coe_mk, Prod.mk.injEq]
        constructor
        · rintro ⟨u, rfl, rfl⟩; exact Classical.choose_spec (hex T hT u)
        · intro hxy
          have hy : y ∈ U.1 := hmap ▸ ⟨(x, y), hxy, rfl⟩
          exact ⟨⟨y, hy⟩, huniq T (Classical.choose_spec (hex T hT ⟨y, hy⟩)) hxy, rfl⟩
      right_inv := fun f => by
        let graph : U.1 →ₗ[F] Vec F a × Vec F (m - a) :=
          { toFun := fun u => (f u, u.1), map_add' := fun _ _ => by simp,
            map_smul' := fun _ _ => by simp }
        have hinj : Function.Injective graph := fun _ _ h => Subtype.ext (Prod.mk.inj h).2
        let gT : {T // πS T = U} :=
          ⟨⟨LinearMap.range graph, (LinearMap.finrank_range_of_inj hinj).trans U.2,
            Submodule.disjoint_def.mpr fun _ h1 h2 => by
              rcases h2 with ⟨u, rfl⟩; have hu : u = 0 := Subtype.ext h1; simp [graph, hu]⟩,
            Subtype.ext (by ext z; exact ⟨by rintro ⟨_, ⟨u, rfl⟩, rfl⟩; exact u.2,
              fun hz => ⟨(f ⟨z, hz⟩, z), ⟨⟨z, hz⟩, rfl⟩, rfl⟩⟩)⟩
        exact LinearMap.ext fun u => huniq gT.1 (Classical.choose_spec (hex gT.1 gT.2 u)) ⟨u, rfl⟩ }
  let eU : U.1 ≃ₗ[F] Vec F b := LinearEquiv.ofFinrankEq _ _ (by simp [Vec, U.2])
  have heL : (U.1 →ₗ[F] Vec F a) ≃ (Vec F b →ₗ[F] Vec F a) :=
    { toFun := fun f => f.comp eU.symm.toLinearMap
      invFun := fun g => g.comp eU.toLinearMap
      left_inv := fun f => by apply LinearMap.ext; intro x; simp
      right_inv := fun g => by apply LinearMap.ext; intro x; simp }
  rw [Nat.card_congr (heU.trans heL), card_linMap]

/-- Pairs of subspaces `(S_1, S_2)` of `Vec F m` with `dim S_1 = a`, `dim S_2 = b`,
`dim (S_1 inf S_2) = c`. -/
private noncomputable def subPairCard (F : Type) [Field F] [Fintype F] (m a b c : ℕ) : ℕ :=
  Nat.card
    {P : Submodule F (Vec F m) × Submodule F (Vec F m) //
      Module.finrank F P.1 = a ∧ Module.finrank F P.2 = b ∧ Module.finrank F ↥(P.1 ⊓ P.2) = c}

private lemma isPolyNat_subPair (m a b c : ℕ) :
    IsPolyNat fun F _ _ _ => subPairCard F m a b c := by
  by_cases hcond : c ≤ a ∧ c ≤ b ∧ a ≤ m
  · rcases hcond with ⟨hca, hcb, ham⟩
    refine isPolyNat_congr
      (isPolyNat_mul (isPolyNat_mul (isPolyNat_grass m c) (isPolyNat_grass (m - c) (a - c)))
        (isPolyNat_mul (isPolyNat_grass (m - a) (b - c)) (isPolyNat_pow ((b - c) * (a - c)))))
      fun F _ _ _ => ?_
    unfold subPairCard
    symm
    rw [mul_assoc]
    refine card_eq_mul_fiber
      (fun (P : {P : Submodule F (Vec F m) × Submodule F (Vec F m) //
          Module.finrank F P.1 = a ∧ Module.finrank F P.2 = b ∧
            Module.finrank F ↥(P.1 ⊓ P.2) = c}) =>
        (⟨P.1.1 ⊓ P.1.2, P.2.2.2⟩ : {W : Submodule F (Vec F m) // Module.finrank F W = c}))
      (grassCard F (m - c) (a - c) * (grassCard F (m - a) (b - c) *
        Fintype.card F ^ ((b - c) * (a - c))))
      fun W => ?_
    let qMap := W.1.mkQ
    have hqdim : Module.finrank F (Vec F m ⧸ W.1) = m - c := by
      have := Submodule.finrank_quotient_add_finrank W.1
      rw [W.2, finrank_vec] at this; omega
    let eQ : (Vec F m ⧸ W.1) ≃ₗ[F] Vec F (m - c) :=
      LinearEquiv.ofFinrankEq _ _ (by simp [Vec, hqdim])
    let πQ : Vec F m →ₗ[F] Vec F (m - c) := eQ.toLinearMap.comp qMap
    have hsurj : Function.Surjective πQ := eQ.surjective.comp (Submodule.mkQ_surjective W.1)
    have hker : LinearMap.ker πQ = W.1 := by ext x; simp [πQ, qMap]
    have hlat : ∀ (T : Submodule F (Vec F (m - c))),
        Module.finrank F (T.comap πQ) = Module.finrank F T + c := by
      intro T
      have hWle : W.1 ≤ T.comap πQ := by
        rw [← hker]; intro x hx; change πQ x ∈ T; rw [LinearMap.mem_ker.mp hx]; exact T.zero_mem
      let fT : (T.comap πQ) →ₗ[F] T :=
        { toFun := fun x => ⟨πQ x.1, x.2⟩
          map_add' := fun _ _ => Subtype.ext (map_add πQ _ _)
          map_smul' := fun _ _ => Subtype.ext (map_smul πQ _ _) }
      have hfT : Function.Surjective fT := fun ⟨y, hy⟩ => by
        obtain ⟨x, rfl⟩ := hsurj y; exact ⟨⟨x, hy⟩, rfl⟩
      have hkT : Module.finrank F (LinearMap.ker fT) = c := by
        let eK : LinearMap.ker fT ≃ₗ[F] W.1 :=
          { toFun := fun x => ⟨x.1.1, by
              rw [← hker]; exact congr_arg Subtype.val x.2⟩
            invFun := fun w => ⟨⟨w.1, hWle w.2⟩, Subtype.ext (by
              change πQ w.1 = 0; rw [← LinearMap.mem_ker, hker]; exact w.2)⟩
            map_add' := fun _ _ => rfl
            map_smul' := fun _ _ => rfl
            left_inv := fun _ => rfl
            right_inv := fun _ => rfl }
        exact eK.finrank_eq.trans W.2
      have hrk := LinearMap.finrank_range_add_finrank_ker fT
      rw [LinearMap.range_eq_top.mpr hfT, finrank_top, hkT] at hrk
      omega
    have heqQ : {P : {P : Submodule F (Vec F m) × Submodule F (Vec F m) //
        Module.finrank F P.1 = a ∧ Module.finrank F P.2 = b ∧
          Module.finrank F ↥(P.1 ⊓ P.2) = c} //
        (⟨P.1.1 ⊓ P.1.2, P.2.2.2⟩ : {W : Submodule F (Vec F m) // Module.finrank F W = c}) = W} ≃
        {Q : Submodule F (Vec F (m - c)) × Submodule F (Vec F (m - c)) //
          Module.finrank F Q.1 = a - c ∧ Module.finrank F Q.2 = b - c ∧ Disjoint Q.1 Q.2} :=
      { toFun := fun ⟨P, hP⟩ =>
          have hPW : P.1.1 ⊓ P.1.2 = W.1 := congr_arg Subtype.val hP
          have h1 : (P.1.1.map πQ).comap πQ = P.1.1 := by
            rw [Submodule.comap_map_eq, hker, ← hPW, sup_eq_left.mpr inf_le_left]
          have h2 : (P.1.2.map πQ).comap πQ = P.1.2 := by
            rw [Submodule.comap_map_eq, hker, ← hPW, sup_eq_left.mpr inf_le_right]
          ⟨(P.1.1.map πQ, P.1.2.map πQ),
            by dsimp only; have := hlat (P.1.1.map πQ); rw [h1, P.2.1] at this; omega,
            by dsimp only; have := hlat (P.1.2.map πQ); rw [h2, P.2.2.1] at this; omega,
            Submodule.disjoint_def.mpr fun y hy1 hy2 => by
              obtain ⟨x, rfl⟩ := hsurj y
              have hx1 : x ∈ P.1.1 := by rw [← h1]; exact hy1
              have hx2 : x ∈ P.1.2 := by rw [← h2]; exact hy2
              have hxW : x ∈ LinearMap.ker πQ := by rw [hker, ← hPW]; exact ⟨hx1, hx2⟩
              exact hxW⟩
        invFun := fun Q =>
          have hinf : Q.1.1.comap πQ ⊓ Q.1.2.comap πQ = W.1 := by
            ext x; simp only [Submodule.mem_inf, Submodule.mem_comap, ← hker, LinearMap.mem_ker]
            exact ⟨fun ⟨h1, h2⟩ => Submodule.disjoint_def.mp Q.2.2.2 _ h1 h2,
              fun h0 => ⟨h0.symm ▸ Q.1.1.zero_mem, h0.symm ▸ Q.1.2.zero_mem⟩⟩
          ⟨⟨(Q.1.1.comap πQ, Q.1.2.comap πQ),
            by rw [hlat, Q.2.1]; omega, by rw [hlat, Q.2.2.1]; omega, by rw [hinf, W.2]⟩,
            Subtype.ext hinf⟩
        left_inv := fun ⟨P, hP⟩ => Subtype.ext (Subtype.ext (Prod.ext
          (by
            change (P.1.1.map πQ).comap πQ = P.1.1
            have hPW : P.1.1 ⊓ P.1.2 = W.1 := congr_arg Subtype.val hP
            rw [Submodule.comap_map_eq, hker, ← hPW, sup_eq_left.mpr inf_le_left])
          (by
            change (P.1.2.map πQ).comap πQ = P.1.2
            have hPW : P.1.1 ⊓ P.1.2 = W.1 := congr_arg Subtype.val hP
            rw [Submodule.comap_map_eq, hker, ← hPW, sup_eq_left.mpr inf_le_right])))
        right_inv := fun Q => Subtype.ext (Prod.ext
          (Submodule.map_comap_eq_of_surjective hsurj Q.1.1)
          (Submodule.map_comap_eq_of_surjective hsurj Q.1.2)) }
    rw [Nat.card_congr heqQ]
    refine card_eq_mul_fiber
      (fun (Q : {Q : Submodule F (Vec F (m - c)) × Submodule F (Vec F (m - c)) //
          Module.finrank F Q.1 = a - c ∧ Module.finrank F Q.2 = b - c ∧ Disjoint Q.1 Q.2}) =>
        (⟨Q.1.1, Q.2.1⟩ : {U : Submodule F (Vec F (m - c)) // Module.finrank F U = a - c}))
      (grassCard F (m - a) (b - c) * Fintype.card F ^ ((b - c) * (a - c)))
      fun Q₁ => ?_
    have heq2 : {Q : {Q : Submodule F (Vec F (m - c)) × Submodule F (Vec F (m - c)) //
        Module.finrank F Q.1 = a - c ∧ Module.finrank F Q.2 = b - c ∧ Disjoint Q.1 Q.2} //
        (⟨Q.1.1, Q.2.1⟩ : {U : Submodule F (Vec F (m - c)) // Module.finrank F U = a - c}) = Q₁} ≃
        {Q₂ : Submodule F (Vec F (m - c)) //
          Module.finrank F Q₂ = b - c ∧ Disjoint Q₁.1 Q₂} :=
      { toFun := fun ⟨Q, hQ⟩ =>
          ⟨Q.1.2, Q.2.2.1, (congr_arg Subtype.val hQ) ▸ Q.2.2.2⟩
        invFun := fun Q₂ => ⟨⟨(Q₁.1, Q₂.1), Q₁.2, Q₂.2.1, Q₂.2.2⟩, rfl⟩
        left_inv := fun ⟨⟨⟨U₁, U₂⟩, h1, h2, hd⟩, hQ⟩ => by
          have : U₁ = Q₁.1 := congr_arg Subtype.val hQ
          subst this; rfl
        right_inv := fun _ => rfl }
    rw [Nat.card_congr heq2,
      card_disjoint_sub F (finrank_vec F _ : Module.finrank F (Vec F (m - c)) = m - c)
        Q₁.1 Q₁.2 (b - c),
      show m - c - (a - c) = m - a by omega]
  · refine isPolyNat_congr (isPolyNat_const 0) fun F _ _ _ => ?_
    unfold subPairCard
    have : IsEmpty {P : Submodule F (Vec F m) × Submodule F (Vec F m) //
        Module.finrank F P.1 = a ∧ Module.finrank F P.2 = b ∧
          Module.finrank F ↥(P.1 ⊓ P.2) = c} :=
      ⟨fun ⟨⟨S₁, S₂⟩, h1, h2, hc⟩ => hcond
        ⟨by rw [← hc, ← h1]; exact Submodule.finrank_mono inf_le_left,
         by rw [← hc, ← h2]; exact Submodule.finrank_mono inf_le_right,
         by rw [← h1]; simpa [Vec] using Submodule.finrank_le S₁⟩⟩
    exact Nat.card_of_isEmpty.symm

/-- Four-fold internal direct sum decompositions of `Vec F r` of dimensions `(m 0, m 1, m 2,
  m 3)`. -/
private noncomputable def dsum4Card (F : Type) [Field F] [Fintype F] (r : ℕ) (m : Fin 4 → ℕ) : ℕ :=
  Nat.card
    {E : Fin 4 → Submodule F (Vec F r) //
      (∀ i, Module.finrank F (E i) = m i) ∧
      Disjoint (E 0) (E 1) ∧ Disjoint (E 0 ⊔ E 1) (E 2) ∧
      Disjoint (E 0 ⊔ E 1 ⊔ E 2) (E 3) ∧ E 0 ⊔ E 1 ⊔ E 2 ⊔ E 3 = ⊤}

private lemma isPolyNat_dsum4 (r : ℕ) (m : Fin 4 → ℕ) :
    IsPolyNat fun F _ _ _ => dsum4Card F r m := by
  by_cases hsum : m 0 + m 1 + m 2 + m 3 = r
  · let c1 := fun (F : Type) [Field F] [Fintype F] (_ : (2 : F) ≠ 0) =>
      grassCard F (r - m 0) (m 1) * Fintype.card F ^ (m 1 * m 0)
    let c2 := fun (F : Type) [Field F] [Fintype F] (_ : (2 : F) ≠ 0) =>
      grassCard F (r - (m 0 + m 1)) (m 2) * Fintype.card F ^ (m 2 * (m 0 + m 1))
    let c3 := fun (F : Type) [Field F] [Fintype F] (_ : (2 : F) ≠ 0) =>
      grassCard F (r - (m 0 + m 1 + m 2)) (m 3) * Fintype.card F ^ (m 3 * (m 0 + m 1 + m 2))
    have hp : IsPolyNat fun F _ _ h2 =>
        grassCard F r (m 0) * (c1 F h2 * (c2 F h2 * c3 F h2)) :=
      isPolyNat_mul (isPolyNat_grass r (m 0))
        (isPolyNat_mul (isPolyNat_mul (isPolyNat_grass _ _) (isPolyNat_pow _))
          (isPolyNat_mul (isPolyNat_mul (isPolyNat_grass _ _) (isPolyNat_pow _))
            (isPolyNat_mul (isPolyNat_grass _ _) (isPolyNat_pow _))))
    refine isPolyNat_congr hp fun F _ _ h2 => ?_
    have hr : Module.finrank F (Vec F r) = r := by simp [Vec]
    have htop : ∀ E : Fin 4 → Submodule F (Vec F r),
        (∀ i, Module.finrank F (E i) = m i) →
        Disjoint (E 0) (E 1) → Disjoint (E 0 ⊔ E 1) (E 2) →
        Disjoint (E 0 ⊔ E 1 ⊔ E 2) (E 3) → E 0 ⊔ E 1 ⊔ E 2 ⊔ E 3 = ⊤ := by
      intro E hm d1 d2 d3
      have f01 : Module.finrank F ↥(E 0 ⊔ E 1) = m 0 + m 1 := by
        have := Submodule.finrank_sup_add_finrank_inf_eq (E 0) (E 1)
        rw [d1.eq_bot, finrank_bot, add_zero, hm 0, hm 1] at this; exact this
      have f012 : Module.finrank F ↥(E 0 ⊔ E 1 ⊔ E 2) = m 0 + m 1 + m 2 := by
        have := Submodule.finrank_sup_add_finrank_inf_eq (E 0 ⊔ E 1) (E 2)
        rw [d2.eq_bot, finrank_bot, add_zero, f01, hm 2] at this; exact this
      have f0123 : Module.finrank F ↥(E 0 ⊔ E 1 ⊔ E 2 ⊔ E 3) = r := by
        have := Submodule.finrank_sup_add_finrank_inf_eq (E 0 ⊔ E 1 ⊔ E 2) (E 3)
        rw [d3.eq_bot, finrank_bot, add_zero, f012, hm 3, hsum] at this; exact this
      exact Submodule.eq_top_of_finrank_eq (f0123.trans hr.symm)
    unfold dsum4Card; symm
    refine card_eq_mul_fiber
      (fun (E : {E : Fin 4 → Submodule F (Vec F r) //
          (∀ i, Module.finrank F (E i) = m i) ∧ Disjoint (E 0) (E 1) ∧
          Disjoint (E 0 ⊔ E 1) (E 2) ∧ Disjoint (E 0 ⊔ E 1 ⊔ E 2) (E 3) ∧
          E 0 ⊔ E 1 ⊔ E 2 ⊔ E 3 = ⊤}) =>
        (⟨E.1 0, E.2.1 0⟩ : {S : Submodule F (Vec F r) // Module.finrank F S = m 0}))
      (c1 F h2 * (c2 F h2 * c3 F h2)) fun E0 => ?_
    let T1 := {P : Submodule F (Vec F r) × Submodule F (Vec F r) × Submodule F (Vec F r) //
      Module.finrank F P.1 = m 1 ∧ Disjoint E0.1 P.1 ∧
      Module.finrank F P.2.1 = m 2 ∧ Disjoint (E0.1 ⊔ P.1) P.2.1 ∧
      Module.finrank F P.2.2 = m 3 ∧ Disjoint (E0.1 ⊔ P.1 ⊔ P.2.1) P.2.2}
    have e1 : {E : {E : Fin 4 → Submodule F (Vec F r) //
        (∀ i, Module.finrank F (E i) = m i) ∧ Disjoint (E 0) (E 1) ∧
        Disjoint (E 0 ⊔ E 1) (E 2) ∧ Disjoint (E 0 ⊔ E 1 ⊔ E 2) (E 3) ∧
        E 0 ⊔ E 1 ⊔ E 2 ⊔ E 3 = ⊤} //
        (⟨E.1 0, E.2.1 0⟩ : {S : Submodule F (Vec F r) // Module.finrank F S = m 0}) = E0} ≃ T1 :=
      { toFun := fun ⟨E, hE⟩ =>
          have h0 : E.1 0 = E0.1 := congr_arg Subtype.val hE
          ⟨(E.1 1, E.1 2, E.1 3), E.2.1 1, h0 ▸ E.2.2.1, E.2.1 2, h0 ▸ E.2.2.2.1,
            E.2.1 3, h0 ▸ E.2.2.2.2.1⟩
        invFun := fun P =>
          let E : Fin 4 → Submodule F (Vec F r) := ![E0.1, P.1.1, P.1.2.1, P.1.2.2]
          have hm : ∀ i, Module.finrank F (E i) = m i := fun i => by
            fin_cases i; exacts [E0.2, P.2.1, P.2.2.2.1, P.2.2.2.2.2.1]
          ⟨⟨E, hm, P.2.2.1, P.2.2.2.2.1, P.2.2.2.2.2.2,
            htop E hm P.2.2.1 P.2.2.2.2.1 P.2.2.2.2.2.2⟩, rfl⟩
        left_inv := fun ⟨E, hE⟩ => Subtype.ext (Subtype.ext (funext fun i => by
          fin_cases i; exacts [congr_arg Subtype.val hE.symm, rfl, rfl, rfl]))
        right_inv := fun _ => rfl }
    rw [Nat.card_congr e1,
      show c1 F h2 = Nat.card {S : Submodule F (Vec F r) //
        Module.finrank F S = m 1 ∧ Disjoint E0.1 S} from
        (card_disjoint_sub F hr E0.1 E0.2 (m 1)).symm]
    refine card_eq_mul_fiber
      (fun P : T1 => (⟨P.1.1, P.2.1, P.2.2.1⟩ :
        {S : Submodule F (Vec F r) // Module.finrank F S = m 1 ∧ Disjoint E0.1 S}))
      (c2 F h2 * c3 F h2) fun E1 => ?_
    have f01 : Module.finrank F ↥(E0.1 ⊔ E1.1) = m 0 + m 1 := by
      have := Submodule.finrank_sup_add_finrank_inf_eq E0.1 E1.1
      rw [E1.2.2.eq_bot, finrank_bot, add_zero, E0.2, E1.2.1] at this; exact this
    let T2 := {P : Submodule F (Vec F r) × Submodule F (Vec F r) //
      Module.finrank F P.1 = m 2 ∧ Disjoint (E0.1 ⊔ E1.1) P.1 ∧
      Module.finrank F P.2 = m 3 ∧ Disjoint (E0.1 ⊔ E1.1 ⊔ P.1) P.2}
    have e2 : {P : T1 // (⟨P.1.1, P.2.1, P.2.2.1⟩ :
        {S : Submodule F (Vec F r) // Module.finrank F S = m 1 ∧ Disjoint E0.1 S}) = E1} ≃ T2 :=
      { toFun := fun ⟨P, hP⟩ =>
          have h1 : P.1.1 = E1.1 := congr_arg Subtype.val hP
          ⟨P.1.2, P.2.2.2.1, h1 ▸ P.2.2.2.2.1, P.2.2.2.2.2.1, h1 ▸ P.2.2.2.2.2.2⟩
        invFun := fun Q =>
          ⟨⟨(E1.1, Q.1), E1.2.1, E1.2.2, Q.2.1, Q.2.2.1, Q.2.2.2.1, Q.2.2.2.2⟩, rfl⟩
        left_inv := fun ⟨⟨⟨U1, U2, U3⟩, _⟩, hP⟩ => by
          have : U1 = E1.1 := congr_arg Subtype.val hP; subst this; rfl
        right_inv := fun _ => rfl }
    rw [Nat.card_congr e2,
      show c2 F h2 = Nat.card {S : Submodule F (Vec F r) //
        Module.finrank F S = m 2 ∧ Disjoint (E0.1 ⊔ E1.1) S} from
        (card_disjoint_sub F hr (E0.1 ⊔ E1.1) f01 (m 2)).symm]
    refine card_eq_mul_fiber
      (fun Q : T2 => (⟨Q.1.1, Q.2.1, Q.2.2.1⟩ :
        {S : Submodule F (Vec F r) // Module.finrank F S = m 2 ∧ Disjoint (E0.1 ⊔ E1.1) S}))
      (c3 F h2) fun E2 => ?_
    have f012 : Module.finrank F ↥(E0.1 ⊔ E1.1 ⊔ E2.1) = m 0 + m 1 + m 2 := by
      have := Submodule.finrank_sup_add_finrank_inf_eq (E0.1 ⊔ E1.1) E2.1
      rw [E2.2.2.eq_bot, finrank_bot, add_zero, f01, E2.2.1] at this; exact this
    have e3 : {Q : T2 // (⟨Q.1.1, Q.2.1, Q.2.2.1⟩ :
        {S : Submodule F (Vec F r) //
          Module.finrank F S = m 2 ∧ Disjoint (E0.1 ⊔ E1.1) S}) = E2} ≃
        {S : Submodule F (Vec F r) //
          Module.finrank F S = m 3 ∧ Disjoint (E0.1 ⊔ E1.1 ⊔ E2.1) S} :=
      { toFun := fun ⟨Q, hQ⟩ =>
          have h2' : Q.1.1 = E2.1 := congr_arg Subtype.val hQ
          ⟨Q.1.2, Q.2.2.2.1, h2' ▸ Q.2.2.2.2⟩
        invFun := fun E3 => ⟨⟨(E2.1, E3.1), E2.2.1, E2.2.2, E3.2.1, E3.2.2⟩, rfl⟩
        left_inv := fun ⟨⟨⟨U2, U3⟩, _⟩, hQ⟩ => by
          have : U2 = E2.1 := congr_arg Subtype.val hQ; subst this; rfl
        right_inv := fun _ => rfl }
    rw [Nat.card_congr e3, card_disjoint_sub F hr (E0.1 ⊔ E1.1 ⊔ E2.1) f012 (m 3)]
  · refine isPolyNat_congr (isPolyNat_const 0) fun F _ _ _ => ?_
    unfold dsum4Card
    have : IsEmpty {E : Fin 4 → Submodule F (Vec F r) //
        (∀ i, Module.finrank F (E i) = m i) ∧ Disjoint (E 0) (E 1) ∧
        Disjoint (E 0 ⊔ E 1) (E 2) ∧ Disjoint (E 0 ⊔ E 1 ⊔ E 2) (E 3) ∧
        E 0 ⊔ E 1 ⊔ E 2 ⊔ E 3 = ⊤} :=
      ⟨fun ⟨E, hm, d1, d2, d3, htop⟩ => hsum (by
        have f1 := Submodule.finrank_sup_add_finrank_inf_eq (E 0) (E 1)
        have f2 := Submodule.finrank_sup_add_finrank_inf_eq (E 0 ⊔ E 1) (E 2)
        have f3 := Submodule.finrank_sup_add_finrank_inf_eq (E 0 ⊔ E 1 ⊔ E 2) (E 3)
        rw [d1.eq_bot, finrank_bot, add_zero, hm 0, hm 1] at f1
        rw [d2.eq_bot, finrank_bot, add_zero, f1, hm 2] at f2
        rw [d3.eq_bot, finrank_bot, add_zero, f2, hm 3, htop, finrank_top] at f3
        simpa [Vec] using f3.symm)⟩
    exact Nat.card_of_isEmpty.symm

/-- Subspace inclusion-exclusion by strong induction: if `sum_{k <= n} qBinom(n, k) * h(k)` is
polynomial for all `n`, then `h(n)` is polynomial for all `n`. -/
private lemma isPolyNat_of_binomial_sum
    (g h : ℕ → ∀ (F : Type) [Field F] [Fintype F], (2 : F) ≠ 0 → ℕ)
    (hg : ∀ n, IsPolyNat (g n))
    (hsum : ∀ (n : ℕ) (F : Type) [Field F] [Fintype F] (h2 : (2 : F) ≠ 0),
      g n F h2 = ∑ k ∈ Finset.range (n + 1), grassCard F n k * h k F h2) :
    ∀ n, IsPolyNat (h n) := by
  intro n
  induction n using Nat.strong_induction_on with
  | h n ih =>
      have hsub : IsPoly fun F _ _ h2 =>
          (g n F h2 : ℤ) -
            ∑ k ∈ Finset.range n, (grassCard F n k : ℤ) * (h k F h2 : ℤ) :=
        isPoly_sub (hg n) (isPoly_sum (Finset.range n) fun k hk =>
          isPoly_mul (isPolyNat_grass n k) (ih k (Finset.mem_range.mp hk)))
      rcases hsub with ⟨P, hP⟩
      refine ⟨P, fun F _ _ h2 => ?_⟩
      have hs := hsum n F h2
      rw [Finset.sum_range_succ] at hs
      have hnn : grassCard F n n = 1 := by
        classical
        unfold grassCard
        have : Unique {S : Submodule F (Vec F n) // Module.finrank F S = n} :=
          { default := ⟨⊤, by simp [Vec]⟩
            uniq := fun S => Subtype.ext (Submodule.eq_top_of_finrank_eq (by rw [S.2,
              finrank_vec])) }
        exact Nat.card_unique
      rw [hnn, one_mul] at hs
      have hsZ : (g n F h2 : ℤ) =
          (∑ k ∈ Finset.range n, (grassCard F n k : ℤ) * (h k F h2 : ℤ)) + (h n F h2 : ℤ) := by
        exact_mod_cast hs
      rw [← hP F h2]; linarith

private lemma card_fin4_lin (F : Type) [Field F] [Fintype F] (a b : ℕ) :
    Nat.card (Fin 4 → (Vec F a →ₗ[F] Vec F b)) = Fintype.card F ^ (4 * b * a) := by
  cases nonempty_fintype (Vec F a →ₗ[F] Vec F b)
  rw [Nat.card_eq_fintype_card, Fintype.card_fun, Fintype.card_fin,
    ← Nat.card_eq_fintype_card, card_linMap, ← pow_mul]
  congr 1; ring

private lemma ncard_eq_zero_iff {α : Type*} [Finite α] : Nat.card α = 0 ↔ IsEmpty α := by
  cases nonempty_fintype α; rw [Nat.card_eq_fintype_card, Fintype.card_eq_zero_iff]

/-! ### Nilpotent Endomorphisms, Generalized `{0, -1, 1}` Decomposition, and Matrix Pairs -/

private noncomputable def nilNullCard (F : Type) [Field F] [Fintype F] (m ν : ℕ) : ℕ :=
  Nat.card
    {N : Module.End F (Vec F m) // N ^ m = 0 ∧ Module.finrank F (LinearMap.ker N) = ν}

private lemma pow_zero_of_le {F : Type} [Field F] {V : Type*} [AddCommGroup V] [Module F V]
    [FiniteDimensional F V] (f : Module.End F V) {k : ℕ} (hk : f ^ k = 0) :
    f ^ Module.finrank F V = 0 := by
  by_contra hne
  have hchain : ∀ j ≤ Module.finrank F V,
      Module.finrank F (LinearMap.range (f ^ j)) + j ≤ Module.finrank F V := by
    intro j
    induction j with
    | zero => intro _; simpa using Submodule.finrank_le (LinearMap.range (f ^ 0))
    | succ j ih =>
        intro hj
        have hprev := ih (Nat.le_of_succ_le hj)
        have hle : LinearMap.range (f ^ (j + 1)) ≤ LinearMap.range (f ^ j) := by
          rintro _ ⟨v, rfl⟩; exact ⟨f v, by rw [pow_succ, Module.End.mul_apply]⟩
        have hlt : LinearMap.range (f ^ (j + 1)) < LinearMap.range (f ^ j) := by
          refine lt_of_le_of_ne hle fun heq => hne ?_
          have hstab : ∀ t : ℕ, LinearMap.range (f ^ (j + t)) = LinearMap.range (f ^ j) := by
            intro t; induction t with
            | zero => simp
            | succ t iht =>
                calc LinearMap.range (f ^ (j + (t + 1)))
                    = (LinearMap.range (f ^ (j + 1))).map (f ^ t) := by
                        rw [show j + (t + 1) = t + (j + 1) by omega, pow_add]
                        exact LinearMap.range_comp (f ^ (j + 1)) (f ^ t)
                  _ = (LinearMap.range (f ^ j)).map (f ^ t) := by rw [heq]
                  _ = LinearMap.range (f ^ (j + t)) := by
                        rw [show j + t = t + j by omega, pow_add]
                        exact (LinearMap.range_comp (f ^ j) (f ^ t)).symm
                  _ = LinearMap.range (f ^ j) := iht
          have hbot : LinearMap.range (f ^ j) = ⊥ := by
            rcases le_total j k with hjk | hkj
            · have := hstab (k - j)
              rw [Nat.add_sub_cancel' hjk, hk, LinearMap.range_zero] at this
              exact this.symm
            · have : f ^ j = 0 := by
                rw [← Nat.add_sub_cancel' hkj, pow_add, hk, zero_mul]
              rw [this, LinearMap.range_zero]
          have hfj : f ^ j = 0 := LinearMap.range_eq_bot.mp hbot
          rw [← Nat.add_sub_cancel' (Nat.le_of_succ_le hj), pow_add, hfj, zero_mul]
        have := Submodule.finrank_lt_finrank_of_lt hlt
        omega
  have h1 := hchain (Module.finrank F V) le_rfl
  have h0 : Module.finrank F (LinearMap.range (f ^ Module.finrank F V)) = 0 := by omega
  exact hne (LinearMap.range_eq_bot.mp (Submodule.finrank_eq_zero.mp h0))

private lemma isPolyNat_nilNull : ∀ m ν : ℕ, IsPolyNat fun F _ _ _ => nilNullCard F m ν := by
  intro m
  induction m using Nat.strong_induction_on with
  | h m ih =>
      intro ν
      by_cases hm0 : m = 0
      · subst hm0
        by_cases hν : ν = 0
        · subst hν
          refine isPolyNat_congr (isPolyNat_const 1) fun F _ _ _ => ?_
          classical
          unfold nilNullCard; symm
          have : Unique {N : Module.End F (Vec F 0) //
              N ^ 0 = 0 ∧ Module.finrank F (LinearMap.ker N) = 0} :=
            { default := ⟨0, Subsingleton.elim _ _, by rw [LinearMap.ker_zero, finrank_top,
              finrank_vec]⟩
              uniq := fun N => Subtype.ext (Subsingleton.elim _ _) }
          exact Nat.card_unique
        · refine isPolyNat_congr (isPolyNat_const 0) fun F _ _ _ => ?_
          classical
          unfold nilNullCard; symm; rw [ncard_eq_zero_iff]
          refine ⟨fun N => hν ?_⟩
          have := finrank_sub_le (LinearMap.ker N.1); rw [N.2.2] at this; omega
      · by_cases hν0 : ν = 0 ∨ m < ν
        · refine isPolyNat_congr (isPolyNat_const 0) fun F _ _ _ => ?_
          classical
          unfold nilNullCard; symm; rw [ncard_eq_zero_iff]
          refine ⟨fun ⟨N, hNm, hk⟩ => ?_⟩
          rcases hν0 with rfl | hlt
          · have hinj : Function.Injective N :=
              LinearMap.ker_eq_bot.mp (Submodule.finrank_eq_zero.mp hk)
            have hinjm : Function.Injective (N ^ m) := by
              have : ⇑(N ^ m) = (⇑N)^[m] := Module.End.coe_pow N m
              rw [this]; exact hinj.iterate m
            let i0 : Fin m := ⟨0, Nat.pos_of_ne_zero hm0⟩
            have h0v : (Pi.single i0 (1 : F) : Vec F m) = 0 := hinjm (by simp [hNm])
            have h10 : (1 : F) = 0 := by simpa [i0] using congr_fun h0v i0
            exact one_ne_zero h10
          · have := Submodule.finrank_le (LinearMap.ker N)
            rw [finrank_vec, hk] at this; omega
        · have hν1 : 1 ≤ ν ∧ ν ≤ m := by omega
          by_cases hνm : ν = m
          · subst hνm
            refine isPolyNat_congr (isPolyNat_const 1) fun F _ _ _ => ?_
            classical
            unfold nilNullCard; symm
            have : Unique {N : Module.End F (Vec F ν) //
                N ^ ν = 0 ∧ Module.finrank F (LinearMap.ker N) = ν} :=
              { default := ⟨0, zero_pow hm0, by rw [LinearMap.ker_zero, finrank_top, finrank_vec]⟩
                uniq := fun ⟨N, _, hk⟩ => Subtype.ext (LinearMap.ker_eq_top.mp
                  (Submodule.eq_top_of_finrank_eq (by rw [hk, finrank_vec]))) }
            exact Nat.card_unique
          · have hlt : m - ν < m := by omega
            let q := m - ν
            have hpoly : IsPolyNat fun F _ _ h2 =>
                grassCard F m ν *
                  ∑ μ ∈ Finset.range (q + 1),
                    nilNullCard F q μ *
                      (injCard F μ ν * Fintype.card F ^ ((q - μ) * ν)) :=
              isPolyNat_mul (isPolyNat_grass m ν)
                (isPolyNat_sum (Finset.range (q + 1)) fun μ _ =>
                  isPolyNat_mul (ih q hlt μ)
                    (isPolyNat_mul (isPolyNat_inj μ ν) (isPolyNat_pow ((q - μ) * ν))))
            refine isPolyNat_congr hpoly fun F _ _ _ => ?_
            classical
            unfold nilNullCard; symm
            refine card_eq_mul_fiber (fun N => ⟨LinearMap.ker N.1, N.2.2⟩) _ fun K => ?_
            obtain ⟨e, he⟩ := exists_split_equiv (finrank_vec F _ : Module.finrank F (Vec F m) = m)
              K.1 K.2
            let Ptype := {P : Module.End F (Vec F q) × (Vec F q →ₗ[F] Vec F ν) //
              P.1 ^ q = 0 ∧ ∀ y : Vec F q, P.1 y = 0 → P.2 y = 0 → y = 0}
            have heN : {N : {N : Module.End F (Vec F m) //
                N ^ m = 0 ∧ Module.finrank F (LinearMap.ker N) = ν} //
                (⟨LinearMap.ker N.1, N.2.2⟩ :
                  {S : Submodule F (Vec F m) // Module.finrank F S = ν}) = K} ≃ Ptype :=
              { toFun := fun ⟨N, hN⟩ =>
                  let M : Module.End F (Vec F ν × Vec F q) :=
                    e.toLinearMap.comp (N.1.comp e.symm.toLinearMap)
                  have hMK : ∀ x : Vec F ν, M (x, 0) = 0 := fun x => by
                    have hx : e.symm (x, 0) ∈ LinearMap.ker N.1 := by
                      have hNK : LinearMap.ker N.1 = K.1 := congr_arg Subtype.val hN
                      rw [hNK, he]; simp
                    simp [M, LinearMap.mem_ker.mp hx]
                  let B : Module.End F (Vec F q) :=
                    (LinearMap.snd F _ _).comp (M.comp (LinearMap.inr F _ _))
                  let α : Vec F q →ₗ[F] Vec F ν :=
                    (LinearMap.fst F _ _).comp (M.comp (LinearMap.inr F _ _))
                  have hpow : ∀ t (y : Vec F q), ((M ^ t) (0, y)).2 = (B ^ t) y := by
                    intro t; induction t with
                    | zero => intro y; rfl
                    | succ t iht =>
                        intro y
                        rw [pow_succ', Module.End.mul_apply,
                          show (M ^ t) (0, y) = (((M ^ t) (0, y)).1, 0) + (0, ((M ^ t) (0, y)).2) by
                            ext <;> simp,
                          map_add, hMK, zero_add, iht, pow_succ', Module.End.mul_apply]
                        rfl
                  have hBm : B ^ m = 0 := LinearMap.ext fun y => by
                    have hMm : M ^ m = 0 := by
                      have : ∀ t, M ^ t = e.toLinearMap.comp ((N.1 ^ t).comp e.symm.toLinearMap) :=
                        by
                        intro t; induction t with
                        | zero => apply LinearMap.ext; intro z; simp
                        | succ t iht =>
                            apply LinearMap.ext; intro z; simp [pow_succ', Module.End.mul_apply,
                              iht, M]
                      rw [this m, N.2.1]; simp
                    simpa [hMm] using (hpow m y).symm
                  ⟨(B, α), by simpa [finrank_vec] using pow_zero_of_le B hBm, fun y hBy hαy => by
                    have hMy : M (0, y) = 0 := Prod.ext hαy hBy
                    have hker : e.symm (0, y) ∈ K.1 := by
                      rw [← congr_arg Subtype.val hN, LinearMap.mem_ker]
                      exact e.injective (by simpa [M] using hMy)
                    simpa using (he (e.symm (0, y))).mp hker⟩
                invFun := fun ⟨⟨B, α⟩, hBq, hinj⟩ =>
                  let M : Module.End F (Vec F ν × Vec F q) :=
                    { toFun := fun z => (α z.2, B z.2)
                      map_add' := fun _ _ => by simp
                      map_smul' := fun _ _ => by simp }
                  have hpow : ∀ t (z : Vec F ν × Vec F q),
                      (M ^ (t + 1)) z = (α ((B ^ t) z.2), (B ^ (t + 1)) z.2) := by
                    intro t; induction t with
                    | zero => intro z; simp [M]
                    | succ t iht =>
                        intro z; rw [pow_succ, Module.End.mul_apply, iht]
                        simp [M, pow_succ, Module.End.mul_apply]
                  have hMm : M ^ m = 0 := by
                    have hq1 : q + 1 ≤ m := by omega
                    have hMq1 : M ^ (q + 1) = 0 := LinearMap.ext fun z => by
                      rw [hpow q z, hBq, pow_succ, hBq]; simp
                    rw [← Nat.add_sub_cancel' hq1, pow_add, hMq1, zero_mul]
                  let N : Module.End F (Vec F m) :=
                    e.symm.toLinearMap.comp (M.comp e.toLinearMap)
                  have hNm : N ^ m = 0 := by
                    have : ∀ t, N ^ t = e.symm.toLinearMap.comp ((M ^ t).comp e.toLinearMap) := by
                      intro t; induction t with
                      | zero => apply LinearMap.ext; intro z; simp
                      | succ t iht => apply LinearMap.ext; intro z; simp [pow_succ',
                        Module.End.mul_apply, iht, N]
                    rw [this m, hMm]; simp
                  have hker : LinearMap.ker N = K.1 := by
                    ext v; rw [LinearMap.mem_ker, he]
                    simp only [N, M, LinearMap.coe_comp, LinearEquiv.coe_coe, Function.comp_apply,
                      LinearMap.coe_mk, AddHom.coe_mk, EmbeddingLike.map_eq_zero_iff,
                        Prod.mk_eq_zero]
                    exact ⟨fun ⟨h1, h2⟩ => hinj _ h2 h1, fun h0 => by simp [h0]⟩
                  ⟨⟨N, hNm, hker ▸ K.2⟩, Subtype.ext hker⟩
                left_inv := fun ⟨N, hN⟩ => by
                  apply Subtype.ext; apply Subtype.ext; apply LinearMap.ext; intro v
                  apply e.injective
                  have h1 : (e v) = ((e v).1, 0) + (0, (e v).2) := by ext <;> simp
                  have h0 : N.1 (e.symm ((e v).1, 0)) = 0 := by
                    have hNK : LinearMap.ker N.1 = K.1 := congr_arg Subtype.val hN
                    rw [← LinearMap.mem_ker, hNK, he]; simp
                  simp only [LinearMap.coe_comp, LinearEquiv.coe_coe, Function.comp_apply,
                    LinearEquiv.apply_symm_apply]
                  conv_rhs => rw [← e.symm_apply_apply v, h1, map_add, map_add, h0, zero_add]
                  ext <;> simp
                right_inv := fun ⟨⟨B, α⟩, _, _⟩ => by
                  refine Subtype.ext (Prod.ext (LinearMap.ext fun y => ?_)
                    (LinearMap.ext fun y => ?_))
                  · dsimp only
                    change (e (e.symm (α (e (e.symm (0, y))).2, B (e (e.symm (0, y))).2))).2 = B y
                    rw [e.apply_symm_apply, e.apply_symm_apply]
                  · dsimp only
                    change (e (e.symm (α (e (e.symm (0, y))).2, B (e (e.symm (0, y))).2))).1 = α y
                    rw [e.apply_symm_apply, e.apply_symm_apply] }
            rw [Nat.card_congr heN,
              card_eq_sum_fiber (fun P : Ptype => Module.finrank F (LinearMap.ker P.1.1))
                (Finset.range (q + 1)) (fun P => Finset.mem_range.mpr
                  (Nat.lt_succ_of_le (finrank_sub_le (LinearMap.ker P.1.1))))]
            refine Finset.sum_congr rfl fun μ hμ => ?_
            refine card_eq_mul_fiber
              (fun P : {P : Ptype // Module.finrank F (LinearMap.ker P.1.1) = μ} =>
                (⟨P.1.1.1, P.1.2.1, P.2⟩ :
                  {B : Module.End F (Vec F q) // B ^ q = 0 ∧ Module.finrank F (LinearMap.ker B) =
                    μ}))
              (injCard F μ ν * Fintype.card F ^ ((q - μ) * ν)) fun B => ?_
            obtain ⟨eB, heB⟩ := exists_split_equiv (finrank_vec F _ : Module.finrank F (Vec F q) =
              q)
              (LinearMap.ker B.1) B.2.2
            have heα : {P : {P : Ptype // Module.finrank F (LinearMap.ker P.1.1) = μ} //
                (⟨P.1.1.1, P.1.2.1, P.2⟩ :
                  {B : Module.End F (Vec F q) //
                    B ^ q = 0 ∧ Module.finrank F (LinearMap.ker B) = μ}) = B} ≃
                {g : Vec F μ →ₗ[F] Vec F ν // Function.Injective g} ×
                  (Vec F (q - μ) →ₗ[F] Vec F ν) :=
              { toFun := fun ⟨P, hP⟩ =>
                  have hPB : P.1.1.1 = B.1 := congr_arg Subtype.val hP
                  let α0 := P.1.1.2.comp eB.symm.toLinearMap
                  (⟨α0.comp (LinearMap.inl F _ _), fun u v huv => sub_eq_zero.mp (by
                      have hker : B.1 (eB.symm (u - v, 0)) = 0 := by
                        rw [← LinearMap.mem_ker, heB]; simp
                      have hα : P.1.1.2 (eB.symm (u - v, 0)) = 0 := by
                        have : P.1.1.2 (eB.symm (u, 0)) = P.1.1.2 (eB.symm (v, 0)) := huv
                        have hsub : (u - v, (0 : Vec F (q - μ))) = (u, 0) - (v, 0) :=
                          by ext <;> simp
                        rw [hsub, map_sub, map_sub, sub_eq_zero]; exact this
                      have := P.1.2.2 _ (hPB.symm ▸ hker) hα
                      simpa using congr_arg (Prod.fst ∘ eB) this)⟩,
                    α0.comp (LinearMap.inr F _ _))
                invFun := fun ⟨g, h⟩ =>
                  let α : Vec F q →ₗ[F] Vec F ν := (g.1.coprod h).comp eB.toLinearMap
                  ⟨⟨⟨(B.1, α), B.2.1, fun y hBy hαy => eB.injective (by
                      have hy2 : (eB y).2 = 0 := (heB y).mp hBy
                      have hy1 : (eB y).1 = 0 := g.2 (by simpa [α, hy2] using hαy)
                      exact Prod.ext (by simpa using hy1) (by simpa using hy2))⟩, B.2.2⟩, rfl⟩
                left_inv := fun ⟨⟨⟨⟨B', α⟩, h1, h2⟩, h3⟩, hP⟩ => by
                  have hBB : B' = B.1 := congr_arg Subtype.val hP; subst hBB
                  refine Subtype.ext (Subtype.ext (Subtype.ext (Prod.ext rfl (LinearMap.ext fun y
                    => ?_))))
                  change α (eB.symm ((eB y).1, 0)) + α (eB.symm (0, (eB y).2)) = α y
                  have hp : ((eB y).1, (0 : Vec F (q - μ))) + (0, (eB y).2) = eB y :=
                    by ext <;> simp
                  rw [← map_add, ← map_add, hp, eB.symm_apply_apply]
                right_inv := fun ⟨_, _⟩ =>
                  Prod.ext (Subtype.ext (LinearMap.ext fun _ => by simp))
                    (LinearMap.ext fun _ => by simp) }
            rw [Nat.card_congr heα, Nat.card_prod, card_linMap]; rfl

private noncomputable def nilTotCard (F : Type) [Field F] [Fintype F] (m : ℕ) : ℕ :=
  Nat.card {N : Module.End F (Vec F m) // N ^ m = 0}

private lemma isPolyNat_nilTot (m : ℕ) : IsPolyNat fun F _ _ _ => nilTotCard F m := by
  refine isPolyNat_congr
    (isPolyNat_sum (Finset.range (m + 1)) fun ν _ => isPolyNat_nilNull m ν)
    fun F _ _ _ => ?_
  classical
  unfold nilTotCard nilNullCard; symm
  exact (card_eq_sum_fiber (fun N : {N : Module.End F (Vec F m) // N ^ m = 0} =>
    Module.finrank F (LinearMap.ker N.1)) (Finset.range (m + 1))
    (fun N => Finset.mem_range.mpr (Nat.lt_succ_of_le
      (finrank_sub_le (LinearMap.ker N.1))))).trans
    (Finset.sum_congr rfl fun ν _ => Nat.card_congr
      { toFun := fun ⟨N, h⟩ => ⟨N.1, N.2, h⟩
        invFun := fun N => ⟨⟨N.1, N.2.1⟩, N.2.2⟩
        left_inv := fun _ => rfl
        right_inv := fun _ => rfl })

/-- Elementary Fitting lemma on finite-dimensional vector spaces: `ker (g^r)` and `range (g^r)` are
complementary whenever `finrank F V = r`. -/
private lemma fitting_isCompl {F : Type} [Field F] {V : Type*} [AddCommGroup V] [Module F V]
    [FiniteDimensional F V] {r : ℕ} (hr : Module.finrank F V = r) (g : Module.End F V) :
    Disjoint (LinearMap.ker (g ^ r)) (LinearMap.range (g ^ r)) ∧
      LinearMap.ker (g ^ r) ⊔ LinearMap.range (g ^ r) = ⊤ := by
  have hstab : LinearMap.ker (g ^ (r + 1)) = LinearMap.ker (g ^ r) := by
    by_contra hne
    have hstrict : ∀ j ≤ r, j + 1 ≤ Module.finrank F (LinearMap.ker (g ^ (j + 1))) := by
      intro j; induction j with
      | zero =>
          intro _
          have hpos : LinearMap.ker g ≠ ⊥ := fun hb => hne (by
            have hinj : Function.Injective g := LinearMap.ker_eq_bot.mp hb
            ext x; simp only [LinearMap.mem_ker, pow_succ', Module.End.mul_apply]
            exact ⟨fun h => hinj (by simpa using h), fun h => by simp [h]⟩)
          exact Nat.pos_of_ne_zero fun h0 => hpos (Submodule.finrank_eq_zero.mp h0)
      | succ j ih =>
          intro hj
          have hle : LinearMap.ker (g ^ (j + 1)) ≤ LinearMap.ker (g ^ (j + 2)) := fun x hx => by
            change (g ^ (j + 2)) x = 0; rw [pow_succ', Module.End.mul_apply,
              LinearMap.mem_ker.mp hx, map_zero]
          have hlt : LinearMap.ker (g ^ (j + 1)) < LinearMap.ker (g ^ (j + 2)) :=
            lt_of_le_of_ne hle fun heq => hne (by
              have hs : ∀ t, LinearMap.ker (g ^ (j + 1 + t)) = LinearMap.ker (g ^ (j + 1)) := by
                intro t; induction t with
                | zero => rfl
                | succ t iht =>
                    ext x; constructor
                    · intro hx
                      have : (g ^ t) x ∈ LinearMap.ker (g ^ (j + 2)) := by
                        change (g ^ (j + 2)) ((g ^ t) x) = 0
                        rw [← Module.End.mul_apply, ← pow_add,
                          show j + 2 + t = j + 1 + (t + 1) by omega]
                        exact hx
                      rw [← heq] at this
                      rw [← iht]; change (g ^ (j + 1 + t)) x = 0; rw [pow_add,
                        Module.End.mul_apply]; exact this
                    · intro hx; rw [← iht] at hx
                      change (g ^ (j + 1 + t + 1)) x = 0
                      rw [pow_succ', Module.End.mul_apply, LinearMap.mem_ker.mp hx, map_zero]
              rw [show r + 1 = j + 1 + (r - j) by omega, hs (r - j)]
              rcases Nat.eq_or_lt_of_le hj with rfl | hlt'
              · rfl
              · rw [show r = j + 1 + (r - j - 1) by omega, hs (r - j - 1)])
          have h1 := Submodule.finrank_lt_finrank_of_lt hlt
          have h2 := ih (by omega)
          change Module.finrank F ↥(LinearMap.ker (g ^ (j + 1))) <
            Module.finrank F ↥(LinearMap.ker (g ^ (j + 2))) at h1
          change j + 1 + 1 ≤ Module.finrank F ↥(LinearMap.ker (g ^ (j + 2)))
          omega
    have := hstrict r le_rfl
    have hle := Submodule.finrank_le (LinearMap.ker (g ^ (r + 1)))
    rw [hr] at hle; omega
  have hpow : ∀ t, LinearMap.ker (g ^ (r + t)) = LinearMap.ker (g ^ r) := by
    intro t; induction t with
    | zero => rfl
    | succ t iht =>
        ext x; constructor
        · intro hx
          have : (g ^ t) x ∈ LinearMap.ker (g ^ (r + 1)) := by
            change (g ^ (r + 1)) ((g ^ t) x) = 0
            rw [← Module.End.mul_apply, ← pow_add, show r + 1 + t = r + (t + 1) by omega]; exact hx
          rw [hstab] at this
          rw [← iht]; change (g ^ (r + t)) x = 0
          rw [pow_add, Module.End.mul_apply]; exact this
        · intro hx; rw [← iht] at hx
          change (g ^ (r + t + 1)) x = 0; rw [pow_succ', Module.End.mul_apply,
            LinearMap.mem_ker.mp hx, map_zero]
  have hdisj : Disjoint (LinearMap.ker (g ^ r)) (LinearMap.range (g ^ r)) := by
    refine Submodule.disjoint_def.mpr ?_
    rintro y hky ⟨x, rfl⟩
    have : x ∈ LinearMap.ker (g ^ (r + r)) := by
      change (g ^ (r + r)) x = 0; rw [pow_add, Module.End.mul_apply]; exact hky
    rw [hpow r] at this; exact LinearMap.mem_ker.mp this
  refine ⟨hdisj, Submodule.eq_top_of_finrank_eq ?_⟩
  have h1 := Submodule.finrank_sup_add_finrank_inf_eq (LinearMap.ker (g ^ r))
    (LinearMap.range (g ^ r))
  have h2 := LinearMap.finrank_range_add_finrank_ker (g ^ r)
  rw [hdisj.eq_bot, finrank_bot, add_zero] at h1
  rw [h1, add_comm, h2]

/-- Coprime commuting power splitting: if `a * g_1 + b * g_2 = 1` with `g_1, g_2, a, b` pairwise
commuting, then `ker ((g_1 * g_2)^r) = ker (g_1^r) sup ker (g_2^r)` with `Disjoint`. -/
private lemma ker_mul_pow_eq_sup {F : Type} [Field F] {V : Type*} [AddCommGroup V] [Module F V]
    (g₁ g₂ : Module.End F V) (hcomm : Commute g₁ g₂) (a₁ a₂ : Module.End F V)
    (ca : Commute a₁ a₂) (c11 : Commute a₁ g₁) (c12 : Commute a₁ g₂)
    (c21 : Commute a₂ g₁) (c22 : Commute a₂ g₂)
    (hbez : a₁ * g₁ + a₂ * g₂ = 1) (r : ℕ) :
    Disjoint (LinearMap.ker (g₁ ^ r)) (LinearMap.ker (g₂ ^ r)) ∧
      LinearMap.ker ((g₁ * g₂) ^ r) = LinearMap.ker (g₁ ^ r) ⊔ LinearMap.ker (g₂ ^ r) := by
  have hc : Commute (a₁ * g₁) (a₂ * g₂) := (ca.mul_left c21.symm).mul_right (c12.mul_left hcomm)
  have hcast : ∀ (k : ℕ) (x : Module.End F V),
      x * ((k : ℕ) : Module.End F V) = (k : F) • x := fun k x => by
    rw [(Nat.commute_cast x k).eq, ← nsmul_eq_mul, ← Nat.cast_smul_eq_nsmul F]
  obtain ⟨u₁, u₂, hu1, hu2, hsum⟩ :
      ∃ u₁ u₂ : Module.End F V, Commute u₁ g₂ ∧ Commute u₂ g₁ ∧
        u₁ * g₁ ^ r + u₂ * g₂ ^ r = 1 := by
    have hbin := hc.add_pow (2 * r)
    rw [hbez, one_pow] at hbin
    let s1 := (Finset.range (2 * r + 1)).filter (fun i => r ≤ i)
    let s2 := (Finset.range (2 * r + 1)).filter (fun i => i < r)
    have hpart : Finset.range (2 * r + 1) = s1 ∪ s2 := by ext i; simp [s1, s2]; omega
    have hdisj : Disjoint s1 s2 := by
      rw [Finset.disjoint_left]; intro i h1 h2
      have := (Finset.mem_filter.mp h1).2; have := (Finset.mem_filter.mp h2).2; omega
    rw [hpart, Finset.sum_union hdisj] at hbin
    refine ⟨∑ i ∈ s1, (Nat.choose (2 * r) i : F) •
        (a₁ ^ i * a₂ ^ (2 * r - i) * g₁ ^ (i - r) * g₂ ^ (2 * r - i)),
      ∑ i ∈ s2, (Nat.choose (2 * r) i : F) •
        (a₁ ^ i * a₂ ^ (2 * r - i) * g₁ ^ i * g₂ ^ (2 * r - i - r)), ?_, ?_, ?_⟩
    · refine Commute.sum_left _ _ _ fun i _ =>
        (((((c12.pow_left _).mul_left (c22.pow_left _)).mul_left (hcomm.pow_left _)).mul_left
          (Commute.pow_self g₂ _)).smul_left _)
    · refine Commute.sum_left _ _ _ fun i _ =>
        (((((c11.pow_left _).mul_left (c21.pow_left _)).mul_left (Commute.pow_self g₁ _)).mul_left
          (hcomm.symm.pow_left _)).smul_left _)
    · rw [Finset.sum_mul, Finset.sum_mul, hbin]; congr 1
      · refine Finset.sum_congr rfl fun i hi => ?_
        have hir : r ≤ i := (Finset.mem_filter.mp hi).2
        rw [hcast, smul_mul_assoc, c11.mul_pow, c22.mul_pow]; congr 1
        have h1 : a₁ ^ i * a₂ ^ (2 * r - i) * g₁ ^ (i - r) * g₂ ^ (2 * r - i) * g₁ ^ r =
            a₁ ^ i * a₂ ^ (2 * r - i) * (g₁ ^ (i - r) * g₁ ^ r) * g₂ ^ (2 * r - i) := by
          simp only [mul_assoc]; rw [(hcomm.symm.pow_pow _ _).eq]
        rw [h1, ← pow_add, Nat.sub_add_cancel hir]
        simp only [mul_assoc]
        rw [← mul_assoc (a₂ ^ _), ((c21.pow_left _).pow_right i).eq, mul_assoc]
      · refine Finset.sum_congr rfl fun i hi => ?_
        have hir : r ≤ 2 * r - i := by have := (Finset.mem_filter.mp hi).2; omega
        rw [hcast, smul_mul_assoc, c11.mul_pow, c22.mul_pow]; congr 1
        rw [mul_assoc, ← pow_add, Nat.sub_add_cancel hir]
        simp only [mul_assoc]
        rw [← mul_assoc (a₂ ^ _), ((c21.pow_left _).pow_right i).eq, mul_assoc]
  refine ⟨Submodule.disjoint_def.mpr fun v h1 h2 => ?_, le_antisymm ?_ ?_⟩
  · have h0 : (u₁ * g₁ ^ r + u₂ * g₂ ^ r) v = 0 := by
      rw [LinearMap.add_apply, Module.End.mul_apply, Module.End.mul_apply,
        LinearMap.mem_ker.mp h1, LinearMap.mem_ker.mp h2, map_zero, map_zero, add_zero]
    rwa [hsum, Module.End.one_apply] at h0
  · intro v hv
    have hv' : v = (u₂ * g₂ ^ r) v + (u₁ * g₁ ^ r) v := by
      have h1 := congr_arg (fun f : Module.End F V => f v) hsum.symm
      rw [Module.End.one_apply, LinearMap.add_apply, add_comm] at h1
      exact h1
    rw [hv']
    refine Submodule.add_mem_sup ?_ ?_
    · change (g₁ ^ r * (u₂ * g₂ ^ r)) v = 0
      rw [← mul_assoc, (hu2.pow_right r).symm.eq, mul_assoc, ← hcomm.mul_pow,
        Module.End.mul_apply, LinearMap.mem_ker.mp hv, map_zero]
    · change (g₂ ^ r * (u₁ * g₁ ^ r)) v = 0
      rw [← mul_assoc, (hu1.pow_right r).symm.eq, mul_assoc, ← hcomm.symm.mul_pow, hcomm.symm.eq,
        Module.End.mul_apply, LinearMap.mem_ker.mp hv, map_zero]
  · refine sup_le (fun v hv => ?_) (fun v hv => ?_)
    · change ((g₁ * g₂) ^ r) v = 0
      rw [hcomm.mul_pow, (hcomm.pow_pow r r).eq, Module.End.mul_apply, LinearMap.mem_ker.mp hv,
        map_zero]
    · change ((g₁ * g₂) ^ r) v = 0
      rw [hcomm.mul_pow, Module.End.mul_apply, LinearMap.mem_ker.mp hv, map_zero]

private noncomputable def avoid3Card (F : Type) [Field F] [Fintype F] (m : ℕ) : ℕ :=
  Nat.card
    {M : Module.End F (Vec F m) //
      Function.Injective M ∧ Function.Injective ⇑(M + 1) ∧ Function.Injective ⇑(M - 1)}

private noncomputable def sqNull3Card (F : Type) [Field F] [Fintype F] (r n0 n1 n2 : ℕ) : ℕ :=
  Nat.card
    {M : Module.End F (Vec F r) //
      Module.finrank F (LinearMap.ker M) = n0 ∧
      Module.finrank F (LinearMap.ker (M + 1)) = n1 ∧
      Module.finrank F (LinearMap.ker (M - 1)) = n2}

private lemma card_fitting4_tup (F : Type) [Field F] [Fintype F] (m0 m1 m2 m3 : ℕ)
    (P : ℕ → ℕ → ℕ → Prop) [∀ a b c, Decidable (P a b c)] :
    Nat.card
      {T : {N : Module.End F (Vec F m0) // N ^ m0 = 0} ×
          {N : Module.End F (Vec F m1) // N ^ m1 = 0} ×
          {N : Module.End F (Vec F m2) // N ^ m2 = 0} ×
          {A : Module.End F (Vec F m3) //
            Function.Injective A ∧ Function.Injective ⇑(A + 1) ∧ Function.Injective ⇑(A - 1)} //
        P (Module.finrank F (LinearMap.ker T.1.1))
          (Module.finrank F (LinearMap.ker T.2.1.1))
          (Module.finrank F (LinearMap.ker T.2.2.1.1))} =
      ∑ n0 ∈ Finset.range (m0 + 1),
      ∑ n1 ∈ Finset.range (m1 + 1),
      ∑ n2 ∈ Finset.range (m2 + 1),
        if P n0 n1 n2 then
          nilNullCard F m0 n0 * nilNullCard F m1 n1 * nilNullCard F m2 n2 * avoid3Card F m3
        else 0 := by
  let S : Finset (Fin (m0 + 1) × Fin (m1 + 1) × Fin (m2 + 1)) := Finset.univ
  have hsum : (∑ n0 ∈ Finset.range (m0 + 1), ∑ n1 ∈ Finset.range (m1 + 1),
      ∑ n2 ∈ Finset.range (m2 + 1),
        if P n0 n1 n2 then
          nilNullCard F m0 n0 * nilNullCard F m1 n1 * nilNullCard F m2 n2 * avoid3Card F m3
        else 0) =
      ∑ t : Fin (m0 + 1) × Fin (m1 + 1) × Fin (m2 + 1),
        if P t.1.1 t.2.1.1 t.2.2.1 then
          nilNullCard F m0 t.1.1 * nilNullCard F m1 t.2.1.1 *
            nilNullCard F m2 t.2.2.1 * avoid3Card F m3
        else 0 := by
    rw [Fintype.sum_prod_type, ← Fin.sum_univ_eq_sum_range]
    refine Finset.sum_congr rfl fun i0 _ => ?_
    rw [Fintype.sum_prod_type, ← Fin.sum_univ_eq_sum_range]
    refine Finset.sum_congr rfl fun i1 _ => (Fin.sum_univ_eq_sum_range _ _).symm
  let Tup := {T : {N : Module.End F (Vec F m0) // N ^ m0 = 0} ×
      {N : Module.End F (Vec F m1) // N ^ m1 = 0} ×
      {N : Module.End F (Vec F m2) // N ^ m2 = 0} ×
      {A : Module.End F (Vec F m3) //
        Function.Injective A ∧ Function.Injective ⇑(A + 1) ∧ Function.Injective ⇑(A - 1)} //
    P (Module.finrank F (LinearMap.ker T.1.1))
      (Module.finrank F (LinearMap.ker T.2.1.1))
      (Module.finrank F (LinearMap.ker T.2.2.1.1))}
  let π (T : Tup) : Fin (m0 + 1) × Fin (m1 + 1) × Fin (m2 + 1) :=
    (⟨Module.finrank F (LinearMap.ker T.1.1.1), Nat.lt_succ_of_le (finrank_sub_le _)⟩,
     ⟨Module.finrank F (LinearMap.ker T.1.2.1.1), Nat.lt_succ_of_le (finrank_sub_le _)⟩,
     ⟨Module.finrank F (LinearMap.ker T.1.2.2.1.1), Nat.lt_succ_of_le (finrank_sub_le _)⟩)
  rw [hsum, card_eq_sum_fiber π S (fun _ => Finset.mem_univ _)]
  refine Finset.sum_congr rfl fun ⟨i0, i1, i2⟩ _ => ?_
  by_cases hP : P i0.1 i1.1 i2.1
  · rw [if_pos hP]
    have ep : {T : Tup // π T = (i0, i1, i2)} ≃
        ({N : Module.End F (Vec F m0) // N ^ m0 = 0 ∧ Module.finrank F (LinearMap.ker N) = i0.1} ×
         {N : Module.End F (Vec F m1) // N ^ m1 = 0 ∧ Module.finrank F (LinearMap.ker N) = i1.1} ×
         {N : Module.End F (Vec F m2) // N ^ m2 = 0 ∧ Module.finrank F (LinearMap.ker N) = i2.1} ×
         {A : Module.End F (Vec F m3) //
           Function.Injective A ∧ Function.Injective ⇑(A + 1) ∧ Function.Injective ⇑(A - 1)}) :=
      { toFun := fun ⟨T, ht⟩ =>
          have h0 : Module.finrank F (LinearMap.ker T.1.1.1) = i0.1 :=
            congr_arg (fun q => q.1.1) ht
          have h1 : Module.finrank F (LinearMap.ker T.1.2.1.1) = i1.1 :=
            congr_arg (fun q => q.2.1.1) ht
          have h2 : Module.finrank F (LinearMap.ker T.1.2.2.1.1) = i2.1 :=
            congr_arg (fun q => q.2.2.1) ht
          (⟨T.1.1.1, T.1.1.2, h0⟩, ⟨T.1.2.1.1, T.1.2.1.2, h1⟩,
            ⟨T.1.2.2.1.1, T.1.2.2.1.2, h2⟩, T.1.2.2.2)
        invFun := fun ⟨⟨N0, hN0, k0⟩, ⟨N1, hN1, k1⟩, ⟨N2, hN2, k2⟩, A3⟩ =>
          ⟨⟨(⟨N0, hN0⟩, ⟨N1, hN1⟩, ⟨N2, hN2⟩, A3),
            by dsimp only; rw [k0, k1, k2]; exact hP⟩,
            Prod.ext (Fin.ext k0) (Prod.ext (Fin.ext k1) (Fin.ext k2))⟩
        left_inv := fun _ => rfl
        right_inv := fun ⟨⟨_, _, _⟩, ⟨_, _, _⟩, ⟨_, _, _⟩, _⟩ => rfl }
    rw [Nat.card_congr ep, Nat.card_prod, Nat.card_prod, Nat.card_prod]
    unfold nilNullCard avoid3Card; ring
  · rw [if_neg hP, ncard_eq_zero_iff]
    refine ⟨fun ⟨T, ht⟩ => hP ?_⟩
    have h0 : Module.finrank F (LinearMap.ker T.1.1.1) = i0.1 := congr_arg (fun q => q.1.1) ht
    have h1 : Module.finrank F (LinearMap.ker T.1.2.1.1) = i1.1 := congr_arg (fun q => q.2.1.1) ht
    have h2 : Module.finrank F (LinearMap.ker T.1.2.2.1.1) = i2.1 := congr_arg (fun q => q.2.2.1) ht
    exact h0 ▸ h1 ▸ h2 ▸ T.2

private lemma restrict_pow_zero {F : Type} [Field F] {r k : ℕ}
    (g : Module.End F (Vec F r)) (S : Submodule F (Vec F r)) (e : S ≃ₗ[F] Vec F k)
    (hinv : ∀ x ∈ S, g x ∈ S) (hker : LinearMap.ker (g ^ r) = S) :
    (e.toLinearMap.comp ((g.restrict hinv).comp e.symm.toLinearMap)) ^ k = 0 := by
  let N : Module.End F (Vec F k) := e.toLinearMap.comp ((g.restrict hinv).comp e.symm.toLinearMap)
  have hpow : ∀ (t : ℕ) (u : Vec F k), ((N ^ t) u) = e ⟨(g ^ t) (e.symm u).1, by
      induction t with
      | zero => exact (e.symm u).2
      | succ t iht => rw [pow_succ', Module.End.mul_apply]; exact hinv _ iht⟩ := fun t => by
    induction t with
    | zero => intro u; simp
    | succ t iht => intro u; simp [pow_succ', Module.End.mul_apply, iht, N]; rfl
  have hr : N ^ r = 0 := LinearMap.ext fun u => by
    rw [hpow r]
    have hmem : (e.symm u).1 ∈ LinearMap.ker (g ^ r) := hker.symm ▸ (e.symm u).2
    apply e.symm.injective; apply Subtype.ext
    rw [e.symm_apply_apply, LinearMap.zero_apply, map_zero, Submodule.coe_zero]
    exact LinearMap.mem_ker.mp hmem
  simpa [Vec] using pow_zero_of_le N hr

private lemma finrank_ker_conj_shift {F : Type} [Field F] {U V : Type}
    [AddCommGroup U] [Module F U] [AddCommGroup V] [Module F V]
    (e : U ≃ₗ[F] V) (A : Module.End F V) (B : Module.End F U)
    (h : ∀ u : U, A (e u) = e (B u)) (c : F) :
    Module.finrank F (LinearMap.ker (A + c • 1)) =
      Module.finrank F (LinearMap.ker (B + c • 1)) :=
  LinearEquiv.finrank_eq
    { toFun := fun x => ⟨e.symm x.1, e.injective (by
        change e (B (e.symm x.1) + c • e.symm x.1) = e 0
        rw [map_add, map_smul, map_zero, ← h, e.apply_symm_apply]
        exact LinearMap.mem_ker.mp x.2)⟩
      invFun := fun y => ⟨e y.1, by
        have hy : B y.1 + c • y.1 = 0 := LinearMap.mem_ker.mp y.2
        change A (e y.1) + c • e y.1 = 0
        rw [h, ← map_smul, ← map_add, hy, map_zero]⟩
      map_add' := fun a b => Subtype.ext (map_add e.symm a.1 b.1)
      map_smul' := fun r a => Subtype.ext (map_smul e.symm r a.1)
      left_inv := fun x => Subtype.ext (e.apply_symm_apply x.1)
      right_inv := fun y => Subtype.ext (e.symm_apply_apply y.1) }

private lemma conj_shift_pow {F : Type} [Field F] {U V : Type}
    [AddCommGroup U] [Module F U] [AddCommGroup V] [Module F V]
    (e : U ≃ₗ[F] V) (B : Module.End F U) (c : F) (t : ℕ) :
    ((e.toLinearMap.comp (B.comp e.symm.toLinearMap)) + c • 1) ^ t =
      e.toLinearMap.comp (((B + c • 1) ^ t).comp e.symm.toLinearMap) := by
  induction t with
  | zero => exact LinearMap.ext fun v => (e.apply_symm_apply v).symm
  | succ t iht =>
      refine LinearMap.ext fun v => ?_
      simp only [pow_succ', Module.End.mul_apply, iht, LinearMap.add_apply,
        LinearMap.smul_apply, Module.End.one_apply, LinearMap.coe_comp, LinearEquiv.coe_coe,
        Function.comp_apply, map_add, map_smul, e.symm_apply_apply]

private lemma finrank_ker_conj_0 {F : Type} [Field F] {U V : Type}
    [AddCommGroup U] [Module F U] [AddCommGroup V] [Module F V]
    (e : U ≃ₗ[F] V) (A : Module.End F V) (B : Module.End F U) (h : ∀ u, A (e u) = e (B u)) :
    Module.finrank F (LinearMap.ker A) = Module.finrank F (LinearMap.ker B) := by
  have h0 := finrank_ker_conj_shift e A B h 0; rwa [zero_smul, add_zero, zero_smul, add_zero] at h0

private lemma finrank_ker_conj_p1 {F : Type} [Field F] {U V : Type}
    [AddCommGroup U] [Module F U] [AddCommGroup V] [Module F V]
    (e : U ≃ₗ[F] V) (A : Module.End F V) (B : Module.End F U) (h : ∀ u, A (e u) = e (B u)) :
    Module.finrank F (LinearMap.ker (A + 1)) = Module.finrank F (LinearMap.ker (B + 1)) := by
  have h1 := finrank_ker_conj_shift e A B h 1; rwa [one_smul, one_smul] at h1

private lemma finrank_ker_conj_m1 {F : Type} [Field F] {U V : Type}
    [AddCommGroup U] [Module F U] [AddCommGroup V] [Module F V]
    (e : U ≃ₗ[F] V) (A : Module.End F V) (B : Module.End F U) (h : ∀ u, A (e u) = e (B u)) :
    Module.finrank F (LinearMap.ker (A - 1)) = Module.finrank F (LinearMap.ker (B - 1)) := by
  have h1 := finrank_ker_conj_shift e A B h (-1)
  rwa [neg_one_smul, neg_one_smul, ← sub_eq_add_neg, ← sub_eq_add_neg] at h1

private lemma conj_pow_eq {F : Type} [Field F] {U V : Type}
    [AddCommGroup U] [Module F U] [AddCommGroup V] [Module F V]
    (e : U ≃ₗ[F] V) (B : Module.End F U) (t : ℕ) :
    (e.toLinearMap.comp (B.comp e.symm.toLinearMap)) ^ t =
      e.toLinearMap.comp ((B ^ t).comp e.symm.toLinearMap) := by
  simpa only [zero_smul, add_zero] using conj_shift_pow e B 0 t

private lemma conj_sub1_pow {F : Type} [Field F] {U V : Type}
    [AddCommGroup U] [Module F U] [AddCommGroup V] [Module F V]
    (e : U ≃ₗ[F] V) (B : Module.End F U) (t : ℕ) :
    ((e.toLinearMap.comp (B.comp e.symm.toLinearMap)) - 1) ^ t =
      e.toLinearMap.comp (((B - 1) ^ t).comp e.symm.toLinearMap) := by
  simpa only [neg_smul, one_smul, ← sub_eq_add_neg] using conj_shift_pow e B (-1) t

private lemma conj_prod3_pow {F : Type} [Field F] {U V : Type}
    [AddCommGroup U] [Module F U] [AddCommGroup V] [Module F V]
    (e : U ≃ₗ[F] V) (B : Module.End F U) (t : ℕ) :
    let M := e.toLinearMap.comp (B.comp e.symm.toLinearMap)
    (M * (M + 1) * (M - 1)) ^ t =
      e.toLinearMap.comp (((B * (B + 1) * (B - 1)) ^ t).comp e.symm.toLinearMap) := by
  intro M
  have h1 : M * (M + 1) * (M - 1) =
      e.toLinearMap.comp ((B * (B + 1) * (B - 1)).comp e.symm.toLinearMap) :=
    LinearMap.ext fun w => by
      simp only [Module.End.mul_apply, LinearMap.add_apply, LinearMap.sub_apply,
        Module.End.one_apply, M, LinearMap.coe_comp, LinearEquiv.coe_coe,
        Function.comp_apply, map_add, map_sub, e.symm_apply_apply]
  rw [h1]; exact conj_pow_eq e (B * (B + 1) * (B - 1)) t

private def mkBlock4 {F : Type} [Field F] {m0 m1 m2 m3 : ℕ}
    (N0 : Module.End F (Vec F m0)) (N1 : Module.End F (Vec F m1))
    (N2 : Module.End F (Vec F m2)) (A3 : Module.End F (Vec F m3)) :
    Module.End F (Vec F m0 × Vec F m1 × Vec F m2 × Vec F m3) :=
  { toFun := fun z => (N0 z.1, (N1 - 1) z.2.1, (N2 + 1) z.2.2.1, A3 z.2.2.2)
    map_add' := fun ⟨a0, a1, a2, a3⟩ ⟨b0, b1, b2, b3⟩ =>
      Prod.ext (map_add N0 a0 b0) (Prod.ext (map_add (N1 - 1) a1 b1)
        (Prod.ext (map_add (N2 + 1) a2 b2) (map_add A3 a3 b3)))
    map_smul' := fun c ⟨a0, a1, a2, a3⟩ =>
      Prod.ext (map_smul N0 c a0) (Prod.ext (map_smul (N1 - 1) c a1)
        (Prod.ext (map_smul (N2 + 1) c a2) (map_smul A3 c a3))) }

private lemma mkBlock4_ker_props {F : Type} [Field F] [Fintype F] (h2 : (2 : F) ≠ 0)
    {r m0 m1 m2 m3 : ℕ} (hm0 : m0 ≤ r) (hm1 : m1 ≤ r) (hm2 : m2 ≤ r)
    (T : {N : Module.End F (Vec F m0) // N ^ m0 = 0} ×
      {N : Module.End F (Vec F m1) // N ^ m1 = 0} ×
      {N : Module.End F (Vec F m2) // N ^ m2 = 0} ×
      {A : Module.End F (Vec F m3) //
        Function.Injective A ∧ Function.Injective ⇑(A + 1) ∧ Function.Injective ⇑(A - 1)}) :
    let B := mkBlock4 T.1.1 T.2.1.1 T.2.2.1.1 T.2.2.2.1
    Module.finrank F (LinearMap.ker B) = Module.finrank F (LinearMap.ker T.1.1) ∧
    Module.finrank F (LinearMap.ker (B + 1)) = Module.finrank F (LinearMap.ker T.2.1.1) ∧
    Module.finrank F (LinearMap.ker (B - 1)) = Module.finrank F (LinearMap.ker T.2.2.1.1) ∧
    (∀ z, z ∈ LinearMap.ker (B ^ r) ↔ z.2 = 0) ∧
    (∀ z, z ∈ LinearMap.ker ((B + 1) ^ r) ↔ z.1 = 0 ∧ z.2.2 = 0) ∧
    (∀ z, z ∈ LinearMap.ker ((B - 1) ^ r) ↔ z.1 = 0 ∧ z.2.1 = 0 ∧ z.2.2.2 = 0) ∧
    (∀ z, z ∈ LinearMap.range ((B * (B + 1) * (B - 1)) ^ r) ↔
      z.1 = 0 ∧ z.2.1 = 0 ∧ z.2.2.1 = 0) := by
  rcases T with ⟨⟨N0, hN0⟩, ⟨N1, hN1⟩, ⟨N2, hN2⟩, ⟨A3, hA0, hA1, hA2⟩⟩
  let Btype := Vec F m0 × Vec F m1 × Vec F m2 × Vec F m3
  have hnil_inv : ∀ {k : ℕ} (N : Module.End F (Vec F k)) (c : F),
      N ^ k = 0 → c ≠ 0 → Function.Injective ⇑(N + c • 1) := fun {k} N c hNk hc => by
    refine LinearMap.ker_eq_bot.mp (eq_bot_iff.mpr fun x hx => ?_)
    have hNx : N x = (-c) • x := by
      have h0 : N x + c • x = 0 := by simpa using hx
      calc N x = (N x + c • x) - c • x := by abel
        _ = (-c) • x := by rw [h0, zero_sub, neg_smul]
    have hpow : ∀ t, (N ^ t) x = (-c) ^ t • x := fun t => by
      induction t with
      | zero => simp
      | succ t iht => rw [pow_succ', Module.End.mul_apply, iht, map_smul, hNx, smul_smul, pow_succ]
    have h0 := hpow k; rw [hNk, LinearMap.zero_apply] at h0
    exact (smul_eq_zero.mp h0.symm).resolve_left (pow_ne_zero _ (neg_ne_zero.mpr hc))
  have hnil_inj_pow : ∀ {k : ℕ} {f : Module.End F (Vec F k)},
      Function.Injective f → ∀ t, Function.Injective ⇑(f ^ t) := fun hf t => by
    induction t with
    | zero => exact Function.injective_id
    | succ t iht => rw [pow_succ']; exact hf.comp iht
  have iN1m : Function.Injective ⇑(N1 - 1) := by
    have he : N1 - 1 = N1 + (-1 : F) • 1 := LinearMap.ext fun v => by simp [sub_eq_add_neg]
    rw [he]; exact hnil_inv N1 (-1) hN1 (neg_ne_zero.mpr one_ne_zero)
  have iN2p : Function.Injective ⇑(N2 + 1) := by simpa using hnil_inv N2 1 hN2 one_ne_zero
  have iN0p : Function.Injective ⇑(N0 + 1) := by simpa using hnil_inv N0 1 hN0 one_ne_zero
  have iN2p2 : Function.Injective ⇑(N2 + (2 : F) • 1) := hnil_inv N2 2 hN2 h2
  have iN0m : Function.Injective ⇑(N0 - 1) := by
    have he : N0 - 1 = N0 + (-1 : F) • 1 := LinearMap.ext fun v => by simp [sub_eq_add_neg]
    rw [he]; exact hnil_inv N0 (-1) hN0 (neg_ne_zero.mpr one_ne_zero)
  have iN1m2 : Function.Injective ⇑(N1 + (-2 : F) • 1) :=
    hnil_inv N1 (-2) hN1 (neg_ne_zero.mpr h2)
  have hN0r : N0 ^ r = 0 := pow_eq_zero_of_le hm0 hN0
  have hN1r : N1 ^ r = 0 := pow_eq_zero_of_le hm1 hN1
  have hN2r : N2 ^ r = 0 := pow_eq_zero_of_le hm2 hN2
  intro B
  have hBp : ∀ t z, (B ^ t) z =
      ((N0 ^ t) z.1, ((N1 - 1) ^ t) z.2.1, ((N2 + 1) ^ t) z.2.2.1, (A3 ^ t) z.2.2.2) := fun t => by
    induction t with
    | zero => intro z; rfl
    | succ t iht =>
        intro z; rw [pow_succ', Module.End.mul_apply, iht]
        exact Prod.ext (by simp only [pow_succ', Module.End.mul_apply]; rfl)
          (Prod.ext (by simp only [pow_succ', Module.End.mul_apply]; rfl)
            (Prod.ext (by simp only [pow_succ', Module.End.mul_apply]; rfl)
              (by simp only [pow_succ', Module.End.mul_apply]; rfl)))
  have hB1p : ∀ t z, ((B + 1) ^ t) z =
      (((N0 + 1) ^ t) z.1, (N1 ^ t) z.2.1, ((N2 + (2 : F) • 1) ^ t) z.2.2.1,
        ((A3 + 1) ^ t) z.2.2.2) := fun t => by
    induction t with
    | zero => intro z; rfl
    | succ t iht =>
        intro z; rw [pow_succ', Module.End.mul_apply, iht]
        refine Prod.ext (by simp only [pow_succ', Module.End.mul_apply]; rfl)
          (Prod.ext ?_ (Prod.ext ?_ (by simp only [pow_succ', Module.End.mul_apply]; rfl)))
        · change (N1 - 1) ((N1 ^ t) z.2.1) + (N1 ^ t) z.2.1 = (N1 ^ (t + 1)) z.2.1
          rw [pow_succ', Module.End.mul_apply, LinearMap.sub_apply, Module.End.one_apply,
            sub_add_cancel]
        · change (N2 + 1) (((N2 + (2 : F) • 1) ^ t) z.2.2.1) +
              ((N2 + (2 : F) • 1) ^ t) z.2.2.1 = ((N2 + (2 : F) • 1) ^ (t + 1)) z.2.2.1
          rw [pow_succ', Module.End.mul_apply, LinearMap.add_apply, LinearMap.add_apply,
            Module.End.one_apply, LinearMap.smul_apply, Module.End.one_apply, two_smul,
            two_smul, add_assoc]
  have hB2p : ∀ t z, ((B - 1) ^ t) z =
      (((N0 - 1) ^ t) z.1, ((N1 + (-2 : F) • 1) ^ t) z.2.1, (N2 ^ t) z.2.2.1,
        ((A3 - 1) ^ t) z.2.2.2) := fun t => by
    induction t with
    | zero => intro z; rfl
    | succ t iht =>
        intro z; rw [pow_succ', Module.End.mul_apply, iht]
        refine Prod.ext (by simp only [pow_succ', Module.End.mul_apply]; rfl)
          (Prod.ext ?_ (Prod.ext ?_ (by simp only [pow_succ', Module.End.mul_apply]; rfl)))
        · change (N1 - 1) (((N1 + (-2 : F) • 1) ^ t) z.2.1) -
              ((N1 + (-2 : F) • 1) ^ t) z.2.1 = ((N1 + (-2 : F) • 1) ^ (t + 1)) z.2.1
          rw [pow_succ', Module.End.mul_apply, LinearMap.sub_apply, LinearMap.add_apply,
            LinearMap.smul_apply, Module.End.one_apply, neg_smul, two_smul]; abel
        · change (N2 + 1) ((N2 ^ t) z.2.2.1) - (N2 ^ t) z.2.2.1 = (N2 ^ (t + 1)) z.2.2.1
          rw [pow_succ', Module.End.mul_apply, LinearMap.add_apply, Module.End.one_apply,
            add_sub_cancel_right]
  have eK0 : LinearMap.ker B ≃ₗ[F] LinearMap.ker N0 :=
    { toFun := fun z => ⟨z.1.1, (Prod.mk.inj z.2).1⟩
      invFun := fun x => ⟨(x.1, 0, 0, 0), Prod.ext x.2
        (Prod.ext (map_zero (N1 - 1)) (Prod.ext (map_zero (N2 + 1)) (map_zero A3)))⟩
      map_add' := fun _ _ => rfl, map_smul' := fun _ _ => rfl
      left_inv := fun ⟨⟨z0, z1, z2, z3⟩, hz⟩ => Subtype.ext (Prod.ext rfl
        (Prod.ext (iN1m ((map_zero (N1 - 1)).trans (congr_arg (fun w : Btype => w.2.1) hz).symm))
          (Prod.ext (iN2p ((map_zero (N2 + 1)).trans (congr_arg (fun w : Btype =>
            w.2.2.1) hz).symm))
            (hA0 ((map_zero A3).trans (congr_arg (fun w : Btype => w.2.2.2) hz).symm)))))
      right_inv := fun _ => rfl }
  have hB1_1 : ∀ z, (B + 1) z =
      ((N0 + 1) z.1, N1 z.2.1, (N2 + (2 : F) • 1) z.2.2.1, (A3 + 1) z.2.2.2) :=
    fun z => by simpa only [pow_one] using hB1p 1 z
  have hB2_1 : ∀ z, (B - 1) z =
      ((N0 - 1) z.1, (N1 + (-2 : F) • 1) z.2.1, N2 z.2.2.1, (A3 - 1) z.2.2.2) :=
    fun z => by simpa only [pow_one] using hB2p 1 z
  have eK1 : LinearMap.ker (B + 1) ≃ₗ[F] LinearMap.ker N1 :=
    { toFun := fun z => ⟨z.1.2.1, congr_arg (fun w : Btype => w.2.1) ((hB1_1 z.1).symm.trans z.2)⟩
      invFun := fun x => ⟨(0, x.1, 0, 0), LinearMap.mem_ker.mpr (by
        rw [hB1_1];
          exact Prod.ext (map_zero _) (Prod.ext x.2 (Prod.ext (map_zero _) (map_zero _))))⟩
      map_add' := fun _ _ => rfl, map_smul' := fun _ _ => rfl
      left_inv := fun ⟨⟨z0, z1, z2, z3⟩, hz⟩ => Subtype.ext (by
        have hz' := (hB1_1 (z0, z1, z2, z3)).symm.trans hz
        exact Prod.ext (iN0p ((map_zero (N0 + 1)).trans (congr_arg Prod.fst hz').symm))
          (Prod.ext rfl (Prod.ext
            (iN2p2 ((map_zero (N2 + (2 : F) • 1)).trans (congr_arg (fun w : Btype =>
              w.2.2.1) hz').symm))
            (hA1 ((map_zero (A3 + 1)).trans (congr_arg (fun w : Btype => w.2.2.2) hz').symm)))))
      right_inv := fun _ => rfl }
  have eK2 : LinearMap.ker (B - 1) ≃ₗ[F] LinearMap.ker N2 :=
    { toFun := fun z => ⟨z.1.2.2.1, congr_arg (fun w : Btype =>
      w.2.2.1) ((hB2_1 z.1).symm.trans z.2)⟩
      invFun := fun x => ⟨(0, 0, x.1, 0), LinearMap.mem_ker.mpr (by
        rw [hB2_1];
          exact Prod.ext (map_zero _) (Prod.ext (map_zero _) (Prod.ext x.2 (map_zero _))))⟩
      map_add' := fun _ _ => rfl, map_smul' := fun _ _ => rfl
      left_inv := fun ⟨⟨z0, z1, z2, z3⟩, hz⟩ => Subtype.ext (by
        have hz' := (hB2_1 (z0, z1, z2, z3)).symm.trans hz
        exact Prod.ext (iN0m ((map_zero (N0 - 1)).trans (congr_arg Prod.fst hz').symm))
          (Prod.ext (iN1m2 ((map_zero (N1 + (-2 : F) • 1)).trans (congr_arg (fun w : Btype =>
            w.2.1) hz').symm))
            (Prod.ext rfl (hA2 ((map_zero (A3 - 1)).trans (congr_arg (fun w : Btype =>
              w.2.2.2) hz').symm)))))
      right_inv := fun _ => rfl }
  have hA3all : Function.Surjective ⇑((A3 * (A3 + 1) * (A3 - 1)) ^ r) :=
    LinearMap.injective_iff_surjective.mp (hnil_inj_pow
      (fun a b h => hA2 (hA1 (hA0 (by simpa only [Module.End.mul_apply] using h)))) r)
  have hBall : ∀ z, ((B * (B + 1) * (B - 1)) ^ r) z =
      (0, 0, 0, ((A3 * (A3 + 1) * (A3 - 1)) ^ r) z.2.2.2) := fun z => by
    have c1 : Commute B (B + 1) := (Commute.refl B).add_right (Commute.one_right B)
    have c2 : Commute (B * (B + 1)) (B - 1) :=
      ((Commute.refl B).sub_right (Commute.one_right B)).mul_left
        (((Commute.refl B).add_left (Commute.one_left B)).sub_right (Commute.one_right _))
    have a1 : Commute A3 (A3 + 1) := (Commute.refl A3).add_right (Commute.one_right A3)
    have a2 : Commute (A3 * (A3 + 1)) (A3 - 1) :=
      ((Commute.refl A3).sub_right (Commute.one_right A3)).mul_left
        (((Commute.refl A3).add_left (Commute.one_left A3)).sub_right (Commute.one_right _))
    rw [c2.mul_pow, c1.mul_pow, Module.End.mul_apply, Module.End.mul_apply,
      hB2p, hB1p, hBp, hN0r, hN1r, hN2r]
    simp only [LinearMap.zero_apply, map_zero]
    exact Prod.ext rfl (Prod.ext rfl (Prod.ext rfl (by
      rw [a2.mul_pow, a1.mul_pow]; rfl)))
  refine ⟨eK0.finrank_eq, eK1.finrank_eq, eK2.finrank_eq,
    fun z => ?_, fun z => ?_, fun z => ?_, fun z => ?_⟩
  · rw [LinearMap.mem_ker, hBp, hN0r, LinearMap.zero_apply]
    refine ⟨fun h => Prod.ext (hnil_inj_pow iN1m r ((congr_arg (fun w : Btype =>
      w.2.1) h).trans (map_zero _).symm))
        (Prod.ext (hnil_inj_pow iN2p r ((congr_arg (fun w : Btype =>
          w.2.2.1) h).trans (map_zero _).symm))
          (hnil_inj_pow hA0 r ((congr_arg (fun w : Btype => w.2.2.2) h).trans (map_zero _).symm))),
      fun h => by rw [show z.2.1 = 0 from congr_arg Prod.fst h,
        show z.2.2.1 = 0 from congr_arg (fun q => q.2.1) h,
        show z.2.2.2 = 0 from congr_arg (fun q => q.2.2) h, map_zero, map_zero, map_zero]; rfl⟩
  · rw [LinearMap.mem_ker, hB1p, hN1r, LinearMap.zero_apply]
    refine ⟨fun h => ⟨hnil_inj_pow iN0p r ((congr_arg Prod.fst h).trans (map_zero _).symm),
        Prod.ext (hnil_inj_pow iN2p2 r ((congr_arg (fun w : Btype =>
          w.2.2.1) h).trans (map_zero _).symm))
          (hnil_inj_pow hA1 r ((congr_arg (fun w : Btype => w.2.2.2) h).trans (map_zero _).symm))⟩,
      fun ⟨h0, h23⟩ => by rw [h0, show z.2.2.1 = 0 from congr_arg Prod.fst h23,
        show z.2.2.2 = 0 from congr_arg Prod.snd h23, map_zero, map_zero, map_zero]; rfl⟩
  · rw [LinearMap.mem_ker, hB2p, hN2r, LinearMap.zero_apply]
    refine ⟨fun h => ⟨hnil_inj_pow iN0m r ((congr_arg Prod.fst h).trans (map_zero _).symm),
        hnil_inj_pow iN1m2 r ((congr_arg (fun w : Btype => w.2.1) h).trans (map_zero _).symm),
        hnil_inj_pow hA2 r ((congr_arg (fun w : Btype => w.2.2.2) h).trans (map_zero _).symm)⟩,
      fun ⟨h0, h1, h3⟩ => by rw [h0, h1, h3, map_zero, map_zero, map_zero]; rfl⟩
  · simp only [LinearMap.mem_range, hBall]
    exact ⟨fun ⟨w, hw⟩ => ⟨(congr_arg Prod.fst hw).symm,
        (congr_arg (fun q : Btype => q.2.1) hw).symm,
        (congr_arg (fun q : Btype => q.2.2.1) hw).symm⟩,
      fun ⟨h0, h1, h2'⟩ => let ⟨w3, hw3⟩ := hA3all z.2.2.2
        ⟨(0, 0, 0, w3), Prod.ext h0.symm (Prod.ext h1.symm (Prod.ext h2'.symm hw3))⟩⟩

private noncomputable def dsum4Equiv {F : Type} [Field F] {r : ℕ}
    (m : Fin 4 → Fin (r + 1)) (E : Fin 4 → Submodule F (Vec F r))
    (hE : (∀ i, Module.finrank F (E i) = (m i).1) ∧ Disjoint (E 0) (E 1) ∧
      Disjoint (E 0 ⊔ E 1) (E 2) ∧ Disjoint (E 0 ⊔ E 1 ⊔ E 2) (E 3) ∧
      E 0 ⊔ E 1 ⊔ E 2 ⊔ E 3 = ⊤)
    (e0 : E 0 ≃ₗ[F] Vec F (m 0).1) (e1 : E 1 ≃ₗ[F] Vec F (m 1).1)
    (e2 : E 2 ≃ₗ[F] Vec F (m 2).1) (e3 : E 3 ≃ₗ[F] Vec F (m 3).1) :
    (Vec F (m 0).1 × Vec F (m 1).1 × Vec F (m 2).1 × Vec F (m 3).1) ≃ₗ[F] Vec F r :=
  LinearEquiv.ofBijective
    { toFun := fun z => (e0.symm z.1).1 + (e1.symm z.2.1).1 + (e2.symm z.2.2.1).1 +
        (e3.symm z.2.2.2).1
      map_add' := fun ⟨_, _, _, _⟩ ⟨_, _, _, _⟩ => by
        simp only [Prod.mk_add_mk, map_add, Submodule.coe_add]; abel
      map_smul' := fun c ⟨_, _, _, _⟩ => by
        simp only [Prod.smul_mk, map_smul, Submodule.coe_smul_of_tower,
          RingHom.id_apply, smul_add] }
    ⟨fun a b hab => by
        have hsum : ((e0.symm (a.1 - b.1)).1 + (e1.symm (a.2.1 - b.2.1)).1 +
            (e2.symm (a.2.2.1 - b.2.2.1)).1) + (e3.symm (a.2.2.2 - b.2.2.2)).1 = 0 := by
          have hs : ((e0.symm a.1).1 + (e1.symm a.2.1).1 + (e2.symm a.2.2.1).1 +
              (e3.symm a.2.2.2).1) - ((e0.symm b.1).1 + (e1.symm b.2.1).1 +
              (e2.symm b.2.2.1).1 + (e3.symm b.2.2.2).1) = 0 := sub_eq_zero.mpr hab
          simp only [map_sub, Submodule.coe_sub]
          rw [← hs]; abel
        have h3 : (e3.symm (a.2.2.2 - b.2.2.2)).1 = 0 := Submodule.disjoint_def.mp hE.2.2.2.1 _
          (by
            have hm : (e0.symm (a.1 - b.1)).1 + (e1.symm (a.2.1 - b.2.1)).1 +
                (e2.symm (a.2.2.1 - b.2.2.1)).1 ∈ E 0 ⊔ E 1 ⊔ E 2 :=
              Submodule.add_mem_sup (Submodule.add_mem_sup (e0.symm _).2 (e1.symm _).2) (e2.symm
                _).2
            have heq : (e3.symm (a.2.2.2 - b.2.2.2)).1 =
                -((e0.symm (a.1 - b.1)).1 + (e1.symm (a.2.1 - b.2.1)).1 +
                  (e2.symm (a.2.2.1 - b.2.2.1)).1) := eq_neg_of_add_eq_zero_right hsum
            rw [heq]; exact neg_mem hm) (e3.symm _).2
        rw [h3, add_zero] at hsum
        have h2' : (e2.symm (a.2.2.1 - b.2.2.1)).1 = 0 := Submodule.disjoint_def.mp hE.2.2.1 _
          (by
            have hm : (e0.symm (a.1 - b.1)).1 + (e1.symm (a.2.1 - b.2.1)).1 ∈ E 0 ⊔ E 1 :=
              Submodule.add_mem_sup (e0.symm _).2 (e1.symm _).2
            rw [show (e2.symm (a.2.2.1 - b.2.2.1)).1 = _ from eq_neg_of_add_eq_zero_right hsum]
            exact neg_mem hm) (e2.symm _).2
        rw [h2', add_zero] at hsum
        have h1' : (e1.symm (a.2.1 - b.2.1)).1 = 0 := Submodule.disjoint_def.mp hE.2.1 _
          (by rw [show (e1.symm (a.2.1 - b.2.1)).1 = _ from eq_neg_of_add_eq_zero_right hsum]
              exact neg_mem (e0.symm _).2) (e1.symm _).2
        rw [h1', add_zero] at hsum
        exact sub_eq_zero.mp (Prod.ext
          (e0.symm.injective (Subtype.ext (hsum.trans (by simp))))
          (Prod.ext
            (e1.symm.injective (Subtype.ext (h1'.trans (by simp))))
            (Prod.ext
              (e2.symm.injective (Subtype.ext (h2'.trans (by simp))))
              (e3.symm.injective (Subtype.ext (h3.trans (by simp))))))),
     fun v => by
        have hv : v ∈ E 0 ⊔ E 1 ⊔ E 2 ⊔ E 3 := hE.2.2.2.2.symm ▸ Submodule.mem_top
        rcases Submodule.mem_sup.mp hv with ⟨v012, h012, v3, hv3, rfl⟩
        rcases Submodule.mem_sup.mp h012 with ⟨v01, h01, v2, hv2, rfl⟩
        rcases Submodule.mem_sup.mp h01 with ⟨v0, hv0, v1, hv1, rfl⟩
        exact ⟨(e0 ⟨v0, hv0⟩, e1 ⟨v1, hv1⟩, e2 ⟨v2, hv2⟩, e3 ⟨v3, hv3⟩), by simp⟩⟩

private lemma dsum4Equiv_apply {F : Type} [Field F] {r : ℕ}
    (m : Fin 4 → Fin (r + 1)) (E : Fin 4 → Submodule F (Vec F r)) (hE)
    (e0 : E 0 ≃ₗ[F] Vec F (m 0).1) (e1 : E 1 ≃ₗ[F] Vec F (m 1).1)
    (e2 : E 2 ≃ₗ[F] Vec F (m 2).1) (e3 : E 3 ≃ₗ[F] Vec F (m 3).1) (z) :
    dsum4Equiv m E hE e0 e1 e2 e3 z =
      (e0.symm z.1).1 + (e1.symm z.2.1).1 + (e2.symm z.2.2.1).1 + (e3.symm z.2.2.2).1 := rfl

private lemma dsum4_inv0 {F : Type} [Field F] {r : ℕ} (m : Fin 4 → Fin (r + 1))
    (E : Fin 4 → Submodule F (Vec F r)) (hE) (e0 : E 0 ≃ₗ[F] Vec F (m 0).1)
    (e1 : E 1 ≃ₗ[F] Vec F (m 1).1) (e2 : E 2 ≃ₗ[F] Vec F (m 2).1)
    (e3 : E 3 ≃ₗ[F] Vec F (m 3).1) {v : Vec F r} (hv : v ∈ E 0) :
    (dsum4Equiv m E hE e0 e1 e2 e3).symm v = (e0 ⟨v, hv⟩, 0, 0, 0) :=
  (dsum4Equiv m E hE e0 e1 e2 e3).injective (by simp [dsum4Equiv_apply])

private lemma dsum4_inv1 {F : Type} [Field F] {r : ℕ} (m : Fin 4 → Fin (r + 1))
    (E : Fin 4 → Submodule F (Vec F r)) (hE) (e0 : E 0 ≃ₗ[F] Vec F (m 0).1)
    (e1 : E 1 ≃ₗ[F] Vec F (m 1).1) (e2 : E 2 ≃ₗ[F] Vec F (m 2).1)
    (e3 : E 3 ≃ₗ[F] Vec F (m 3).1) {v : Vec F r} (hv : v ∈ E 1) :
    (dsum4Equiv m E hE e0 e1 e2 e3).symm v = (0, e1 ⟨v, hv⟩, 0, 0) :=
  (dsum4Equiv m E hE e0 e1 e2 e3).injective (by simp [dsum4Equiv_apply])

private lemma dsum4_inv2 {F : Type} [Field F] {r : ℕ} (m : Fin 4 → Fin (r + 1))
    (E : Fin 4 → Submodule F (Vec F r)) (hE) (e0 : E 0 ≃ₗ[F] Vec F (m 0).1)
    (e1 : E 1 ≃ₗ[F] Vec F (m 1).1) (e2 : E 2 ≃ₗ[F] Vec F (m 2).1)
    (e3 : E 3 ≃ₗ[F] Vec F (m 3).1) {v : Vec F r} (hv : v ∈ E 2) :
    (dsum4Equiv m E hE e0 e1 e2 e3).symm v = (0, 0, e2 ⟨v, hv⟩, 0) :=
  (dsum4Equiv m E hE e0 e1 e2 e3).injective (by simp [dsum4Equiv_apply])

private lemma dsum4_inv3 {F : Type} [Field F] {r : ℕ} (m : Fin 4 → Fin (r + 1))
    (E : Fin 4 → Submodule F (Vec F r)) (hE) (e0 : E 0 ≃ₗ[F] Vec F (m 0).1)
    (e1 : E 1 ≃ₗ[F] Vec F (m 1).1) (e2 : E 2 ≃ₗ[F] Vec F (m 2).1)
    (e3 : E 3 ≃ₗ[F] Vec F (m 3).1) {v : Vec F r} (hv : v ∈ E 3) :
    (dsum4Equiv m E hE e0 e1 e2 e3).symm v = (0, 0, 0, e3 ⟨v, hv⟩) :=
  (dsum4Equiv m E hE e0 e1 e2 e3).injective (by simp [dsum4Equiv_apply])

private lemma sq_fitting4_inv_eof {F : Type} [Field F] {r : ℕ}
    (m : Fin 4 → Fin (r + 1)) (E : Fin 4 → Submodule F (Vec F r)) (hE)
    (e0 : E 0 ≃ₗ[F] Vec F (m 0).1) (e1 : E 1 ≃ₗ[F] Vec F (m 1).1)
    (e2 : E 2 ≃ₗ[F] Vec F (m 2).1) (e3 : E 3 ≃ₗ[F] Vec F (m 3).1)
    (B : Module.End F (Vec F (m 0).1 × Vec F (m 1).1 × Vec F (m 2).1 × Vec F (m 3).1))
    (hk0 : ∀ z, z ∈ LinearMap.ker (B ^ r) ↔ z.2 = 0)
    (hk1 : ∀ z, z ∈ LinearMap.ker ((B + 1) ^ r) ↔ z.1 = 0 ∧ z.2.2 = 0)
    (hk2 : ∀ z, z ∈ LinearMap.ker ((B - 1) ^ r) ↔ z.1 = 0 ∧ z.2.1 = 0 ∧ z.2.2.2 = 0)
    (hk3 : ∀ z, z ∈ LinearMap.range ((B * (B + 1) * (B - 1)) ^ r) ↔
      z.1 = 0 ∧ z.2.1 = 0 ∧ z.2.2.1 = 0) :
    let eAll := dsum4Equiv m E hE e0 e1 e2 e3
    let M : Module.End F (Vec F r) := eAll.toLinearMap.comp (B.comp eAll.symm.toLinearMap)
    (![LinearMap.ker (M ^ r), LinearMap.ker ((M + 1) ^ r), LinearMap.ker ((M - 1) ^ r),
      LinearMap.range ((M * (M + 1) * (M - 1)) ^ r)] : Fin 4 → Submodule F (Vec F r)) = E := by
  intro eAll M
  have hpowM := conj_shift_pow eAll B
  ext i v; fin_cases i
  · change (M ^ r) v = 0 ↔ v ∈ E 0
    have h0r := congr_arg (fun f : Module.End F _ => f v) (hpowM 0 r)
    simp only [zero_smul, add_zero, LinearMap.coe_comp, LinearEquiv.coe_coe,
      Function.comp_apply] at h0r
    rw [h0r, EmbeddingLike.map_eq_zero_iff, ← LinearMap.mem_ker, hk0]
    refine ⟨fun h => ?_, fun hv => by rw [dsum4_inv0 m E hE e0 e1 e2 e3 hv]; rfl⟩
    rw [← eAll.apply_symm_apply v, dsum4Equiv_apply,
      show (eAll.symm v).2.1 = 0 from congr_arg Prod.fst h,
      show (eAll.symm v).2.2.1 = 0 from congr_arg (fun q => q.2.1) h,
      show (eAll.symm v).2.2.2 = 0 from congr_arg (fun q => q.2.2) h]
    simp
  · change ((M + 1) ^ r) v = 0 ↔ v ∈ E 1
    have h1r := congr_arg (fun f : Module.End F _ => f v) (hpowM 1 r)
    simp only [one_smul, LinearMap.coe_comp, LinearEquiv.coe_coe, Function.comp_apply] at h1r
    rw [h1r, EmbeddingLike.map_eq_zero_iff, ← LinearMap.mem_ker, hk1]
    refine ⟨fun ⟨h0, h23⟩ => ?_,
      fun hv => by rw [dsum4_inv1 m E hE e0 e1 e2 e3 hv]; exact ⟨rfl, rfl⟩⟩
    rw [← eAll.apply_symm_apply v, dsum4Equiv_apply, h0,
      show (eAll.symm v).2.2.1 = 0 from congr_arg Prod.fst h23,
      show (eAll.symm v).2.2.2 = 0 from congr_arg Prod.snd h23]
    simp
  · change ((M - 1) ^ r) v = 0 ↔ v ∈ E 2
    have h2r := congr_arg (fun f : Module.End F _ => f v) (conj_sub1_pow eAll B r)
    simp only [LinearMap.coe_comp, LinearEquiv.coe_coe, Function.comp_apply] at h2r
    rw [h2r, EmbeddingLike.map_eq_zero_iff, ← LinearMap.mem_ker, hk2]
    refine ⟨fun ⟨h0, h1, h3⟩ => ?_,
      fun hv => by rw [dsum4_inv2 m E hE e0 e1 e2 e3 hv]; exact ⟨rfl, rfl, rfl⟩⟩
    rw [← eAll.apply_symm_apply v, dsum4Equiv_apply, h0, h1, h3]
    simp
  · change v ∈ LinearMap.range ((M * (M + 1) * (M - 1)) ^ r) ↔ v ∈ E 3
    rw [show (M * (M + 1) * (M - 1)) ^ r =
      eAll.toLinearMap.comp (((B * (B + 1) * (B - 1)) ^ r).comp eAll.symm.toLinearMap) from
      conj_prod3_pow eAll B r]
    have hiff : v ∈ LinearMap.range
        (eAll.toLinearMap.comp (((B * (B + 1) * (B - 1)) ^ r).comp eAll.symm.toLinearMap)) ↔
        eAll.symm v ∈ LinearMap.range ((B * (B + 1) * (B - 1)) ^ r) :=
      ⟨fun ⟨w, hw⟩ => ⟨eAll.symm w, eAll.injective (by simpa using hw)⟩,
       fun ⟨u, hu⟩ => ⟨eAll u, by simp [hu]⟩⟩
    rw [hiff, hk3]
    refine ⟨fun ⟨h0, h1, h2'⟩ => ?_,
      fun hv => by rw [dsum4_inv3 m E hE e0 e1 e2 e3 hv]; exact ⟨rfl, rfl, rfl⟩⟩
    rw [← eAll.apply_symm_apply v, dsum4Equiv_apply, h0, h1, h2']
    simp

private lemma sq_fitting4_a3_inj {F : Type} [Field F] {r m3 : ℕ}
    (M : Module.End F (Vec F r)) (E : Fin 4 → Submodule F (Vec F r))
    (hdis3 : Disjoint (E 0 ⊔ E 1 ⊔ E 2) (E 3))
    (hME0 : LinearMap.ker (M ^ r) = E 0) (hME1 : LinearMap.ker ((M + 1) ^ r) = E 1)
    (hME2 : LinearMap.ker ((M - 1) ^ r) = E 2)
    (e3 : E 3 ≃ₗ[F] Vec F m3) (inv3 : ∀ x ∈ E 3, M x ∈ E 3) :
    let A3 : Module.End F (Vec F m3) :=
      e3.toLinearMap.comp ((M.restrict inv3).comp e3.symm.toLinearMap)
    Function.Injective A3 ∧ Function.Injective ⇑(A3 + 1) ∧ Function.Injective ⇑(A3 - 1) := by
  intro A3
  have hdis : ∀ {i : Fin 3} {x : Vec F r}, x ∈ E 3 → x ∈ E i.castSucc → x = 0 := by
    intro i x hx3 hxi
    refine Submodule.disjoint_def.mp hdis3 x ?_ hx3
    fin_cases i
    · exact Submodule.mem_sup_left (Submodule.mem_sup_left hxi)
    · exact Submodule.mem_sup_left (Submodule.mem_sup_right hxi)
    · exact Submodule.mem_sup_right hxi
  have hpow0 : ∀ {g : Module.End F (Vec F r)} {x : Vec F r}, g x = 0 → (g ^ r) x = 0 := by
    intro g x hx; cases r with
    | zero => exact Subsingleton.elim _ _
    | succ _ => rw [pow_succ, Module.End.mul_apply, hx, map_zero]
  refine ⟨LinearMap.ker_eq_bot.mp (eq_bot_iff.mpr fun u hu => ?_),
    LinearMap.ker_eq_bot.mp (eq_bot_iff.mpr fun u hu => ?_),
    LinearMap.ker_eq_bot.mp (eq_bot_iff.mpr fun u hu => ?_)⟩
  · have h1 := congr_arg e3.symm hu
    simp only [map_zero, A3, LinearMap.coe_comp, LinearEquiv.coe_coe,
      Function.comp_apply, e3.symm_apply_apply] at h1
    exact e3.symm.injective (Subtype.ext ((hdis (i := 0) (e3.symm u).2
      (hME0 ▸ LinearMap.mem_ker.mpr (hpow0 (congr_arg Subtype.val h1)))).trans (by simp)))
  · have h1 := congr_arg e3.symm hu
    simp only [LinearMap.add_apply, Module.End.one_apply, map_add, map_zero, A3,
      LinearMap.coe_comp, LinearEquiv.coe_coe, Function.comp_apply, e3.symm_apply_apply] at h1
    exact e3.symm.injective (Subtype.ext ((hdis (i := 1) (e3.symm u).2
      (hME1 ▸ LinearMap.mem_ker.mpr (hpow0 (congr_arg Subtype.val h1)))).trans (by simp)))
  · have h1 := congr_arg e3.symm hu
    simp only [LinearMap.sub_apply, Module.End.one_apply, map_sub, map_zero, A3,
      LinearMap.coe_comp, LinearEquiv.coe_coe, Function.comp_apply, e3.symm_apply_apply] at h1
    exact e3.symm.injective (Subtype.ext ((hdis (i := 2) (e3.symm u).2
      (hME2 ▸ LinearMap.mem_ker.mpr (hpow0 (congr_arg Subtype.val h1)))).trans (by simp)))

private lemma dsum4_ri0 {F : Type} [Field F] {r : ℕ} (m : Fin 4 → Fin (r + 1))
    (E : Fin 4 → Submodule F (Vec F r)) (hE) (e0 : E 0 ≃ₗ[F] Vec F (m 0).1)
    (e1 : E 1 ≃ₗ[F] Vec F (m 1).1) (e2 : E 2 ≃ₗ[F] Vec F (m 2).1)
    (e3 : E 3 ≃ₗ[F] Vec F (m 3).1) (N0 N1 N2 A3) (inv0) :
    let eAll := dsum4Equiv m E hE e0 e1 e2 e3
    let M : Module.End F (Vec F r) :=
      eAll.toLinearMap.comp ((mkBlock4 N0 N1 N2 A3).comp eAll.symm.toLinearMap)
    e0.toLinearMap.comp ((M.restrict inv0).comp e0.symm.toLinearMap) = N0 := by
  intro eAll M; refine LinearMap.ext fun u => e0.symm.injective ?_
  rw [LinearMap.comp_apply, LinearEquiv.coe_coe, e0.symm_apply_apply]; refine Subtype.ext ?_
  change eAll (mkBlock4 N0 N1 N2 A3 (eAll.symm (e0.symm u).1)) = (e0.symm (N0 u)).1
  rw [dsum4_inv0 m E hE e0 e1 e2 e3 (e0.symm u).2, e0.apply_symm_apply]
  simp [eAll, dsum4Equiv_apply, mkBlock4]

private lemma dsum4_ri1 {F : Type} [Field F] {r : ℕ} (m : Fin 4 → Fin (r + 1))
    (E : Fin 4 → Submodule F (Vec F r)) (hE) (e0 : E 0 ≃ₗ[F] Vec F (m 0).1)
    (e1 : E 1 ≃ₗ[F] Vec F (m 1).1) (e2 : E 2 ≃ₗ[F] Vec F (m 2).1)
    (e3 : E 3 ≃ₗ[F] Vec F (m 3).1) (N0 N1 N2 A3) (inv1) :
    let eAll := dsum4Equiv m E hE e0 e1 e2 e3
    let M : Module.End F (Vec F r) :=
      eAll.toLinearMap.comp ((mkBlock4 N0 N1 N2 A3).comp eAll.symm.toLinearMap)
    e1.toLinearMap.comp (((M + 1).restrict inv1).comp e1.symm.toLinearMap) = N1 := by
  intro eAll M; refine LinearMap.ext fun u => e1.symm.injective ?_
  rw [LinearMap.comp_apply, LinearEquiv.coe_coe, e1.symm_apply_apply]; refine Subtype.ext ?_
  change eAll (mkBlock4 N0 N1 N2 A3 (eAll.symm (e1.symm u).1)) + (e1.symm u).1 =
    (e1.symm (N1 u)).1
  rw [dsum4_inv1 m E hE e0 e1 e2 e3 (e1.symm u).2, e1.apply_symm_apply]
  simp [eAll, dsum4Equiv_apply, mkBlock4]

private lemma dsum4_ri2 {F : Type} [Field F] {r : ℕ} (m : Fin 4 → Fin (r + 1))
    (E : Fin 4 → Submodule F (Vec F r)) (hE) (e0 : E 0 ≃ₗ[F] Vec F (m 0).1)
    (e1 : E 1 ≃ₗ[F] Vec F (m 1).1) (e2 : E 2 ≃ₗ[F] Vec F (m 2).1)
    (e3 : E 3 ≃ₗ[F] Vec F (m 3).1) (N0 N1 N2 A3) (inv2) :
    let eAll := dsum4Equiv m E hE e0 e1 e2 e3
    let M : Module.End F (Vec F r) :=
      eAll.toLinearMap.comp ((mkBlock4 N0 N1 N2 A3).comp eAll.symm.toLinearMap)
    e2.toLinearMap.comp (((M - 1).restrict inv2).comp e2.symm.toLinearMap) = N2 := by
  intro eAll M; refine LinearMap.ext fun u => e2.symm.injective ?_
  rw [LinearMap.comp_apply, LinearEquiv.coe_coe, e2.symm_apply_apply]; refine Subtype.ext ?_
  change eAll (mkBlock4 N0 N1 N2 A3 (eAll.symm (e2.symm u).1)) - (e2.symm u).1 =
    (e2.symm (N2 u)).1
  rw [dsum4_inv2 m E hE e0 e1 e2 e3 (e2.symm u).2, e2.apply_symm_apply]
  simp [eAll, dsum4Equiv_apply, mkBlock4]

private lemma dsum4_ri3 {F : Type} [Field F] {r : ℕ} (m : Fin 4 → Fin (r + 1))
    (E : Fin 4 → Submodule F (Vec F r)) (hE) (e0 : E 0 ≃ₗ[F] Vec F (m 0).1)
    (e1 : E 1 ≃ₗ[F] Vec F (m 1).1) (e2 : E 2 ≃ₗ[F] Vec F (m 2).1)
    (e3 : E 3 ≃ₗ[F] Vec F (m 3).1) (N0 N1 N2 A3) (inv3) :
    let eAll := dsum4Equiv m E hE e0 e1 e2 e3
    let M : Module.End F (Vec F r) :=
      eAll.toLinearMap.comp ((mkBlock4 N0 N1 N2 A3).comp eAll.symm.toLinearMap)
    e3.toLinearMap.comp ((M.restrict inv3).comp e3.symm.toLinearMap) = A3 := by
  intro eAll M; refine LinearMap.ext fun u => e3.symm.injective ?_
  rw [LinearMap.comp_apply, LinearEquiv.coe_coe, e3.symm_apply_apply]; refine Subtype.ext ?_
  change eAll (mkBlock4 N0 N1 N2 A3 (eAll.symm (e3.symm u).1)) = (e3.symm (A3 u)).1
  rw [dsum4_inv3 m E hE e0 e1 e2 e3 (e3.symm u).2, e3.apply_symm_apply]
  simp [eAll, dsum4Equiv_apply, mkBlock4]

private lemma dsum4_li {F : Type} [Field F] {r : ℕ} (m : Fin 4 → Fin (r + 1))
    (E : Fin 4 → Submodule F (Vec F r)) (hE) (e0 : E 0 ≃ₗ[F] Vec F (m 0).1)
    (e1 : E 1 ≃ₗ[F] Vec F (m 1).1) (e2 : E 2 ≃ₗ[F] Vec F (m 2).1)
    (e3 : E 3 ≃ₗ[F] Vec F (m 3).1) (M : Module.End F (Vec F r)) (inv0 inv1 inv2 inv3) :
    let eAll := dsum4Equiv m E hE e0 e1 e2 e3
    eAll.toLinearMap.comp ((mkBlock4
      (e0.toLinearMap.comp ((M.restrict inv0).comp e0.symm.toLinearMap))
      (e1.toLinearMap.comp (((M + 1).restrict inv1).comp e1.symm.toLinearMap))
      (e2.toLinearMap.comp (((M - 1).restrict inv2).comp e2.symm.toLinearMap))
      (e3.toLinearMap.comp ((M.restrict inv3).comp e3.symm.toLinearMap))).comp
        eAll.symm.toLinearMap) = M := by
  intro eAll; refine LinearMap.ext fun v => ?_
  change eAll (mkBlock4 _ _ _ _ (eAll.symm v)) = M v
  conv_rhs => rw [← eAll.apply_symm_apply v]
  set z := eAll.symm v
  simp only [eAll, dsum4Equiv_apply, mkBlock4, LinearMap.coe_mk, AddHom.coe_mk,
    LinearMap.coe_comp, LinearEquiv.coe_coe, Function.comp_apply, LinearMap.sub_apply,
    LinearMap.add_apply, Module.End.one_apply, map_sub, map_add, Submodule.coe_sub,
    Submodule.coe_add, e0.symm_apply_apply, e1.symm_apply_apply, e2.symm_apply_apply,
    e3.symm_apply_apply, LinearMap.restrict_apply]
  abel

private lemma sq_fitting4_fiber (F : Type) [Field F] [Fintype F] (h2 : (2 : F) ≠ 0) (r : ℕ)
    (P : ℕ → ℕ → ℕ → Prop) [∀ a b c, Decidable (P a b c)]
    (m : Fin 4 → Fin (r + 1))
    (E : {E : Fin 4 → Submodule F (Vec F r) //
      (∀ i, Module.finrank F (E i) = (m i).1) ∧ Disjoint (E 0) (E 1) ∧
      Disjoint (E 0 ⊔ E 1) (E 2) ∧ Disjoint (E 0 ⊔ E 1 ⊔ E 2) (E 3) ∧
      E 0 ⊔ E 1 ⊔ E 2 ⊔ E 3 = ⊤}) :
    let Eof (M : Module.End F (Vec F r)) : Fin 4 → Submodule F (Vec F r) :=
      ![LinearMap.ker (M ^ r), LinearMap.ker ((M + 1) ^ r), LinearMap.ker ((M - 1) ^ r),
        LinearMap.range ((M * (M + 1) * (M - 1)) ^ r)]
    Nat.card {M : {M : Module.End F (Vec F r) //
        P (Module.finrank F (LinearMap.ker M))
          (Module.finrank F (LinearMap.ker (M + 1)))
          (Module.finrank F (LinearMap.ker (M - 1)))} // Eof M.1 = E.1} =
      ∑ n0 ∈ Finset.range ((m 0).1 + 1),
      ∑ n1 ∈ Finset.range ((m 1).1 + 1),
      ∑ n2 ∈ Finset.range ((m 2).1 + 1),
        if P n0 n1 n2 then
          nilNullCard F (m 0).1 n0 * nilNullCard F (m 1).1 n1 *
            nilNullCard F (m 2).1 n2 * avoid3Card F (m 3).1
        else 0 := by
  intro Eof
  let Mtype := {M : Module.End F (Vec F r) //
    P (Module.finrank F (LinearMap.ker M))
      (Module.finrank F (LinearMap.ker (M + 1)))
      (Module.finrank F (LinearMap.ker (M - 1)))}
  -- Identify `Vec F r` with `Prod4 = Vec (m 0) x Vec (m 1) x Vec (m 2) x Vec (m 3)` along `E`!
  let e0 : E.1 0 ≃ₗ[F] Vec F (m 0).1 := LinearEquiv.ofFinrankEq _ _ (by rw [E.2.1 0, finrank_vec])
  let e1 : E.1 1 ≃ₗ[F] Vec F (m 1).1 := LinearEquiv.ofFinrankEq _ _ (by rw [E.2.1 1, finrank_vec])
  let e2 : E.1 2 ≃ₗ[F] Vec F (m 2).1 := LinearEquiv.ofFinrankEq _ _ (by rw [E.2.1 2, finrank_vec])
  let e3 : E.1 3 ≃ₗ[F] Vec F (m 3).1 := LinearEquiv.ofFinrankEq _ _ (by rw [E.2.1 3, finrank_vec])
  let Btype : Type := Vec F (m 0).1 × Vec F (m 1).1 × Vec F (m 2).1 × Vec F (m 3).1
  let eAll : Btype ≃ₗ[F] Vec F r := dsum4Equiv m E.1 E.2 e0 e1 e2 e3
  let NilT (k : ℕ) := {N : Module.End F (Vec F k) // N ^ k = 0}
  let AvT (k : ℕ) := {A : Module.End F (Vec F k) //
    Function.Injective A ∧ Function.Injective ⇑(A + 1) ∧ Function.Injective ⇑(A - 1)}
  let mkBlock := @mkBlock4 F _ (m 0).1 (m 1).1 (m 2).1 (m 3).1
  let Tup := {T : NilT (m 0).1 × NilT (m 1).1 × NilT (m 2).1 × AvT (m 3).1 //
    P (Module.finrank F (LinearMap.ker T.1.1))
      (Module.finrank F (LinearMap.ker T.2.1.1))
      (Module.finrank F (LinearMap.ker T.2.2.1.1))}
  have hmle : ∀ i : Fin 4, (m i).1 ≤ r := fun i => E.2.1 i ▸ finrank_sub_le (E.1 i)
  have hkerBlock := mkBlock4_ker_props (F := F) (m3 := (m 3).1) h2 (hmle 0) (hmle 1) (hmle 2)
  have hbij : {M : Mtype // Eof M.1 = E.1} ≃ Tup :=
    { toFun := fun ⟨M, hM⟩ =>
        have hME0 : LinearMap.ker (M.1 ^ r) = E.1 0 := congr_fun hM 0
        have hME1 : LinearMap.ker ((M.1 + 1) ^ r) = E.1 1 := congr_fun hM 1
        have hME2 : LinearMap.ker ((M.1 - 1) ^ r) = E.1 2 := congr_fun hM 2
        have hME3 : LinearMap.range ((M.1 * (M.1 + 1) * (M.1 - 1)) ^ r) = E.1 3 := congr_fun hM 3
        have inv0 : ∀ x ∈ E.1 0, M.1 x ∈ E.1 0 := fun x hx => by
          rw [← hME0] at hx ⊢; change (M.1 ^ r) (M.1 x) = 0
          rw [← Module.End.mul_apply, ← pow_succ, pow_succ', Module.End.mul_apply,
            LinearMap.mem_ker.mp hx, map_zero]
        have inv1 : ∀ x ∈ E.1 1, (M.1 + 1) x ∈ E.1 1 := fun x hx => by
          rw [← hME1] at hx ⊢; change ((M.1 + 1) ^ r) ((M.1 + 1) x) = 0
          rw [← Module.End.mul_apply, ← pow_succ, pow_succ', Module.End.mul_apply,
            LinearMap.mem_ker.mp hx, map_zero]
        have inv2 : ∀ x ∈ E.1 2, (M.1 - 1) x ∈ E.1 2 := fun x hx => by
          rw [← hME2] at hx ⊢; change ((M.1 - 1) ^ r) ((M.1 - 1) x) = 0
          rw [← Module.End.mul_apply, ← pow_succ, pow_succ', Module.End.mul_apply,
            LinearMap.mem_ker.mp hx, map_zero]
        have inv3 : ∀ x ∈ E.1 3, M.1 x ∈ E.1 3 := fun x hx => by
          rw [← hME3] at hx ⊢; rcases hx with ⟨y, rfl⟩
          have hc : Commute M.1 ((M.1 * (M.1 + 1) * (M.1 - 1)) ^ r) :=
            ((((Commute.refl _).mul_right ((Commute.refl _).add_right (Commute.one_right
              _))).mul_right
              ((Commute.refl _).sub_right (Commute.one_right _))).pow_right r)
          exact ⟨M.1 y, congr_arg (fun f : Module.End F _ => f y) hc.symm.eq⟩
        let N0 : Module.End F (Vec F (m 0).1) :=
          e0.toLinearMap.comp ((M.1.restrict inv0).comp e0.symm.toLinearMap)
        let N1 : Module.End F (Vec F (m 1).1) :=
          e1.toLinearMap.comp (((M.1 + 1).restrict inv1).comp e1.symm.toLinearMap)
        let N2 : Module.End F (Vec F (m 2).1) :=
          e2.toLinearMap.comp (((M.1 - 1).restrict inv2).comp e2.symm.toLinearMap)
        let A3 : Module.End F (Vec F (m 3).1) :=
          e3.toLinearMap.comp ((M.1.restrict inv3).comp e3.symm.toLinearMap)
        have hN0 : N0 ^ (m 0).1 = 0 := restrict_pow_zero M.1 (E.1 0) e0 inv0 hME0
        have hN1 : N1 ^ (m 1).1 = 0 := restrict_pow_zero (M.1 + 1) (E.1 1) e1 inv1 hME1
        have hN2 : N2 ^ (m 2).1 = 0 := restrict_pow_zero (M.1 - 1) (E.1 2) e2 inv2 hME2
        have hA3 := sq_fitting4_a3_inj M.1 E.1 E.2.2.2.2.1 hME0 hME1 hME2 e3 inv3
        have hconj : ∀ z : Btype, M.1 (eAll z) = eAll (mkBlock N0 N1 N2 A3 z) := fun z => by
          change M.1 ((e0.symm z.1).1 + (e1.symm z.2.1).1 + (e2.symm z.2.2.1).1 +
              (e3.symm z.2.2.2).1) =
            (e0.symm (N0 z.1)).1 + (e1.symm ((N1 - 1) z.2.1)).1 +
              (e2.symm ((N2 + 1) z.2.2.1)).1 + (e3.symm (A3 z.2.2.2)).1
          simp only [N0, N1, N2, A3, LinearMap.sub_apply, LinearMap.add_apply,
            Module.End.one_apply, LinearMap.coe_comp, LinearEquiv.coe_coe, Function.comp_apply,
            map_sub, map_add, Submodule.coe_sub, Submodule.coe_add,
            e0.symm_apply_apply, e1.symm_apply_apply, e2.symm_apply_apply, e3.symm_apply_apply,
            LinearMap.restrict_apply]
          abel
        have hk := hkerBlock (⟨N0, hN0⟩, ⟨N1, hN1⟩, ⟨N2, hN2⟩, ⟨A3, hA3⟩)
        have k0 := (finrank_ker_conj_0 eAll M.1 (mkBlock N0 N1 N2 A3) hconj).trans hk.1
        have k1 := (finrank_ker_conj_p1 eAll M.1 (mkBlock N0 N1 N2 A3) hconj).trans hk.2.1
        have k2 := (finrank_ker_conj_m1 eAll M.1 (mkBlock N0 N1 N2 A3) hconj).trans hk.2.2.1
        ⟨(⟨N0, hN0⟩, ⟨N1, hN1⟩, ⟨N2, hN2⟩, ⟨A3, hA3⟩), by
          dsimp only; rw [← k0, ← k1, ← k2]; exact M.2⟩
      invFun := fun T =>
        let B := mkBlock T.1.1.1 T.1.2.1.1 T.1.2.2.1.1 T.1.2.2.2.1
        let M : Module.End F (Vec F r) := eAll.toLinearMap.comp (B.comp eAll.symm.toLinearMap)
        have hk := hkerBlock T.1
        have hcB : ∀ z, M (eAll z) = eAll (B z) := fun z => by
          change eAll (B (eAll.symm (eAll z))) = eAll (B z); rw [eAll.symm_apply_apply]
        have hMP : P (Module.finrank F (LinearMap.ker M))
            (Module.finrank F (LinearMap.ker (M + 1)))
            (Module.finrank F (LinearMap.ker (M - 1))) := by
          rw [(finrank_ker_conj_0 eAll M B hcB).trans hk.1,
              (finrank_ker_conj_p1 eAll M B hcB).trans hk.2.1,
              (finrank_ker_conj_m1 eAll M B hcB).trans hk.2.2.1]
          exact T.2
        ⟨⟨M, hMP⟩, sq_fitting4_inv_eof m E.1 E.2 e0 e1 e2 e3 B
          hk.2.2.2.1 hk.2.2.2.2.1 hk.2.2.2.2.2.1 hk.2.2.2.2.2.2⟩
      left_inv := fun ⟨M, _⟩ => Subtype.ext (Subtype.ext
        (dsum4_li m E.1 E.2 e0 e1 e2 e3 M.1 _ _ _ _))
      right_inv := fun T => Subtype.ext (Prod.ext
        (Subtype.ext (dsum4_ri0 m E.1 E.2 e0 e1 e2 e3 _ _ _ _ _))
        (Prod.ext (Subtype.ext (dsum4_ri1 m E.1 E.2 e0 e1 e2 e3 _ _ _ _ _))
          (Prod.ext (Subtype.ext (dsum4_ri2 m E.1 E.2 e0 e1 e2 e3 _ _ _ _ _))
            (Subtype.ext (dsum4_ri3 m E.1 E.2 e0 e1 e2 e3 _ _ _ _ _))))) }
  exact (Nat.card_congr hbij).trans
    (card_fitting4_tup F (m 0).1 (m 1).1 (m 2).1 (m 3).1 P)

/-- Four-way generalized-eigenspace decomposition at `{0, -1, 1}` over any field with `2 != 0`. -/
private lemma sq_fitting4_card (F : Type) [Field F] [Fintype F] (h2 : (2 : F) ≠ 0) (r : ℕ)
    (P : ℕ → ℕ → ℕ → Prop) [∀ a b c, Decidable (P a b c)] :
    Nat.card
      {M : Module.End F (Vec F r) //
        P (Module.finrank F (LinearMap.ker M))
          (Module.finrank F (LinearMap.ker (M + 1)))
          (Module.finrank F (LinearMap.ker (M - 1)))} =
      ∑ m : Fin 4 → Fin (r + 1),
        dsum4Card F r (fun i => (m i).1) *
          (∑ n0 ∈ Finset.range ((m 0).1 + 1),
           ∑ n1 ∈ Finset.range ((m 1).1 + 1),
           ∑ n2 ∈ Finset.range ((m 2).1 + 1),
             if P n0 n1 n2 then
               nilNullCard F (m 0).1 n0 * nilNullCard F (m 1).1 n1 *
                 nilNullCard F (m 2).1 n2 * avoid3Card F (m 3).1
             else 0) := by
  classical
  let Eof (M : Module.End F (Vec F r)) : Fin 4 → Submodule F (Vec F r) :=
    ![LinearMap.ker (M ^ r), LinearMap.ker ((M + 1) ^ r), LinearMap.ker ((M - 1) ^ r),
      LinearMap.range ((M * (M + 1) * (M - 1)) ^ r)]
  have hEof : ∀ M : Module.End F (Vec F r),
      Disjoint (Eof M 0) (Eof M 1) ∧ Disjoint (Eof M 0 ⊔ Eof M 1) (Eof M 2) ∧
      Disjoint (Eof M 0 ⊔ Eof M 1 ⊔ Eof M 2) (Eof M 3) ∧
      Eof M 0 ⊔ Eof M 1 ⊔ Eof M 2 ⊔ Eof M 3 = ⊤ := by
    intro M
    have c01 : Commute M (M + 1) := (Commute.refl M).add_right (Commute.one_right M)
    have c02 : Commute M (M - 1) := (Commute.refl M).sub_right (Commute.one_right M)
    have c12 : Commute (M + 1) (M - 1) :=
      ((Commute.refl M).add_left (Commute.one_left M)).sub_right (Commute.one_right (M + 1))
    have s01 := ker_mul_pow_eq_sup M (M + 1) c01 (-1) 1
      (Commute.one_right (-1)) (Commute.one_left M).neg_left (Commute.one_left (M + 1)).neg_left
      (Commute.one_left M) (Commute.one_left (M + 1)) (by apply LinearMap.ext; intro v; simp) r
    have s012 : Disjoint (LinearMap.ker ((M * (M + 1)) ^ r)) (LinearMap.ker ((M - 1) ^ r)) ∧
        LinearMap.ker ((M * (M + 1) * (M - 1)) ^ r) =
          LinearMap.ker ((M * (M + 1)) ^ r) ⊔ LinearMap.ker ((M - 1) ^ r) := by
      let u₁ : Module.End F (Vec F r) := (2 : F)⁻¹ • 1
      let u₂ : Module.End F (Vec F r) := -((2 : F)⁻¹ • (M + (2 : F) • 1))
      have hb : u₁ * (M * (M + 1)) + u₂ * (M - 1) = 1 := LinearMap.ext fun v => by
        simp only [u₁, u₂, LinearMap.add_apply, Module.End.mul_apply, LinearMap.neg_apply,
          LinearMap.smul_apply, LinearMap.sub_apply, Module.End.one_apply, map_sub, map_add]
        have hlin : (2 : F)⁻¹ • M (M v) + (2 : F)⁻¹ • M v +
            (-((2 : F)⁻¹ • (M (M v) + (2 : F) • M v)) - -((2 : F)⁻¹ • (M v + (2 : F) • v))) =
            (2 : F)⁻¹ • ((2 : F) • v) := by
          simp only [smul_add, two_smul]; abel
        rw [hlin, inv_smul_smul₀ h2]
      exact ker_mul_pow_eq_sup (M * (M + 1)) (M - 1) (c02.mul_left c12) u₁ u₂
        ((Commute.one_left u₂).smul_left _) ((Commute.one_left _).smul_left _)
        ((Commute.one_left _).smul_left _)
        (((((Commute.refl M).add_left ((Commute.one_left M).smul_left (2 : F))).mul_right
          (c01.add_left ((Commute.one_left (M + 1)).smul_left (2 : F)))).smul_left _).neg_left)
        ((((c02.add_left ((Commute.one_left _).smul_left (2 : F))).smul_left _).neg_left))
        hb r
    have sfit := fitting_isCompl (finrank_vec F _ : Module.finrank F (Vec F r) = r)
      (M * (M + 1) * (M - 1))
    have e0 : Eof M 0 = LinearMap.ker (M ^ r) := rfl
    have e1 : Eof M 1 = LinearMap.ker ((M + 1) ^ r) := rfl
    have e2 : Eof M 2 = LinearMap.ker ((M - 1) ^ r) := rfl
    have e3 : Eof M 3 = LinearMap.range ((M * (M + 1) * (M - 1)) ^ r) := rfl
    rw [e0, e1, e2, e3, ← s01.2, ← s012.2]
    exact ⟨s01.1, s012.1, sfit.1, sfit.2⟩
  refine card_eq_sum_mul_fiber
    (fun M : {M : Module.End F (Vec F r) //
        P (Module.finrank F (LinearMap.ker M))
          (Module.finrank F (LinearMap.ker (M + 1)))
          (Module.finrank F (LinearMap.ker (M - 1)))} =>
      fun i : Fin 4 => (⟨Module.finrank F (Eof M.1 i),
        Nat.lt_succ_of_le (finrank_sub_le _)⟩ : Fin (r + 1)))
    Finset.univ (fun _ => Finset.mem_univ _)
    (fun M => Eof M.1)
    (fun m E => (∀ i, Module.finrank F (E i) = (m i).1) ∧ Disjoint (E 0) (E 1) ∧
      Disjoint (E 0 ⊔ E 1) (E 2) ∧ Disjoint (E 0 ⊔ E 1 ⊔ E 2) (E 3) ∧
      E 0 ⊔ E 1 ⊔ E 2 ⊔ E 3 = ⊤)
    (fun M => ⟨fun _ => rfl, hEof M.1⟩)
    (fun m => ∑ n0 ∈ Finset.range ((m 0).1 + 1), ∑ n1 ∈ Finset.range ((m 1).1 + 1),
      ∑ n2 ∈ Finset.range ((m 2).1 + 1),
        if P n0 n1 n2 then
          nilNullCard F (m 0).1 n0 * nilNullCard F (m 1).1 n1 *
            nilNullCard F (m 2).1 n2 * avoid3Card F (m 3).1
        else 0)
    fun m _ E hE => ?_
  rw [← sq_fitting4_fiber F h2 r P m ⟨E, hE⟩]
  exact Nat.card_congr
    { toFun := fun ⟨M, _, hME⟩ => ⟨M, hME⟩
      invFun := fun ⟨M, hME⟩ =>
        ⟨M, funext fun i => Fin.ext ((congr_arg (fun S : Submodule F (Vec F r) =>
          Module.finrank F S)
          (congr_fun hME i)).trans (hE.1 i)), hME⟩
      left_inv := fun ⟨_, _, _⟩ => rfl
      right_inv := fun _ => rfl }

private lemma isPolyNat_avoid3 : ∀ m : ℕ, IsPolyNat fun F _ _ _ => avoid3Card F m := by
  intro m
  induction m using Nat.strong_induction_on with
  | h m ih =>
      let S : Finset (Fin 4 → Fin (m + 1)) :=
        Finset.univ.filter fun d => (d 3).1 < m
      have hsub : IsPoly fun F _ _ h2 =>
          (Fintype.card F : ℤ) ^ (m * m) -
            ∑ d ∈ S,
              (dsum4Card F m (fun i => (d i).1) : ℤ) *
                ((nilTotCard F (d 0).1 : ℤ) * (nilTotCard F (d 1).1 : ℤ) *
                  (nilTotCard F (d 2).1 : ℤ) * (avoid3Card F (d 3).1 : ℤ)) :=
        isPoly_sub (isPoly_pow_card (m * m))
          (isPoly_sum S fun d hd =>
            isPoly_mul (isPolyNat_dsum4 m _)
              (isPoly_mul
                (isPoly_mul (isPoly_mul (isPolyNat_nilTot _) (isPolyNat_nilTot _))
                  (isPolyNat_nilTot _))
                (ih (d 3).1 (Finset.mem_filter.mp hd).2)))
      rcases hsub with ⟨P, hP⟩
      refine ⟨P, fun F _ _ h2 => ?_⟩
      classical
      have htot := @sq_fitting4_card F _ _ h2 m (fun _ _ _ => True) (fun _ _ _ => instDecidableTrue)
      have hlhs : Nat.card {M : Module.End F (Vec F m) // True} = Fintype.card F ^ (m * m) := by
        rw [Nat.card_congr (Equiv.subtypeUnivEquiv fun _ => trivial), card_linMap]
      rw [hlhs] at htot
      have hsum_nil : ∀ k, ∑ n ∈ Finset.range (k + 1), nilNullCard F k n = nilTotCard F k := by
        intro k; unfold nilTotCard nilNullCard; symm
        exact (card_eq_sum_fiber (fun N : {N : Module.End F (Vec F k) // N ^ k = 0} =>
          Module.finrank F (LinearMap.ker N.1)) (Finset.range (k + 1))
          (fun _ => Finset.mem_range.mpr (Nat.lt_succ_of_le (finrank_sub_le _)))).trans
          (Finset.sum_congr rfl fun ν _ => Nat.card_congr
            { toFun := fun ⟨N, h⟩ => ⟨N.1, N.2, h⟩
              invFun := fun N => ⟨⟨N.1, N.2.1⟩, N.2.2⟩
              left_inv := fun _ => rfl
              right_inv := fun _ => rfl })
      have hsimp : ∀ d : Fin 4 → Fin (m + 1),
          (∑ n0 ∈ Finset.range ((d 0).1 + 1), ∑ n1 ∈ Finset.range ((d 1).1 + 1),
            ∑ n2 ∈ Finset.range ((d 2).1 + 1),
              nilNullCard F (d 0).1 n0 * nilNullCard F (d 1).1 n1 *
                nilNullCard F (d 2).1 n2 * avoid3Card F (d 3).1) =
          nilTotCard F (d 0).1 * nilTotCard F (d 1).1 *
            nilTotCard F (d 2).1 * avoid3Card F (d 3).1 := by
        intro d
        have s2 : ∀ a b, (∑ n2 ∈ Finset.range ((d 2).1 + 1),
            a * b * nilNullCard F (d 2).1 n2 * avoid3Card F (d 3).1) =
            a * b * nilTotCard F (d 2).1 * avoid3Card F (d 3).1 := fun a b => by
          rw [← Finset.sum_mul, ← Finset.mul_sum, hsum_nil]
        have s1 : ∀ a, (∑ n1 ∈ Finset.range ((d 1).1 + 1),
            a * nilNullCard F (d 1).1 n1 * nilTotCard F (d 2).1 * avoid3Card F (d 3).1) =
            a * nilTotCard F (d 1).1 * nilTotCard F (d 2).1 * avoid3Card F (d 3).1 := fun a => by
          rw [← Finset.sum_mul, ← Finset.sum_mul, ← Finset.mul_sum, hsum_nil]
        simp_rw [s2, s1, ← Finset.sum_mul, hsum_nil]
      simp_rw [if_true, hsimp] at htot
      let dTop : Fin 4 → Fin (m + 1) := ![0, 0, 0, Fin.last m]
      have hsplit : (Finset.univ : Finset (Fin 4 → Fin (m + 1))) =
          S ∪ (Finset.univ.filter fun d => (d 3).1 = m) := by
        ext d; simp [S]; have := (d 3).2; omega
      have hdisj : Disjoint S (Finset.univ.filter fun d => (d 3).1 = m) := by
        rw [Finset.disjoint_left]; intro d h1 h2
        have := (Finset.mem_filter.mp h1).2; have := (Finset.mem_filter.mp h2).2; omega
      rw [hsplit, Finset.sum_union hdisj] at htot
      have htop_sum : ∑ d ∈ Finset.univ.filter (fun d : Fin 4 → Fin (m + 1) => (d 3).1 = m),
          dsum4Card F m (fun i => (d i).1) *
            (nilTotCard F (d 0).1 * nilTotCard F (d 1).1 *
              nilTotCard F (d 2).1 * avoid3Card F (d 3).1) = avoid3Card F m := by
        rw [Finset.sum_eq_single dTop]
        · have hd1 : dsum4Card F m (fun i => (dTop i).1) = 1 := by
            unfold dsum4Card
            have : Unique {E : Fin 4 → Submodule F (Vec F m) //
                (∀ i, Module.finrank F (E i) = (dTop i).1) ∧ Disjoint (E 0) (E 1) ∧
                Disjoint (E 0 ⊔ E 1) (E 2) ∧ Disjoint (E 0 ⊔ E 1 ⊔ E 2) (E 3) ∧
                E 0 ⊔ E 1 ⊔ E 2 ⊔ E 3 = ⊤} :=
              { default := ⟨![⊥, ⊥, ⊥, ⊤], fun i => by
                    fin_cases i
                    exacts [finrank_bot F _, finrank_bot F _, finrank_bot F _,
                      (finrank_top F _).trans (finrank_vec F m)],
                  by simp, by simp, by simp, by simp⟩
                uniq := fun E => Subtype.ext (by
                  ext i : 1; fin_cases i
                  · exact Submodule.finrank_eq_zero.mp (E.2.1 0)
                  · exact Submodule.finrank_eq_zero.mp (E.2.1 1)
                  · exact Submodule.finrank_eq_zero.mp (E.2.1 2)
                  · exact Submodule.eq_top_of_finrank_eq (by
                      simpa [finrank_vec, dTop] using E.2.1 3)) }
            exact Nat.card_unique
          have hn0 : nilTotCard F 0 = 1 := by
            unfold nilTotCard
            have : Unique {N : Module.End F (Vec F 0) // N ^ 0 = 0} :=
              { default := ⟨0, Subsingleton.elim _ _⟩
                uniq := fun _ => Subtype.ext (Subsingleton.elim _ _) }
            exact Nat.card_unique
          simp [dTop, hd1, hn0]
        · intro d hd hne
          have hd3 : (d 3).1 = m := (Finset.mem_filter.mp hd).2
          have hsum_ne : (d 0).1 + (d 1).1 + (d 2).1 + (d 3).1 ≠ m := fun hs => hne (by
            ext i; rw [hd3] at hs
            have h0 : (d 0).1 = 0 := by omega
            have h1 : (d 1).1 = 0 := by omega
            have h2' : (d 2).1 = 0 := by omega
            fin_cases i <;> simp [dTop, h0, h1, h2', hd3])
          have hd0 : dsum4Card F m (fun i => (d i).1) = 0 := by
            unfold dsum4Card; rw [ncard_eq_zero_iff]
            refine ⟨fun ⟨E, hm, d1, d2, d3, ht⟩ => hsum_ne ?_⟩
            have f1 := Submodule.finrank_sup_add_finrank_inf_eq (E 0) (E 1)
            have f2 := Submodule.finrank_sup_add_finrank_inf_eq (E 0 ⊔ E 1) (E 2)
            have f3 := Submodule.finrank_sup_add_finrank_inf_eq (E 0 ⊔ E 1 ⊔ E 2) (E 3)
            rw [d1.eq_bot, finrank_bot, add_zero, hm 0, hm 1] at f1
            rw [d2.eq_bot, finrank_bot, add_zero, f1, hm 2] at f2
            rw [d3.eq_bot, finrank_bot, add_zero, f2, hm 3, ht, finrank_top, finrank_vec] at f3
            exact f3.symm
          simp [hd0]
        · intro h; exact absurd (Finset.mem_filter.mpr ⟨Finset.mem_univ _, by simp [dTop]⟩) h
      rw [htop_sum] at htot
      have htotZ : (Fintype.card F : ℤ) ^ (m * m) =
          (∑ d ∈ S, (dsum4Card F m (fun i => (d i).1) : ℤ) *
            ((nilTotCard F (d 0).1 : ℤ) * (nilTotCard F (d 1).1 : ℤ) *
              (nilTotCard F (d 2).1 : ℤ) * (avoid3Card F (d 3).1 : ℤ))) +
          (avoid3Card F m : ℤ) := by exact_mod_cast htot
      rw [← hP F h2]; linarith

private lemma isPolyNat_sqNull3 (r n0 n1 n2 : ℕ) :
    IsPolyNat fun F _ _ _ => sqNull3Card F r n0 n1 n2 := by
  refine isPolyNat_congr
    (isPolyNat_sum (Finset.univ : Finset (Fin 4 → Fin (r + 1))) fun d _ =>
      isPolyNat_mul (isPolyNat_dsum4 r (fun i => (d i).1))
        (isPolyNat_mul
          (isPolyNat_mul
            (isPolyNat_mul (isPolyNat_nilNull (d 0).1 n0) (isPolyNat_nilNull (d 1).1 n1))
            (isPolyNat_nilNull (d 2).1 n2))
          (isPolyNat_avoid3 (d 3).1)))
    fun F _ _ h2 => ?_
  classical
  have h := sq_fitting4_card F h2 r (fun a b c => a = n0 ∧ b = n1 ∧ c = n2)
  symm; unfold sqNull3Card; rw [h]
  refine Finset.sum_congr rfl fun d _ => ?_
  congr 1
  by_cases hle : n0 ≤ (d 0).1 ∧ n1 ≤ (d 1).1 ∧ n2 ≤ (d 2).1
  · rw [Finset.sum_eq_single n0 (fun a _ ha => by simp [ha])
        (fun ha => absurd (Finset.mem_range.mpr (by omega)) ha),
      Finset.sum_eq_single n1 (fun b _ hb => by simp [hb])
        (fun hb => absurd (Finset.mem_range.mpr (by omega)) hb),
      Finset.sum_eq_single n2 (fun c _ hc => by simp [hc])
        (fun hc => absurd (Finset.mem_range.mpr (by omega)) hc)]
    simp
  · have hzero : nilNullCard F (d 0).1 n0 * nilNullCard F (d 1).1 n1 *
        nilNullCard F (d 2).1 n2 * avoid3Card F (d 3).1 = 0 := by
      have hk : ∀ k n, k < n → nilNullCard F k n = 0 := fun k n hkn => by
        unfold nilNullCard; rw [ncard_eq_zero_iff]
        exact ⟨fun N => by
          have := Submodule.finrank_le (LinearMap.ker N.1); rw [finrank_vec, N.2.2] at this; omega⟩
      by_cases h0 : n0 ≤ (d 0).1
      · by_cases h1 : n1 ≤ (d 1).1
        · have h2' : (d 2).1 < n2 := by omega
          simp [hk _ _ h2']
        · simp [hk _ _ (by omega : (d 1).1 < n1)]
      · simp [hk _ _ (by omega : (d 0).1 < n0)]
    rw [hzero]
    refine Finset.sum_eq_zero fun a ha => Finset.sum_eq_zero fun b hb =>
      Finset.sum_eq_zero fun c hc => ?_
    split_ifs with hp
    · exfalso; apply hle
      have := Finset.mem_range.mp ha; have := Finset.mem_range.mp hb
      have := Finset.mem_range.mp hc; omega
    · rfl

/-! ### Kronecker Reduction for Matrix Pairs and Exact Count of `Rep_n(cexAlg)(F)` -/

private def stdProj (F : Type) [Field F] (r u d0 : ℕ) : Vec F u →ₗ[F] Vec F r where
  toFun v i := if h : i.1 < d0 ∧ i.1 < u then v ⟨i.1, h.2⟩ else 0
  map_add' x y := by ext i; by_cases h : i.1 < d0 ∧ i.1 < u <;> simp [h]
  map_smul' c x := by ext i; by_cases h : i.1 < d0 ∧ i.1 < u <;> simp [h]

private lemma stdProj_rank (F : Type) [Field F] {r u d0 : ℕ} (hr : d0 ≤ r) (hu : d0 ≤ u) :
    Module.finrank F (LinearMap.range (stdProj F r u d0)) = d0 := by
  let emb : Vec F d0 →ₗ[F] LinearMap.range (stdProj F r u d0) :=
    { toFun := fun w => ⟨fun i => if h : i.1 < d0 then w ⟨i.1, h⟩ else 0,
        ⟨fun j => if h : j.1 < d0 then w ⟨j.1, h⟩ else 0, by
          ext i; simp only [stdProj, LinearMap.coe_mk, AddHom.coe_mk]
          by_cases h : i.1 < d0
          · have hiu : i.1 < u := lt_of_lt_of_le h hu
            simp [h, hiu]
          · simp [h]⟩⟩
      map_add' := fun a b => by apply Subtype.ext; ext i; dsimp; by_cases h : i.1 < d0 <;> simp [h]
      map_smul' := fun c a => by
        apply Subtype.ext; ext i; dsimp; by_cases h : i.1 < d0 <;> simp [h] }
  have hbij : Function.Bijective emb :=
    ⟨fun a b hab => by
      ext k; have := congr_fun (congr_arg Subtype.val hab) ⟨k.1, lt_of_lt_of_le k.2 hr⟩
      simpa [emb, k.2] using this,
     fun ⟨y, ⟨v, hv⟩⟩ => ⟨fun k => v ⟨k.1, lt_of_lt_of_le k.2 hu⟩, Subtype.ext (by
      ext i; have hvi := congr_fun hv i
      change (if h : i.1 < d0 then v ⟨i.1, lt_of_lt_of_le h hu⟩ else 0) = y i
      rw [← hvi]; change _ = if h : i.1 < d0 ∧ i.1 < u then v ⟨i.1, h.2⟩ else 0
      by_cases h : i.1 < d0
      · simp [h, lt_of_lt_of_le h hu]
      · simp [h])⟩⟩
  simpa [Vec] using (LinearEquiv.ofBijective emb hbij).finrank_eq.symm

/-- Equivalence between arbitrary `G0 : Vec F u -> Vec F r` of rank `d0` and `stdProj F r u d0`
via pre/post linear equivalences. -/
private lemma exists_equiv_stdProj {F : Type} [Field F] {r u d0 : ℕ}
    (G0 : Vec F u →ₗ[F] Vec F r) (hrk : Module.finrank F (LinearMap.range G0) = d0) :
    d0 ≤ r ∧ d0 ≤ u ∧
      ∃ (eU : Vec F u ≃ₗ[F] Vec F u) (eR : Vec F r ≃ₗ[F] Vec F r),
        eR.toLinearMap.comp (G0.comp eU.symm.toLinearMap) = stdProj F r u d0 := by
  have hdr : d0 ≤ r :=
    hrk ▸ (by simpa [finrank_vec] using Submodule.finrank_le (LinearMap.range G0))
  have hker : Module.finrank F (LinearMap.ker G0) = u - d0 := by
    have := LinearMap.finrank_range_add_finrank_ker G0
    rw [hrk] at this; rw [finrank_vec] at this; omega
  have hdu : d0 ≤ u := by
    have := LinearMap.finrank_range_add_finrank_ker G0
    rw [hrk] at this; rw [finrank_vec] at this; omega
  obtain ⟨sR, hsR⟩ := exists_split_equiv (finrank_vec F _ : Module.finrank F (Vec F r) = r)
    (LinearMap.range G0) hrk
  obtain ⟨sK, hsK⟩ := exists_split_equiv (finrank_vec F _ : Module.finrank F (Vec F u) = u)
    (LinearMap.ker G0) hker
  have hud : u - (u - d0) = d0 := by omega
  let splitVec (n k : ℕ) (hk : k ≤ n) : Vec F n ≃ₗ[F] Vec F k × Vec F (n - k) :=
    { toFun := fun v => (fun i => v ⟨i.1, lt_of_lt_of_le i.2 hk⟩,
        fun j => v ⟨k + j.1, by omega⟩)
      invFun := fun p i => if h : i.1 < k then p.1 ⟨i.1, h⟩ else p.2 ⟨i.1 - k, by omega⟩
      map_add' := fun _ _ => rfl
      map_smul' := fun _ _ => rfl
      left_inv := fun v => by
        ext i; dsimp; split_ifs with h
        · rfl
        · congr 1; ext; dsimp; omega
      right_inv := fun ⟨a, b⟩ => by
        apply Prod.ext
        · ext i; simp [i.2]
        · ext j; dsimp
          have h : ¬ k + j.1 < k := by omega
          simp [h] }
  let castVec {a b : ℕ} (h : a = b) : Vec F a ≃ₗ[F] Vec F b :=
    { toFun := fun v i => v (i.cast h.symm)
      invFun := fun v i => v (i.cast h)
      map_add' := fun _ _ => rfl
      map_smul' := fun _ _ => rfl
      left_inv := fun _ => rfl
      right_inv := fun _ => rfl }
  let sU0 : Vec F u ≃ₗ[F] Vec F d0 × Vec F (u - d0) :=
    sK.trans ((LinearEquiv.prodComm F _ _).trans ((castVec hud).prodCongr (LinearEquiv.refl F _)))
  have hsU0 : ∀ v, v ∈ LinearMap.ker G0 ↔ (sU0 v).1 = 0 := fun v => by
    rw [hsK]; refine ⟨fun h => by ext i; simp [sU0, castVec, h], fun h => ?_⟩
    ext i; simpa [sU0, castVec] using congr_fun h (i.cast hud)
  let φ : Vec F d0 →ₗ[F] Vec F d0 :=
    (LinearMap.fst F _ _).comp (sR.toLinearMap.comp (G0.comp
      (sU0.symm.toLinearMap.comp (LinearMap.inl F _ _))))
  have hφ_inj : Function.Injective φ := LinearMap.ker_eq_bot.mp (eq_bot_iff.mpr fun x hx => by
    have hmem : G0 (sU0.symm (x, 0)) ∈ LinearMap.range G0 := ⟨_, rfl⟩
    have h2 : (sR (G0 (sU0.symm (x, 0)))).2 = 0 := (hsR _).mp hmem
    have h0 : G0 (sU0.symm (x, 0)) = 0 := sR.injective (by
      rw [map_zero]; exact Prod.ext hx h2)
    have hk' := (hsU0 (sU0.symm (x, 0))).mp h0
    simpa using hk')
  let eφ : Vec F d0 ≃ₗ[F] Vec F d0 :=
    LinearEquiv.ofBijective φ ⟨hφ_inj, LinearMap.injective_iff_surjective.mp hφ_inj⟩
  let eU : Vec F u ≃ₗ[F] Vec F u :=
    sU0.trans ((eφ.prodCongr (LinearEquiv.refl F _)).trans (splitVec u d0 hdu).symm)
  let eR : Vec F r ≃ₗ[F] Vec F r := sR.trans (splitVec r d0 hdr).symm
  refine ⟨hdr, hdu, eU, eR, ?_⟩
  apply LinearMap.ext; intro v
  apply (splitVec r d0 hdr).injective
  have h1 : splitVec r d0 hdr (eR (G0 (eU.symm v))) =
      sR (G0 (sU0.symm (eφ.symm ((splitVec u d0 hdu v).1), (splitVec u d0 hdu v).2))) := by
    simp [eR, eU]
  have hsplit : (eφ.symm ((splitVec u d0 hdu v).1), (splitVec u d0 hdu v).2) =
      (eφ.symm ((splitVec u d0 hdu v).1), 0) + (0, (splitVec u d0 hdu v).2) := by ext <;> simp
  have hker2 : G0 (sU0.symm (0, (splitVec u d0 hdu v).2)) = 0 := by
    rw [← LinearMap.mem_ker, hsU0]; simp
  change splitVec r d0 hdr (eR (G0 (eU.symm v))) = splitVec r d0 hdr (stdProj F r u d0 v)
  rw [h1, hsplit, map_add, map_add, map_add, hker2, map_zero, add_zero]
  have hfst : (sR (G0 (sU0.symm (eφ.symm ((splitVec u d0 hdu v).1), 0)))).1 =
      (splitVec u d0 hdu v).1 := eφ.apply_symm_apply _
  have hsnd : (sR (G0 (sU0.symm (eφ.symm ((splitVec u d0 hdu v).1), 0)))).2 = 0 :=
    (hsR _).mp ⟨_, rfl⟩
  apply Prod.ext
  · rw [hfst]; ext i; dsimp [splitVec, stdProj]
    rw [dif_pos ⟨i.2, lt_of_lt_of_le i.2 hdu⟩]
  · rw [hsnd]; ext j; dsimp [splitVec, stdProj]
    have hj : ¬ (d0 + j.1 < d0 ∧ d0 + j.1 < u) := by omega
    rw [dif_neg hj]

private noncomputable def fixedG0Card (F : Type) [Field F] [Fintype F] (r u d0 d1 d2 d3 : ℕ) : ℕ :=
  Nat.card
    {G1 : Vec F u →ₗ[F] Vec F r //
      Module.finrank F (LinearMap.range G1) = d1 ∧
      Module.finrank F (LinearMap.range (stdProj F r u d0 + G1)) = d2 ∧
      Module.finrank F (LinearMap.range (stdProj F r u d0 - G1)) = d3}

private noncomputable def rankCard (F : Type) [Field F] [Fintype F] (r u e : ℕ) : ℕ :=
  Nat.card
    {D : Vec F u →ₗ[F] Vec F r // Module.finrank F (LinearMap.range D) = e}

private lemma isPolyNat_rank (r u e : ℕ) : IsPolyNat fun F _ _ _ => rankCard F r u e := by
  refine isPolyNat_congr (isPolyNat_mul (isPolyNat_grass r e) (isPolyNat_surj u e))
    fun F _ _ _ => ?_
  classical
  unfold rankCard; symm
  refine card_eq_mul_fiber (fun D => ⟨LinearMap.range D.1, D.2⟩) (surjCard F u e) fun S => ?_
  let eS : S.1 ≃ₗ[F] Vec F e := LinearEquiv.ofFinrankEq _ _ (by rw [S.2, finrank_vec])
  refine Nat.card_congr
    { toFun := fun ⟨D, hD⟩ =>
        have hDS : LinearMap.range D.1 = S.1 := congr_arg Subtype.val hD
        ⟨eS.toLinearMap.comp (D.1.codRestrict S.1 fun v => hDS ▸ ⟨v, rfl⟩),
          eS.surjective.comp fun ⟨y, hy⟩ => by
            rcases hDS.symm ▸ hy with ⟨v, rfl⟩; exact ⟨v, rfl⟩⟩
      invFun := fun g =>
        have hrng : LinearMap.range (S.1.subtype.comp (eS.symm.toLinearMap.comp g.1)) = S.1 := by
          ext y; simp only [LinearMap.mem_range, LinearMap.coe_comp, Submodule.coe_subtype,
            LinearEquiv.coe_coe, Function.comp_apply]
          exact ⟨fun ⟨v, hv⟩ => hv ▸ (eS.symm (g.1 v)).2, fun hy => by
            obtain ⟨v, hv⟩ := g.2 (eS ⟨y, hy⟩); exact ⟨v, by simp [hv]⟩⟩
        ⟨⟨S.1.subtype.comp (eS.symm.toLinearMap.comp g.1), by rw [hrng, S.2]⟩, Subtype.ext hrng⟩
      left_inv := fun ⟨D, _⟩ => Subtype.ext (Subtype.ext (LinearMap.ext fun v => by
        dsimp only [LinearMap.coe_comp, Submodule.coe_subtype, LinearEquiv.coe_coe,
          Function.comp_apply]
        rw [eS.symm_apply_apply]; rfl))
      right_inv := fun g => Subtype.ext (LinearMap.ext fun v => eS.apply_symm_apply (g.1 v)) }

/-- Block rank formula for `[[M, B2], [C2, 0]]`: equals `rk B2 + rk C2 +
  rk (mkQ_{im B2} o M o sub_{ker C2})`. -/
private lemma block_border_rank {F : Type} [Field F] {d m n : ℕ}
    (M : Module.End F (Vec F d)) (B2 : Vec F m →ₗ[F] Vec F d) (C2 : Vec F d →ₗ[F] Vec F n) :
    let L : Vec F d × Vec F m →ₗ[F] Vec F d × Vec F n :=
      { toFun := fun p => (M p.1 + B2 p.2, C2 p.1)
        map_add' := fun _ _ => Prod.ext (by simp; abel) (by simp)
        map_smul' := fun _ _ => by simp [smul_add] }
    Module.finrank F (LinearMap.range L) =
      Module.finrank F (LinearMap.range B2) + Module.finrank F (LinearMap.range C2) +
        Module.finrank F (LinearMap.range
          ((LinearMap.range B2).mkQ.comp (M.comp (LinearMap.ker C2).subtype))) := by
  intro L
  let K := LinearMap.ker C2
  let S := LinearMap.range B2
  let res : K →ₗ[F] Vec F d ⧸ S := S.mkQ.comp (M.comp K.subtype)
  have hkerL : Module.finrank F (LinearMap.ker L) =
      Module.finrank F (LinearMap.ker res) + Module.finrank F (LinearMap.ker B2) := by
    let π : LinearMap.ker L →ₗ[F] LinearMap.ker res :=
      { toFun := fun p =>
          have hC : p.1.1 ∈ K := (Prod.mk.inj p.2).2
          have hM : M p.1.1 ∈ S := ⟨-p.1.2, by
            rw [map_neg]; refine neg_eq_iff_add_eq_zero.mpr ?_
            rw [add_comm]; exact (Prod.mk.inj p.2).1⟩
          ⟨⟨p.1.1, hC⟩, (Submodule.Quotient.mk_eq_zero S).mpr hM⟩
        map_add' := fun _ _ => rfl
        map_smul' := fun _ _ => rfl }
    have hπ_surj : Function.Surjective π := fun ⟨⟨x, hxC⟩, hxM⟩ => by
      obtain ⟨y, hy⟩ := (Submodule.Quotient.mk_eq_zero S).mp hxM
      exact ⟨⟨(x, -y), Prod.ext (by simp [L, hy]) hxC⟩, rfl⟩
    have hπ_ker : LinearMap.ker π ≃ₗ[F] LinearMap.ker B2 :=
      { toFun := fun p => ⟨p.1.1.2, by
          have hx0 : p.1.1.1 = 0 := congr_arg (Subtype.val ∘ Subtype.val) p.2
          simpa [L, hx0] using (Prod.mk.inj p.1.2).1⟩
        invFun := fun y => ⟨⟨(0, y.1), Prod.ext (by simp [L,
          LinearMap.mem_ker.mp y.2]) (by simp [L])⟩, rfl⟩
        map_add' := fun _ _ => rfl
        map_smul' := fun _ _ => rfl
        left_inv := fun p => Subtype.ext (Subtype.ext (Prod.ext
          (congr_arg (Subtype.val ∘ Subtype.val) p.2).symm rfl))
        right_inv := fun _ => rfl }
    have := LinearMap.finrank_range_add_finrank_ker (V := ↥(LinearMap.ker L)) (V₂ :=
      ↥(LinearMap.ker res)) π
    rw [LinearMap.range_eq_top.mpr hπ_surj, finrank_top, hπ_ker.finrank_eq] at this
    omega
  have hL := LinearMap.finrank_range_add_finrank_ker L
  have hB := LinearMap.finrank_range_add_finrank_ker B2
  have hC := LinearMap.finrank_range_add_finrank_ker C2
  have hR := LinearMap.finrank_range_add_finrank_ker res
  simp only [Module.finrank_prod, finrank_vec] at hL hB hC
  have hK' : Module.finrank F K = Module.finrank F (LinearMap.ker C2) := rfl
  have hS' : Module.finrank F S = Module.finrank F (LinearMap.range B2) := rfl
  have hRC : Module.finrank F (LinearMap.range res) + Module.finrank F (LinearMap.ker res) =
      Module.finrank F (LinearMap.ker C2) := hR
  have hres0 : Module.finrank F (LinearMap.range
      ((LinearMap.range B2).mkQ.comp (M.comp (LinearMap.ker C2).subtype))) =
      Module.finrank F (LinearMap.range res) := rfl
  rw [hres0]; omega

private lemma card_linMap_range_eq (F : Type) [Field F] [Fintype F] {u d f : ℕ}
    (S : Submodule F (Vec F d)) (hS : Module.finrank F S = f) :
    Nat.card {B : Vec F u →ₗ[F] Vec F d // LinearMap.range B = S} = surjCard F u f := by
  let eS : S ≃ₗ[F] Vec F f := LinearEquiv.ofFinrankEq _ _ (by rw [hS, finrank_vec])
  exact Nat.card_congr
    { toFun := fun B =>
        ⟨eS.toLinearMap.comp (B.1.codRestrict S fun v => B.2.le ⟨v, rfl⟩), fun y => by
          obtain ⟨v, hv⟩ : (eS.symm y).1 ∈ LinearMap.range B.1 := B.2.symm ▸ (eS.symm y).2
          exact ⟨v, eS.symm.injective (Subtype.ext (by simpa using hv))⟩⟩
      invFun := fun g =>
        ⟨S.subtype.comp (eS.symm.toLinearMap.comp g.1),
          le_antisymm (by rintro _ ⟨v, rfl⟩; exact (eS.symm _).2) fun x hx => by
            obtain ⟨v, hv⟩ := g.2 (eS ⟨x, hx⟩); exact ⟨v, by simp [hv]⟩⟩
      left_inv := fun _ => Subtype.ext (LinearMap.ext fun v => by simp)
      right_inv := fun _ => Subtype.ext (LinearMap.ext fun v =>
        eS.symm.injective (Subtype.ext (by simp))) }

private lemma card_linMap_ker_eq (F : Type) [Field F] [Fintype F] {d r f : ℕ} (hf : f ≤ d)
    (K : Submodule F (Vec F d)) (hK : Module.finrank F K = d - f) :
    Nat.card {C : Vec F d →ₗ[F] Vec F r // LinearMap.ker C = K} = injCard F f r := by
  obtain ⟨sK, hsK⟩ := exists_split_equiv (finrank_vec F _ : Module.finrank F (Vec F d) = d) K hK
  let eFc : Vec F (d - (d - f)) ≃ₗ[F] Vec F f :=
    LinearEquiv.ofFinrankEq _ _ (by rw [finrank_vec, finrank_vec, Nat.sub_sub_self hf])
  exact Nat.card_congr
    { toFun := fun C =>
        ⟨C.1.comp (sK.symm.toLinearMap.comp ((LinearMap.inr F _ _).comp eFc.symm.toLinearMap)),
          fun y1 y2 h => eFc.symm.injective (by
            have hm : sK.symm (0, eFc.symm y1 - eFc.symm y2) ∈ K := by
              rw [← C.2, LinearMap.mem_ker]
              have hd : ((0 : Vec F (d - f)), eFc.symm y1 - eFc.symm y2) =
                  (0, eFc.symm y1) - (0, eFc.symm y2) := by ext <;> simp
              rw [hd, map_sub, map_sub]; exact sub_eq_zero.mpr h
            have h0 := (hsK _).mp hm; rw [sK.apply_symm_apply] at h0
            exact sub_eq_zero.mp h0)⟩
      invFun := fun g =>
        ⟨g.1.comp (eFc.toLinearMap.comp ((LinearMap.snd F _ _).comp sK.toLinearMap)), by
          ext x; simp only [LinearMap.mem_ker, LinearMap.coe_comp, LinearEquiv.coe_coe,
            Function.comp_apply, LinearMap.snd_apply, hsK]
          exact ⟨fun h =>
            eFc.injective ((g.2 (h.trans (map_zero g.1).symm)).trans (map_zero eFc).symm),
            fun h => by rw [h, map_zero, map_zero]⟩⟩
      left_inv := fun C => Subtype.ext (LinearMap.ext fun x => by
        have hp : sK x = ((sK x).1, 0) + (0, (sK x).2) := by ext <;> simp
        have h0 : C.1 (sK.symm ((sK x).1, 0)) = 0 := by rw [← LinearMap.mem_ker, C.2, hsK]; simp
        conv_rhs => rw [← sK.symm_apply_apply x, hp, map_add, map_add, h0, zero_add]
        simp)
      right_inv := fun _ => Subtype.ext (LinearMap.ext fun y => by simp) }

private lemma fixedG0_subpair_fiber (F : Type) [Field F] [Fintype F]
    (d0 um2 rm2 fB fC c m1 m2 m3 : ℕ) (hfB : fB ≤ d0) (hfC : fC ≤ d0)
    (P : {P : Submodule F (Vec F d0) × Submodule F (Vec F d0) //
      Module.finrank F P.1 = fB ∧ Module.finrank F P.2 = d0 - fC ∧
      Module.finrank F ↥(P.1 ⊓ P.2) = c}) :
    Nat.card ({B2 : Vec F um2 →ₗ[F] Vec F d0 // LinearMap.range B2 = P.1.1} ×
      {C2 : Vec F d0 →ₗ[F] Vec F rm2 // LinearMap.ker C2 = P.1.2} ×
      {M : Module.End F (Vec F d0) //
        Module.finrank F (LinearMap.range (P.1.1.mkQ.comp (M.comp P.1.2.subtype))) = m1 ∧
        Module.finrank F (LinearMap.range (P.1.1.mkQ.comp ((M + 1).comp P.1.2.subtype))) = m2 ∧
        Module.finrank F (LinearMap.range (P.1.1.mkQ.comp ((M - 1).comp P.1.2.subtype))) = m3}) =
      surjCard F um2 fB * injCard F fC rm2 *
        Fintype.card F ^ (d0 * d0 - (d0 - fC) * (d0 - fB)) *
        fixedG0Card F (d0 - fB) (d0 - fC) ((d0 - fC) - c) m1 m2 m3 := by
  let kC := d0 - fC; let qB := d0 - fB
  have hdk : d0 - kC = fC := Nat.sub_sub_self hfC
  have _ : fB ≤ d0 := hfB
  let resId : P.1.2 →ₗ[F] Vec F d0 ⧸ P.1.1 := P.1.1.mkQ.comp P.1.2.subtype
  have hresId_rk : Module.finrank F (LinearMap.range resId) = kC - c := by
    have hker : LinearMap.ker resId ≃ₗ[F] (P.1.1 ⊓ P.1.2 : Submodule F (Vec F d0)) :=
      { toFun := fun x => ⟨x.1.1, (Submodule.Quotient.mk_eq_zero P.1.1).mp x.2, x.1.2⟩
        invFun := fun y => ⟨⟨y.1, y.2.2⟩, (Submodule.Quotient.mk_eq_zero P.1.1).mpr y.2.1⟩
        map_add' := fun _ _ => rfl, map_smul' := fun _ _ => rfl
        left_inv := fun _ => rfl, right_inv := fun _ => rfl }
    have := LinearMap.finrank_range_add_finrank_ker resId
    rw [P.2.2.1, hker.finrank_eq, P.2.2.2] at this; omega
  obtain ⟨sK, hsK⟩ := exists_split_equiv (finrank_vec F _ : Module.finrank F (Vec F d0) = d0)
    P.1.2 P.2.2.1
  let eFc : Vec F (d0 - kC) ≃ₗ[F] Vec F fC :=
    LinearEquiv.ofFinrankEq _ _ (by rw [finrank_vec, finrank_vec, hdk])
  obtain ⟨sS, hsS⟩ := exists_split_equiv (finrank_vec F _ : Module.finrank F (Vec F d0) = d0)
    P.1.1 P.2.1
  let eK0 : P.1.2 ≃ₗ[F] Vec F kC :=
    { toFun := fun x => (sK x.1).1
      invFun := fun u => ⟨sK.symm (u, 0), (hsK _).mpr (by simp)⟩
      map_add' := fun a b => by simp, map_smul' := fun r a => by simp
      left_inv := fun x => Subtype.ext (sK.injective (by
        rw [sK.apply_symm_apply]; exact Prod.ext rfl ((hsK x.1).mp x.2).symm))
      right_inv := fun u => by simp }
  let πS : Vec F d0 →ₗ[F] Vec F qB := (LinearMap.snd F _ _).comp sS.toLinearMap
  have hkerπ : P.1.1 = LinearMap.ker πS := Submodule.ext fun x => hsS x
  let eQ0 : (Vec F d0 ⧸ P.1.1) ≃ₗ[F] Vec F qB :=
    (Submodule.quotEquivOfEq P.1.1 _ hkerπ).trans
      (LinearMap.quotKerEquivOfSurjective πS fun y => ⟨sS.symm (0, y), by simp [πS]⟩)
  have heQ0_mk : ∀ x : Vec F d0, eQ0 (P.1.1.mkQ x) = (sS x).2 := fun _ => rfl
  let resId0 : Vec F kC →ₗ[F] Vec F qB := eQ0.toLinearMap.comp (resId.comp eK0.symm.toLinearMap)
  have hres0_rk : Module.finrank F (LinearMap.range resId0) = kC - c := by
    dsimp only [resId0]
    rw [LinearMap.range_comp, LinearMap.range_comp_of_range_eq_top _ (LinearEquiv.range eK0.symm)]
    exact (eQ0.ofSubmodules _ _ rfl).finrank_eq.symm.trans hresId_rk
  obtain ⟨_, _, uT, rT, hresStd⟩ := exists_equiv_stdProj resId0 hres0_rk
  let FreeA := (Vec F kC →ₗ[F] Vec F fB) × (Vec F fC →ₗ[F] Vec F d0)
  have hrkRes : ∀ L : P.1.2 →ₗ[F] Vec F d0 ⧸ P.1.1,
      Module.finrank F (LinearMap.range
        (rT.toLinearMap.comp (eQ0.toLinearMap.comp
          (L.comp (eK0.symm.toLinearMap.comp uT.symm.toLinearMap))))) =
      Module.finrank F (LinearMap.range L) := fun L => by
    have hs1 : LinearMap.range (eK0.symm.toLinearMap.comp uT.symm.toLinearMap) = ⊤ :=
      LinearMap.range_eq_top.mpr (eK0.symm.surjective.comp uT.symm.surjective)
    rw [LinearMap.range_comp, LinearMap.range_comp, LinearMap.range_comp_of_range_eq_top L hs1]
    exact (rT.ofSubmodules _ _ rfl).finrank_eq.symm.trans
      (eQ0.ofSubmodules _ _ rfl).finrank_eq.symm
  have heM : {M : Module.End F (Vec F d0) //
      Module.finrank F (LinearMap.range (P.1.1.mkQ.comp (M.comp P.1.2.subtype))) = m1 ∧
      Module.finrank F (LinearMap.range (P.1.1.mkQ.comp ((M + 1).comp P.1.2.subtype))) = m2 ∧
      Module.finrank F (LinearMap.range (P.1.1.mkQ.comp ((M - 1).comp P.1.2.subtype))) = m3} ≃
      FreeA × {G1 : Vec F kC →ₗ[F] Vec F qB //
        Module.finrank F (LinearMap.range G1) = m1 ∧
        Module.finrank F (LinearMap.range (stdProj F qB kC (kC - c) + G1)) = m2 ∧
        Module.finrank F (LinearMap.range (stdProj F qB kC (kC - c) - G1)) = m3} :=
    { toFun := fun M =>
        let mk1 := sS.toLinearMap.comp (M.1.comp (sK.symm.toLinearMap.comp (LinearMap.inl F _ _)))
        let a11 : Vec F kC →ₗ[F] Vec F fB := (LinearMap.fst F _ _).comp mk1
        let a21 : Vec F kC →ₗ[F] Vec F qB := (LinearMap.snd F _ _).comp mk1
        let a_2 : Vec F fC →ₗ[F] Vec F d0 :=
          M.1.comp (sK.symm.toLinearMap.comp ((LinearMap.inr F _ _).comp eFc.symm.toLinearMap))
        let g1 : Vec F kC →ₗ[F] Vec F qB := rT.toLinearMap.comp (a21.comp uT.symm.toLinearMap)
        have hg1 : g1 = rT.toLinearMap.comp (eQ0.toLinearMap.comp
            ((P.1.1.mkQ.comp (M.1.comp P.1.2.subtype)).comp
              (eK0.symm.toLinearMap.comp uT.symm.toLinearMap))) := LinearMap.ext fun _ => rfl
        have hgp : stdProj F qB kC (kC - c) + g1 = rT.toLinearMap.comp (eQ0.toLinearMap.comp
            ((P.1.1.mkQ.comp ((M.1 + 1).comp P.1.2.subtype)).comp
              (eK0.symm.toLinearMap.comp uT.symm.toLinearMap))) := LinearMap.ext fun u => by
          have hs := congr_arg (fun f => f u) hresStd.symm
          have hg := congr_arg (fun f => f u) hg1
          change stdProj F qB kC (kC - c) u + g1 u = _
          rw [hs, hg]; simp only [resId0, resId, LinearMap.coe_comp, LinearEquiv.coe_coe,
            Function.comp_apply, LinearMap.add_apply, Module.End.one_apply, map_add]; abel
        have hgm : stdProj F qB kC (kC - c) - g1 = -(rT.toLinearMap.comp (eQ0.toLinearMap.comp
            ((P.1.1.mkQ.comp ((M.1 - 1).comp P.1.2.subtype)).comp
              (eK0.symm.toLinearMap.comp uT.symm.toLinearMap)))) := LinearMap.ext fun u => by
          have hs := congr_arg (fun f => f u) hresStd.symm
          have hg := congr_arg (fun f => f u) hg1
          change stdProj F qB kC (kC - c) u - g1 u = _
          rw [hs, hg]; simp only [resId0, resId, LinearMap.coe_comp, LinearEquiv.coe_coe,
            Function.comp_apply, LinearMap.sub_apply, Module.End.one_apply, LinearMap.neg_apply,
              map_sub]; abel
        ((a11, a_2), ⟨g1,
          (congr_arg (fun f => Module.finrank F (LinearMap.range f)) hg1).trans
            ((hrkRes _).trans M.2.1),
          (congr_arg (fun f => Module.finrank F (LinearMap.range f)) hgp).trans
            ((hrkRes _).trans M.2.2.1),
          (congr_arg (fun f => Module.finrank F (LinearMap.range f)) hgm).trans
            (by rw [LinearMap.range_neg]; exact (hrkRes _).trans M.2.2.2)⟩)
      invFun := fun ⟨⟨a11, a_2⟩, g1⟩ =>
        let a21 : Vec F kC →ₗ[F] Vec F qB := rT.symm.toLinearMap.comp (g1.1.comp uT.toLinearMap)
        let m1L : Vec F kC →ₗ[F] Vec F d0 := sS.symm.toLinearMap.comp (a11.prod a21)
        let m2L : Vec F (d0 - kC) →ₗ[F] Vec F d0 := a_2.comp eFc.toLinearMap
        let M : Module.End F (Vec F d0) := (m1L.coprod m2L).comp sK.toLinearMap
        have hMres : ∀ u : Vec F kC, eQ0 (P.1.1.mkQ (M (eK0.symm u).1)) = a21 u := fun u => by
          rw [heQ0_mk]; simp [M, m1L, eK0]
        have hg1 : rT.toLinearMap.comp (eQ0.toLinearMap.comp
            ((P.1.1.mkQ.comp (M.comp P.1.2.subtype)).comp
              (eK0.symm.toLinearMap.comp uT.symm.toLinearMap))) = g1.1 := LinearMap.ext fun u => by
          change rT (eQ0 (P.1.1.mkQ (M (eK0.symm (uT.symm u)).1))) = g1.1 u
          rw [hMres]; simp [a21]
        have hgp : rT.toLinearMap.comp (eQ0.toLinearMap.comp
            ((P.1.1.mkQ.comp ((M + 1).comp P.1.2.subtype)).comp
              (eK0.symm.toLinearMap.comp uT.symm.toLinearMap))) =
            stdProj F qB kC (kC - c) + g1.1 := LinearMap.ext fun u => by
          have hs := congr_arg (fun f => f u) hresStd
          have hg := congr_arg (fun f => f u) hg1
          change _ = stdProj F qB kC (kC - c) u + g1.1 u
          rw [← hs, ← hg]; simp only [resId0, resId, LinearMap.coe_comp, LinearEquiv.coe_coe,
            Function.comp_apply, LinearMap.add_apply, Module.End.one_apply, map_add]; abel
        have hgm : rT.toLinearMap.comp (eQ0.toLinearMap.comp
            ((P.1.1.mkQ.comp ((M - 1).comp P.1.2.subtype)).comp
              (eK0.symm.toLinearMap.comp uT.symm.toLinearMap))) =
            -(stdProj F qB kC (kC - c) - g1.1) := LinearMap.ext fun u => by
          have hs := congr_arg (fun f => f u) hresStd
          have hg := congr_arg (fun f => f u) hg1
          change _ = -(stdProj F qB kC (kC - c) u - g1.1 u)
          rw [← hs, ← hg]; simp only [resId0, resId, LinearMap.coe_comp, LinearEquiv.coe_coe,
            Function.comp_apply, LinearMap.sub_apply, Module.End.one_apply, map_sub]; abel
        ⟨M,
          (hrkRes _).symm.trans
            ((congr_arg (fun f => Module.finrank F (LinearMap.range f)) hg1).trans g1.2.1),
          (hrkRes _).symm.trans
            ((congr_arg (fun f => Module.finrank F (LinearMap.range f)) hgp).trans g1.2.2.1),
          (hrkRes _).symm.trans
            ((congr_arg (fun f => Module.finrank F (LinearMap.range f)) hgm).trans
              (by rw [LinearMap.range_neg]; exact g1.2.2.2))⟩
      left_inv := fun M => Subtype.ext (LinearMap.ext fun x => by
        have hp : sK x = ((sK x).1, 0) + (0, (sK x).2) := by ext <;> simp
        change sS.symm ((sS (M.1 (sK.symm ((sK x).1, 0)))).1,
            rT.symm (rT ((sS (M.1 (sK.symm (uT.symm (uT (sK x).1), 0)))).2))) +
          M.1 (sK.symm (0, eFc.symm (eFc (sK x).2))) = M.1 x
        rw [uT.symm_apply_apply, rT.symm_apply_apply, Prod.mk.eta, sS.symm_apply_apply,
          eFc.symm_apply_apply, ← map_add, ← map_add, ← hp, sK.symm_apply_apply])
      right_inv := fun ⟨⟨a11, a_2⟩, g1⟩ =>
        Prod.ext (Prod.ext
          (LinearMap.ext fun u => by
            dsimp only [LinearMap.coe_comp, LinearEquiv.coe_coe, Function.comp_apply]
            rw [LinearMap.inl_apply, sK.apply_symm_apply]; simp)
          (LinearMap.ext fun v => by
            dsimp only [LinearMap.coe_comp, LinearEquiv.coe_coe, Function.comp_apply]
            rw [LinearMap.inr_apply, sK.apply_symm_apply]; simp))
          (Subtype.ext (LinearMap.ext fun u => by
            dsimp only [LinearMap.coe_comp, LinearEquiv.coe_coe, Function.comp_apply]
            rw [LinearMap.inl_apply, sK.apply_symm_apply]; simp)) }
  have hFreeA : Nat.card FreeA = Fintype.card F ^ (d0 * d0 - kC * qB) := by
    rw [Nat.card_prod, card_linMap, card_linMap, ← pow_add]; congr 1
    have e1 : fB + qB = d0 := by omega
    have e2 : fC + kC = d0 := by omega
    have e3 : kC * fB + fC * d0 + kC * qB = d0 * d0 := by
      calc kC * fB + fC * d0 + kC * qB = kC * (fB + qB) + fC * d0 := by ring
        _ = kC * d0 + fC * d0 := by rw [e1]
        _ = (fC + kC) * d0 := by ring
        _ = d0 * d0 := by rw [e2]
    omega
  have hBcard := card_linMap_range_eq F (u := um2) P.1.1 P.2.1
  have hCcard := card_linMap_ker_eq F (r := rm2) hfC P.1.2 P.2.2.1
  have hFcard : Nat.card FreeA * fixedG0Card F qB kC (kC - c) m1 m2 m3 =
      Fintype.card F ^ (d0 * d0 - kC * qB) * fixedG0Card F qB kC (kC - c) m1 m2 m3 := by
    rw [hFreeA]
  rw [Nat.card_prod, Nat.card_prod, hBcard, hCcard, Nat.card_congr heM, Nat.card_prod]
  change surjCard F um2 fB * (injCard F fC rm2 * (Nat.card FreeA *
    fixedG0Card F qB kC (kC - c) m1 m2 m3)) = _
  rw [hFcard]; ring

private def borderMap {F : Type} [Field F] {d0 um2 rm2 : ℕ}
    (M : Module.End F (Vec F d0)) (B2 : Vec F um2 →ₗ[F] Vec F d0)
    (C2 : Vec F d0 →ₗ[F] Vec F rm2) : Vec F d0 × Vec F um2 →ₗ[F] Vec F d0 × Vec F rm2 where
  toFun p := (M p.1 + B2 p.2, C2 p.1)
  map_add' a b := Prod.ext (by simp; abel) (map_add C2 a.1 b.1)
  map_smul' r a := Prod.ext (by simp) (map_smul C2 r a.1)

private lemma border_rk_iff {F : Type} [Field F] {d0 um2 rm2 : ℕ}
    (M : Module.End F (Vec F d0)) (B2 : Vec F um2 →ₗ[F] Vec F d0) (C2 : Vec F d0 →ₗ[F] Vec F rm2)
    (S K : Submodule F (Vec F d0)) (hB : LinearMap.range B2 = S) (hC : LinearMap.ker C2 = K)
    {e fB fC k : ℕ} (hS : Module.finrank F S = fB) (hK : Module.finrank F K = d0 - fC)
    (hfC : fC ≤ d0) (hk : e + fB + fC ≤ k) :
    e + Module.finrank F (LinearMap.range (borderMap M B2 C2)) = k ↔
      Module.finrank F (LinearMap.range (S.mkQ.comp (M.comp K.subtype))) = k - (e + fB + fC) := by
  subst hB; subst hC
  have hb := block_border_rank M B2 C2
  have hc := LinearMap.finrank_range_add_finrank_ker C2
  rw [hK, finrank_vec] at hc
  change Module.finrank F (LinearMap.range (borderMap M B2 C2)) = _ at hb
  omega

private lemma fixedG0_pos_border_fib (F : Type) [Field F] [Fintype F]
    (d0 um2 rm2 e fB fC c d1 d2 d3 : ℕ) (hfCd : fC ≤ d0)
    (hsh : e + fB + fC ≤ d1 ∧ e + fB + fC ≤ d2 ∧ e + fB + fC ≤ d3)
    (S K : Submodule F (Vec F d0)) (hS : Module.finrank F S = fB)
    (hK : Module.finrank F K = d0 - fC) (hSK : Module.finrank F ↥(S ⊓ K) = c) :
    Nat.card {Q : {Q : {Q : {Q : Module.End F (Vec F d0) × (Vec F um2 →ₗ[F] Vec F d0) ×
          (Vec F d0 →ₗ[F] Vec F rm2) //
        e + Module.finrank F (LinearMap.range (borderMap Q.1 Q.2.1 Q.2.2)) = d1 ∧
        e + Module.finrank F (LinearMap.range (borderMap (Q.1 + 1) Q.2.1 Q.2.2)) = d2 ∧
        e + Module.finrank F (LinearMap.range (borderMap (Q.1 - 1) Q.2.1 Q.2.2)) = d3} //
        Module.finrank F (LinearMap.range Q.1.2.1) = fB} //
        Module.finrank F (LinearMap.range Q.1.1.2.2) = fC} //
      Module.finrank F ↥(LinearMap.range Q.1.1.1.2.1 ⊓ LinearMap.ker Q.1.1.1.2.2) = c ∧
        (LinearMap.range Q.1.1.1.2.1, LinearMap.ker Q.1.1.1.2.2) = (S, K)} =
      Nat.card ({B2 : Vec F um2 →ₗ[F] Vec F d0 // LinearMap.range B2 = S} ×
        {C2 : Vec F d0 →ₗ[F] Vec F rm2 // LinearMap.ker C2 = K} ×
        {M : Module.End F (Vec F d0) //
          Module.finrank F (LinearMap.range (S.mkQ.comp (M.comp K.subtype))) =
            d1 - (e + fB + fC) ∧
          Module.finrank F (LinearMap.range (S.mkQ.comp ((M + 1).comp K.subtype))) =
            d2 - (e + fB + fC) ∧
          Module.finrank F (LinearMap.range (S.mkQ.comp ((M - 1).comp K.subtype))) =
            d3 - (e + fB + fC)}) := by
  have hC2rk : ∀ C2 : Vec F d0 →ₗ[F] Vec F rm2,
      LinearMap.ker C2 = K → Module.finrank F (LinearMap.range C2) = fC := fun C2 hC => by
    have := LinearMap.finrank_range_add_finrank_ker C2
    rw [hC, hK, finrank_vec] at this; omega
  exact Nat.card_congr
    { toFun := fun Q =>
        have hB : LinearMap.range Q.1.1.1.1.2.1 = S := (Prod.mk.inj Q.2.2).1
        have hC : LinearMap.ker Q.1.1.1.1.2.2 = K := (Prod.mk.inj Q.2.2).2
        (⟨Q.1.1.1.1.2.1, hB⟩, ⟨Q.1.1.1.1.2.2, hC⟩, ⟨Q.1.1.1.1.1,
          (border_rk_iff _ _ _ S K hB hC hS hK hfCd hsh.1).mp Q.1.1.1.2.1,
          (border_rk_iff _ _ _ S K hB hC hS hK hfCd hsh.2.1).mp Q.1.1.1.2.2.1,
          (border_rk_iff _ _ _ S K hB hC hS hK hfCd hsh.2.2).mp Q.1.1.1.2.2.2⟩)
      invFun := fun T =>
        ⟨⟨⟨⟨(T.2.2.1, T.1.1, T.2.1.1),
          (border_rk_iff _ _ _ S K T.1.2 T.2.1.2 hS hK hfCd hsh.1).mpr T.2.2.2.1,
          (border_rk_iff _ _ _ S K T.1.2 T.2.1.2 hS hK hfCd hsh.2.1).mpr T.2.2.2.2.1,
          (border_rk_iff _ _ _ S K T.1.2 T.2.1.2 hS hK hfCd hsh.2.2).mpr T.2.2.2.2.2⟩,
          (congr_arg (fun U : Submodule F (Vec F d0) => Module.finrank F U) T.1.2).trans hS⟩,
          hC2rk T.2.1.1 T.2.1.2⟩,
          (congr_arg (fun U : Submodule F (Vec F d0) => Module.finrank F U)
            (congr_arg₂ (· ⊓ ·) T.1.2 T.2.1.2)).trans hSK,
          Prod.ext T.1.2 T.2.1.2⟩
      left_inv := fun _ => Subtype.ext (Subtype.ext (Subtype.ext (Subtype.ext
        (Prod.ext rfl (Prod.ext rfl rfl)))))
      right_inv := fun _ =>
        Prod.ext (Subtype.ext rfl) (Prod.ext (Subtype.ext rfl) (Subtype.ext rfl)) }

private lemma fixedG0_pos_border (F : Type) [Field F] [Fintype F]
    (d0 um2 rm2 e fB fC d1 d2 d3 : ℕ) (hfBd : fB ≤ d0) (hfCd : fC ≤ d0)
    (hsh : e + fB + fC ≤ d1 ∧ e + fB + fC ≤ d2 ∧ e + fB + fC ≤ d3) :
    Nat.card {Q : {Q : {Q : Module.End F (Vec F d0) × (Vec F um2 →ₗ[F] Vec F d0) ×
          (Vec F d0 →ₗ[F] Vec F rm2) //
        e + Module.finrank F (LinearMap.range (borderMap Q.1 Q.2.1 Q.2.2)) = d1 ∧
        e + Module.finrank F (LinearMap.range (borderMap (Q.1 + 1) Q.2.1 Q.2.2)) = d2 ∧
        e + Module.finrank F (LinearMap.range (borderMap (Q.1 - 1) Q.2.1 Q.2.2)) = d3} //
        Module.finrank F (LinearMap.range Q.1.2.1) = fB} //
        Module.finrank F (LinearMap.range Q.1.1.2.2) = fC} =
      surjCard F um2 fB * injCard F fC rm2 *
          Fintype.card F ^ (d0 * d0 - (d0 - fC) * (d0 - fB)) *
        ∑ c ∈ Finset.Icc (fB + (d0 - fC) - d0) (min fB (d0 - fC)),
          subPairCard F d0 fB (d0 - fC) c *
            fixedG0Card F (d0 - fB) (d0 - fC) ((d0 - fC) - c)
              (d1 - (e + fB + fC)) (d2 - (e + fB + fC)) (d3 - (e + fB + fC)) := by
  let brd := @borderMap F _ d0 um2 rm2
  let rkB (M : Module.End F (Vec F d0)) (B2 : Vec F um2 →ₗ[F] Vec F d0)
      (C2 : Vec F d0 →ₗ[F] Vec F rm2) := Module.finrank F (LinearMap.range (brd M B2 C2))
  let Red := {Q : Module.End F (Vec F d0) × (Vec F um2 →ₗ[F] Vec F d0) ×
      (Vec F d0 →ₗ[F] Vec F rm2) //
    e + rkB Q.1 Q.2.1 Q.2.2 = d1 ∧ e + rkB (Q.1 + 1) Q.2.1 Q.2.2 = d2 ∧
    e + rkB (Q.1 - 1) Q.2.1 Q.2.2 = d3}
  let kC := d0 - fC; let qB := d0 - fB; let sh := e + fB + fC
  have hstep : ∀ Q : {Q : {Q : Red // Module.finrank F (LinearMap.range Q.1.2.1) = fB} //
      Module.finrank F (LinearMap.range Q.1.1.2.2) = fC},
      Module.finrank F (LinearMap.ker Q.1.1.1.2.2) = kC := fun Q => by
    have := LinearMap.finrank_range_add_finrank_ker Q.1.1.1.2.2
    rw [Q.2, finrank_vec] at this; omega
  let A := surjCard F um2 fB * injCard F fC rm2 * Fintype.card F ^ (d0 * d0 - kC * qB)
  have hrhs : A * (∑ c ∈ Finset.Icc (fB + kC - d0) (min fB kC),
        subPairCard F d0 fB kC c * fixedG0Card F qB kC (kC - c) (d1 - sh) (d2 - sh) (d3 - sh)) =
      ∑ c ∈ Finset.Icc (fB + kC - d0) (min fB kC),
        subPairCard F d0 fB kC c *
          (A * fixedG0Card F qB kC (kC - c) (d1 - sh) (d2 - sh) (d3 - sh)) := by
    rw [Finset.mul_sum]; exact Finset.sum_congr rfl fun c _ => (Nat.mul_left_comm _ _ _).symm
  rw [hrhs]; unfold subPairCard
  let R2 := {Q : {Q : Red // Module.finrank F (LinearMap.range Q.1.2.1) = fB} //
    Module.finrank F (LinearMap.range Q.1.1.2.2) = fC}
  refine card_eq_sum_mul_fiber
    (fun Q : R2 => Module.finrank F ↥(LinearMap.range Q.1.1.1.2.1 ⊓ LinearMap.ker Q.1.1.1.2.2))
    (Finset.Icc (fB + kC - d0) (min fB kC))
    (fun Q => by
      have hsup := Submodule.finrank_sup_add_finrank_inf_eq
        (LinearMap.range Q.1.1.1.2.1) (LinearMap.ker Q.1.1.1.2.2)
      have hle : Module.finrank F ↥(LinearMap.range Q.1.1.1.2.1 ⊔ LinearMap.ker Q.1.1.1.2.2) ≤ d0 :=
        finrank_sub_le _
      have hi1 : Module.finrank F ↥(LinearMap.range Q.1.1.1.2.1 ⊓ LinearMap.ker Q.1.1.1.2.2) ≤ fB :=
        (Submodule.finrank_mono inf_le_left).trans_eq Q.1.2
      have hi2 : Module.finrank F ↥(LinearMap.range Q.1.1.1.2.1 ⊓ LinearMap.ker Q.1.1.1.2.2) ≤ kC :=
        (Submodule.finrank_mono inf_le_right).trans_eq (hstep Q)
      have hq1 := Q.1.2; have hq2 := hstep Q
      exact Finset.mem_Icc.mpr ⟨by omega, le_min hi1 hi2⟩)
    (fun Q : R2 => (LinearMap.range Q.1.1.1.2.1, LinearMap.ker Q.1.1.1.2.2))
    (fun c P => Module.finrank F P.1 = fB ∧ Module.finrank F P.2 = kC ∧
      Module.finrank F ↥(P.1 ⊓ P.2) = c)
    (fun Q => ⟨Q.1.2, hstep Q, rfl⟩)
    (fun c => A * fixedG0Card F qB kC (kC - c) (d1 - sh) (d2 - sh) (d3 - sh))
    fun c _ P hP => ?_
  exact (fixedG0_pos_border_fib F d0 um2 rm2 e fB fC c d1 d2 d3 hfCd hsh
      P.1 P.2 hP.1 hP.2.1 hP.2.2).trans
    (fixedG0_subpair_fiber F d0 um2 rm2 fB fC c (d1 - sh) (d2 - sh) (d3 - sh) hfBd hfCd ⟨P, hP⟩)

private lemma isPolyNat_fixedG0 :
    ∀ s r u d0 d1 d2 d3 : ℕ, r + u = s → d0 ≤ r → d0 ≤ u →
      IsPolyNat fun F _ _ _ => fixedG0Card F r u d0 d1 d2 d3 := by
  intro s
  induction s using Nat.strong_induction_on with
  | h s ih =>
      intro r u d0 d1 d2 d3 hs hdr hdu
      by_cases hsq : d0 = r ∧ d0 = u
      · rcases hsq with ⟨rfl, rfl⟩
        by_cases hle : d1 ≤ d0 ∧ d2 ≤ d0 ∧ d3 ≤ d0
        · refine isPolyNat_congr
            (isPolyNat_sqNull3 d0 (d0 - d1) (d0 - d2) (d0 - d3)) fun F _ _ _ => ?_
          classical
          have hid : stdProj F d0 d0 d0 = 1 := by
            apply LinearMap.ext; intro v; ext i; simp [stdProj]
          unfold sqNull3Card fixedG0Card; rw [hid]
          have hrk : ∀ (f : Module.End F (Vec F d0)) (k : ℕ), k ≤ d0 →
              (Module.finrank F (LinearMap.ker f) = d0 - k ↔
                Module.finrank F (LinearMap.range f) = k) := by
            intro f k hk
            have := LinearMap.finrank_range_add_finrank_ker f
            rw [finrank_vec] at this; omega
          have hiff : ∀ M : Module.End F (Vec F d0),
              (Module.finrank F (LinearMap.ker M) = d0 - d1 ∧
               Module.finrank F (LinearMap.ker (M + 1)) = d0 - d2 ∧
               Module.finrank F (LinearMap.ker (M - 1)) = d0 - d3) ↔
              (Module.finrank F (LinearMap.range M) = d1 ∧
               Module.finrank F (LinearMap.range (1 + M)) = d2 ∧
               Module.finrank F (LinearMap.range (1 - M)) = d3) := fun M => by
            have hadd : (1 : Module.End F (Vec F d0)) + M = M + 1 := add_comm 1 M
            have hsub : (1 : Module.End F (Vec F d0)) - M = -(M - 1) := by
              apply LinearMap.ext; intro v; simp
            rw [hrk M d1 hle.1, hrk (M + 1) d2 hle.2.1, hrk (M - 1) d3 hle.2.2,
              hadd, hsub, LinearMap.range_neg]
          exact Nat.card_congr
            { toFun := fun M => ⟨M.1, (hiff M.1).mp M.2⟩
              invFun := fun M => ⟨M.1, (hiff M.1).mpr M.2⟩
              left_inv := fun _ => rfl
              right_inv := fun _ => rfl }
        · refine isPolyNat_congr (isPolyNat_const 0) fun F _ _ _ => ?_
          classical
          unfold fixedG0Card; symm; rw [ncard_eq_zero_iff]
          exact ⟨fun ⟨G1, h1, h2', h3⟩ => hle ⟨
            h1 ▸ finrank_sub_le _,
            h2' ▸ finrank_sub_le _,
            h3 ▸ finrank_sub_le _⟩⟩
      · let rm := r - d0
        let um := u - d0
        let term (e : ℕ) : ∀ (F : Type) [Field F] [Fintype F], (2 : F) ≠ 0 → ℕ :=
          fun F _ _ _ =>
            rankCard F rm um e * Fintype.card F ^ (2 * d0 * e) *
              (∑ fB ∈ Finset.range (min d0 (um - e) + 1),
               ∑ fC ∈ Finset.range (min d0 (rm - e) + 1),
                 if h0 : fB = 0 ∧ fC = 0 then
                   if e ≤ d1 ∧ e ≤ d2 ∧ e ≤ d3 ∧ d1 ≤ e + d0 ∧ d2 ≤ e + d0 ∧ d3 ≤ e + d0 then
                     sqNull3Card F d0 (d0 - (d1 - e)) (d0 - (d2 - e)) (d0 - (d3 - e))
                   else 0
                 else if e + fB + fC ≤ d1 ∧ e + fB + fC ≤ d2 ∧ e + fB + fC ≤ d3 then
                   let kC := d0 - fC; let qB := d0 - fB; let sh := e + fB + fC
                   surjCard F (um - e) fB * injCard F fC (rm - e) *
                     Fintype.card F ^ (d0 * d0 - kC * qB) *
                     ∑ c ∈ Finset.Icc (fB + kC - d0) (min fB kC),
                       subPairCard F d0 fB kC c *
                         fixedG0Card F qB kC (kC - c) (d1 - sh) (d2 - sh) (d3 - sh)
                 else 0)
        have hpoly : IsPolyNat fun F _ _ h2 =>
            ∑ e ∈ Finset.range (min rm um + 1), term e F h2 := by
          refine isPolyNat_sum _ fun e _ =>
            isPolyNat_mul (isPolyNat_mul (isPolyNat_rank rm um e) (isPolyNat_pow _))
              (isPolyNat_sum _ fun fB hfB => isPolyNat_sum _ fun fC hfC => ?_)
          have hfBd : fB ≤ d0 := le_trans (Nat.le_of_lt_succ (Finset.mem_range.mp hfB))
            (min_le_left _ _)
          have hfCd : fC ≤ d0 := le_trans (Nat.le_of_lt_succ (Finset.mem_range.mp hfC))
            (min_le_left _ _)
          by_cases h0 : fB = 0 ∧ fC = 0
          · simp only [dif_pos h0]
            by_cases he : e ≤ d1 ∧ e ≤ d2 ∧ e ≤ d3 ∧ d1 ≤ e + d0 ∧ d2 ≤ e + d0 ∧ d3 ≤ e + d0
            · simp only [if_pos he]; exact isPolyNat_sqNull3 _ _ _ _
            · simp only [if_neg he]; exact isPolyNat_const 0
          · simp only [dif_neg h0]
            by_cases hsh : e + fB + fC ≤ d1 ∧ e + fB + fC ≤ d2 ∧ e + fB + fC ≤ d3
            · simp only [if_pos hsh]
              refine isPolyNat_mul
                (isPolyNat_mul (isPolyNat_mul (isPolyNat_surj _ _) (isPolyNat_inj _ _))
                  (isPolyNat_pow _))
                (isPolyNat_sum _ fun c hc => isPolyNat_mul (isPolyNat_subPair _ _ _ _) ?_)
              have hc' := Finset.mem_Icc.mp hc
              have hlt : (d0 - fB) + (d0 - fC) < s := by omega
              exact ih _ hlt (d0 - fB) (d0 - fC) (d0 - fC - c) _ _ _ rfl (by omega) (by omega)
            · simp only [if_neg hsh]; exact isPolyNat_const 0
        refine isPolyNat_congr hpoly fun F _ _ _ => ?_
        classical
        symm; unfold fixedG0Card
        -- Split `Vec F u ~= Vec F d0 x Vec F um` and `Vec F r ~= Vec F d0 x Vec F rm`
        let sp (n k : ℕ) (hk : k ≤ n) : Vec F n ≃ₗ[F] Vec F k × Vec F (n - k) :=
          { toFun := fun v => (fun i => v ⟨i.1, lt_of_lt_of_le i.2 hk⟩,
              fun j => v ⟨k + j.1, by omega⟩)
            invFun := fun p i => if h : i.1 < k then p.1 ⟨i.1, h⟩ else p.2 ⟨i.1 - k, by omega⟩
            map_add' := fun _ _ => rfl
            map_smul' := fun _ _ => rfl
            left_inv := fun v => by
              ext i; dsimp; split_ifs with h
              · rfl
              · congr 1; ext; dsimp; omega
            right_inv := fun ⟨a, b⟩ => Prod.ext (by ext i; simp [i.2])
              (by ext j; dsimp; simp [show ¬ k + j.1 < k by omega]) }
        let mkBlk (A : Module.End F (Vec F d0)) (B : Vec F um →ₗ[F] Vec F d0)
            (C : Vec F d0 →ₗ[F] Vec F rm) (D : Vec F um →ₗ[F] Vec F rm) :
            Vec F d0 × Vec F um →ₗ[F] Vec F d0 × Vec F rm :=
          { toFun := fun p => (A p.1 + B p.2, C p.1 + D p.2)
            map_add' := fun _ _ => Prod.ext (by simp; abel) (by simp; abel)
            map_smul' := fun _ _ => by simp [smul_add] }
        let Blk4 := Module.End F (Vec F d0) × (Vec F um →ₗ[F] Vec F d0) ×
          (Vec F d0 →ₗ[F] Vec F rm) × (Vec F um →ₗ[F] Vec F rm)
        let rkOf (f : Vec F d0 × Vec F um →ₗ[F] Vec F d0 × Vec F rm) :=
          Module.finrank F (LinearMap.range f)
        have hblkEq : {G1 : Vec F u →ₗ[F] Vec F r //
            Module.finrank F (LinearMap.range G1) = d1 ∧
            Module.finrank F (LinearMap.range (stdProj F r u d0 + G1)) = d2 ∧
            Module.finrank F (LinearMap.range (stdProj F r u d0 - G1)) = d3} ≃
            {T : Blk4 //
              rkOf (mkBlk T.1 T.2.1 T.2.2.1 T.2.2.2) = d1 ∧
              rkOf (mkBlk (T.1 + 1) T.2.1 T.2.2.1 T.2.2.2) = d2 ∧
              rkOf (mkBlk (T.1 - 1) T.2.1 T.2.2.1 T.2.2.2) = d3} := by
          let eL : (Vec F u →ₗ[F] Vec F r) ≃ Blk4 :=
            { toFun := fun G =>
                let H := (sp r d0 hdr).toLinearMap.comp (G.comp (sp u d0 hdu).symm.toLinearMap)
                ((LinearMap.fst F _ _).comp (H.comp (LinearMap.inl F _ _)),
                 (LinearMap.fst F _ _).comp (H.comp (LinearMap.inr F _ _)),
                 (LinearMap.snd F _ _).comp (H.comp (LinearMap.inl F _ _)),
                 (LinearMap.snd F _ _).comp (H.comp (LinearMap.inr F _ _)))
              invFun := fun T =>
                (sp r d0 hdr).symm.toLinearMap.comp
                  ((mkBlk T.1 T.2.1 T.2.2.1 T.2.2.2).comp (sp u d0 hdu).toLinearMap)
              left_inv := fun G => by
                apply LinearMap.ext; intro v; apply (sp r d0 hdr).injective
                have hp : sp u d0 hdu v = ((sp u d0 hdu v).1, 0) + (0, (sp u d0 hdu v).2) := by
                  ext <;> simp
                simp only [LinearMap.coe_comp, LinearEquiv.coe_coe, Function.comp_apply,
                  LinearEquiv.apply_symm_apply, mkBlk, LinearMap.coe_mk, AddHom.coe_mk]
                conv_rhs => rw [← (sp u d0 hdu).symm_apply_apply v, hp, map_add, map_add]
                ext <;> simp
              right_inv := fun ⟨_, _, _, _⟩ =>
                Prod.ext (LinearMap.ext fun _ => by simp [mkBlk])
                  (Prod.ext (LinearMap.ext fun _ => by simp [mkBlk])
                    (Prod.ext (LinearMap.ext fun _ => by simp [mkBlk])
                      (LinearMap.ext fun _ => by simp [mkBlk]))) }
          have hrkConj : ∀ (H : Vec F d0 × Vec F um →ₗ[F] Vec F d0 × Vec F rm),
              Module.finrank F (LinearMap.range
                ((sp r d0 hdr).symm.toLinearMap.comp (H.comp (sp u d0 hdu).toLinearMap))) =
              rkOf H := fun H => by
            have h1 : LinearMap.range (H.comp (sp u d0 hdu).toLinearMap) = LinearMap.range H :=
              LinearMap.range_comp_of_range_eq_top H (LinearEquiv.range _)
            rw [LinearMap.range_comp, h1]
            exact ((sp r d0 hdr).symm.ofSubmodules (LinearMap.range H) _ rfl).finrank_eq.symm
          have hstd : (sp r d0 hdr).toLinearMap.comp
              ((stdProj F r u d0).comp (sp u d0 hdu).symm.toLinearMap) = mkBlk 1 0 0 0 := by
            apply LinearMap.ext; rintro ⟨x, y⟩; apply Prod.ext
            · ext i; have hi : i.1 < u := lt_of_lt_of_le i.2 hdu
              dsimp [sp, stdProj, mkBlk]; rw [dif_pos ⟨i.2, hi⟩]; simp
            · ext j; have hj : ¬ (d0 + j.1 < d0 ∧ d0 + j.1 < u) := by omega
              dsimp [sp, stdProj, mkBlk]; rw [dif_neg hj]; simp
          have hiffG : ∀ G : Vec F u →ₗ[F] Vec F r,
              (Module.finrank F (LinearMap.range G) = d1 ∧
               Module.finrank F (LinearMap.range (stdProj F r u d0 + G)) = d2 ∧
               Module.finrank F (LinearMap.range (stdProj F r u d0 - G)) = d3) ↔
              (rkOf (mkBlk (eL G).1 (eL G).2.1 (eL G).2.2.1 (eL G).2.2.2) = d1 ∧
               rkOf (mkBlk ((eL G).1 + 1) (eL G).2.1 (eL G).2.2.1 (eL G).2.2.2) = d2 ∧
               rkOf (mkBlk ((eL G).1 - 1) (eL G).2.1 (eL G).2.2.1 (eL G).2.2.2) = d3) := fun G => by
            have hG : G = eL.symm (eL G) := (eL.symm_apply_apply G).symm
            have hadd : stdProj F r u d0 + G = (sp r d0 hdr).symm.toLinearMap.comp
                ((mkBlk ((eL G).1 + 1) (eL G).2.1 (eL G).2.2.1 (eL G).2.2.2).comp
                  (sp u d0 hdu).toLinearMap) := by
              apply LinearMap.ext; intro v; apply (sp r d0 hdr).injective
              have h0 : sp r d0 hdr (stdProj F r u d0 v) = mkBlk 1 0 0 0 (sp u d0 hdu v) := by
                simpa using congr_arg (fun f => f (sp u d0 hdu v)) hstd
              have h1 : sp r d0 hdr (G v) =
                  mkBlk (eL G).1 (eL G).2.1 (eL G).2.2.1 (eL G).2.2.2 (sp u d0 hdu v) := by
                simpa [eL] using congr_arg (sp r d0 hdr) (congr_arg (fun f => f v) hG)
              simp only [LinearMap.add_apply, map_add, LinearMap.coe_comp, LinearEquiv.coe_coe,
                Function.comp_apply, LinearEquiv.apply_symm_apply, h0, h1]
              dsimp [mkBlk]; (ext <;> simp); abel
            have hsub : Module.finrank F (LinearMap.range (stdProj F r u d0 - G)) =
                rkOf (mkBlk ((eL G).1 - 1) (eL G).2.1 (eL G).2.2.1 (eL G).2.2.2) := by
              have : G - stdProj F r u d0 = (sp r d0 hdr).symm.toLinearMap.comp
                  ((mkBlk ((eL G).1 - 1) (eL G).2.1 (eL G).2.2.1 (eL G).2.2.2).comp
                    (sp u d0 hdu).toLinearMap) := by
                apply LinearMap.ext; intro v; apply (sp r d0 hdr).injective
                have h0 : sp r d0 hdr (stdProj F r u d0 v) = mkBlk 1 0 0 0 (sp u d0 hdu v) := by
                  simpa using congr_arg (fun f => f (sp u d0 hdu v)) hstd
                have h1 : sp r d0 hdr (G v) =
                    mkBlk (eL G).1 (eL G).2.1 (eL G).2.2.1 (eL G).2.2.2 (sp u d0 hdu v) := by
                  simpa [eL] using congr_arg (sp r d0 hdr) (congr_arg (fun f => f v) hG)
                simp only [LinearMap.sub_apply, map_sub, LinearMap.coe_comp, LinearEquiv.coe_coe,
                  Function.comp_apply, LinearEquiv.apply_symm_apply, h0, h1]
                dsimp [mkBlk]; (ext <;> simp); abel
              have hneg : stdProj F r u d0 - G = -(G - stdProj F r u d0) := by
                apply LinearMap.ext; intro v; simp
              rw [hneg,
                LinearMap.range_neg, this, hrkConj]
            have h0rk : Module.finrank F (LinearMap.range G) =
                rkOf (mkBlk (eL G).1 (eL G).2.1 (eL G).2.2.1 (eL G).2.2.2) := by
              conv_lhs => rw [hG]
              exact hrkConj _
            rw [h0rk, hadd, hrkConj, hsub]
          exact
            { toFun := fun G => ⟨eL G.1, (hiffG G.1).mp G.2⟩
              invFun := fun T => ⟨eL.symm T.1,
                (hiffG _).mpr (by simpa only [eL.apply_symm_apply] using T.2)⟩
              left_inv := fun G => Subtype.ext (eL.left_inv G.1)
              right_inv := fun T => Subtype.ext (eL.right_inv T.1) }
        let BlkS := {T : Blk4 //
          rkOf (mkBlk T.1 T.2.1 T.2.2.1 T.2.2.2) = d1 ∧
          rkOf (mkBlk (T.1 + 1) T.2.1 T.2.2.1 T.2.2.2) = d2 ∧
          rkOf (mkBlk (T.1 - 1) T.2.1 T.2.2.1 T.2.2.2) = d3}
        have hrk4 : ∀ D0 : Vec F um →ₗ[F] Vec F rm,
            Module.finrank F (LinearMap.range D0) < min rm um + 1 := fun D0 =>
          Nat.lt_succ_of_le (le_min (finrank_sub_le (LinearMap.range D0)) (by
            have h := LinearMap.finrank_range_add_finrank_ker D0
            rw [finrank_vec] at h; omega))
        rw [Nat.card_congr hblkEq,
          card_eq_sum_fiber (fun T : BlkS => Module.finrank F (LinearMap.range T.1.2.2.2))
            (Finset.range (min rm um + 1)) (fun T => Finset.mem_range.mpr (hrk4 T.1.2.2.2))]
        refine Finset.sum_congr rfl fun e he => ?_
        have herm : e ≤ rm :=
          le_trans (Nat.le_of_lt_succ (Finset.mem_range.mp he)) (min_le_left _ _)
        have heum : e ≤ um :=
          le_trans (Nat.le_of_lt_succ (Finset.mem_range.mp he)) (min_le_right _ _)
        dsimp only [term]; rw [mul_assoc]
        refine card_eq_mul_fiber (fun T => (⟨T.1.1.2.2.2, T.2⟩ :
            {D : Vec F um →ₗ[F] Vec F rm // Module.finrank F (LinearMap.range D) = e}))
          _ fun D => ?_
        obtain ⟨_, _, eUm, eRm, hDstd⟩ := exists_equiv_stdProj D.1 D.2
        -- Reduce `D` to `stdProj rm um e`, split `um = e + (um - e)`, `rm = e + (rm - e)`, and
        -- shear!
        let um2 := um - e; let rm2 := rm - e
        let brd (M : Module.End F (Vec F d0)) (B2 : Vec F um2 →ₗ[F] Vec F d0)
            (C2 : Vec F d0 →ₗ[F] Vec F rm2) : Vec F d0 × Vec F um2 →ₗ[F] Vec F d0 × Vec F rm2 :=
          { toFun := fun p => (M p.1 + B2 p.2, C2 p.1)
            map_add' := fun _ _ => Prod.ext (by simp; abel) (by simp)
            map_smul' := fun _ _ => by simp [smul_add] }
        let rkB (M : Module.End F (Vec F d0)) (B2 : Vec F um2 →ₗ[F] Vec F d0)
            (C2 : Vec F d0 →ₗ[F] Vec F rm2) := Module.finrank F (LinearMap.range (brd M B2 C2))
        let Red := {Q : Module.End F (Vec F d0) × (Vec F um2 →ₗ[F] Vec F d0) ×
            (Vec F d0 →ₗ[F] Vec F rm2) //
            e + rkB Q.1 Q.2.1 Q.2.2 = d1 ∧ e + rkB (Q.1 + 1) Q.2.1 Q.2.2 = d2 ∧
            e + rkB (Q.1 - 1) Q.2.1 Q.2.2 = d3}
        have hshear : ∀ (M : Module.End F (Vec F d0)) (B1 : Vec F e →ₗ[F] Vec F d0)
            (B2 : Vec F um2 →ₗ[F] Vec F d0) (C1 : Vec F d0 →ₗ[F] Vec F e)
            (C2 : Vec F d0 →ₗ[F] Vec F rm2),
            rkOf (mkBlk M ((B1.coprod B2).comp (sp um e heum).toLinearMap)
              ((sp rm e herm).symm.toLinearMap.comp (C1.prod C2))
              (stdProj F rm um e)) = e + rkB (M - B1.comp C1) B2 C2 := by
          intro M B1 B2 C1 C2
          let sL : (Vec F d0 × Vec F e × Vec F um2) ≃ₗ[F] (Vec F d0 × Vec F um) :=
            { toFun := fun p => (p.1, (sp um e heum).symm (p.2.1 - C1 p.1, p.2.2))
              invFun := fun q => (q.1, (sp um e heum q.2).1 + C1 q.1, (sp um e heum q.2).2)
              map_add' := fun a b => Prod.ext rfl (by
                dsimp only [Prod.snd_add]
                rw [← map_add]; congr 1; exact Prod.ext (by simp; abel) rfl)
              map_smul' := fun c a => Prod.ext rfl (by
                dsimp only [Prod.smul_snd, RingHom.id_apply]
                rw [← map_smul]; congr 1; exact Prod.ext (by simp [smul_sub]) rfl)
              left_inv := fun _ => by simp
              right_inv := fun _ => by simp }
          let sR : (Vec F d0 × Vec F rm) ≃ₗ[F] (Vec F e × (Vec F d0 × Vec F rm2)) :=
            { toFun := fun p =>
                let q := sp rm e herm p.2
                (q.1, (p.1 - B1 q.1, q.2))
              invFun := fun q => (q.2.1 + B1 q.1, (sp rm e herm).symm (q.1, q.2.2))
              map_add' := fun _ _ => Prod.ext (by simp) (Prod.ext (by simp; abel) (by simp))
              map_smul' := fun _ _ => by simp [smul_sub]
              left_inv := fun _ => by simp
              right_inv := fun _ => by simp }
          let F0 := mkBlk M ((B1.coprod B2).comp (sp um e heum).toLinearMap)
            ((sp rm e herm).symm.toLinearMap.comp (C1.prod C2)) (stdProj F rm um e)
          let F1 := sR.toLinearMap.comp (F0.comp sL.toLinearMap)
          have hF1 : F1 =
              { toFun := fun p => (p.2.1, brd (M - B1.comp C1) B2 C2 (p.1, p.2.2))
                map_add' := fun a b => Prod.ext rfl (map_add (brd (M - B1.comp C1) B2 C2)
                  (a.1, a.2.2) (b.1, b.2.2))
                map_smul' := fun c a => Prod.ext rfl (map_smul (brd (M - B1.comp C1) B2 C2)
                  c (a.1, a.2.2)) } := by
            apply LinearMap.ext; rintro ⟨x, y1, y2⟩
            have hst : sp rm e herm (stdProj F rm um e ((sp um e heum).symm (y1 - C1 x, y2))) =
                (y1 - C1 x, 0) := by
              apply Prod.ext
              · ext i; dsimp [sp, stdProj]
                rw [dif_pos ⟨i.2, lt_of_lt_of_le i.2 heum⟩, dif_pos i.2]
              · ext j; dsimp [sp, stdProj]
                rw [dif_neg (show ¬ (e + j.1 < e ∧ e + j.1 < um) by omega)]
            have hq : sp rm e herm (F0 (sL (x, y1, y2))).2 = (y1, C2 x) := by
              change sp rm e herm ((sp rm e herm).symm (C1 x, C2 x) +
                stdProj F rm um e ((sp um e heum).symm (y1 - C1 x, y2))) = _
              rw [map_add, (sp rm e herm).apply_symm_apply, hst]
              exact Prod.ext (add_sub_cancel _ _) (add_zero _)
            have hf1 : (F0 (sL (x, y1, y2))).1 = M x + B1 (y1 - C1 x) + B2 y2 := by
              change M x + (B1.coprod B2) (sp um e heum ((sp um e heum).symm (y1 - C1 x, y2))) = _
              rw [(sp um e heum).apply_symm_apply, LinearMap.coprod_apply, add_assoc]
            change ((sp rm e herm (F0 (sL (x, y1, y2))).2).1,
              ((F0 (sL (x, y1, y2))).1 - B1 (sp rm e herm (F0 (sL (x, y1, y2))).2).1,
               (sp rm e herm (F0 (sL (x, y1, y2))).2).2)) = _
            rw [hq, hf1]
            refine Prod.ext rfl (Prod.ext ?_ rfl)
            change M x + B1 (y1 - C1 x) + B2 y2 - B1 y1 = M x - B1 (C1 x) + B2 y2
            rw [map_sub]; abel
          have hrkEq : rkOf F0 = Module.finrank F (LinearMap.range F1) := by
            dsimp [F1, rkOf]
            rw [LinearMap.range_comp,
              LinearMap.range_comp_of_range_eq_top F0 (LinearEquiv.range sL)]
            exact (sR.ofSubmodules (LinearMap.range F0) _ rfl).finrank_eq
          have hrng1 : LinearMap.range F1 =
              (⊤ : Submodule F (Vec F e)).prod (LinearMap.range (brd (M - B1.comp C1) B2 C2)) := by
            rw [hF1]; ext ⟨z1, z2⟩
            simp only [LinearMap.mem_range, LinearMap.coe_mk, AddHom.coe_mk, Prod.mk.injEq,
              Submodule.mem_prod, Submodule.mem_top, true_and]
            exact ⟨fun ⟨⟨x, _, y2⟩, _, h⟩ => ⟨(x, y2), h⟩,
              fun ⟨⟨x, y2⟩, h⟩ => ⟨(x, z1, y2), rfl, h⟩⟩
          have hfp : Module.finrank F
              ↥((⊤ : Submodule F (Vec F e)).prod (LinearMap.range (brd (M - B1.comp C1) B2 C2))) =
              e + rkB (M - B1.comp C1) B2 C2 := by
            let ep : ↥((⊤ : Submodule F (Vec F e)).prod
                (LinearMap.range (brd (M - B1.comp C1) B2 C2))) ≃ₗ[F]
                Vec F e × ↥(LinearMap.range (brd (M - B1.comp C1) B2 C2)) :=
              { toFun := fun z => (z.1.1, ⟨z.1.2, z.2.2⟩)
                invFun := fun p => ⟨(p.1, p.2.1), Submodule.mem_top, p.2.2⟩
                map_add' := fun _ _ => rfl, map_smul' := fun _ _ => rfl
                left_inv := fun _ => rfl, right_inv := fun _ => rfl }
            rw [ep.finrank_eq, Module.finrank_prod, finrank_vec]
          rw [hrkEq, hrng1, hfp]
        let FreeBC := (Vec F e →ₗ[F] Vec F d0) × (Vec F d0 →ₗ[F] Vec F e)
        have heShear : {T : {T : {T : Blk4 //
            rkOf (mkBlk T.1 T.2.1 T.2.2.1 T.2.2.2) = d1 ∧
            rkOf (mkBlk (T.1 + 1) T.2.1 T.2.2.1 T.2.2.2) = d2 ∧
            rkOf (mkBlk (T.1 - 1) T.2.1 T.2.2.1 T.2.2.2) = d3} //
            Module.finrank F (LinearMap.range T.1.2.2.2) = e} //
            (⟨T.1.1.2.2.2, T.2⟩ : {D // Module.finrank F (LinearMap.range D) = e}) = D} ≃
            FreeBC × Red :=
          { toFun := fun ⟨⟨⟨⟨A, B, C, D'⟩, h1, h2', h3⟩, _⟩, hD⟩ =>
              have hDD : D' = D.1 := congr_arg Subtype.val hD
              let B' := B.comp (eUm.symm.toLinearMap.comp (sp um e heum).symm.toLinearMap)
              let B1 := B'.comp (LinearMap.inl F _ _)
              let B2 := B'.comp (LinearMap.inr F _ _)
              let C' := (sp rm e herm).toLinearMap.comp (eRm.toLinearMap.comp C)
              let C1 := (LinearMap.fst F _ _).comp C'
              let C2 := (LinearMap.snd F _ _).comp C'
              have hB : B.comp eUm.symm.toLinearMap =
                  (B1.coprod B2).comp (sp um e heum).toLinearMap := by
                apply LinearMap.ext; intro y; have hp : sp um e heum y = ((sp um e heum y).1, 0) +
                  (0, (sp um e heum y).2) := by
                  ext <;> simp
                simp only [B1, B2, B', LinearMap.coe_comp, LinearEquiv.coe_coe, Function.comp_apply,
                  LinearMap.coprod_apply, LinearMap.inl_apply]
                rw [← map_add, ← map_add, ← map_add, LinearMap.inr_apply, ← hp,
                  LinearEquiv.symm_apply_apply]
              have hC : eRm.toLinearMap.comp C =
                  (sp rm e herm).symm.toLinearMap.comp (C1.prod C2) := by
                apply LinearMap.ext; intro x; simp [C1, C2, C']
              have hconj : ∀ M, rkOf (mkBlk M B C D.1) = e + rkB (M - B1.comp C1) B2 C2 := fun M =>
                by
                rw [← hshear M B1 B2 C1 C2, ← hB, ← hC, ← hDstd]
                let uE := (LinearEquiv.refl F (Vec F d0)).prodCongr eUm.symm
                let rE := (LinearEquiv.refl F (Vec F d0)).prodCongr eRm
                have : mkBlk M (B.comp eUm.symm.toLinearMap) (eRm.toLinearMap.comp C)
                    (eRm.toLinearMap.comp (D.1.comp eUm.symm.toLinearMap)) =
                    rE.toLinearMap.comp ((mkBlk M B C D.1).comp uE.toLinearMap) := by
                  apply LinearMap.ext; rintro ⟨x, y⟩; simp [mkBlk, uE, rE, map_add]
                rw [this]; dsimp [rkOf]
                rw [LinearMap.range_comp,
                  LinearMap.range_comp_of_range_eq_top _ (LinearEquiv.range uE)]
                exact (rE.ofSubmodules _ _ rfl).finrank_eq
              ((B1, C1), ⟨(A - B1.comp C1, B2, C2),
                (hconj A).symm.trans (hDD ▸ h1),
                (by
                  have he1 : A - B1.comp C1 + 1 = A + 1 - B1.comp C1 :=
                    sub_add_eq_add_sub A (B1.comp C1) 1
                  have hr2 : rkOf (mkBlk (A + 1) B C D.1) = d2 := by rw [← hDD]; exact h2'
                  exact (congr_arg (fun X => e + rkB X B2 C2) he1).trans
                    ((hconj (A + 1)).symm.trans hr2)),
                (by
                  have he2 : A - B1.comp C1 - 1 = A - 1 - B1.comp C1 :=
                    sub_right_comm A (B1.comp C1) 1
                  have hr3 : rkOf (mkBlk (A - 1) B C D.1) = d3 := by rw [← hDD]; exact h3
                  exact (congr_arg (fun X => e + rkB X B2 C2) he2).trans
                    ((hconj (A - 1)).symm.trans hr3))⟩)
            invFun := fun ⟨⟨B1, C1⟩, ⟨⟨A', B2, C2⟩, h1, h2', h3⟩⟩ =>
              let B0 := (B1.coprod B2).comp (sp um e heum).toLinearMap
              let C0 := (sp rm e herm).symm.toLinearMap.comp (C1.prod C2)
              let B := B0.comp eUm.toLinearMap
              let C := eRm.symm.toLinearMap.comp C0
              let A := A' + B1.comp C1
              have hconj : ∀ M, rkOf (mkBlk M B C D.1) = e + rkB (M - B1.comp C1) B2 C2 := fun M =>
                by
                rw [← hshear M B1 B2 C1 C2, ← hDstd]
                let uE := (LinearEquiv.refl F (Vec F d0)).prodCongr eUm.symm
                let rE := (LinearEquiv.refl F (Vec F d0)).prodCongr eRm
                have : mkBlk M B0 C0 (eRm.toLinearMap.comp (D.1.comp eUm.symm.toLinearMap)) =
                    rE.toLinearMap.comp ((mkBlk M B C D.1).comp uE.toLinearMap) := by
                  apply LinearMap.ext; rintro ⟨x, y⟩; simp [mkBlk, B, C, uE, rE, map_add]
                rw [this]; dsimp [rkOf]
                rw [LinearMap.range_comp,
                  LinearMap.range_comp_of_range_eq_top _ (LinearEquiv.range uE)]
                exact (rE.ofSubmodules _ _ rfl).finrank_eq
              ⟨⟨⟨(A, B, C, D.1),
                (hconj A).trans (by simpa [A] using h1),
                (hconj (A + 1)).trans (by
                  have : A + 1 - B1.comp C1 = A' + 1 := by
                    apply LinearMap.ext; intro x; simp [A]; abel
                  rw [this]; exact h2'),
                (hconj (A - 1)).trans (by
                  have : A - 1 - B1.comp C1 = A' - 1 := by
                    apply LinearMap.ext; intro x; simp [A]; abel
                  rw [this]; exact h3)⟩, D.2⟩, rfl⟩
            left_inv := fun ⟨⟨⟨⟨A, B, C, D'⟩, _, _, _⟩, _⟩, hD⟩ => by
              have : D' = D.1 := congr_arg Subtype.val hD; subst this
              refine Subtype.ext (Subtype.ext (Subtype.ext
                (Prod.ext (sub_add_cancel _ _) (Prod.ext ?_ (Prod.ext ?_ rfl)))))
              · apply LinearMap.ext; intro y
                have hp : sp um e heum (eUm y) =
                    ((sp um e heum (eUm y)).1, 0) + (0, (sp um e heum (eUm y)).2) := by ext <;> simp
                dsimp only
                simp only [LinearMap.coe_comp, LinearEquiv.coe_coe, Function.comp_apply,
                  LinearMap.coprod_apply, LinearMap.inl_apply]
                rw [← map_add, ← map_add, ← map_add, LinearMap.inr_apply, ← hp,
                  LinearEquiv.symm_apply_apply,
                  LinearEquiv.symm_apply_apply]
              · apply LinearMap.ext; intro x; simp
            right_inv := fun ⟨⟨B1, C1⟩, ⟨⟨A', B2, C2⟩, _, _, _⟩⟩ => by
              have eB1 : (((B1.coprod B2).comp (sp um e heum).toLinearMap).comp
                eUm.toLinearMap).comp
                  (eUm.symm.toLinearMap.comp ((sp um e heum).symm.toLinearMap.comp (LinearMap.inl F
                    _ _))) = B1 :=
                LinearMap.ext fun y => by simp
              have eB2 : (((B1.coprod B2).comp (sp um e heum).toLinearMap).comp
                eUm.toLinearMap).comp
                  (eUm.symm.toLinearMap.comp ((sp um e heum).symm.toLinearMap.comp (LinearMap.inr F
                    _ _))) = B2 :=
                LinearMap.ext fun y => by simp
              have eC1 : (LinearMap.fst F _ _).comp ((sp rm e herm).toLinearMap.comp
                  (eRm.toLinearMap.comp (eRm.symm.toLinearMap.comp
                    ((sp rm e herm).symm.toLinearMap.comp (C1.prod C2))))) = C1 :=
                LinearMap.ext fun x => by simp
              have eC2 : (LinearMap.snd F _ _).comp ((sp rm e herm).toLinearMap.comp
                  (eRm.toLinearMap.comp (eRm.symm.toLinearMap.comp
                    ((sp rm e herm).symm.toLinearMap.comp (C1.prod C2))))) = C2 :=
                LinearMap.ext fun x => by simp
              refine Prod.ext (Prod.ext eB1 eC1) (Subtype.ext (Prod.ext ?_ (Prod.ext eB2 eC2)))
              have eBC : B1.comp C1 = _ := (congr_arg₂ LinearMap.comp eB1 eC1).symm
              exact (congr_arg (fun X => A' + B1.comp C1 - X) eBC.symm).trans
                (add_sub_cancel_right A' (B1.comp C1)) }
        have hcardFree : Nat.card FreeBC = Fintype.card F ^ (2 * d0 * e) := by
          rw [Nat.card_prod, card_linMap, card_linMap, ← pow_add]
          congr 1; ring
        rw [Nat.card_congr heShear, Nat.card_prod, hcardFree]; congr 1
        -- Partition `Red` by `(fB = rk B2, fC = rk C2)`!
        rw [card_eq_sum_fiber (fun Q : Red => Module.finrank F (LinearMap.range Q.1.2.1))
          (Finset.range (min d0 um2 + 1)) (fun Q => Finset.mem_range.mpr (Nat.lt_succ_of_le
            (le_min (finrank_sub_le _)
              (by have := LinearMap.finrank_range_add_finrank_ker Q.1.2.1
                  rw [finrank_vec] at this; omega))))]
        refine Finset.sum_congr rfl fun fB hfB => ?_
        rw [card_eq_sum_fiber
          (fun Q : {Q : Red // Module.finrank F (LinearMap.range Q.1.2.1) = fB} =>
            Module.finrank F (LinearMap.range Q.1.1.2.2))
          (Finset.range (min d0 rm2 + 1)) (fun Q => Finset.mem_range.mpr (Nat.lt_succ_of_le
            (le_min (by
                have := LinearMap.finrank_range_add_finrank_ker Q.1.1.2.2
                rw [finrank_vec] at this; omega)
              (finrank_sub_le _))))]
        refine Finset.sum_congr rfl fun fC hfC => ?_
        have hfBd : fB ≤ d0 :=
          le_trans (Nat.le_of_lt_succ (Finset.mem_range.mp hfB)) (min_le_left _ _)
        have hfCd : fC ≤ d0 :=
          le_trans (Nat.le_of_lt_succ (Finset.mem_range.mp hfC)) (min_le_left _ _)
        by_cases h0 : fB = 0 ∧ fC = 0
        · rw [dif_pos h0]
          rcases h0 with ⟨rfl, rfl⟩
          have hrkB0 : ∀ M, rkB M 0 0 = Module.finrank F (LinearMap.range M) := fun M =>
            LinearEquiv.finrank_eq
              { toFun := fun z => ⟨z.1.1, by
                  rcases z.2 with ⟨p, hp⟩
                  have h1 := congr_arg Prod.fst hp
                  dsimp [brd] at h1
                  exact ⟨p.1, (add_zero (M p.1)).symm.trans h1⟩⟩
                invFun := fun y => ⟨(y.1, 0), by
                  rcases y.2 with ⟨x, hx⟩
                  exact ⟨(x, 0), Prod.ext ((add_zero (M x)).trans hx) rfl⟩⟩
                map_add' := fun _ _ => rfl
                map_smul' := fun _ _ => rfl
                left_inv := fun z => Subtype.ext (Prod.ext rfl (by
                  rcases z.2 with ⟨p, hp⟩
                  have h2 := congr_arg Prod.snd hp; dsimp [brd] at h2; exact h2))
                right_inv := fun _ => rfl }
          by_cases he' : e ≤ d1 ∧ e ≤ d2 ∧ e ≤ d3 ∧ d1 ≤ e + d0 ∧ d2 ≤ e + d0 ∧ d3 ≤ e + d0
          · rw [if_pos he']
            unfold sqNull3Card
            have hnull : ∀ (f : Module.End F (Vec F d0)) (k : ℕ), e ≤ k → k ≤ e + d0 →
                (e + Module.finrank F (LinearMap.range f) = k ↔
                  Module.finrank F (LinearMap.ker f) = d0 - (k - e)) := fun f k h1 h2 => by
              have := LinearMap.finrank_range_add_finrank_ker f
              rw [finrank_vec] at this; omega
            refine Nat.card_congr
              { toFun := fun ⟨⟨Q, hb⟩, hc⟩ =>
                  have hB0 : Q.1.2.1 = 0 := LinearMap.range_eq_bot.mp
                    (Submodule.finrank_eq_zero.mp hb)
                  have hC0 : Q.1.2.2 = 0 := LinearMap.range_eq_bot.mp
                    (Submodule.finrank_eq_zero.mp hc)
                  ⟨Q.1.1,
                    (hnull _ d1 he'.1 he'.2.2.2.1).mp (by simpa [hB0, hC0, hrkB0] using Q.2.1),
                    (hnull _ d2 he'.2.1 he'.2.2.2.2.1).mp (by simpa [hB0, hC0,
                      hrkB0] using Q.2.2.1),
                    (hnull _ d3 he'.2.2.1 he'.2.2.2.2.2).mp (by simpa [hB0, hC0,
                      hrkB0] using Q.2.2.2)⟩
                invFun := fun M =>
                  ⟨⟨⟨(M.1, 0, 0),
                    by rw [hrkB0]; exact (hnull _ d1 he'.1 he'.2.2.2.1).mpr M.2.1,
                    by rw [hrkB0]; exact (hnull _ d2 he'.2.1 he'.2.2.2.2.1).mpr M.2.2.1,
                    by rw [hrkB0]; exact (hnull _ d3 he'.2.2.1 he'.2.2.2.2.2).mpr M.2.2.2⟩,
                    by simp⟩, by simp⟩
                left_inv := fun ⟨⟨⟨⟨_, B2, C2⟩, _⟩, hb⟩, hc⟩ => by
                  have hB0 : B2 = 0 := LinearMap.range_eq_bot.mp
                    (Submodule.finrank_eq_zero.mp hb)
                  have hC0 : C2 = 0 := LinearMap.range_eq_bot.mp
                    (Submodule.finrank_eq_zero.mp hc)
                  exact Subtype.ext (Subtype.ext (Subtype.ext
                    (Prod.ext rfl (Prod.ext hB0.symm hC0.symm))))
                right_inv := fun ⟨_, _, _, _⟩ => rfl }
          · rw [if_neg he', ncard_eq_zero_iff]
            refine ⟨fun ⟨⟨Q, hb⟩, hc⟩ => he' ?_⟩
            have hB0 : Q.1.2.1 = 0 := LinearMap.range_eq_bot.mp (Submodule.finrank_eq_zero.mp hb)
            have hC0 : Q.1.2.2 = 0 := LinearMap.range_eq_bot.mp (Submodule.finrank_eq_zero.mp hc)
            have r1 := Q.2.1; have r2 := Q.2.2.1; have r3 := Q.2.2.2
            rw [hB0, hC0, hrkB0] at r1 r2 r3
            have l1 : Module.finrank F (LinearMap.range Q.1.1) ≤ d0 := finrank_sub_le _
            have l2 : Module.finrank F (LinearMap.range (Q.1.1 + 1)) ≤ d0 := finrank_sub_le _
            have l3 : Module.finrank F (LinearMap.range (Q.1.1 - 1)) ≤ d0 := finrank_sub_le _
            omega
        · rw [dif_neg h0]
          by_cases hsh : e + fB + fC ≤ d1 ∧ e + fB + fC ≤ d2 ∧ e + fB + fC ≤ d3
          · rw [if_pos hsh]
            exact fixedG0_pos_border F d0 um2 rm2 e fB fC d1 d2 d3 hfBd hfCd hsh
          · rw [if_neg hsh, ncard_eq_zero_iff]
            refine ⟨fun ⟨⟨Q, hb⟩, hc⟩ => hsh ?_⟩
            have b1 := block_border_rank Q.1.1 Q.1.2.1 Q.1.2.2
            have b2 := block_border_rank (Q.1.1 + 1) Q.1.2.1 Q.1.2.2
            have b3 := block_border_rank (Q.1.1 - 1) Q.1.2.1 Q.1.2.2
            have r1 : e + rkB Q.1.1 Q.1.2.1 Q.1.2.2 = d1 := Q.2.1
            have r2 : e + rkB (Q.1.1 + 1) Q.1.2.1 Q.1.2.2 = d2 := Q.2.2.1
            have r3 : e + rkB (Q.1.1 - 1) Q.1.2.1 Q.1.2.2 = d3 := Q.2.2.2
            change Module.finrank F (LinearMap.range (brd _ _ _)) = _ at b1 b2 b3
            dsimp only [rkB] at r1 r2 r3
            rw [b1, hb, hc] at r1; rw [b2, hb, hc] at r2; rw [b3, hb, hc] at r3
            omega

private noncomputable def pairGdtotCard (F : Type) [Field F] [Fintype F] (r u dtot : ℕ) : ℕ :=
  Nat.card
    {G : (Vec F u →ₗ[F] Vec F r) × (Vec F u →ₗ[F] Vec F r) //
      Module.finrank F (LinearMap.range G.1) + Module.finrank F (LinearMap.range G.2) +
        Module.finrank F (LinearMap.range (G.1 + G.2)) +
        Module.finrank F (LinearMap.range (G.1 - G.2)) = dtot}

private lemma card_pairG_fixedG0 (F : Type) [Field F] [Fintype F] {r u : ℕ}
    (G0 : Vec F u →ₗ[F] Vec F r) (d0 d1 d2 d3 : ℕ)
    (h0 : Module.finrank F (LinearMap.range G0) = d0) :
    Nat.card {G1 : Vec F u →ₗ[F] Vec F r //
      Module.finrank F (LinearMap.range G1) = d1 ∧
      Module.finrank F (LinearMap.range (G0 + G1)) = d2 ∧
      Module.finrank F (LinearMap.range (G0 - G1)) = d3} =
      fixedG0Card F r u d0 d1 d2 d3 := by
  obtain ⟨_, _, eU, eR, hstd⟩ := exists_equiv_stdProj G0 h0
  have hrkC : ∀ H : Vec F u →ₗ[F] Vec F r,
      Module.finrank F (LinearMap.range (eR.toLinearMap.comp (H.comp eU.symm.toLinearMap))) =
      Module.finrank F (LinearMap.range H) := fun H => by
    rw [LinearMap.range_comp, LinearMap.range_comp_of_range_eq_top H (LinearEquiv.range eU.symm)]
    exact (eR.ofSubmodules _ _ rfl).finrank_eq.symm
  unfold fixedG0Card
  exact Nat.card_congr
    { toFun := fun G1 =>
        ⟨eR.toLinearMap.comp (G1.1.comp eU.symm.toLinearMap),
          (hrkC G1.1).trans G1.2.1,
          by
            have he : stdProj F r u d0 + eR.toLinearMap.comp (G1.1.comp eU.symm.toLinearMap) =
                eR.toLinearMap.comp ((G0 + G1.1).comp eU.symm.toLinearMap) := by
              rw [← hstd]; apply LinearMap.ext; intro v; simp
            exact (congr_arg (fun f => Module.finrank F (LinearMap.range f)) he).trans
              ((hrkC (G0 + G1.1)).trans G1.2.2.1),
          by
            have he : stdProj F r u d0 - eR.toLinearMap.comp (G1.1.comp eU.symm.toLinearMap) =
                eR.toLinearMap.comp ((G0 - G1.1).comp eU.symm.toLinearMap) := by
              rw [← hstd]; apply LinearMap.ext; intro v; simp
            exact (congr_arg (fun f => Module.finrank F (LinearMap.range f)) he).trans
              ((hrkC (G0 - G1.1)).trans G1.2.2.2)⟩
      invFun := fun H1 =>
        let G1 := eR.symm.toLinearMap.comp (H1.1.comp eU.toLinearMap)
        ⟨G1,
          (hrkC G1).symm.trans (by
            have he : eR.toLinearMap.comp (G1.comp eU.symm.toLinearMap) = H1.1 :=
              LinearMap.ext fun v => by simp [G1]
            exact (congr_arg (fun f => Module.finrank F (LinearMap.range f)) he).trans H1.2.1),
          (hrkC (G0 + G1)).symm.trans (by
            have he : eR.toLinearMap.comp ((G0 + G1).comp eU.symm.toLinearMap) =
                stdProj F r u d0 + H1.1 := LinearMap.ext fun v => by
              have hs := congr_arg (fun f => f v) hstd; simp [G1, ← hs]
            exact (congr_arg (fun f => Module.finrank F (LinearMap.range f)) he).trans H1.2.2.1),
          (hrkC (G0 - G1)).symm.trans (by
            have he : eR.toLinearMap.comp ((G0 - G1).comp eU.symm.toLinearMap) =
                stdProj F r u d0 - H1.1 := LinearMap.ext fun v => by
              have hs := congr_arg (fun f => f v) hstd; simp [G1, ← hs]
            exact (congr_arg (fun f => Module.finrank F (LinearMap.range f)) he).trans H1.2.2.2)⟩
      left_inv := fun G1 => Subtype.ext (LinearMap.ext fun v => by simp)
      right_inv := fun H1 => Subtype.ext (LinearMap.ext fun v => by simp) }

private lemma isPolyNat_pairGdtot (r u dtot : ℕ) :
    IsPolyNat fun F _ _ _ => pairGdtotCard F r u dtot := by
  let mx := min r u
  let S : Finset (Fin 4 → Fin (mx + 1)) :=
    Finset.univ.filter fun d => (d 0).1 + (d 1).1 + (d 2).1 + (d 3).1 = dtot
  refine isPolyNat_congr
    (isPolyNat_sum S fun d _ =>
      isPolyNat_mul (isPolyNat_rank r u (d 0).1)
        (isPolyNat_fixedG0 (r + u) r u (d 0).1 (d 1).1 (d 2).1 (d 3).1 rfl
          (le_trans (Nat.le_of_lt_succ (d 0).2) (min_le_left _ _))
          (le_trans (Nat.le_of_lt_succ (d 0).2) (min_le_right _ _))))
    fun F _ _ _ => ?_
  have hrkLe : ∀ f : Vec F u →ₗ[F] Vec F r, Module.finrank F (LinearMap.range f) ≤ mx := fun f =>
    le_min (finrank_sub_le _)
      (by have := LinearMap.finrank_range_add_finrank_ker f; rw [finrank_vec] at this; omega)
  unfold pairGdtotCard rankCard; symm
  let PG := {G : (Vec F u →ₗ[F] Vec F r) × (Vec F u →ₗ[F] Vec F r) //
    Module.finrank F (LinearMap.range G.1) + Module.finrank F (LinearMap.range G.2) +
      Module.finrank F (LinearMap.range (G.1 + G.2)) +
      Module.finrank F (LinearMap.range (G.1 - G.2)) = dtot}
  let π1 (G : PG) : Fin 4 → Fin (mx + 1) :=
    ![⟨Module.finrank F (LinearMap.range G.1.1), Nat.lt_succ_of_le (hrkLe _)⟩,
      ⟨Module.finrank F (LinearMap.range G.1.2), Nat.lt_succ_of_le (hrkLe _)⟩,
      ⟨Module.finrank F (LinearMap.range (G.1.1 + G.1.2)), Nat.lt_succ_of_le (hrkLe _)⟩,
      ⟨Module.finrank F (LinearMap.range (G.1.1 - G.1.2)), Nat.lt_succ_of_le (hrkLe _)⟩]
  refine card_eq_sum_mul_fiber π1 S (fun G => Finset.mem_filter.mpr ⟨Finset.mem_univ _, G.2⟩)
    (fun G : PG => G.1.1)
    (fun d G0 => Module.finrank F (LinearMap.range G0) = (d 0).1)
    (fun _ => rfl)
    (fun d => fixedG0Card F r u (d 0).1 (d 1).1 (d 2).1 (d 3).1)
    fun d hd G0 hG0 => ?_
  have hsd : (d 0).1 + (d 1).1 + (d 2).1 + (d 3).1 = dtot := (Finset.mem_filter.mp hd).2
  rw [← card_pairG_fixedG0 F G0 (d 0).1 (d 1).1 (d 2).1 (d 3).1 hG0]
  exact Nat.card_congr
    { toFun := fun ⟨G, hd', h0⟩ =>
        ⟨G.1.2, congr_arg Fin.val (congr_fun hd' 1),
          h0 ▸ congr_arg Fin.val (congr_fun hd' 2),
          h0 ▸ congr_arg Fin.val (congr_fun hd' 3)⟩
      invFun := fun ⟨G1, h1, h2', h3⟩ =>
        have hsum : Module.finrank F (LinearMap.range G0) +
            Module.finrank F (LinearMap.range G1) +
            Module.finrank F (LinearMap.range (G0 + G1)) +
            Module.finrank F (LinearMap.range (G0 - G1)) = dtot := by
          have s1 := congr_arg₂ (· + ·) hG0 h1
          have s2 := congr_arg₂ (· + ·) s1 h2'
          exact (congr_arg₂ (· + ·) s2 h3).trans hsd
        ⟨⟨(G0, G1), hsum⟩, funext fun i => Fin.ext (by
          fin_cases i; exacts [hG0, h1, h2', h3]), rfl⟩
      left_inv := fun ⟨⟨⟨A0, _⟩, _⟩, _, h0⟩ => by
        dsimp only at h0; subst h0; rfl
      right_inv := fun ⟨_, _, _, _⟩ => rfl }

private noncomputable def surjPairGCard (F : Type) [Field F] [Fintype F] (r u dtot : ℕ) : ℕ :=
  Nat.card
    {G : (Vec F u →ₗ[F] Vec F r) × (Vec F u →ₗ[F] Vec F r) //
      LinearMap.range G.1 ⊔ LinearMap.range G.2 = ⊤ ∧
      Module.finrank F (LinearMap.range G.1) + Module.finrank F (LinearMap.range G.2) +
        Module.finrank F (LinearMap.range (G.1 + G.2)) +
        Module.finrank F (LinearMap.range (G.1 - G.2)) = dtot}

private lemma card_surjPairG_of_sub (F : Type) [Field F] [Fintype F] {r u dtot k : ℕ}
    (S : Submodule F (Vec F r)) (hS : Module.finrank F S = k) :
    Nat.card {G : (Vec F u →ₗ[F] Vec F r) × (Vec F u →ₗ[F] Vec F r) //
      LinearMap.range G.1 ⊔ LinearMap.range G.2 = S ∧
      Module.finrank F (LinearMap.range G.1) + Module.finrank F (LinearMap.range G.2) +
        Module.finrank F (LinearMap.range (G.1 + G.2)) +
        Module.finrank F (LinearMap.range (G.1 - G.2)) = dtot} =
      surjPairGCard F k u dtot := by
  let eS : S ≃ₗ[F] Vec F k := LinearEquiv.ofFinrankEq _ _ (by rw [hS, finrank_vec])
  let liftS (f : Vec F u →ₗ[F] Vec F k) : Vec F u →ₗ[F] Vec F r :=
    S.subtype.comp (eS.symm.toLinearMap.comp f)
  have hrkL : ∀ f : Vec F u →ₗ[F] Vec F k,
      Module.finrank F (LinearMap.range (liftS f)) = Module.finrank F (LinearMap.range f) :=
    fun f => by
      have hinj : Function.Injective (S.subtype.comp eS.symm.toLinearMap) :=
        Subtype.val_injective.comp eS.symm.injective
      have heq : LinearMap.range (liftS f) =
          LinearMap.range ((S.subtype.comp eS.symm.toLinearMap).comp (LinearMap.range f).subtype) :=
        Submodule.ext fun y => by simp [liftS]
      rw [heq]; exact LinearMap.finrank_range_of_inj fun a b h => Subtype.ext (hinj h)
  have hsum4 : ∀ (a1 a2 a3 a4 b1 b2 b3 b4 : ℕ),
      a1 = b1 → a2 = b2 → a3 = b3 → a4 = b4 → a1 + a2 + a3 + a4 = b1 + b2 + b3 + b4 :=
    fun _ _ _ _ _ _ _ _ e1 e2 e3 e4 => by omega
  unfold surjPairGCard
  exact Nat.card_congr
    { toFun := fun ⟨⟨G1, G2⟩, hGS, hdt⟩ =>
        let g1 : Vec F u →ₗ[F] Vec F k := eS.toLinearMap.comp (G1.codRestrict S fun v =>
          hGS ▸ Submodule.mem_sup_left ⟨v, rfl⟩)
        let g2 : Vec F u →ₗ[F] Vec F k := eS.toLinearMap.comp (G2.codRestrict S fun v =>
          hGS ▸ Submodule.mem_sup_right ⟨v, rfl⟩)
        have hl1 : liftS g1 = G1 := LinearMap.ext fun v => by simp [liftS, g1]
        have hl2 : liftS g2 = G2 := LinearMap.ext fun v => by simp [liftS, g2]
        have hlp : liftS (g1 + g2) = G1 + G2 := by
          rw [← hl1, ← hl2]; exact LinearMap.ext fun v => by simp [liftS]
        have hlm : liftS (g1 - g2) = G1 - G2 := by
          rw [← hl1, ← hl2]; exact LinearMap.ext fun v => by simp [liftS]
        have rkEq : ∀ x y, liftS x = y →
            Module.finrank F (LinearMap.range x) = Module.finrank F (LinearMap.range y) :=
          fun x y h => (hrkL x).symm.trans (congr_arg (fun f =>
            Module.finrank F (LinearMap.range f)) h)
        ⟨(g1, g2), top_unique fun y _ => by
            have hy : (eS.symm y).1 ∈ LinearMap.range G1 ⊔ LinearMap.range G2 :=
              hGS.symm ▸ (eS.symm y).2
            rcases Submodule.mem_sup.mp hy with ⟨_, ⟨v1, rfl⟩, _, ⟨v2, rfl⟩, hsum⟩
            have hy' : y = g1 v1 + g2 v2 := eS.symm.injective (Subtype.ext (by
              simpa [g1, g2] using hsum.symm))
            rw [hy']; exact Submodule.add_mem_sup ⟨v1, rfl⟩ ⟨v2, rfl⟩,
          (hsum4 _ _ _ _ _ _ _ _ (rkEq g1 G1 hl1) (rkEq g2 G2 hl2)
            (rkEq (g1 + g2) (G1 + G2) hlp) (rkEq (g1 - g2) (G1 - G2) hlm)).trans hdt⟩
      invFun := fun ⟨⟨g1, g2⟩, htop, hdt⟩ =>
        have hlp : liftS g1 + liftS g2 = liftS (g1 + g2) :=
          LinearMap.ext fun v => by simp [liftS]
        have hlm : liftS g1 - liftS g2 = liftS (g1 - g2) :=
          LinearMap.ext fun v => by simp [liftS]
        have hsup : LinearMap.range (liftS g1) ⊔ LinearMap.range (liftS g2) = S := by
          refine le_antisymm (sup_le (by rintro _ ⟨v, rfl⟩; exact (eS.symm _).2)
            (by rintro _ ⟨v, rfl⟩; exact (eS.symm _).2)) fun y hy => ?_
          have hmem : eS ⟨y, hy⟩ ∈ LinearMap.range g1 ⊔ LinearMap.range g2 :=
            htop.symm ▸ Submodule.mem_top
          rcases Submodule.mem_sup.mp hmem with ⟨_, ⟨v1, rfl⟩, _, ⟨v2, rfl⟩, hs⟩
          have hy' : y = liftS g1 v1 + liftS g2 v2 := by
            simpa [liftS] using congr_arg (Subtype.val ∘ eS.symm) hs.symm
          rw [hy']; exact Submodule.add_mem_sup ⟨v1, rfl⟩ ⟨v2, rfl⟩
        ⟨(liftS g1, liftS g2), hsup,
          (hsum4 _ _ _ _ _ _ _ _ (hrkL g1) (hrkL g2)
            ((congr_arg (fun f => Module.finrank F (LinearMap.range f)) hlp).trans (hrkL (g1 + g2)))
            ((congr_arg (fun f => Module.finrank F (LinearMap.range f)) hlm).trans
              (hrkL (g1 - g2)))).trans hdt⟩
      left_inv := fun ⟨⟨_, _⟩, _, _⟩ => Subtype.ext (Prod.ext
        (LinearMap.ext fun v => by simp [liftS]) (LinearMap.ext fun v => by simp [liftS]))
      right_inv := fun ⟨⟨_, _⟩, _, _⟩ => Subtype.ext (Prod.ext
        (LinearMap.ext fun _ => eS.symm.injective (Subtype.ext (by
          dsimp only; simp only [LinearMap.coe_comp, LinearEquiv.coe_coe, Function.comp_apply,
            LinearEquiv.symm_apply_apply]; rfl)))
        (LinearMap.ext fun _ => eS.symm.injective (Subtype.ext (by
          dsimp only; simp only [LinearMap.coe_comp, LinearEquiv.coe_coe, Function.comp_apply,
            LinearEquiv.symm_apply_apply]; rfl)))) }

private lemma isPolyNat_surjPairG (u dtot : ℕ) :
    ∀ r, IsPolyNat fun F _ _ _ => surjPairGCard F r u dtot := by
  refine isPolyNat_of_binomial_sum
    (fun r F _ _ _ => pairGdtotCard F r u dtot)
    (fun r F _ _ _ => surjPairGCard F r u dtot)
    (fun r => isPolyNat_pairGdtot r u dtot) fun r F _ _ _ => ?_
  unfold pairGdtotCard grassCard
  let PG := {G : (Vec F u →ₗ[F] Vec F r) × (Vec F u →ₗ[F] Vec F r) //
    Module.finrank F (LinearMap.range G.1) + Module.finrank F (LinearMap.range G.2) +
      Module.finrank F (LinearMap.range (G.1 + G.2)) +
      Module.finrank F (LinearMap.range (G.1 - G.2)) = dtot}
  refine card_eq_sum_mul_fiber
    (fun G : PG => Module.finrank F ↥(LinearMap.range G.1.1 ⊔ LinearMap.range G.1.2))
    (Finset.range (r + 1))
    (fun G => Finset.mem_range.mpr (Nat.lt_succ_of_le (finrank_sub_le _)))
    (fun G : PG => LinearMap.range G.1.1 ⊔ LinearMap.range G.1.2)
    (fun k S => Module.finrank F S = k) (fun _ => rfl)
    (fun k => surjPairGCard F k u dtot) fun k _ S hS => ?_
  rw [← card_surjPairG_of_sub F S hS]
  exact Nat.card_congr
    { toFun := fun ⟨G, _, hGS⟩ => ⟨G.1, hGS, G.2⟩
      invFun := fun ⟨G, hGS, hdt⟩ => ⟨⟨G, hdt⟩, hGS.symm ▸ hS, hGS⟩
      left_inv := fun ⟨_, _, _⟩ => rfl
      right_inv := fun ⟨_, _, _⟩ => rfl }

/-- For fixed `G : Fin 4 -> (Vec F u -> Vec F r)` with `sum_i rk(G i) = dtot`, count all pairs
`(a : Fin 4 -> (Vec F s -> Vec F r), b : Fin 4 -> (Vec F u -> Vec F s))` such that
`a j o b i = (if i = j then G i else 0)`. -/
private noncomputable def abRawCard (F : Type) [Field F] [Fintype F] (r u dtot s : ℕ) : ℕ :=
  if dtot ≤ 4 * r then
    ∑ ρ ∈ Finset.Icc dtot (min s (4 * r)),
      grassCard F (4 * r - dtot) (ρ - dtot) * surjCard F s ρ *
        Fintype.card F ^ (4 * u * (s - ρ))
  else 0

private lemma card_ab_of_fixedG (F : Type) [Field F] [Fintype F] {r u dtot : ℕ}
    (G : Fin 4 → (Vec F u →ₗ[F] Vec F r))
    (hdtot : ∑ i : Fin 4, Module.finrank F (LinearMap.range (G i)) = dtot) (s : ℕ) :
    Nat.card
      {P : (Fin 4 → (Vec F s →ₗ[F] Vec F r)) × (Fin 4 → (Vec F u →ₗ[F] Vec F s)) //
        ∀ i j : Fin 4, P.1 j ∘ₗ P.2 i = if i = j then G i else 0} =
      abRawCard F r u dtot s := by
  have hle4 : dtot ≤ 4 * r := by
    rw [← hdtot]
    have hb : ∀ i : Fin 4, Module.finrank F (LinearMap.range (G i)) ≤ r :=
      fun i => finrank_sub_le (LinearMap.range (G i))
    rw [Fin.sum_univ_four]
    have := hb 0; have := hb 1; have := hb 2; have := hb 3; omega
  unfold abRawCard; rw [if_pos hle4]
  let V4 := Fin 4 → Vec F r
  have hdimV4 : Module.finrank F V4 = 4 * r := by simp [V4, Module.finrank_pi_fintype]
  let WG : Submodule F V4 := Submodule.pi Set.univ fun i => LinearMap.range (G i)
  have hdimWG : Module.finrank F WG = dtot := by
    let eW : WG ≃ₗ[F] (∀ i : Fin 4, LinearMap.range (G i)) :=
      { toFun := fun x i => ⟨x.1 i, x.2 i trivial⟩
        invFun := fun f => ⟨fun i => (f i).1, fun i _ => (f i).2⟩
        map_add' := fun _ _ => rfl
        map_smul' := fun _ _ => rfl
        left_inv := fun _ => rfl
        right_inv := fun _ => rfl }
    rw [eW.finrank_eq, Module.finrank_pi_fintype, hdtot]
  let ιG (i : Fin 4) : Vec F u →ₗ[F] V4 :=
    LinearMap.pi fun j => if i = j then G i else 0
  let bundle (a : Fin 4 → (Vec F s →ₗ[F] Vec F r)) : Vec F s →ₗ[F] V4 := LinearMap.pi a
  have hcond : ∀ (a : Fin 4 → (Vec F s →ₗ[F] Vec F r)) (b : Fin 4 → (Vec F u →ₗ[F] Vec F s)),
      (∀ i j, a j ∘ₗ b i = if i = j then G i else 0) ↔
      ∀ i, bundle a ∘ₗ b i = ιG i := fun a b =>
    ⟨fun h i => LinearMap.ext fun v => funext fun j => congr_arg (fun f => f v) (h i j),
     fun h i j => LinearMap.ext fun v => congr_fun (congr_arg (fun f => f v) (h i)) j⟩
  have hWGle : ∀ a : Fin 4 → (Vec F s →ₗ[F] Vec F r),
      (∃ b : Fin 4 → (Vec F u →ₗ[F] Vec F s), ∀ i, bundle a ∘ₗ b i = ιG i) ↔
      WG ≤ LinearMap.range (bundle a) := fun a => by
    constructor
    · rintro ⟨b, hb⟩ w hw
      have hwsum : w = ∑ i : Fin 4, ιG i (hw i trivial).choose := by
        ext j k
        have hsum : (∑ i : Fin 4, ιG i (hw i trivial).choose) j = G j (hw j trivial).choose := by
          rw [Finset.sum_apply, Finset.sum_eq_single j
            (fun i _ hij => by change (if i = j then G i else 0) _ = 0; rw [if_neg hij]; rfl)
            (fun hj => absurd (Finset.mem_univ j) hj)]
          change (if j = j then G j else 0) _ = _; rw [if_pos rfl]
        rw [hsum, (hw j trivial).choose_spec]
      rw [hwsum]
      exact Submodule.sum_mem _ fun i _ =>
        ⟨b i (hw i trivial).choose, by
          simpa using congr_arg (fun f => f (hw i trivial).choose) (hb i)⟩
    · intro hle
      have hex : ∀ i : Fin 4, ∃ bi : Vec F u →ₗ[F] Vec F s, bundle a ∘ₗ bi = ιG i := fun i => by
        have hbv : ∀ k : Fin u, ∃ x : Vec F s, bundle a x = ιG i (Pi.single k 1) := fun k =>
          hle fun j _ => by
            change (if i = j then G i else 0) (Pi.single k 1) ∈ LinearMap.range (G j)
            split_ifs with hij
            · subst hij; exact ⟨Pi.single k 1, rfl⟩
            · exact (LinearMap.range (G j)).zero_mem
        refine ⟨(Pi.basisFun F (Fin u)).constr F fun k => (hbv k).choose,
          (Pi.basisFun F (Fin u)).ext fun k => by simp [(hbv k).choose_spec]⟩
      exact ⟨fun i => (hex i).choose, fun i => (hex i).choose_spec⟩
  let Tot := {P : (Fin 4 → (Vec F s →ₗ[F] Vec F r)) × (Fin 4 → (Vec F u →ₗ[F] Vec F s)) //
    ∀ i j : Fin 4, P.1 j ∘ₗ P.2 i = if i = j then G i else 0}
  rw [card_eq_sum_fiber (fun P : Tot => Module.finrank F (LinearMap.range (bundle P.1.1)))
    (Finset.Icc dtot (min s (4 * r))) (fun P => by
      have hW : WG ≤ LinearMap.range (bundle P.1.1) :=
        (hWGle P.1.1).mp ⟨P.1.2, (hcond P.1.1 P.1.2).mp P.2⟩
      have hlo : dtot ≤ Module.finrank F (LinearMap.range (bundle P.1.1)) :=
        hdimWG ▸ Submodule.finrank_mono hW
      have h1 : Module.finrank F (LinearMap.range (bundle P.1.1)) ≤ s := by
        have := LinearMap.finrank_range_add_finrank_ker (bundle P.1.1)
        rw [finrank_vec] at this; omega
      have h2' : Module.finrank F (LinearMap.range (bundle P.1.1)) ≤ 4 * r :=
        hdimV4 ▸ Submodule.finrank_le _
      exact Finset.mem_Icc.mpr ⟨hlo, le_min h1 h2'⟩)]
  refine Finset.sum_congr rfl fun ρ hρ => ?_
  have hρ' := Finset.mem_Icc.mp hρ
  have hρs : ρ ≤ s := le_trans hρ'.2 (min_le_left _ _)
  let Aset := {A : Vec F s →ₗ[F] V4 // WG ≤ LinearMap.range A ∧
    Module.finrank F (LinearMap.range A) = ρ}
  have hfibB : Nat.card {P : Tot // Module.finrank F (LinearMap.range (bundle P.1.1)) = ρ} =
      Nat.card Aset * Fintype.card F ^ (4 * u * (s - ρ)) := by
    let πA : {P : Tot // Module.finrank F (LinearMap.range (bundle P.1.1)) = ρ} → Aset :=
      fun P => ⟨bundle P.1.1.1, (hWGle P.1.1.1).mp ⟨P.1.1.2, (hcond _ _).mp P.1.2⟩, P.2⟩
    refine card_eq_mul_fiber πA (Fintype.card F ^ (4 * u * (s - ρ))) fun A => ?_
    let a0 : Fin 4 → (Vec F s →ₗ[F] Vec F r) := fun j => (LinearMap.proj j).comp A.1
    have ha0 : bundle a0 = A.1 := rfl
    obtain ⟨b0, hb0⟩ := (hWGle a0).mpr A.2.1
    have hkerA : Module.finrank F (LinearMap.ker A.1) = s - ρ := by
      have := LinearMap.finrank_range_add_finrank_ker A.1
      rw [A.2.2, finrank_vec] at this; omega
    let eK : LinearMap.ker A.1 ≃ₗ[F] Vec F (s - ρ) :=
      LinearEquiv.ofFinrankEq _ _ (by rw [hkerA, finrank_vec])
    have heb : {P // πA P = A} ≃
        (Fin 4 → (Vec F u →ₗ[F] Vec F (s - ρ))) :=
      { toFun := fun ⟨P, hP⟩ i =>
          have hPA : bundle P.1.1.1 = A.1 := congr_arg Subtype.val hP
          eK.toLinearMap.comp ((P.1.1.2 i - b0 i).codRestrict (LinearMap.ker A.1) fun v => by
            have h1 := congr_arg (fun f => f v) ((hcond _ _).mp P.1.2 i)
            have h2' := congr_arg (fun f => f v) (hb0 i)
            change A.1 (P.1.1.2 i v - b0 i v) = 0
            rw [hPA] at h1; rw [ha0] at h2'
            rw [map_sub]; exact sub_eq_zero.mpr (h1.trans h2'.symm))
        invFun := fun k =>
          let b : Fin 4 → (Vec F u →ₗ[F] Vec F s) := fun i =>
            b0 i + (LinearMap.ker A.1).subtype.comp (eK.symm.toLinearMap.comp (k i))
          have hb : ∀ i, bundle a0 ∘ₗ b i = ιG i := fun i => by
            apply LinearMap.ext; intro v
            have h1 := congr_arg (fun f => f v) (hb0 i)
            have h2' : A.1 (eK.symm (k i v)).1 = 0 := (eK.symm (k i v)).2
            simpa [b, ha0, h2'] using h1
          ⟨⟨⟨(a0, b), (hcond a0 b).mpr hb⟩, A.2.2⟩, rfl⟩
        left_inv := fun ⟨P, hP⟩ => by
          have ha : P.1.1.1 = a0 := funext fun j => LinearMap.ext fun v =>
            congr_fun (congr_arg (fun f => f v) (congr_arg Subtype.val hP)) j
          refine Subtype.ext (Subtype.ext (Subtype.ext
            (Prod.ext ha.symm (funext fun i => LinearMap.ext fun v => ?_))))
          dsimp only [LinearMap.add_apply, LinearMap.coe_comp, Submodule.coe_subtype,
            LinearEquiv.coe_coe, Function.comp_apply]
          rw [eK.symm_apply_apply]; exact add_sub_cancel (b0 i v) (P.1.1.2 i v)
        right_inv := fun k => funext fun i => LinearMap.ext fun v => by
          apply eK.symm.injective; apply Subtype.ext; dsimp only
          simp only [LinearEquiv.symm_apply_apply, LinearMap.codRestrict_apply,
            LinearMap.coe_comp, Submodule.coe_subtype, LinearEquiv.coe_coe,
            Function.comp_apply, add_sub_cancel_left] }
    rw [Nat.card_congr heb, card_fin4_lin]; congr 1; ring
  rw [hfibB]; congr 1
  -- Count `Aset`: choose `R >= WG` of dim `rho` (`grassCard (4r - dtot) (rho - dtot)`), then
  -- surjection!
  let Rset := {R : Submodule F V4 // WG ≤ R ∧ Module.finrank F R = ρ}
  have hAcard : Nat.card Aset = Nat.card Rset * surjCard F s ρ := by
    refine card_eq_mul_fiber (fun A : Aset => (⟨LinearMap.range A.1, A.2.1, A.2.2⟩ : Rset))
      (surjCard F s ρ) fun R => ?_
    let eR : R.1 ≃ₗ[F] Vec F ρ := LinearEquiv.ofFinrankEq _ _ (by rw [R.2.2, finrank_vec])
    exact Nat.card_congr
      { toFun := fun ⟨A, hA⟩ =>
          have hAR : LinearMap.range A.1 = R.1 := congr_arg Subtype.val hA
          ⟨eR.toLinearMap.comp (A.1.codRestrict R.1 fun x => hAR ▸ ⟨x, rfl⟩),
            eR.surjective.comp fun ⟨y, hy⟩ => by rcases hAR.symm ▸ hy with ⟨x, rfl⟩; exact ⟨x, rfl⟩⟩
        invFun := fun g =>
          have hrng : LinearMap.range (R.1.subtype.comp (eR.symm.toLinearMap.comp g.1)) = R.1 := by
            ext y; simp only [LinearMap.mem_range, LinearMap.coe_comp, Submodule.coe_subtype,
              LinearEquiv.coe_coe, Function.comp_apply]
            exact ⟨fun ⟨x, hx⟩ => hx ▸ (eR.symm (g.1 x)).2, fun hy => by
              obtain ⟨x, hx⟩ := g.2 (eR ⟨y, hy⟩); exact ⟨x, by simp [hx]⟩⟩
          ⟨⟨R.1.subtype.comp (eR.symm.toLinearMap.comp g.1),
            by rw [hrng]; exact R.2.1, by rw [hrng, R.2.2]⟩,
            Subtype.ext hrng⟩
        left_inv := fun ⟨A, _⟩ => Subtype.ext (Subtype.ext (LinearMap.ext fun x => by
          dsimp only [LinearMap.coe_comp, Submodule.coe_subtype, LinearEquiv.coe_coe,
            Function.comp_apply]; rw [eR.symm_apply_apply]; rfl))
        right_inv := fun g => Subtype.ext (LinearMap.ext fun x => eR.apply_symm_apply (g.1 x)) }
  rw [hAcard]; congr 1
  have hQdim : Module.finrank F (V4 ⧸ WG) = 4 * r - dtot := by
    have := Submodule.finrank_quotient_add_finrank WG
    rw [hdimWG, hdimV4] at this; omega
  let eQ : (V4 ⧸ WG) ≃ₗ[F] Vec F (4 * r - dtot) :=
    LinearEquiv.ofFinrankEq _ _ (by rw [hQdim, finrank_vec])
  let πQ : V4 →ₗ[F] Vec F (4 * r - dtot) := eQ.toLinearMap.comp WG.mkQ
  have hπS : Function.Surjective πQ := eQ.surjective.comp (Submodule.mkQ_surjective WG)
  have hπK : LinearMap.ker πQ = WG := by ext y; simp [πQ]
  have hlat : ∀ T : Submodule F (Vec F (4 * r - dtot)),
      Module.finrank F (T.comap πQ) = Module.finrank F T + dtot := fun T => by
    let fT : (T.comap πQ) →ₗ[F] T :=
      { toFun := fun x => ⟨πQ x.1, x.2⟩, map_add' := fun _ _ => Subtype.ext (map_add πQ _ _),
        map_smul' := fun _ _ => Subtype.ext (map_smul πQ _ _) }
    have hfS : Function.Surjective fT := fun ⟨y, hy⟩ => by
      obtain ⟨x, rfl⟩ := hπS y; exact ⟨⟨x, hy⟩, rfl⟩
    have hfK : LinearMap.ker fT ≃ₗ[F] WG :=
      { toFun := fun x => ⟨x.1.1, by rw [← hπK]; exact congr_arg Subtype.val x.2⟩
        invFun := fun w =>
          have hw0 : πQ w.1 = 0 := LinearMap.mem_ker.mp (hπK.symm ▸ w.2)
          ⟨⟨w.1, by change πQ w.1 ∈ T; rw [hw0]; exact T.zero_mem⟩, Subtype.ext hw0⟩
        map_add' := fun _ _ => rfl, map_smul' := fun _ _ => rfl
        left_inv := fun _ => rfl, right_inv := fun _ => rfl }
    have := LinearMap.finrank_range_add_finrank_ker fT
    rw [LinearMap.range_eq_top.mpr hfS, finrank_top, hfK.finrank_eq, hdimWG] at this; omega
  exact Nat.card_congr
    { toFun := fun R =>
        have hc : (R.1.map πQ).comap πQ = R.1 := by
          rw [Submodule.comap_map_eq, hπK, sup_eq_left.mpr R.2.1]
        ⟨R.1.map πQ, by have := hlat (R.1.map πQ); rw [hc, R.2.2] at this; omega⟩
      invFun := fun T =>
        ⟨T.1.comap πQ, fun w hw => by
            have : πQ w = 0 := by rwa [← LinearMap.mem_ker, hπK]
            change πQ w ∈ T.1; rw [this]; exact T.1.zero_mem,
          by rw [hlat, T.2]; omega⟩
      left_inv := fun R => Subtype.ext (by
        change (R.1.map πQ).comap πQ = R.1
        rw [Submodule.comap_map_eq, hπK, sup_eq_left.mpr R.2.1])
      right_inv := fun T => Subtype.ext (Submodule.map_comap_eq_of_surjective hπS T.1) }

private noncomputable def gabRawCard (F : Type) [Field F] [Fintype F] (r u s : ℕ) : ℕ :=
  Nat.card
    {Q : ((Vec F u →ₗ[F] Vec F r) × (Vec F u →ₗ[F] Vec F r)) ×
        (Fin 4 → (Vec F s →ₗ[F] Vec F r)) × (Fin 4 → (Vec F u →ₗ[F] Vec F s)) //
      LinearMap.range Q.1.1 ⊔ LinearMap.range Q.1.2 = ⊤ ∧
      let G : Fin 4 → (Vec F u →ₗ[F] Vec F r) :=
        ![Q.1.1, Q.1.2, -(Q.1.1 + Q.1.2), -Q.1.1 + Q.1.2]
      ∀ i j : Fin 4, Q.2.1 j ∘ₗ Q.2.2 i = if i = j then G i else 0}

private noncomputable def gabSpanCard (F : Type) [Field F] [Fintype F] (r u s : ℕ) : ℕ :=
  Nat.card
    {Q : ((Vec F u →ₗ[F] Vec F r) × (Vec F u →ₗ[F] Vec F r)) ×
        (Fin 4 → (Vec F s →ₗ[F] Vec F r)) × (Fin 4 → (Vec F u →ₗ[F] Vec F s)) //
      LinearMap.range Q.1.1 ⊔ LinearMap.range Q.1.2 = ⊤ ∧
      (⨆ i : Fin 4, LinearMap.range (Q.2.2 i)) = ⊤ ∧
      let G : Fin 4 → (Vec F u →ₗ[F] Vec F r) :=
        ![Q.1.1, Q.1.2, -(Q.1.1 + Q.1.2), -Q.1.1 + Q.1.2]
      ∀ i j : Fin 4, Q.2.1 j ∘ₗ Q.2.2 i = if i = j then G i else 0}

private lemma isPolyNat_gabRaw (r u s : ℕ) :
  IsPolyNat fun F _ _ _ => gabRawCard F r u s := by
  have hab : ∀ dtot, IsPolyNat fun F _ _ _ => abRawCard F r u dtot s := fun dtot => by
    by_cases h : dtot ≤ 4 * r
    · refine isPolyNat_congr
        (isPolyNat_sum (Finset.Icc dtot (min s (4 * r))) fun ρ _ =>
          isPolyNat_mul
            (isPolyNat_mul (isPolyNat_grass (4 * r - dtot) (ρ - dtot)) (isPolyNat_surj s ρ))
            (isPolyNat_pow (4 * u * (s - ρ))))
        fun F _ _ _ => by simp only [abRawCard, if_pos h]
    · refine isPolyNat_congr (isPolyNat_const 0) fun F _ _ _ => by simp [abRawCard, h]
  refine isPolyNat_congr
    (isPolyNat_sum (Finset.range (4 * r + 1)) fun dtot _ =>
      isPolyNat_mul (isPolyNat_surjPairG u dtot r) (hab dtot))
    fun F _ _ _ => ?_
  unfold gabRawCard; symm
  let dtOf (g : (Vec F u →ₗ[F] Vec F r) × (Vec F u →ₗ[F] Vec F r)) :=
    Module.finrank F (LinearMap.range g.1) + Module.finrank F (LinearMap.range g.2) +
      Module.finrank F (LinearMap.range (g.1 + g.2)) +
      Module.finrank F (LinearMap.range (g.1 - g.2))
  rw [card_eq_sum_fiber (fun Q => dtOf Q.1.1) (Finset.range (4 * r + 1)) (fun Q => by
    have hl : ∀ f : Vec F u →ₗ[F] Vec F r, Module.finrank F (LinearMap.range f) ≤ r := fun f =>
      finrank_sub_le _
    have := hl Q.1.1.1; have := hl Q.1.1.2
    have := hl (Q.1.1.1 + Q.1.1.2); have := hl (Q.1.1.1 - Q.1.1.2)
    exact Finset.mem_range.mpr (by dsimp [dtOf]; omega))]
  refine Finset.sum_congr rfl fun dtot _ => ?_
  refine card_eq_mul_fiber
    (fun Q => (⟨Q.1.1.1, Q.1.2.1, Q.2⟩ :
      {g : (Vec F u →ₗ[F] Vec F r) × (Vec F u →ₗ[F] Vec F r) //
        LinearMap.range g.1 ⊔ LinearMap.range g.2 = ⊤ ∧ dtOf g = dtot}))
    (abRawCard F r u dtot s) fun g => ?_
  let G : Fin 4 → (Vec F u →ₗ[F] Vec F r) := ![g.1.1, g.1.2, -(g.1.1 + g.1.2), -g.1.1 + g.1.2]
  have hGdt : ∑ i : Fin 4, Module.finrank F (LinearMap.range (G i)) = dtot := by
    rw [Fin.sum_univ_four]
    have h3 : -g.1.1 + g.1.2 = -(g.1.1 - g.1.2) := by apply LinearMap.ext; intro v; simp; abel
    have e0 : Module.finrank F (LinearMap.range (G 0)) =
      Module.finrank F (LinearMap.range g.1.1) := rfl
    have e1 : Module.finrank F (LinearMap.range (G 1)) =
      Module.finrank F (LinearMap.range g.1.2) := rfl
    have e2 : Module.finrank F (LinearMap.range (G 2)) = Module.finrank F (LinearMap.range (g.1.1 +
      g.1.2)) := by
      change Module.finrank F (LinearMap.range (-(g.1.1 + g.1.2))) = _
      rw [LinearMap.range_neg]
    have e3 : Module.finrank F (LinearMap.range (G 3)) =
      Module.finrank F (LinearMap.range (g.1.1 - g.1.2)) := by
      change Module.finrank F (LinearMap.range (-g.1.1 + g.1.2)) = _
      rw [h3, LinearMap.range_neg]
    rw [e0, e1, e2, e3]; simpa only [← add_assoc] using g.2.2
  rw [← card_ab_of_fixedG F G hGdt s]
  exact Nat.card_congr
    { toFun := fun ⟨Q, hQ⟩ =>
        have hg : Q.1.1.1 = g.1 := congr_arg Subtype.val hQ
        ⟨Q.1.1.2, by dsimp [G]; rw [← hg]; exact Q.1.2.2⟩
      invFun := fun P => ⟨⟨⟨(g.1, P.1), g.2.1, P.2⟩, g.2.2⟩, rfl⟩
      left_inv := fun ⟨⟨⟨⟨g', P⟩, _⟩, _⟩, hQ⟩ => by
        have : g' = g.1 := congr_arg Subtype.val hQ; subst this; rfl
      right_inv := fun _ => rfl }
private lemma gabRawCard_eq_sum (r u s : ℕ) (F : Type) [Field F] [Fintype F] :
  gabRawCard F r u s =
    ∑ k ∈ Finset.range (s + 1),
      grassCard F s k * (Fintype.card F ^ (4 * r * (s - k)) * gabSpanCard F r u k) := by
  unfold gabRawCard grassCard
  let GR := {Q : ((Vec F u →ₗ[F] Vec F r) × (Vec F u →ₗ[F] Vec F r)) ×
      (Fin 4 → (Vec F s →ₗ[F] Vec F r)) × (Fin 4 → (Vec F u →ₗ[F] Vec F s)) //
    LinearMap.range Q.1.1 ⊔ LinearMap.range Q.1.2 = ⊤ ∧
    let G : Fin 4 → (Vec F u →ₗ[F] Vec F r) :=
      ![Q.1.1, Q.1.2, -(Q.1.1 + Q.1.2), -Q.1.1 + Q.1.2]
    ∀ i j : Fin 4, Q.2.1 j ∘ₗ Q.2.2 i = if i = j then G i else 0}
  refine card_eq_sum_mul_fiber
    (fun Q : GR => Module.finrank F ↥(⨆ i : Fin 4, LinearMap.range (Q.1.2.2 i)))
    (Finset.range (s + 1))
    (fun _ => Finset.mem_range.mpr (Nat.lt_succ_of_le (finrank_sub_le _)))
    (fun Q : GR => ⨆ i : Fin 4, LinearMap.range (Q.1.2.2 i))
    (fun k J => Module.finrank F J = k) (fun _ => rfl)
    (fun k => Fintype.card F ^ (4 * r * (s - k)) * gabSpanCard F r u k) fun k _ J hJ => ?_
  obtain ⟨sJ, hsJ⟩ := exists_split_equiv
    (finrank_vec F _ : Module.finrank F (Vec F s) = s) J hJ
  let FreeExt := Fin 4 → (Vec F (s - k) →ₗ[F] Vec F r)
  have hFreeCard : Nat.card FreeExt = Fintype.card F ^ (4 * r * (s - k)) := card_fin4_lin F _ r
  unfold gabSpanCard
  rw [← hFreeCard, ← Nat.card_prod]
  exact Nat.card_congr
    { toFun := fun ⟨Q, _, hQJ⟩ =>
        let a1 : Fin 4 → (Vec F k →ₗ[F] Vec F r) := fun j =>
          Q.1.2.1 j ∘ₗ sJ.symm.toLinearMap ∘ₗ LinearMap.inl F _ _
        let a2 : FreeExt := fun j =>
          Q.1.2.1 j ∘ₗ sJ.symm.toLinearMap ∘ₗ LinearMap.inr F _ _
        let b1 : Fin 4 → (Vec F u →ₗ[F] Vec F k) := fun i =>
          (LinearMap.fst F _ _).comp (sJ.toLinearMap.comp (Q.1.2.2 i))
        have hbJ : ∀ i v, (sJ (Q.1.2.2 i v)).2 = 0 := fun i v =>
          (hsJ _).mp (hQJ ▸ Submodule.mem_iSup_of_mem i ⟨v, rfl⟩)
        have hcomp : ∀ i j, a1 j ∘ₗ b1 i = Q.1.2.1 j ∘ₗ Q.1.2.2 i := fun i j => by
          apply LinearMap.ext; intro v; dsimp [a1, b1]
          have he : sJ (Q.1.2.2 i v) = ((sJ (Q.1.2.2 i v)).1, 0) := Prod.ext rfl (hbJ i v)
          rw [← he, sJ.symm_apply_apply]
        (a2, ⟨(Q.1.1, a1, b1), Q.2.1, top_unique fun y _ => by
            have hy : sJ.symm (y, 0) ∈ ⨆ i, LinearMap.range (Q.1.2.2 i) :=
              hQJ.symm ▸ (hsJ _).mpr (by simp)
            have hmap : (⨆ i, LinearMap.range (Q.1.2.2 i)).map
                ((LinearMap.fst F _ _).comp sJ.toLinearMap) ≤ ⨆ i, LinearMap.range (b1 i) := by
              rw [Submodule.map_iSup]
              exact iSup_mono fun i => by rintro _ ⟨_, ⟨v, rfl⟩, rfl⟩; exact ⟨v, rfl⟩
            exact hmap ⟨sJ.symm (y, 0), hy, by simp⟩,
          fun i j => (hcomp i j).trans (Q.2.2 i j)⟩)
      invFun := fun ⟨a2, Q1⟩ =>
        let a : Fin 4 → (Vec F s →ₗ[F] Vec F r) := fun j =>
          ((Q1.1.2.1 j).coprod (a2 j)).comp sJ.toLinearMap
        let b : Fin 4 → (Vec F u →ₗ[F] Vec F s) := fun i =>
          sJ.symm.toLinearMap.comp ((LinearMap.inl F _ _).comp (Q1.1.2.2 i))
        have hsup : (⨆ i : Fin 4, LinearMap.range (b i)) = J := by
          refine le_antisymm (iSup_le fun i => by
              rintro _ ⟨v, rfl⟩; exact (hsJ _).mpr (by simp [b]))
            fun x hx => ?_
          have hx2 : (sJ x).2 = 0 := (hsJ x).mp hx
          have h1 : (sJ x).1 ∈ ⨆ i, LinearMap.range (Q1.1.2.2 i) :=
            Q1.2.2.1.symm ▸ Submodule.mem_top
          have hmap : (⨆ i, LinearMap.range (Q1.1.2.2 i)).map
              (sJ.symm.toLinearMap.comp (LinearMap.inl F _ _)) ≤ ⨆ i, LinearMap.range (b i) := by
            rw [Submodule.map_iSup]
            exact iSup_mono fun i => by rintro _ ⟨_, ⟨v, rfl⟩, rfl⟩; exact ⟨v, rfl⟩
          have hxEq : sJ.symm ((sJ x).1, 0) = x := sJ.injective (by
            rw [sJ.apply_symm_apply]; exact Prod.ext rfl hx2.symm)
          exact hmap ⟨(sJ x).1, h1, hxEq⟩
        ⟨⟨(Q1.1.1, a, b), Q1.2.1, fun i j => by
            have hc : a j ∘ₗ b i = Q1.1.2.1 j ∘ₗ Q1.1.2.2 i :=
              LinearMap.ext fun v => by simp [a, b]
            rw [hc]; exact Q1.2.2.2 i j⟩, hsup.symm ▸ hJ, hsup⟩
      left_inv := fun ⟨Q, _, hQJ⟩ => by
        refine Subtype.ext (Subtype.ext (Prod.ext rfl
          (Prod.ext (funext fun j => LinearMap.ext fun x => ?_)
            (funext fun i => LinearMap.ext fun v => ?_))))
        · have hp : sJ x = ((sJ x).1, 0) + (0, (sJ x).2) := by ext <;> simp
          simp only [LinearMap.coe_comp, LinearEquiv.coe_coe, Function.comp_apply,
            LinearMap.coprod_apply, LinearMap.inl_apply, LinearMap.inr_apply]
          rw [← map_add, ← map_add, ← hp, sJ.symm_apply_apply]
        · have h2' : (sJ (Q.1.2.2 i v)).2 = 0 :=
            (hsJ _).mp (hQJ ▸ Submodule.mem_iSup_of_mem i ⟨v, rfl⟩)
          apply sJ.injective; simp; exact Prod.ext rfl h2'.symm
      right_inv := fun ⟨a2, Q1⟩ =>
        Prod.ext (funext fun j => LinearMap.ext fun y => by simp)
          (Subtype.ext (Prod.ext rfl (Prod.ext
            (funext fun j => LinearMap.ext fun y => by simp)
            (funext fun i => LinearMap.ext fun v => by simp)))) }
private lemma isPolyNat_gabSpan (r u : ℕ) :
    ∀ s, IsPolyNat fun F _ _ _ => gabSpanCard F r u s := by
  intro s
  induction s using Nat.strong_induction_on with
  | h s ih =>
      have hsub : IsPoly fun F _ _ h2 =>
          (gabRawCard F r u s : ℤ) -
            ∑ k ∈ Finset.range s,
              (grassCard F s k : ℤ) *
                (((Fintype.card F : ℤ) ^ (4 * r * (s - k))) * (gabSpanCard F r u k : ℤ)) :=
        isPoly_sub (isPolyNat_gabRaw r u s) (isPoly_sum (Finset.range s) fun k hk =>
          isPoly_mul (isPolyNat_grass s k)
            (isPoly_mul (isPoly_pow_card _) (ih k (Finset.mem_range.mp hk))))
      rcases hsub with ⟨P, hP⟩
      refine ⟨P, fun F _ _ h2 => ?_⟩
      have hs := gabRawCard_eq_sum r u s F
      rw [Finset.sum_range_succ, Nat.sub_self, mul_zero, pow_zero, one_mul] at hs
      have hss : grassCard F s s = 1 := by
        classical
        unfold grassCard
        have : Unique {S : Submodule F (Vec F s) // Module.finrank F S = s} :=
          { default := ⟨⊤, by simp [Vec]⟩
            uniq := fun S => Subtype.ext (Submodule.eq_top_of_finrank_eq (by rw [S.2,
              finrank_vec])) }
        exact Nat.card_unique
      rw [hss, one_mul] at hs
      have hsZ : (gabRawCard F r u s : ℤ) =
          (∑ k ∈ Finset.range s, (grassCard F s k : ℤ) *
            ((Fintype.card F : ℤ) ^ (4 * r * (s - k)) * (gabSpanCard F r u k : ℤ))) +
          (gabSpanCard F r u s : ℤ) := by exact_mod_cast hs
      rw [← hP F h2]; linarith

/-- Number of `4`-tuples of endomorphisms of `Vec F n` representing `cexAlg`. -/
private noncomputable def repEndCard (F : Type) [Field F] [Fintype F] (n : ℕ) : ℕ :=
  Nat.card
    {X : Fin 4 → Module.End F (Vec F n) //
      (∀ i j : Fin 4, i ≠ j → X i * X j = 0) ∧
      X 2 * X 2 = -(X 0 * X 0) - X 1 * X 1 ∧
      X 3 * X 3 = -(X 0 * X 0) + X 1 * X 1}

private lemma isPolyNat_repEnd (n : ℕ) : IsPolyNat fun F _ _ _ => repEndCard F n := by
  refine isPolyNat_congr
    (isPolyNat_sum (Finset.range (n + 1)) fun r _ =>
      isPolyNat_mul (isPolyNat_grass n r)
        (isPolyNat_sum (Finset.range (n - r + 1)) fun s _ =>
          isPolyNat_mul (isPolyNat_grass (n - r) s)
            (isPolyNat_mul (isPolyNat_pow (4 * r * (n - r - s)))
              (isPolyNat_gabSpan r (n - r - s) s))))
    fun F _ _ _ => ?_
  unfold repEndCard; symm
  let Rtype := {X : Fin 4 → Module.End F (Vec F n) //
    (∀ i j : Fin 4, i ≠ j → X i * X j = 0) ∧
    X 2 * X 2 = -(X 0 * X 0) - X 1 * X 1 ∧
    X 3 * X 3 = -(X 0 * X 0) + X 1 * X 1}
  let Iof (X : Rtype) : Submodule F (Vec F n) :=
    LinearMap.range (X.1 0 * X.1 0) ⊔ LinearMap.range (X.1 1 * X.1 1)
  have hXkill : ∀ (X : Rtype) (i : Fin 4) (v : Vec F n), v ∈ Iof X → X.1 i v = 0 := by
    intro X i v hv
    have h0 : X.1 i * (X.1 0 * X.1 0) = 0 := by
      by_cases hi : i = 0
      · subst hi
        have h00 : X.1 0 * X.1 0 = -(X.1 2 * X.1 2) - X.1 1 * X.1 1 := by rw [X.2.2.1]; abel
        rw [← mul_assoc, h00, sub_mul, neg_mul (X.1 2 * X.1 2) (X.1 0), mul_assoc, mul_assoc,
          X.2.1 2 0 (by simp), X.2.1 1 0 (by simp)]; simp
      · rw [← mul_assoc, X.2.1 i 0 hi, zero_mul]
    have h1 : X.1 i * (X.1 1 * X.1 1) = 0 := by
      by_cases hi : i = 1
      · subst hi
        have h11 : X.1 1 * X.1 1 = X.1 3 * X.1 3 + X.1 0 * X.1 0 := by rw [X.2.2.2]; abel
        rw [← mul_assoc, h11, add_mul, mul_assoc, mul_assoc,
          X.2.1 3 1 (by simp), X.2.1 0 1 (by simp)]; simp
      · rw [← mul_assoc, X.2.1 i 1 hi, zero_mul]
    rcases Submodule.mem_sup.mp hv with ⟨_, ⟨u0, rfl⟩, _, ⟨u1, rfl⟩, rfl⟩
    rw [map_add]
    have e0 := congr_arg (fun f => f u0) h0
    have e1 := congr_arg (fun f => f u1) h1
    simp only [Module.End.mul_apply, LinearMap.zero_apply] at e0 e1
    simp [e0, e1]
  have hXsq_mem : ∀ (X : Rtype) (i : Fin 4) (v : Vec F n), (X.1 i * X.1 i) v ∈ Iof X := by
    intro X i v
    have hi : i = 0 ∨ i = 1 ∨ i = 2 ∨ i = 3 := by fin_cases i <;> simp
    rcases hi with rfl | rfl | rfl | rfl
    · exact Submodule.mem_sup_left ⟨v, rfl⟩
    · exact Submodule.mem_sup_right ⟨v, rfl⟩
    · rw [X.2.2.1]; exact Submodule.sub_mem _ (Submodule.neg_mem _ (Submodule.mem_sup_left ⟨v,
      rfl⟩))
        (Submodule.mem_sup_right ⟨v, rfl⟩)
    · rw [X.2.2.2]; exact Submodule.add_mem _ (Submodule.neg_mem _ (Submodule.mem_sup_left ⟨v,
      rfl⟩))
        (Submodule.mem_sup_right ⟨v, rfl⟩)
  rw [card_eq_sum_fiber (fun X : Rtype => Module.finrank F (Iof X)) (Finset.range (n + 1))
    (fun X => Finset.mem_range.mpr (Nat.lt_succ_of_le (finrank_sub_le _)))]
  refine Finset.sum_congr rfl fun r _ => ?_
  let m := n - r
  refine card_eq_mul_fiber
    (fun X => (⟨Iof X.1, X.2⟩ : {I : Submodule F (Vec F n) // Module.finrank F I = r}))
    _ fun I => ?_
  obtain ⟨sI, hsI⟩ := exists_split_equiv (finrank_vec F _ : Module.finrank F (Vec F n) = n) I.1 I.2
  -- Under `sI : Vec F n ~= Vec F r x Vec F m`, `X i` is `(alpha i : Vec F m -> Vec F r, B i : End
  -- (Vec F m))`!
  let Mtype := {P : (Fin 4 → (Vec F m →ₗ[F] Vec F r)) × (Fin 4 → Module.End F (Vec F m)) //
    (∀ i j : Fin 4, P.2 i ∘ₗ P.2 j = 0) ∧
    (∀ i j : Fin 4, i ≠ j → P.1 i ∘ₗ P.2 j = 0) ∧
    P.1 2 ∘ₗ P.2 2 = -(P.1 0 ∘ₗ P.2 0 + P.1 1 ∘ₗ P.2 1) ∧
    P.1 3 ∘ₗ P.2 3 = -(P.1 0 ∘ₗ P.2 0) + P.1 1 ∘ₗ P.2 1 ∧
    LinearMap.range (P.1 0 ∘ₗ P.2 0) ⊔ LinearMap.range (P.1 1 ∘ₗ P.2 1) = ⊤}
  have heI : {X : {X : Rtype // Module.finrank F (Iof X) = r} //
      (⟨Iof X.1, X.2⟩ : {I : Submodule F (Vec F n) // Module.finrank F I = r}) = I} ≃ Mtype :=
    { toFun := fun ⟨X, hX⟩ =>
        have hXI : Iof X.1 = I.1 := congr_arg Subtype.val hX
        let H (i : Fin 4) := sI.toLinearMap.comp (X.1.1 i ∘ₗ sI.symm.toLinearMap)
        let α (i : Fin 4) : Vec F m →ₗ[F] Vec F r :=
          (LinearMap.fst F _ _).comp (H i ∘ₗ LinearMap.inr F _ _)
        let B (i : Fin 4) : Module.End F (Vec F m) :=
          (LinearMap.snd F _ _).comp (H i ∘ₗ LinearMap.inr F _ _)
        have hH0 : ∀ i (x : Vec F r), H i (x, 0) = 0 := fun i x => by
          have : sI.symm (x, 0) ∈ Iof X.1 := hXI.symm ▸ (hsI _).mpr (by simp)
          simp [H, hXkill X.1 i _ this]
        have hHmul : ∀ i j (p : Vec F r × Vec F m),
            (sI.toLinearMap.comp ((X.1.1 i * X.1.1 j).comp sI.symm.toLinearMap)) p =
            ((α i ∘ₗ B j) p.2, (B i ∘ₗ B j) p.2) := fun i j ⟨x, y⟩ => by
          have h1 : H j (x, y) = ((H j (0, y)).1, 0) + (0, B j y) := by
            have : (x, y) = (x, 0) + (0, y) := by ext <;> simp
            rw [this, map_add, hH0, zero_add]; ext <;> simp [B]
          have hstep : (sI.toLinearMap.comp ((X.1.1 i * X.1.1 j).comp sI.symm.toLinearMap)) (x, y) =
              H i (H j (x, y)) := by simp [H, Module.End.mul_apply]
          rw [hstep, h1, map_add, hH0, zero_add]; rfl
        ⟨(α, B),
          fun i j => LinearMap.ext fun y => by
            by_cases hij : i = j
            · subst hij
              have hm : (X.1.1 i * X.1.1 i) (sI.symm (0, y)) ∈ I.1 := hXI ▸ hXsq_mem X.1 i _
              simpa using (congr_arg Prod.snd (hHmul i i (0, y))).symm.trans ((hsI _).mp hm)
            · have := congr_arg Prod.snd (hHmul i j (0, y))
              rw [X.1.2.1 i j hij] at this; simpa using this.symm,
          fun i j hij => LinearMap.ext fun y => by
            have := congr_arg Prod.fst (hHmul i j (0, y))
            rw [X.1.2.1 i j hij] at this; simpa using this.symm,
          LinearMap.ext fun y => by
            have h2' : (sI ((X.1.1 2 * X.1.1 2) (sI.symm (0, y)))).1 = (α 2 ∘ₗ B 2) y :=
              congr_arg Prod.fst (hHmul 2 2 (0, y))
            have h0 : (sI ((X.1.1 0 * X.1.1 0) (sI.symm (0, y)))).1 = (α 0 ∘ₗ B 0) y :=
              congr_arg Prod.fst (hHmul 0 0 (0, y))
            have h1 : (sI ((X.1.1 1 * X.1.1 1) (sI.symm (0, y)))).1 = (α 1 ∘ₗ B 1) y :=
              congr_arg Prod.fst (hHmul 1 1 (0, y))
            change (α 2 ∘ₗ B 2) y = -((α 0 ∘ₗ B 0) y + (α 1 ∘ₗ B 1) y)
            rw [← h2', ← h0, ← h1, X.1.2.2.1]
            simp only [LinearMap.sub_apply, LinearMap.neg_apply, map_sub, map_neg,
              Prod.fst_sub, Prod.fst_neg]; abel,
          LinearMap.ext fun y => by
            have h3 : (sI ((X.1.1 3 * X.1.1 3) (sI.symm (0, y)))).1 = (α 3 ∘ₗ B 3) y :=
              congr_arg Prod.fst (hHmul 3 3 (0, y))
            have h0 : (sI ((X.1.1 0 * X.1.1 0) (sI.symm (0, y)))).1 = (α 0 ∘ₗ B 0) y :=
              congr_arg Prod.fst (hHmul 0 0 (0, y))
            have h1 : (sI ((X.1.1 1 * X.1.1 1) (sI.symm (0, y)))).1 = (α 1 ∘ₗ B 1) y :=
              congr_arg Prod.fst (hHmul 1 1 (0, y))
            change (α 3 ∘ₗ B 3) y = -((α 0 ∘ₗ B 0) y) + (α 1 ∘ₗ B 1) y
            rw [← h3, ← h0, ← h1, X.1.2.2.2]
            simp only [LinearMap.add_apply, LinearMap.neg_apply, map_add, map_neg,
              Prod.fst_add, Prod.fst_neg],
          top_unique fun z _ => by
            have hz : sI.symm (z, 0) ∈ Iof X.1 := hXI.symm ▸ (hsI _).mpr (by simp)
            rcases Submodule.mem_sup.mp hz with ⟨_, ⟨v0, rfl⟩, _, ⟨v1, rfl⟩, hs⟩
            have hz0 : (sI ((X.1.1 0 * X.1.1 0) v0)).1 = (α 0 ∘ₗ B 0) (sI v0).2 := by
              simpa using congr_arg Prod.fst (hHmul 0 0 (sI v0))
            have hz1 : (sI ((X.1.1 1 * X.1.1 1) v1)).1 = (α 1 ∘ₗ B 1) (sI v1).2 := by
              simpa using congr_arg Prod.fst (hHmul 1 1 (sI v1))
            have : z = (α 0 ∘ₗ B 0) (sI v0).2 + (α 1 ∘ₗ B 1) (sI v1).2 := by
              rw [← hz0, ← hz1]
              have := congr_arg (Prod.fst ∘ sI) hs.symm
              simpa [map_add] using this
            rw [this]; exact Submodule.add_mem_sup ⟨_, rfl⟩ ⟨_, rfl⟩⟩
      invFun := fun ⟨⟨α, B⟩, hBB, hαB, h2', h3, hsup⟩ =>
        let mkX (i : Fin 4) : Module.End F (Vec F n) :=
          sI.symm.toLinearMap.comp
            ({ toFun := fun p => (α i p.2, B i p.2)
               map_add' := fun _ _ => by simp
               map_smul' := fun _ _ => by simp } ∘ₗ sI.toLinearMap)
        have hmul : ∀ i j v, sI ((mkX i * mkX j) v) = ((α i ∘ₗ B j) (sI v).2, 0) := fun i j v => by
          have hb0 : B i (B j (sI v).2) = 0 := congr_arg (fun f => f (sI v).2) (hBB i j)
          simp [mkX, Module.End.mul_apply, hb0]
        have hR : (∀ i j, i ≠ j → mkX i * mkX j = 0) ∧
            mkX 2 * mkX 2 = -(mkX 0 * mkX 0) - mkX 1 * mkX 1 ∧
            mkX 3 * mkX 3 = -(mkX 0 * mkX 0) + mkX 1 * mkX 1 :=
          ⟨fun i j hij => LinearMap.ext fun v => sI.injective (by
              rw [hmul, hαB i j hij]; simp),
           LinearMap.ext fun v => sI.injective (by
              simp only [LinearMap.sub_apply, LinearMap.neg_apply, map_sub, map_neg, hmul, h2']
              (ext <;> simp); abel),
           LinearMap.ext fun v => sI.injective (by
              simp only [LinearMap.add_apply, LinearMap.neg_apply, map_add, map_neg, hmul, h3]
              ext <;> simp)⟩
        have hIeq : Iof ⟨mkX, hR⟩ = I.1 := by
          refine le_antisymm (sup_le (by rintro _ ⟨v, rfl⟩; rw [hsI, hmul])
            (by rintro _ ⟨v, rfl⟩; rw [hsI, hmul])) fun v hv => ?_
          have hv2 : (sI v).2 = 0 := (hsI v).mp hv
          have hz : (sI v).1 ∈ LinearMap.range (α 0 ∘ₗ B 0) ⊔ LinearMap.range (α 1 ∘ₗ B 1) :=
            hsup.symm ▸ Submodule.mem_top
          rcases Submodule.mem_sup.mp hz with ⟨_, ⟨y0, rfl⟩, _, ⟨y1, rfl⟩, hs⟩
          have hvEq : v = (mkX 0 * mkX 0) (sI.symm (0, y0)) +
              (mkX 1 * mkX 1) (sI.symm (0, y1)) := sI.injective (by
            simp only [map_add, hmul, sI.apply_symm_apply]
            exact Prod.ext hs.symm (by simp [hv2]))
          rw [hvEq]; exact Submodule.add_mem_sup ⟨_, rfl⟩ ⟨_, rfl⟩
        ⟨⟨⟨mkX, hR⟩, by rw [hIeq, I.2]⟩, Subtype.ext hIeq⟩
      left_inv := fun ⟨X, hX⟩ => by
        have hXI : Iof X.1 = I.1 := congr_arg Subtype.val hX
        refine Subtype.ext (Subtype.ext (Subtype.ext (funext fun i => LinearMap.ext fun v => ?_)))
        apply sI.injective
        have hp : sI v = ((sI v).1, 0) + (0, (sI v).2) := by ext <;> simp
        have h0 : X.1.1 i (sI.symm ((sI v).1, 0)) = 0 :=
          hXkill X.1 i _ (hXI.symm ▸ (hsI _).mpr (by simp))
        simp only [LinearMap.coe_comp, LinearEquiv.coe_coe, Function.comp_apply,
          sI.apply_symm_apply, LinearMap.coe_mk, AddHom.coe_mk]
        conv_rhs => rw [← sI.symm_apply_apply v, hp, map_add, map_add, h0, zero_add]
        ext <;> rfl
      right_inv := fun ⟨⟨α, B⟩, _, _, _, _, _⟩ => by
        refine Subtype.ext (Prod.ext (funext fun i => LinearMap.ext fun y => ?_)
          (funext fun i => LinearMap.ext fun y => ?_))
        · dsimp only
          change (sI (sI.symm (α i (sI (sI.symm (0, y))).2, B i (sI (sI.symm (0, y))).2))).1 = α i y
          rw [sI.apply_symm_apply, sI.apply_symm_apply]
        · dsimp only
          change (sI (sI.symm (α i (sI (sI.symm (0, y))).2, B i (sI (sI.symm (0, y))).2))).2 = B i y
          rw [sI.apply_symm_apply, sI.apply_symm_apply] }
  rw [Nat.card_congr heI,
    card_eq_sum_fiber (fun P : Mtype => Module.finrank F ↥(⨆ i : Fin 4, LinearMap.range (P.1.2 i)))
      (Finset.range (m + 1)) (fun P => Finset.mem_range.mpr
        (Nat.lt_succ_of_le (finrank_sub_le _)))]
  refine Finset.sum_congr rfl fun s _ => ?_
  let u := m - s
  refine card_eq_mul_fiber
    (fun P => (⟨⨆ i : Fin 4, LinearMap.range (P.1.1.2 i), P.2⟩ :
      {J : Submodule F (Vec F m) // Module.finrank F J = s}))
    (Fintype.card F ^ (4 * r * u) * gabSpanCard F r u s) fun J => ?_
  obtain ⟨sJ, hsJ⟩ := exists_split_equiv (finrank_vec F _ : Module.finrank F (Vec F m) = m) J.1 J.2
  let FreeD := Fin 4 → (Vec F u →ₗ[F] Vec F r)
  have hFreeD : Nat.card FreeD = Fintype.card F ^ (4 * r * u) := by
    rw [card_fin4_lin]
  unfold gabSpanCard
  rw [← hFreeD, ← Nat.card_prod]
  refine Nat.card_congr
    { toFun := fun ⟨P, hP⟩ =>
        have hPJ : (⨆ i : Fin 4, LinearMap.range (P.1.1.2 i)) = J.1 := congr_arg Subtype.val hP
        have hkillJ : ∀ i (y : Vec F m), y ∈ J.1 → P.1.1.2 i y = 0 := fun i y hy => by
          rw [← hPJ] at hy
          refine Submodule.iSup_induction (fun j => LinearMap.range (P.1.1.2 j))
            (motive := fun y => P.1.1.2 i y = 0) hy
            (by rintro j _ ⟨w, rfl⟩; exact congr_arg (fun f => f w) (P.1.2.1 i j)) (map_zero _)
            (fun _ _ h1 h2' => by rw [map_add, h1, h2', add_zero])
        let a : Fin 4 → (Vec F s →ₗ[F] Vec F r) := fun j =>
          P.1.1.1 j ∘ₗ sJ.symm.toLinearMap ∘ₗ LinearMap.inl F _ _
        let δ : FreeD := fun j =>
          P.1.1.1 j ∘ₗ sJ.symm.toLinearMap ∘ₗ LinearMap.inr F _ _
        let b : Fin 4 → (Vec F u →ₗ[F] Vec F s) := fun i =>
          (LinearMap.fst F _ _).comp (sJ.toLinearMap.comp
            (P.1.1.2 i ∘ₗ sJ.symm.toLinearMap ∘ₗ LinearMap.inr F _ _))
        have hcomp : ∀ i j, a j ∘ₗ b i =
            (P.1.1.1 j ∘ₗ P.1.1.2 i) ∘ₗ sJ.symm.toLinearMap ∘ₗ LinearMap.inr F _ _ := fun i j => by
          apply LinearMap.ext; intro z
          change P.1.1.1 j (sJ.symm ((sJ (P.1.1.2 i (sJ.symm (0, z)))).1, 0)) =
            P.1.1.1 j (P.1.1.2 i (sJ.symm (0, z)))
          have h2' : (sJ (P.1.1.2 i (sJ.symm (0, z)))).2 = 0 :=
            (hsJ _).mp (hPJ ▸ Submodule.mem_iSup_of_mem i ⟨_, rfl⟩)
          have heq : ((sJ (P.1.1.2 i (sJ.symm (0, z)))).1, (0 : Vec F u)) =
              sJ (P.1.1.2 i (sJ.symm (0, z))) := Prod.ext rfl h2'.symm
          rw [heq, sJ.symm_apply_apply]
        have hrng : ∀ i, LinearMap.range (a i ∘ₗ b i) =
            LinearMap.range (P.1.1.1 i ∘ₗ P.1.1.2 i) := fun i => by
          rw [hcomp]; ext w; constructor
          · rintro ⟨z, rfl⟩; exact ⟨sJ.symm (0, z), rfl⟩
          · rintro ⟨y, rfl⟩
            refine ⟨(sJ y).2, ?_⟩
            have hp : sJ y = ((sJ y).1, 0) + (0, (sJ y).2) := by ext <;> simp
            have h0 : P.1.1.2 i (sJ.symm ((sJ y).1, 0)) = 0 :=
              hkillJ i _ ((hsJ _).mpr (by simp))
            change P.1.1.1 i (P.1.1.2 i (sJ.symm (0, (sJ y).2))) = P.1.1.1 i (P.1.1.2 i y)
            conv_rhs => rw [← sJ.symm_apply_apply y, hp, map_add, map_add, h0, zero_add]
        let g0 := a 0 ∘ₗ b 0; let g1 := a 1 ∘ₗ b 1
        (δ, ⟨((g0, g1), a, b),
          by rw [hrng 0, hrng 1]; exact P.1.2.2.2.2.2,
          top_unique fun x _ => by
            have hx : sJ.symm (x, 0) ∈ ⨆ i, LinearMap.range (P.1.1.2 i) :=
              hPJ.symm ▸ (hsJ _).mpr (by simp)
            have hmap : (⨆ i, LinearMap.range (P.1.1.2 i)).map
                ((LinearMap.fst F _ _).comp sJ.toLinearMap) ≤ ⨆ i, LinearMap.range (b i) := by
              rw [Submodule.map_iSup]; exact iSup_mono fun i => by
                rintro _ ⟨_, ⟨y, rfl⟩, rfl⟩
                refine ⟨(sJ y).2, ?_⟩
                have hp : sJ y = ((sJ y).1, 0) + (0, (sJ y).2) := by ext <;> simp
                have h0 : P.1.1.2 i (sJ.symm ((sJ y).1, 0)) = 0 :=
                  hkillJ i _ ((hsJ _).mpr (by simp))
                conv_rhs => rw [← sJ.symm_apply_apply y, hp, map_add]
                simp [b, h0]
            exact hmap ⟨sJ.symm (x, 0), hx, by simp⟩,
          fun i j => by
            by_cases hij : i = j
            · subst hij; rw [if_pos rfl]
              fin_cases i
              · rfl
              · rfl
              · change a 2 ∘ₗ b 2 = -(g0 + g1)
                rw [hcomp 2 2, P.1.2.2.2.1]; apply LinearMap.ext; intro z
                simp only [g0, g1, hcomp]; rfl
              · change a 3 ∘ₗ b 3 = -g0 + g1
                rw [hcomp 3 3, P.1.2.2.2.2.1]; apply LinearMap.ext; intro z
                simp only [g0, g1, hcomp]; rfl
            · rw [if_neg hij, hcomp, P.1.2.2.1 j i (Ne.symm hij)]; rfl⟩)
      invFun := fun ⟨δ, Q⟩ =>
        let α (j : Fin 4) : Vec F m →ₗ[F] Vec F r :=
          ((Q.1.2.1 j).coprod (δ j)).comp sJ.toLinearMap
        let B (i : Fin 4) : Module.End F (Vec F m) :=
          sJ.symm.toLinearMap.comp
            ((LinearMap.inl F _ _).comp ((Q.1.2.2 i).comp ((LinearMap.snd F _ _).comp
              sJ.toLinearMap)))
        have hcomp : ∀ i j, α j ∘ₗ B i =
            (Q.1.2.1 j ∘ₗ Q.1.2.2 i).comp ((LinearMap.snd F _ _).comp sJ.toLinearMap) :=
          fun i j => by apply LinearMap.ext; intro y; simp [α, B]
        have hsurj2 : Function.Surjective ((LinearMap.snd F _ _).comp sJ.toLinearMap) :=
          (Prod.snd_surjective).comp sJ.surjective
        have hJeq : (⨆ i : Fin 4, LinearMap.range (B i)) = J.1 := by
          have hrB : ∀ i, LinearMap.range (B i) =
              (LinearMap.range (Q.1.2.2 i)).map (sJ.symm.toLinearMap.comp (LinearMap.inl F _ _)) :=
            fun i => by
              ext y; simp only [B, LinearMap.mem_range, Submodule.mem_map, LinearMap.coe_comp,
                LinearEquiv.coe_coe, Function.comp_apply]
              exact ⟨fun ⟨w, hw⟩ => ⟨_, ⟨(sJ w).2, rfl⟩, hw⟩,
                fun ⟨_, ⟨z, rfl⟩, hw⟩ => ⟨sJ.symm (0, z), by simpa using hw⟩⟩
          simp_rw [hrB, ← Submodule.map_iSup, Q.2.2.1]
          ext y; simp only [Submodule.mem_map, Submodule.mem_top, true_and, LinearMap.coe_comp,
            LinearEquiv.coe_coe, Function.comp_apply, LinearMap.inl_apply, hsJ]
          exact ⟨fun ⟨x, hx⟩ => by rw [← hx]; simp,
            fun hy => ⟨(sJ y).1, sJ.injective (by
              rw [sJ.apply_symm_apply]; exact Prod.ext rfl hy.symm)⟩⟩
        ⟨⟨⟨(α, B),
          fun i j => by apply LinearMap.ext; intro y; simp [B],
          fun i j hij => by
            have hq := Q.2.2.2 j i; rw [if_neg hij.symm] at hq; rw [hcomp, hq]; rfl,
          by
            have q2 : Q.1.2.1 2 ∘ₗ Q.1.2.2 2 = -(Q.1.1.1 + Q.1.1.2) := by simpa using Q.2.2.2 2 2
            have q0 : Q.1.2.1 0 ∘ₗ Q.1.2.2 0 = Q.1.1.1 := by simpa using Q.2.2.2 0 0
            have q1 : Q.1.2.1 1 ∘ₗ Q.1.2.2 1 = Q.1.1.2 := by simpa using Q.2.2.2 1 1
            rw [hcomp 2 2, hcomp 0 0, hcomp 1 1, q2, q0, q1]; rfl,
          by
            have q3 : Q.1.2.1 3 ∘ₗ Q.1.2.2 3 = -Q.1.1.1 + Q.1.1.2 := by simpa using Q.2.2.2 3 3
            have q0 : Q.1.2.1 0 ∘ₗ Q.1.2.2 0 = Q.1.1.1 := by simpa using Q.2.2.2 0 0
            have q1 : Q.1.2.1 1 ∘ₗ Q.1.2.2 1 = Q.1.1.2 := by simpa using Q.2.2.2 1 1
            rw [hcomp 3 3, hcomp 0 0, hcomp 1 1, q3, q0, q1]; rfl,
          by
            have q0 : Q.1.2.1 0 ∘ₗ Q.1.2.2 0 = Q.1.1.1 := by simpa using Q.2.2.2 0 0
            have q1 : Q.1.2.1 1 ∘ₗ Q.1.2.2 1 = Q.1.1.2 := by simpa using Q.2.2.2 1 1
            rw [hcomp 0 0, hcomp 1 1, q0, q1,
              LinearMap.range_comp_of_range_eq_top _ (LinearMap.range_eq_top.mpr hsurj2),
              LinearMap.range_comp_of_range_eq_top _ (LinearMap.range_eq_top.mpr hsurj2)]
            exact Q.2.1⟩, by rw [hJeq, J.2]⟩, Subtype.ext hJeq⟩
      left_inv := fun ⟨P, hP⟩ => by
        have hPJ : (⨆ i : Fin 4, LinearMap.range (P.1.1.2 i)) = J.1 := congr_arg Subtype.val hP
        apply Subtype.ext; apply Subtype.ext; apply Subtype.ext
        refine Prod.ext (funext fun j => LinearMap.ext fun y => ?_)
          (funext fun i => LinearMap.ext fun y => ?_)
        · have hp : sJ y = ((sJ y).1, 0) + (0, (sJ y).2) := by ext <;> simp
          simp only [LinearMap.coe_comp, LinearEquiv.coe_coe, Function.comp_apply,
            LinearMap.coprod_apply, LinearMap.inl_apply, LinearMap.inr_apply]
          rw [← map_add, ← map_add, ← hp, sJ.symm_apply_apply]
        · have hp : sJ y = ((sJ y).1, 0) + (0, (sJ y).2) := by ext <;> simp
          have h0 : P.1.1.2 i (sJ.symm ((sJ y).1, 0)) = 0 := by
            have hmem : sJ.symm ((sJ y).1, 0) ∈ ⨆ k, LinearMap.range (P.1.1.2 k) :=
              hPJ.symm ▸ (hsJ _).mpr (by simp)
            exact Submodule.iSup_induction (fun k => LinearMap.range (P.1.1.2 k))
              (motive := fun w => P.1.1.2 i w = 0) hmem
              (by rintro k _ ⟨w, rfl⟩; exact congr_arg (fun f => f w) (P.1.2.1 i k)) (map_zero _)
              (fun _ _ h1 h2' => by rw [map_add, h1, h2', add_zero])
          have h2' : (sJ (P.1.1.2 i (sJ.symm (0, (sJ y).2)))).2 = 0 :=
            (hsJ _).mp (hPJ ▸ Submodule.mem_iSup_of_mem i ⟨_, rfl⟩)
          apply sJ.injective
          conv_rhs => rw [← sJ.symm_apply_apply y, hp, map_add, map_add, h0, zero_add]
          simp; exact Prod.ext rfl h2'.symm
      right_inv := fun ⟨δ, Q⟩ => by
        have q0 : Q.1.2.1 0 ∘ₗ Q.1.2.2 0 = Q.1.1.1 := by simpa using Q.2.2.2 0 0
        have q1 : Q.1.2.1 1 ∘ₗ Q.1.2.2 1 = Q.1.1.2 := by simpa using Q.2.2.2 1 1
        have ea : ∀ j, (((Q.1.2.1 j).coprod (δ j)).comp sJ.toLinearMap) ∘ₗ
            sJ.symm.toLinearMap ∘ₗ LinearMap.inl F _ _ = Q.1.2.1 j :=
          fun j => LinearMap.ext fun x => by simp
        have eb : ∀ i, (LinearMap.fst F _ _).comp (sJ.toLinearMap.comp
            ((sJ.symm.toLinearMap.comp ((LinearMap.inl F _ _).comp
              ((Q.1.2.2 i).comp ((LinearMap.snd F _ _).comp sJ.toLinearMap)))) ∘ₗ
              sJ.symm.toLinearMap ∘ₗ LinearMap.inr F _ _)) = Q.1.2.2 i :=
          fun i => LinearMap.ext fun z => by simp
        refine Prod.ext (funext fun j => LinearMap.ext fun z => by simp)
          (Subtype.ext (Prod.ext (Prod.ext ?_ ?_) (Prod.ext (funext ea) (funext eb))))
        · exact (congr_arg₂ LinearMap.comp (ea 0) (eb 0)).trans q0
        · exact (congr_arg₂ LinearMap.comp (ea 1) (eb 1)).trans q1 }

/-! ## Section 4: Assembly of `HasPolynomialCount cexAlg` and the Main Disproof -/

private lemma repSpace_card_eq_repEndCard (K : Type) [Field K] [Fintype K] (n : ℕ) :
    Nat.card (RepSpace cexAlg K n) = repEndCard K n := by
  let eM : Matrix (Fin n) (Fin n) K ≃ₐ[K] Module.End K (Vec K n) := Matrix.toLinAlgEquiv'
  let SatM (M : Fin 4 → Matrix (Fin n) (Fin n) K) : Prop :=
    (∀ i j : Fin 4, i ≠ j → M i * M j = 0) ∧
      M 2 * M 2 = -(M 0 * M 0) - M 1 * M 1 ∧
      M 3 * M 3 = -(M 0 * M 0) + M 1 * M 1
  have h0 : Nat.card (RepSpace cexAlg K n) = Nat.card {M // SatM M} :=
    (Nat.card_congr (quadraticAlgHomEquiv cexAlg K (Matrix (Fin n) (Fin n) K))).trans
      (Nat.card_congr (Equiv.subtypeEquivRight fun M => cexAlg_sat_iff M))
  refine h0.trans (Nat.card_congr
    { toFun := fun M =>
        ⟨fun i => eM (M.1 i),
          fun i j hij => by rw [← map_mul, M.2.1 i j hij, map_zero],
          by rw [← map_mul, M.2.2.1, map_sub, map_neg, map_mul, map_mul],
          by rw [← map_mul, M.2.2.2, map_add, map_neg, map_mul, map_mul]⟩
      invFun := fun X =>
        ⟨fun i => eM.symm (X.1 i),
          fun i j hij => by rw [← map_mul, X.2.1 i j hij, map_zero],
          by rw [← map_mul, X.2.2.1, map_sub, map_neg, map_mul, map_mul],
          by rw [← map_mul, X.2.2.2, map_add, map_neg, map_mul, map_mul]⟩
      left_inv := fun M => Subtype.ext (funext fun i => eM.symm_apply_apply (M.1 i))
      right_inv := fun X => Subtype.ext (funext fun i => eM.apply_symm_apply (X.1 i)) })

private theorem cexAlg_hasPolynomialCount : HasPolynomialCount cexAlg := by
  intro n _
  obtain ⟨P, hP⟩ := isPolyNat_repEnd n
  refine ⟨P.map (Int.castRingHom ℚ), 3, fun p hp hp3 => ?_⟩
  have : Fact p.Prime := ⟨hp⟩
  have h2 : (2 : ZMod p) ≠ 0 := Ring.two_ne_zero (by rw [ZMod.ringChar_zmod_n]; omega)
  have hrep : (repEndCard (ZMod p) n : ℤ) = P.eval (Fintype.card (ZMod p) : ℤ) :=
    hP (ZMod p) h2
  rw [ZMod.card p] at hrep
  have hZ : (Nat.card (RepSpace cexAlg (ZMod p) n) : ℤ) = P.eval (p : ℤ) :=
    (congr_arg Nat.cast (repSpace_card_eq_repEndCard (ZMod p) n)).trans hrep
  have hQ : (Nat.card (RepSpace cexAlg (ZMod p) n) : ℚ) =
      Int.cast (P.eval (p : ℤ)) := by
    simpa only [Int.cast_natCast] using congr_arg (Int.cast : ℤ → ℚ) hZ
  have hmap : (P.map (Int.castRingHom ℚ)).eval (p : ℚ) =
      Int.cast (P.eval (p : ℤ)) := by
    rw [show (p : ℚ) = Int.cast (p : ℤ) from (Int.cast_natCast p).symm,
      Polynomial.eval_map, Polynomial.eval₂_at_intCast, Int.coe_castRingHom]; rfl
  exact hQ.trans hmap.symm

end Mo471756

theorem OMA.disproof : ¬ (type_of% @OMA.S_mo_471756.main) := fun h =>
  Mo471756.cexAlg_dual_not_polyCount
    (h Mo471756.cexAlg Mo471756.cexAlg_isSplit Mo471756.cexAlg_isKoszul
      Mo471756.cexAlg_hasPolynomialCount)
