import OMAStatements.S_mo_292268
import Mathlib

/-!
# Disproof of MathOverflow 292268

We disprove all three characterizations in `OMA.S_mo_292268.main`:
1. For the bound-quiver characterizations (`{0, 1, λ}` and `F(λ)`), we construct a tame
   4-dimensional local Frobenius algebra `FrobAlg α β` over `ℂ` (`x² = α z, y² = β z,
   xy = z, yx = 0`) with `α, β ∈ ℂ` not contained in any single `ℚ(λ)`, whose regular
   representation is indecomposable and forces `α, β ∈ F(λ)`.
2. For the presentation-independent `F(λ)` characterization, we use the wild 5-dimensional
   3-Kronecker algebra `K3` over `AlgebraicClosure ℚ`, where every finite-dimensional
   representation already has entries in a finite extension `ℚ(λ)` by the primitive element
   theorem.
-/

namespace MO292268Proof

open OMA.S_mo_292268

private lemma subfield_natCast_mem {F : Type*} [Field F] (K : Subfield F) (n : ℕ) :
    (n : F) ∈ K := by
  induction n with
  | zero => simp
  | succ n ih => simpa using K.add_mem ih K.one_mem

private lemma subfield_ratCast_mem {F : Type*} [Field F] (K : Subfield F) (q : ℚ) :
    (q : F) ∈ K := by
  rw [Rat.cast_def]
  exact K.div_mem (K.intCast_mem q.num) (subfield_natCast_mem K q.den)

private lemma countable_polynomial {R : Type*} [Semiring R] [Countable R] :
    Countable (Polynomial R) :=
  Function.Injective.countable
    (f := fun p : Polynomial R =>
      Finsupp.onFinset p.support p.coeff (fun _ hn => Polynomial.mem_support_iff.mpr hn))
    (fun p q h => by
      ext n
      simpa using congr_arg (fun f : ℕ →₀ R => f n) h)

/-! ## Part 1: 3-Kronecker algebra over `AlgebraicClosure ℚ` -/

structure K3 (k : Type) where
  e1 : k
  e2 : k
  a : k
  b : k
  c : k

namespace K3

lemma eq_iff {k : Type} (u v : K3 k) :
    u = v ↔ u.e1 = v.e1 ∧ u.e2 = v.e2 ∧ u.a = v.a ∧ u.b = v.b ∧ u.c = v.c := by
  cases u; cases v; simp

instance {k : Type} [Field k] : Zero (K3 k) := ⟨⟨0, 0, 0, 0, 0⟩⟩
instance {k : Type} [Field k] : One (K3 k) := ⟨⟨1, 1, 0, 0, 0⟩⟩
instance {k : Type} [Field k] : Add (K3 k) :=
  ⟨fun u v => ⟨u.e1 + v.e1, u.e2 + v.e2, u.a + v.a, u.b + v.b, u.c + v.c⟩⟩
instance {k : Type} [Field k] : Neg (K3 k) :=
  ⟨fun u => ⟨-u.e1, -u.e2, -u.a, -u.b, -u.c⟩⟩
instance {k : Type} [Field k] : Mul (K3 k) :=
  ⟨fun u v =>
    ⟨u.e1 * v.e1, u.e2 * v.e2,
      u.e2 * v.a + u.a * v.e1,
      u.e2 * v.b + u.b * v.e1,
      u.e2 * v.c + u.c * v.e1⟩⟩
instance {k : Type} [Field k] : SMul k (K3 k) :=
  ⟨fun r u => ⟨r * u.e1, r * u.e2, r * u.a, r * u.b, r * u.c⟩⟩

@[simp] lemma zero_e1 {k : Type} [Field k] : (0 : K3 k).e1 = 0 := rfl
@[simp] lemma zero_e2 {k : Type} [Field k] : (0 : K3 k).e2 = 0 := rfl
@[simp] lemma zero_a {k : Type} [Field k] : (0 : K3 k).a = 0 := rfl
@[simp] lemma zero_b {k : Type} [Field k] : (0 : K3 k).b = 0 := rfl
@[simp] lemma zero_c {k : Type} [Field k] : (0 : K3 k).c = 0 := rfl
@[simp] lemma one_e1 {k : Type} [Field k] : (1 : K3 k).e1 = 1 := rfl
@[simp] lemma one_e2 {k : Type} [Field k] : (1 : K3 k).e2 = 1 := rfl
@[simp] lemma one_a {k : Type} [Field k] : (1 : K3 k).a = 0 := rfl
@[simp] lemma one_b {k : Type} [Field k] : (1 : K3 k).b = 0 := rfl
@[simp] lemma one_c {k : Type} [Field k] : (1 : K3 k).c = 0 := rfl
@[simp] lemma add_e1 {k : Type} [Field k] (u v : K3 k) : (u + v).e1 = u.e1 + v.e1 := rfl
@[simp] lemma add_e2 {k : Type} [Field k] (u v : K3 k) : (u + v).e2 = u.e2 + v.e2 := rfl
@[simp] lemma add_a {k : Type} [Field k] (u v : K3 k) : (u + v).a = u.a + v.a := rfl
@[simp] lemma add_b {k : Type} [Field k] (u v : K3 k) : (u + v).b = u.b + v.b := rfl
@[simp] lemma add_c {k : Type} [Field k] (u v : K3 k) : (u + v).c = u.c + v.c := rfl
@[simp] lemma neg_e1 {k : Type} [Field k] (u : K3 k) : (-u).e1 = -u.e1 := rfl
@[simp] lemma neg_e2 {k : Type} [Field k] (u : K3 k) : (-u).e2 = -u.e2 := rfl
@[simp] lemma neg_a {k : Type} [Field k] (u : K3 k) : (-u).a = -u.a := rfl
@[simp] lemma neg_b {k : Type} [Field k] (u : K3 k) : (-u).b = -u.b := rfl
@[simp] lemma neg_c {k : Type} [Field k] (u : K3 k) : (-u).c = -u.c := rfl
@[simp] lemma mul_e1 {k : Type} [Field k] (u v : K3 k) : (u * v).e1 = u.e1 * v.e1 := rfl
@[simp] lemma mul_e2 {k : Type} [Field k] (u v : K3 k) : (u * v).e2 = u.e2 * v.e2 := rfl
@[simp] lemma mul_a {k : Type} [Field k] (u v : K3 k) :
    (u * v).a = u.e2 * v.a + u.a * v.e1 := rfl
@[simp] lemma mul_b {k : Type} [Field k] (u v : K3 k) :
    (u * v).b = u.e2 * v.b + u.b * v.e1 := rfl
@[simp] lemma mul_c {k : Type} [Field k] (u v : K3 k) :
    (u * v).c = u.e2 * v.c + u.c * v.e1 := rfl
@[simp] lemma smul_e1 {k : Type} [Field k] (r : k) (u : K3 k) : (r • u).e1 = r * u.e1 := rfl
@[simp] lemma smul_e2 {k : Type} [Field k] (r : k) (u : K3 k) : (r • u).e2 = r * u.e2 := rfl
@[simp] lemma smul_a {k : Type} [Field k] (r : k) (u : K3 k) : (r • u).a = r * u.a := rfl
@[simp] lemma smul_b {k : Type} [Field k] (r : k) (u : K3 k) : (r • u).b = r * u.b := rfl
@[simp] lemma smul_c {k : Type} [Field k] (r : k) (u : K3 k) : (r • u).c = r * u.c := rfl

instance {k : Type} [Field k] : Ring (K3 k) where
  add_assoc u v w := by rw [eq_iff]; simp [add_assoc]
  zero_add u := by rw [eq_iff]; simp
  add_zero u := by rw [eq_iff]; simp
  nsmul := nsmulRec
  zsmul := zsmulRec
  neg_add_cancel u := by rw [eq_iff]; simp
  add_comm u v := by rw [eq_iff]; simp [add_comm]
  left_distrib u v w := by rw [eq_iff]; refine ⟨?_, ?_, ?_, ?_, ?_⟩ <;> simp <;> ring
  right_distrib u v w := by rw [eq_iff]; refine ⟨?_, ?_, ?_, ?_, ?_⟩ <;> simp <;> ring
  zero_mul u := by rw [eq_iff]; simp
  mul_zero u := by rw [eq_iff]; simp
  mul_assoc u v w := by rw [eq_iff]; refine ⟨?_, ?_, ?_, ?_, ?_⟩ <;> simp <;> ring
  one_mul u := by rw [eq_iff]; simp
  mul_one u := by rw [eq_iff]; simp

instance {k : Type} [Field k] : Algebra k (K3 k) where
  algebraMap :=
    { toFun := fun r => ⟨r, r, 0, 0, 0⟩
      map_one' := rfl
      map_mul' := fun r s => by rw [eq_iff]; simp
      map_zero' := rfl
      map_add' := fun r s => by rw [eq_iff]; simp }
  commutes' r u := by rw [eq_iff]; refine ⟨?_, ?_, ?_, ?_, ?_⟩ <;> simp <;> ring
  smul_def' r u := by rw [eq_iff]; refine ⟨?_, ?_, ?_, ?_, ?_⟩ <;> simp

def toFin5 {k : Type} [Field k] : K3 k ≃ₗ[k] (Fin 5 → k) where
  toFun u := ![u.e1, u.e2, u.a, u.b, u.c]
  map_add' u v := by ext i; fin_cases i <;> rfl
  map_smul' r u := by ext i; fin_cases i <;> rfl
  invFun f := ⟨f 0, f 1, f 2, f 3, f 4⟩
  left_inv u := by cases u; rfl
  right_inv f := by ext i; fin_cases i <;> rfl

instance {k : Type} [Field k] : Module.Finite k (K3 k) :=
  Module.Finite.equiv (toFin5 (k := k)).symm

def gE1 (k : Type) [Field k] : K3 k := ⟨1, 0, 0, 0, 0⟩
def gE2 (k : Type) [Field k] : K3 k := ⟨0, 1, 0, 0, 0⟩
def gA (k : Type) [Field k] : K3 k := ⟨0, 0, 1, 0, 0⟩
def gB (k : Type) [Field k] : K3 k := ⟨0, 0, 0, 1, 0⟩
def gC (k : Type) [Field k] : K3 k := ⟨0, 0, 0, 0, 1⟩

def gens (k : Type) [Field k] : Fin 5 → K3 k := ![gE1 k, gE2 k, gA k, gB k, gC k]

lemma adjoin_gens (k : Type) [Field k] :
    Algebra.adjoin k (Set.range (gens k)) = ⊤ := by
  rw [eq_top_iff]
  intro u _
  have hu : u = u.e1 • gE1 k + u.e2 • gE2 k + u.a • gA k + u.b • gB k + u.c • gC k := by
    rw [eq_iff]; simp [gE1, gE2, gA, gB, gC]
  rw [hu]
  have hmem : ∀ i : Fin 5, gens k i ∈ Algebra.adjoin k (Set.range (gens k)) := fun i =>
    Algebra.subset_adjoin ⟨i, rfl⟩
  exact add_mem (add_mem (add_mem (add_mem
    (Subalgebra.smul_mem _ (hmem 0) _)
    (Subalgebra.smul_mem _ (hmem 1) _))
    (Subalgebra.smul_mem _ (hmem 2) _))
    (Subalgebra.smul_mem _ (hmem 3) _))
    (Subalgebra.smul_mem _ (hmem 4) _)

lemma hasIntrinsic_algClosure_rat :
    HasIntrinsicPrimeFieldForm (AlgebraicClosure ℚ) (K3 (AlgebraicClosure ℚ)) := by
  classical
  refine ⟨5, gens (AlgebraicClosure ℚ), adjoin_gens _, ?_⟩
  intro d ρ _
  let S : Finset (AlgebraicClosure ℚ) :=
    (Finset.univ : Finset (Fin 5 × Fin d × Fin d)).image
      (fun p => ρ (gens (AlgebraicClosure ℚ) p.1) p.2.1 p.2.2)
  let L : IntermediateField ℚ (AlgebraicClosure ℚ) :=
    IntermediateField.adjoin ℚ (S : Set (AlgebraicClosure ℚ))
  have halg : Algebra.IsAlgebraic ℚ (AlgebraicClosure ℚ) := AlgebraicClosure.isAlgebraic ℚ
  have hfin : FiniteDimensional ℚ L :=
    IntermediateField.finiteDimensional_adjoin
      (fun x _ => (halg.isAlgebraic x).isIntegral)
  obtain ⟨γ, hγ⟩ := Field.exists_primitive_element ℚ L
  refine ⟨1, (γ : AlgebraicClosure ℚ), ?_⟩
  intro i r c
  simp only [Units.val_one, one_mul, inv_one, mul_one]
  have hmemS : ρ (gens (AlgebraicClosure ℚ) i) r c ∈ (S : Set (AlgebraicClosure ℚ)) :=
    Finset.mem_coe.mpr (Finset.mem_image.mpr ⟨(i, r, c), Finset.mem_univ _, rfl⟩)
  have hmemL : ρ (gens (AlgebraicClosure ℚ) i) r c ∈ L :=
    IntermediateField.subset_adjoin ℚ _ hmemS
  let Ksub : Subfield (AlgebraicClosure ℚ) :=
    Subfield.closure ({(γ : AlgebraicClosure ℚ)} : Set (AlgebraicClosure ℚ))
  let KsubL : IntermediateField ℚ L :=
    { carrier := {x : L | (x : AlgebraicClosure ℚ) ∈ Ksub}
      mul_mem' := fun hx hy => Ksub.mul_mem hx hy
      one_mem' := Ksub.one_mem
      add_mem' := fun hx hy => Ksub.add_mem hx hy
      zero_mem' := Ksub.zero_mem
      inv_mem' := fun _ hx => Ksub.inv_mem hx
      algebraMap_mem' := fun q => by
        change ((algebraMap ℚ L q : L) : AlgebraicClosure ℚ) ∈ Ksub
        have : ((algebraMap ℚ L q : L) : AlgebraicClosure ℚ) = (q : AlgebraicClosure ℚ) := rfl
        rw [this]
        exact subfield_ratCast_mem Ksub q }
  have htop : (⊤ : IntermediateField ℚ L) ≤ KsubL := by
    rw [← hγ, IntermediateField.adjoin_le_iff]
    intro w hw
    rw [Set.mem_singleton_iff] at hw
    subst hw
    exact Subfield.subset_closure (Set.mem_singleton _)
  exact htop (show (⟨ρ (gens (AlgebraicClosure ℚ) i) r c, hmemL⟩ : L) ∈
    (⊤ : IntermediateField ℚ L) from trivial)

def rep2 {k : Type} [Field k] (α β : k) : K3 k →ₐ[k] Matrix (Fin 2) (Fin 2) k where
  toFun u := !![u.e1, 0; u.a + α * u.b + β * u.c, u.e2]
  map_one' := by ext i j; fin_cases i <;> fin_cases j <;> simp
  map_mul' u v := by
    ext i j
    fin_cases i <;> fin_cases j <;> (simp [Matrix.mul_apply, Fin.sum_univ_two]; try ring)
  map_zero' := by ext i j; fin_cases i <;> fin_cases j <;> simp
  map_add' u v := by
    ext i j; fin_cases i <;> fin_cases j <;> (simp; try ring)
  commutes' r := by
    ext i j
    fin_cases i <;> fin_cases j <;> simp [Algebra.algebraMap_eq_smul_one]

lemma rep2_indec {k : Type} [Field k] (α β : k) :
    IsIndecomposableRep k (K3 k) 2 (rep2 α β) := by
  refine ⟨by norm_num, ?_⟩
  intro E hE hcomm
  have h1 := hcomm (gE1 k)
  have h01 : E 0 1 = 0 := by
    have := congr_fun (congr_fun h1 0) 1
    simpa [rep2, gE1, Matrix.mul_apply, Fin.sum_univ_two] using this.symm
  have h10 : E 1 0 = 0 := by
    have := congr_fun (congr_fun h1 1) 0
    simpa [rep2, gE1, Matrix.mul_apply, Fin.sum_univ_two] using this
  have ha := hcomm (gA k)
  have hdiag : E 1 1 = E 0 0 := by
    have := congr_fun (congr_fun ha 1) 0
    simpa [rep2, gA, Matrix.mul_apply, Fin.sum_univ_two, h01, h10] using this
  have hidem : E 0 0 * E 0 0 = E 0 0 := by
    have := congr_fun (congr_fun hE 0) 0
    simpa [Matrix.mul_apply, Fin.sum_univ_two, h01, h10] using this
  have h00 : E 0 0 = 0 ∨ E 0 0 = 1 := by
    have : E 0 0 * (E 0 0 - 1) = 0 := by linear_combination hidem
    rcases mul_eq_zero.mp this with h | h
    · exact Or.inl h
    · exact Or.inr (sub_eq_zero.mp h)
  rcases h00 with h0 | h1'
  · left; ext i j; fin_cases i <;> fin_cases j <;> simp [h01, h10, hdiag, h0]
  · right; ext i j; fin_cases i <;> fin_cases j <;> simp [h01, h10, hdiag, h1']

lemma rep2_iso_relations {k : Type} [Field k] {α β : k}
    {ρ : K3 k →ₐ[k] Matrix (Fin 2) (Fin 2) k}
    (h : IsRepIso k (K3 k) 2 (rep2 α β) ρ) :
    ρ (gA k) ≠ 0 ∧ ρ (gB k) = α • ρ (gA k) ∧ ρ (gC k) = β • ρ (gA k) := by
  rcases h with ⟨P, hP⟩
  have hA0 : rep2 α β (gA k) ≠ 0 := by
    intro h0
    have := congr_fun (congr_fun h0 1) 0
    simp [rep2, gA] at this
  have hB0 : rep2 α β (gB k) = α • rep2 α β (gA k) := by
    ext i j; fin_cases i <;> fin_cases j <;> simp [rep2, gA, gB]
  have hC0 : rep2 α β (gC k) = β • rep2 α β (gA k) := by
    ext i j; fin_cases i <;> fin_cases j <;> simp [rep2, gA, gC]
  refine ⟨?_, ?_, ?_⟩
  · intro h0
    apply hA0
    have h1 := hP (gA k)
    rw [h0] at h1
    have h2 : ((P⁻¹ : (Matrix (Fin 2) (Fin 2) k)ˣ) : Matrix (Fin 2) (Fin 2) k) *
        ((P : Matrix (Fin 2) (Fin 2) k) * rep2 α β (gA k) *
          ((P⁻¹ : (Matrix (Fin 2) (Fin 2) k)ˣ) : Matrix (Fin 2) (Fin 2) k)) *
        (P : Matrix (Fin 2) (Fin 2) k) = 0 := by
      rw [h1]; simp
    simpa [Matrix.mul_assoc] using h2
  · rw [← hP (gB k), ← hP (gA k), hB0, Matrix.mul_smul, Matrix.smul_mul]
  · rw [← hP (gC k), ← hP (gA k), hC0, Matrix.mul_smul, Matrix.smul_mul]

private lemma ratCurve_monomial_natDegree_lt {k : Type} [Field k] (A B C : Polynomial k)
    (D L N : ℕ) (hA : A.natDegree ≤ D) (hB : B.natDegree ≤ D) (hC : C.natDegree ≤ D)
    (hN : 2 * L * D < N) (i j : ℕ) (hi : i ≤ L) (hj : j ≤ L) :
    (A ^ (2 * L - i - j) * B ^ i * C ^ j).natDegree < N := by
  have hmul1 := Polynomial.natDegree_mul_le (p := A ^ (2 * L - i - j) * B ^ i) (q := C ^ j)
  have hmul2 := Polynomial.natDegree_mul_le (p := A ^ (2 * L - i - j)) (q := B ^ i)
  have hpowA : (A ^ (2 * L - i - j)).natDegree ≤ (2 * L - i - j) * A.natDegree :=
    Polynomial.natDegree_pow_le
  have hpowB : (B ^ i).natDegree ≤ i * B.natDegree := Polynomial.natDegree_pow_le
  have hpowC : (C ^ j).natDegree ≤ j * C.natDegree := Polynomial.natDegree_pow_le
  have hle1 : (2 * L - i - j) * A.natDegree ≤ (2 * L - i - j) * D := Nat.mul_le_mul_left _ hA
  have hle2 : i * B.natDegree ≤ i * D := Nat.mul_le_mul_left _ hB
  have hle3 : j * C.natDegree ≤ j * D := Nat.mul_le_mul_left _ hC
  have hsum : (2 * L - i - j) * D + i * D + j * D = 2 * L * D := by
    have : (2 * L - i - j) + i + j = 2 * L := by omega
    calc (2 * L - i - j) * D + i * D + j * D
        = ((2 * L - i - j) + i + j) * D := by ring
      _ = 2 * L * D := by rw [this]
  omega

lemma exists_annihilator_ratCurve {k : Type} [Field k] (A B C : Polynomial k) :
    ∃ P : MvPolynomial (Fin 2) k, P ≠ 0 ∧
      ∀ t : k, A.eval t ≠ 0 →
        MvPolynomial.eval ![B.eval t / A.eval t, C.eval t / A.eval t] P = 0 := by
  set D : ℕ := 1 + max A.natDegree (max B.natDegree C.natDegree) with hD
  set L : ℕ := 2 * D + 1 with hL
  set N : ℕ := 2 * L * D + 1 with hN
  have hAdeg : A.natDegree ≤ D := by
    rw [hD]; exact le_trans (le_max_left _ _) (Nat.le_add_left _ 1)
  have hBdeg : B.natDegree ≤ D := by
    rw [hD]; exact le_trans (le_trans (le_max_left _ _) (le_max_right _ _)) (Nat.le_add_left _ 1)
  have hCdeg : C.natDegree ≤ D := by
    rw [hD]; exact le_trans (le_trans (le_max_right _ _) (le_max_right _ _)) (Nat.le_add_left _ 1)
  have hNlt : 2 * L * D < N := by rw [hN]; omega
  let polyOf : ((Fin (L + 1) × Fin (L + 1)) → k) → Polynomial k := fun f =>
    ∑ p : Fin (L + 1) × Fin (L + 1),
      f p • (A ^ (2 * L - p.1.val - p.2.val) * B ^ p.1.val * C ^ p.2.val)
  let φ : ((Fin (L + 1) × Fin (L + 1)) → k) →ₗ[k] (Fin N → k) :=
    { toFun := fun f i => (polyOf f).coeff i.val
      map_add' := fun f g => by
        ext i
        have : polyOf (f + g) = polyOf f + polyOf g := by
          simp [polyOf, add_smul, Finset.sum_add_distrib]
        simp [this]
      map_smul' := fun r f => by
        ext i
        have : polyOf (r • f) = r • polyOf f := by
          simp [polyOf, mul_smul, Finset.smul_sum]
        simp [this] }
  have hlt : Module.finrank k (Fin N → k) <
      Module.finrank k ((Fin (L + 1) × Fin (L + 1)) → k) := by
    rw [Module.finrank_pi_fintype, Module.finrank_pi_fintype]
    simp only [Module.finrank_self, Finset.sum_const, Finset.card_univ, Fintype.card_prod,
      Fintype.card_fin, smul_eq_mul, mul_one]
    rw [hN, hL]
    nlinarith
  have hker_pos : 0 < Module.finrank k (LinearMap.ker φ) := by
    have h1 := LinearMap.finrank_range_add_finrank_ker φ
    have h2 := Submodule.finrank_le (LinearMap.range φ)
    omega
  obtain ⟨⟨f, hfker⟩, hfne0⟩ := Module.finrank_pos_iff_exists_ne_zero.mp hker_pos
  have hfne : f ≠ 0 := fun h0 => hfne0 (Subtype.ext h0)
  have hpoly : polyOf f = 0 := by
    ext m
    rw [Polynomial.coeff_zero]
    by_cases hm : m < N
    · exact congr_fun (LinearMap.mem_ker.mp hfker) ⟨m, hm⟩
    · rw [Polynomial.finsetSum_coeff]
      apply Finset.sum_eq_zero
      intro p _
      rw [Polynomial.coeff_smul, Polynomial.coeff_eq_zero_of_natDegree_lt]
      · simp
      · exact lt_of_lt_of_le (ratCurve_monomial_natDegree_lt A B C D L N hAdeg hBdeg hCdeg hNlt
          p.1.val p.2.val (Nat.lt_succ_iff.mp p.1.isLt) (Nat.lt_succ_iff.mp p.2.isLt))
          (not_lt.mp hm)
  let P : MvPolynomial (Fin 2) k :=
    ∑ p : Fin (L + 1) × Fin (L + 1),
      MvPolynomial.monomial (Finsupp.single 0 p.1.val + Finsupp.single 1 p.2.val) (f p)
  refine ⟨P, ?_, ?_⟩
  · intro hP0
    apply hfne
    ext p
    have hcoeff := congr_arg
      (MvPolynomial.coeff (Finsupp.single 0 p.1.val + Finsupp.single 1 p.2.val)) hP0
    simp only [P, MvPolynomial.coeff_zero, MvPolynomial.coeff_sum] at hcoeff
    rw [Finset.sum_eq_single p] at hcoeff
    · rw [MvPolynomial.coeff_monomial, if_pos rfl] at hcoeff
      exact hcoeff
    · intro q _ hqp
      rw [MvPolynomial.coeff_monomial, if_neg]
      intro heq
      apply hqp
      have h0 : q.1.val = p.1.val := by
        have := congr_arg (fun d : Fin 2 →₀ ℕ => d 0) heq
        simpa using this
      have h1 : q.2.val = p.2.val := by
        have := congr_arg (fun d : Fin 2 →₀ ℕ => d 1) heq
        simpa using this
      exact Prod.ext (Fin.ext h0) (Fin.ext h1)
    · intro hp; exact absurd (Finset.mem_univ p) hp
  · intro t ht
    have hev : (∑ p : Fin (L + 1) × Fin (L + 1),
        f p * (A.eval t ^ (2 * L - p.1.val - p.2.val) *
          B.eval t ^ p.1.val * C.eval t ^ p.2.val)) = 0 := by
      have := congr_arg (Polynomial.eval t) hpoly
      simpa [polyOf, Polynomial.eval_finsetSum, Polynomial.eval_smul, Polynomial.eval_mul,
        Polynomial.eval_pow, smul_eq_mul] using this
    have hscale : A.eval t ^ (2 * L) *
        MvPolynomial.eval ![B.eval t / A.eval t, C.eval t / A.eval t] P = 0 := by
      rw [map_sum, Finset.mul_sum]
      rw [← hev]
      refine Finset.sum_congr rfl fun p _ => ?_
      have hp1 : p.1.val ≤ L := Nat.lt_succ_iff.mp p.1.isLt
      have hp2 : p.2.val ≤ L := Nat.lt_succ_iff.mp p.2.isLt
      have hs0 : (Finsupp.single (0 : Fin 2) p.1.val).prod
          (fun x e => (![B.eval t / A.eval t, C.eval t / A.eval t] x) ^ e) =
          (B.eval t / A.eval t) ^ p.1.val := by
        exact Finsupp.prod_single_index
          (h := fun x e => (![B.eval t / A.eval t, C.eval t / A.eval t] x) ^ e) (pow_zero _)
      have hs1 : (Finsupp.single (1 : Fin 2) p.2.val).prod
          (fun x e => (![B.eval t / A.eval t, C.eval t / A.eval t] x) ^ e) =
          (C.eval t / A.eval t) ^ p.2.val := by
        exact Finsupp.prod_single_index
          (h := fun x e => (![B.eval t / A.eval t, C.eval t / A.eval t] x) ^ e) (pow_zero _)
      rw [MvPolynomial.eval_monomial, Finsupp.prod_add_index' (fun _ => pow_zero _)
        (fun _ _ _ => pow_add _ _ _), hs0, hs1, div_pow, div_pow]
      have hpow : A.eval t ^ (2 * L) =
          A.eval t ^ (2 * L - p.1.val - p.2.val) * A.eval t ^ p.1.val * A.eval t ^ p.2.val := by
        rw [← pow_add, ← pow_add]
        congr 1; omega
      rw [hpow]
      have h1 : A.eval t ^ p.1.val ≠ 0 := pow_ne_zero _ ht
      have h2 : A.eval t ^ p.2.val ≠ 0 := pow_ne_zero _ ht
      calc A.eval t ^ (2 * L - p.1.val - p.2.val) * A.eval t ^ p.1.val * A.eval t ^ p.2.val *
            (f p * (B.eval t ^ p.1.val / A.eval t ^ p.1.val *
              (C.eval t ^ p.2.val / A.eval t ^ p.2.val)))
          = f p * (A.eval t ^ (2 * L - p.1.val - p.2.val) *
              (A.eval t ^ p.1.val * (B.eval t ^ p.1.val / A.eval t ^ p.1.val)) *
              (A.eval t ^ p.2.val * (C.eval t ^ p.2.val / A.eval t ^ p.2.val))) := by ring
        _ = f p * (A.eval t ^ (2 * L - p.1.val - p.2.val) * B.eval t ^ p.1.val *
              C.eval t ^ p.2.val) := by
            rw [mul_div_cancel₀ _ h1, mul_div_cancel₀ _ h2]
    exact (mul_eq_zero.mp hscale).resolve_left (pow_ne_zero _ ht)

lemma exists_eval_ne_zero_fin2 {k : Type} [Field k] [Infinite k]
    (Q : MvPolynomial (Fin 2) k) (hQ : Q ≠ 0) :
    ∃ α β : k, MvPolynomial.eval ![α, β] Q ≠ 0 := by
  by_contra h
  push Not at h
  apply hQ
  apply MvPolynomial.funext
  intro x
  have hx : x = ![x 0, x 1] := by ext i; fin_cases i <;> rfl
  rw [hx, map_zero]
  exact h (x 0) (x 1)

lemma not_isTame_K3 {k : Type} [Field k] [Infinite k] : ¬ IsTame k (K3 k) := by
  classical
  intro htame
  obtain ⟨n, Φ, m, E, hcov⟩ := htame 2 (by norm_num)
  let polyFor : Fin n × Fin 2 × Fin 2 → MvPolynomial (Fin 2) k := fun idx =>
    (exists_annihilator_ratCurve
      ((Φ idx.1 (gA k)) idx.2.1 idx.2.2)
      ((Φ idx.1 (gB k)) idx.2.1 idx.2.2)
      ((Φ idx.1 (gC k)) idx.2.1 idx.2.2)).choose
  have hpolyFor_ne : ∀ idx, polyFor idx ≠ 0 := fun idx =>
    (exists_annihilator_ratCurve _ _ _).choose_spec.1
  let polyExc : Fin m × Fin 2 × Fin 2 → MvPolynomial (Fin 2) k := fun idx =>
    if (E idx.1 (gA k)) idx.2.1 idx.2.2 ≠ 0 then
      MvPolynomial.X 0 -
        MvPolynomial.C ((E idx.1 (gB k)) idx.2.1 idx.2.2 / (E idx.1 (gA k)) idx.2.1 idx.2.2)
    else 1
  have hpolyExc_ne : ∀ idx, polyExc idx ≠ 0 := by
    intro idx
    dsimp only [polyExc]
    split_ifs
    · intro h0
      have hne : (0 : Fin 2 →₀ ℕ) ≠ Finsupp.single 0 1 := by
        intro heq
        have := congr_arg (fun f : Fin 2 →₀ ℕ => f 0) heq
        simp at this
      have := congr_arg (MvPolynomial.coeff (Finsupp.single 0 1)) h0
      simp [MvPolynomial.coeff_X, MvPolynomial.coeff_C, hne] at this
    · exact one_ne_zero
  let Q : MvPolynomial (Fin 2) k :=
    (∏ idx : Fin n × Fin 2 × Fin 2, polyFor idx) *
      (∏ idx : Fin m × Fin 2 × Fin 2, polyExc idx)
  have hQne : Q ≠ 0 :=
    mul_ne_zero (Finset.prod_ne_zero_iff.mpr fun idx _ => hpolyFor_ne idx)
      (Finset.prod_ne_zero_iff.mpr fun idx _ => hpolyExc_ne idx)
  obtain ⟨α, β, hQev⟩ := exists_eval_ne_zero_fin2 Q hQne
  rcases hcov (rep2 α β) (rep2_indec α β) with ⟨j, hiso⟩ | ⟨i, t, hiso⟩
  · obtain ⟨hAne, hBeq, _⟩ := rep2_iso_relations hiso
    have hex : ∃ r s : Fin 2, (E j (gA k)) r s ≠ 0 := by
      by_contra hall
      push Not at hall
      apply hAne; ext r s; exact hall r s
    rcases hex with ⟨r, s, hrs⟩
    have hα : α = (E j (gB k)) r s / (E j (gA k)) r s := by
      have h1 := congr_fun (congr_fun hBeq r) s
      simp only [Matrix.smul_apply, smul_eq_mul] at h1
      rw [h1, mul_div_cancel_right₀ _ hrs]
    have hzero : MvPolynomial.eval ![α, β] (polyExc (j, r, s)) = 0 := by
      simp [polyExc, hrs, hα]
    have hprod0 : MvPolynomial.eval ![α, β] (∏ idx : Fin m × Fin 2 × Fin 2, polyExc idx) = 0 := by
      rw [map_prod]
      exact Finset.prod_eq_zero (Finset.mem_univ (j, r, s)) hzero
    exact hQev (by simp [Q, hprod0])
  · obtain ⟨hAne, hBeq, hCeq⟩ := rep2_iso_relations hiso
    have hex : ∃ r s : Fin 2, (evalPolyRep k (K3 k) 2 (Φ i) t (gA k)) r s ≠ 0 := by
      by_contra hall
      push Not at hall
      apply hAne; ext r s; exact hall r s
    rcases hex with ⟨r, s, hrs⟩
    have hAt : ((Φ i (gA k)) r s).eval t ≠ 0 := by
      simpa [evalPolyRep, AlgHom.mapMatrix_apply, Matrix.map_apply] using hrs
    have hα : α = ((Φ i (gB k)) r s).eval t / ((Φ i (gA k)) r s).eval t := by
      have h1 := congr_fun (congr_fun hBeq r) s
      simp only [evalPolyRep, AlgHom.comp_apply, AlgHom.mapMatrix_apply, Matrix.map_apply,
        Polynomial.coe_aeval_eq_eval, Matrix.smul_apply, smul_eq_mul] at h1
      rw [h1, mul_div_cancel_right₀ _ hAt]
    have hβ : β = ((Φ i (gC k)) r s).eval t / ((Φ i (gA k)) r s).eval t := by
      have h1 := congr_fun (congr_fun hCeq r) s
      simp only [evalPolyRep, AlgHom.comp_apply, AlgHom.mapMatrix_apply, Matrix.map_apply,
        Polynomial.coe_aeval_eq_eval, Matrix.smul_apply, smul_eq_mul] at h1
      rw [h1, mul_div_cancel_right₀ _ hAt]
    have hzero : MvPolynomial.eval ![α, β] (polyFor (i, r, s)) = 0 := by
      dsimp only [polyFor]
      rw [hα, hβ]
      exact (exists_annihilator_ratCurve _ _ _).choose_spec.2 t hAt
    have hprod0 : MvPolynomial.eval ![α, β] (∏ idx : Fin n × Fin 2 × Fin 2, polyFor idx) = 0 := by
      rw [map_prod]
      exact Finset.prod_eq_zero (Finset.mem_univ (i, r, s)) hzero
    exact hQev (by simp [Q, hprod0])

end K3

/-! ## Part 2A: Algebraically independent `(α, β)` in `ℂ` and `FrobAlg α β` -/

noncomputable def ratSubfield (t : ℂ) : Subfield ℂ where
  carrier := {z : ℂ | ∃ p q : Polynomial ℚ,
    Polynomial.aeval t q ≠ 0 ∧ z = Polynomial.aeval t p / Polynomial.aeval t q}
  zero_mem' := ⟨0, 1, by simp, by simp⟩
  one_mem' := ⟨1, 1, by simp, by simp⟩
  add_mem' := by
    rintro _ _ ⟨p₁, q₁, hq₁, rfl⟩ ⟨p₂, q₂, hq₂, rfl⟩
    refine ⟨p₁ * q₂ + p₂ * q₁, q₁ * q₂, by simp [hq₁, hq₂], ?_⟩
    simp only [map_add, map_mul]
    field_simp [hq₁, hq₂]
  neg_mem' := by
    rintro _ ⟨p, q, hq, rfl⟩
    refine ⟨-p, q, hq, by simp [neg_div]⟩
  mul_mem' := by
    rintro _ _ ⟨p₁, q₁, hq₁, rfl⟩ ⟨p₂, q₂, hq₂, rfl⟩
    refine ⟨p₁ * p₂, q₁ * q₂, by simp [hq₁, hq₂], ?_⟩
    simp only [map_mul]
    ring
  inv_mem' := by
    rintro _ ⟨p, q, hq, rfl⟩
    by_cases hp : Polynomial.aeval t p = 0
    · refine ⟨0, 1, by simp, by simp [hp]⟩
    · refine ⟨q, p, hp, by simp [inv_div]⟩

lemma subfield_closure_le_ratSubfield (t : ℂ) :
    Subfield.closure ({t} : Set ℂ) ≤ ratSubfield t := by
  rw [Subfield.closure_le]
  intro z hz
  rw [Set.mem_singleton_iff] at hz
  subst hz
  exact ⟨Polynomial.X, 1, by simp, by simp⟩

lemma countable_ratSubfield (t : ℂ) : Set.Countable (ratSubfield t : Set ℂ) := by
  have : Countable (Polynomial ℚ) := countable_polynomial
  let f : Polynomial ℚ × Polynomial ℚ → ℂ := fun pq =>
    Polynomial.aeval t pq.1 / Polynomial.aeval t pq.2
  have hsub : (ratSubfield t : Set ℂ) ⊆ Set.range f := by
    rintro z ⟨p, q, _, rfl⟩
    exact ⟨(p, q), rfl⟩
  exact (Set.countable_range f).mono hsub

lemma not_countable_univ_complex : ¬ Set.Countable (Set.univ : Set ℂ) := by
  intro h
  have hR : Set.Countable (Set.univ : Set ℝ) := by
    have hpre := h.preimage Complex.ofReal_injective
    simpa using hpre
  exact Set.not_countable_univ hR

lemma exists_not_isAlgebraic_of_countable (K : Subfield ℂ) (hK : Set.Countable (K : Set ℂ)) :
    ∃ x : ℂ, ¬ IsAlgebraic K x := by
  have : Countable K := hK.to_subtype
  have : Countable (Polynomial K) := countable_polynomial
  have hsub : {x : ℂ | IsAlgebraic K x} ⊆
      ⋃ p : {p : Polynomial K // p ≠ 0},
        ((p.1.map (algebraMap K ℂ)).roots.toFinset : Set ℂ) := by
    rintro x ⟨p, hp, hpx⟩
    refine Set.mem_iUnion.mpr ⟨⟨p, hp⟩, ?_⟩
    rw [Finset.mem_coe, Multiset.mem_toFinset, Polynomial.mem_roots]
    · rw [Polynomial.IsRoot.def, ← Polynomial.eval₂_eq_eval_map]
      exact hpx
    · exact (Polynomial.map_ne_zero_iff (algebraMap K ℂ).injective).mpr hp
  have hcnt : Set.Countable {x : ℂ | IsAlgebraic K x} :=
    (Set.countable_iUnion fun p => (p.1.map (algebraMap K ℂ)).roots.toFinset.countable_toSet).mono
      hsub
  by_contra hall
  push Not at hall
  have huniv : ({x : ℂ | IsAlgebraic K x} : Set ℂ) = Set.univ := by
    ext x; simp [hall x]
  rw [huniv] at hcnt
  exact not_countable_univ_complex hcnt

lemma exists_algIndep_pair :
    ∃ α β : ℂ, α ≠ 0 ∧ β ≠ 0 ∧
      ∀ lam : ℂ, ¬ (α ∈ Subfield.closure ({lam} : Set ℂ) ∧
        β ∈ Subfield.closure ({lam} : Set ℂ)) := by
  have hcnt0 : Set.Countable ((⊥ : Subfield ℂ) : Set ℂ) :=
    (countable_ratSubfield 0).mono (bot_le : (⊥ : Subfield ℂ) ≤ ratSubfield 0)
  obtain ⟨α, hα⟩ := exists_not_isAlgebraic_of_countable ⊥ hcnt0
  have hα0 : α ≠ 0 := by
    intro h0; apply hα; rw [h0]; exact isAlgebraic_zero
  let K₁ : Subfield ℂ := ratSubfield α
  obtain ⟨β, hβ⟩ := exists_not_isAlgebraic_of_countable K₁ (countable_ratSubfield α)
  have hβ0 : β ≠ 0 := by
    intro h0; apply hβ; rw [h0]; exact isAlgebraic_zero
  refine ⟨α, β, hα0, hβ0, ?_⟩
  rintro lam ⟨hαlam, hβlam⟩
  have hαrat : α ∈ ratSubfield lam := subfield_closure_le_ratSubfield lam hαlam
  have hβrat : β ∈ ratSubfield lam := subfield_closure_le_ratSubfield lam hβlam
  rcases hαrat with ⟨p, q, hqlam, hαeq⟩
  have hqne : q ≠ 0 := by
    intro h0; exact hqlam (by simp [h0])
  have hcomp : (algebraMap K₁ ℂ).comp (algebraMap ℚ K₁) = algebraMap ℚ ℂ := by
    ext q; simp
  have hlamAlg : IsAlgebraic K₁ lam := by
    let αK : K₁ := ⟨α, subfield_closure_le_ratSubfield α (Subfield.subset_closure rfl)⟩
    let R : Polynomial K₁ :=
      p.map (algebraMap ℚ K₁) - Polynomial.C αK * q.map (algebraMap ℚ K₁)
    refine ⟨R, ?_, ?_⟩
    · intro hR0
      have hex : ∃ n : ℕ, q.coeff n ≠ 0 := by
        by_contra hall
        push Not at hall
        apply hqne; ext n; simpa using hall n
      rcases hex with ⟨n, hqn⟩
      have hcn := congr_arg (fun f : Polynomial K₁ => ((f.coeff n : K₁) : ℂ)) hR0
      simp only [R, Polynomial.coeff_zero, Polynomial.coeff_sub, Polynomial.coeff_C_mul,
        Polynomial.coeff_map, Subfield.coe_zero, Subfield.coe_sub, Subfield.coe_mul, αK] at hcn
      have hαq : α = (p.coeff n : ℂ) / (q.coeff n : ℂ) := by
        have hqC : (q.coeff n : ℂ) ≠ 0 := Rat.cast_ne_zero.mpr hqn
        have hsub : (p.coeff n : ℂ) - α * (q.coeff n : ℂ) = 0 := by
          simpa using hcn
        have heq : α * (q.coeff n : ℂ) = (p.coeff n : ℂ) := (sub_eq_zero.mp hsub).symm
        exact eq_div_of_mul_eq hqC heq
      apply hα
      refine ⟨Polynomial.X - Polynomial.C ⟨(p.coeff n / q.coeff n : ℚ),
        subfield_ratCast_mem (⊥ : Subfield ℂ) _⟩, ?_, ?_⟩
      · exact Polynomial.X_sub_C_ne_zero _
      · rw [map_sub, Polynomial.aeval_X, Polynomial.aeval_C]
        change α - ((p.coeff n / q.coeff n : ℚ) : ℂ) = 0
        rw [Rat.cast_div, hαq, sub_self]
    · simp only [R, map_sub, map_mul, Polynomial.aeval_def, Polynomial.eval₂_map,
        Polynomial.eval₂_C, hcomp]
      have h1 : Polynomial.eval₂ (algebraMap ℚ ℂ) lam p =
          α * Polynomial.eval₂ (algebraMap ℚ ℂ) lam q := by
        change Polynomial.aeval lam p = α * Polynomial.aeval lam q
        rw [hαeq, div_mul_cancel₀ _ hqlam]
      change Polynomial.eval₂ (algebraMap ℚ ℂ) lam p -
          α * Polynomial.eval₂ (algebraMap ℚ ℂ) lam q = 0
      exact sub_eq_zero.mpr h1
  have hLalg : Algebra.IsAlgebraic K₁ (IntermediateField.adjoin K₁ ({lam} : Set ℂ)) :=
    IntermediateField.isAlgebraic_adjoin (fun x hx => by
      rw [Set.mem_singleton_iff] at hx; subst hx; exact hlamAlg.isIntegral)
  have hβmem : β ∈ IntermediateField.adjoin K₁ ({lam} : Set ℂ) := by
    rcases hβrat with ⟨p₂, q₂, _, rfl⟩
    let L : IntermediateField K₁ ℂ := IntermediateField.adjoin K₁ ({lam} : Set ℂ)
    have hlamL : lam ∈ L := IntermediateField.subset_adjoin K₁ _ rfl
    have hevL : ∀ f : Polynomial ℚ, Polynomial.aeval lam f ∈ L := fun f => by
      rw [Polynomial.aeval_eq_sum_range]
      refine L.toSubring.sum_mem fun i _ => ?_
      have hci : ((f.coeff i : ℚ) : ℂ) ∈ L := by
        have : ((f.coeff i : ℚ) : ℂ) ∈ (K₁ : Set ℂ) := subfield_ratCast_mem K₁ (f.coeff i)
        exact L.algebraMap_mem ⟨_, this⟩
      simpa [Algebra.smul_def] using L.mul_mem hci (L.pow_mem hlamL i)
    exact L.div_mem (hevL p₂) (hevL q₂)
  obtain ⟨P, hPne, hPev⟩ := hLalg.isAlgebraic ⟨β, hβmem⟩
  apply hβ
  refine ⟨P, hPne, ?_⟩
  let L : IntermediateField K₁ ℂ := IntermediateField.adjoin K₁ ({lam} : Set ℂ)
  have hval := congr_arg L.val hPev
  rw [← Polynomial.aeval_algHom_apply, map_zero] at hval
  exact hval

/-! ## Part 2B: The 4-dimensional local Frobenius algebra `FrobAlg α β` -/

structure FrobAlg (α β : ℂ) where
  c0 : ℂ
  c1 : ℂ
  c2 : ℂ
  c3 : ℂ

namespace FrobAlg

lemma eq_iff {α β : ℂ} (u v : FrobAlg α β) :
    u = v ↔ u.c0 = v.c0 ∧ u.c1 = v.c1 ∧ u.c2 = v.c2 ∧ u.c3 = v.c3 := by
  cases u; cases v; simp

instance {α β : ℂ} : Zero (FrobAlg α β) := ⟨⟨0, 0, 0, 0⟩⟩
instance {α β : ℂ} : One (FrobAlg α β) := ⟨⟨1, 0, 0, 0⟩⟩
instance {α β : ℂ} : Add (FrobAlg α β) :=
  ⟨fun u v => ⟨u.c0 + v.c0, u.c1 + v.c1, u.c2 + v.c2, u.c3 + v.c3⟩⟩
instance {α β : ℂ} : Neg (FrobAlg α β) :=
  ⟨fun u => ⟨-u.c0, -u.c1, -u.c2, -u.c3⟩⟩
instance {α β : ℂ} : Mul (FrobAlg α β) :=
  ⟨fun u v =>
    ⟨u.c0 * v.c0,
      u.c0 * v.c1 + u.c1 * v.c0,
      u.c0 * v.c2 + u.c2 * v.c0,
      u.c0 * v.c3 + u.c3 * v.c0 + α * u.c1 * v.c1 + u.c1 * v.c2 + β * u.c2 * v.c2⟩⟩
instance {α β : ℂ} : SMul ℂ (FrobAlg α β) :=
  ⟨fun r u => ⟨r * u.c0, r * u.c1, r * u.c2, r * u.c3⟩⟩

@[simp] lemma zero_c0 {α β : ℂ} : (0 : FrobAlg α β).c0 = 0 := rfl
@[simp] lemma zero_c1 {α β : ℂ} : (0 : FrobAlg α β).c1 = 0 := rfl
@[simp] lemma zero_c2 {α β : ℂ} : (0 : FrobAlg α β).c2 = 0 := rfl
@[simp] lemma zero_c3 {α β : ℂ} : (0 : FrobAlg α β).c3 = 0 := rfl
@[simp] lemma one_c0 {α β : ℂ} : (1 : FrobAlg α β).c0 = 1 := rfl
@[simp] lemma one_c1 {α β : ℂ} : (1 : FrobAlg α β).c1 = 0 := rfl
@[simp] lemma one_c2 {α β : ℂ} : (1 : FrobAlg α β).c2 = 0 := rfl
@[simp] lemma one_c3 {α β : ℂ} : (1 : FrobAlg α β).c3 = 0 := rfl
@[simp] lemma add_c0 {α β : ℂ} (u v : FrobAlg α β) : (u + v).c0 = u.c0 + v.c0 := rfl
@[simp] lemma add_c1 {α β : ℂ} (u v : FrobAlg α β) : (u + v).c1 = u.c1 + v.c1 := rfl
@[simp] lemma add_c2 {α β : ℂ} (u v : FrobAlg α β) : (u + v).c2 = u.c2 + v.c2 := rfl
@[simp] lemma add_c3 {α β : ℂ} (u v : FrobAlg α β) : (u + v).c3 = u.c3 + v.c3 := rfl
@[simp] lemma neg_c0 {α β : ℂ} (u : FrobAlg α β) : (-u).c0 = -u.c0 := rfl
@[simp] lemma neg_c1 {α β : ℂ} (u : FrobAlg α β) : (-u).c1 = -u.c1 := rfl
@[simp] lemma neg_c2 {α β : ℂ} (u : FrobAlg α β) : (-u).c2 = -u.c2 := rfl
@[simp] lemma neg_c3 {α β : ℂ} (u : FrobAlg α β) : (-u).c3 = -u.c3 := rfl
@[simp] lemma mul_c0 {α β : ℂ} (u v : FrobAlg α β) : (u * v).c0 = u.c0 * v.c0 := rfl
@[simp] lemma mul_c1 {α β : ℂ} (u v : FrobAlg α β) :
    (u * v).c1 = u.c0 * v.c1 + u.c1 * v.c0 := rfl
@[simp] lemma mul_c2 {α β : ℂ} (u v : FrobAlg α β) :
    (u * v).c2 = u.c0 * v.c2 + u.c2 * v.c0 := rfl
@[simp] lemma mul_c3 {α β : ℂ} (u v : FrobAlg α β) :
    (u * v).c3 = u.c0 * v.c3 + u.c3 * v.c0 + α * u.c1 * v.c1 + u.c1 * v.c2 + β * u.c2 * v.c2 :=
  rfl
@[simp] lemma smul_c0 {α β : ℂ} (r : ℂ) (u : FrobAlg α β) : (r • u).c0 = r * u.c0 := rfl
@[simp] lemma smul_c1 {α β : ℂ} (r : ℂ) (u : FrobAlg α β) : (r • u).c1 = r * u.c1 := rfl
@[simp] lemma smul_c2 {α β : ℂ} (r : ℂ) (u : FrobAlg α β) : (r • u).c2 = r * u.c2 := rfl
@[simp] lemma smul_c3 {α β : ℂ} (r : ℂ) (u : FrobAlg α β) : (r • u).c3 = r * u.c3 := rfl

instance {α β : ℂ} : Ring (FrobAlg α β) where
  add_assoc u v w := by rw [eq_iff]; simp [add_assoc]
  zero_add u := by rw [eq_iff]; simp
  add_zero u := by rw [eq_iff]; simp
  nsmul := nsmulRec
  zsmul := zsmulRec
  neg_add_cancel u := by rw [eq_iff]; simp
  add_comm u v := by rw [eq_iff]; simp [add_comm]
  left_distrib u v w := by rw [eq_iff]; refine ⟨?_, ?_, ?_, ?_⟩ <;> simp <;> ring
  right_distrib u v w := by rw [eq_iff]; refine ⟨?_, ?_, ?_, ?_⟩ <;> simp <;> ring
  zero_mul u := by rw [eq_iff]; simp
  mul_zero u := by rw [eq_iff]; simp
  mul_assoc u v w := by rw [eq_iff]; refine ⟨?_, ?_, ?_, ?_⟩ <;> simp <;> ring
  one_mul u := by rw [eq_iff]; simp
  mul_one u := by rw [eq_iff]; simp

instance {α β : ℂ} : Algebra ℂ (FrobAlg α β) where
  algebraMap :=
    { toFun := fun r => ⟨r, 0, 0, 0⟩
      map_one' := rfl
      map_mul' := fun r s => by rw [eq_iff]; simp
      map_zero' := rfl
      map_add' := fun r s => by rw [eq_iff]; simp }
  commutes' r u := by rw [eq_iff]; refine ⟨?_, ?_, ?_, ?_⟩ <;> simp <;> ring
  smul_def' r u := by rw [eq_iff]; refine ⟨?_, ?_, ?_, ?_⟩ <;> simp

def toFin4 (α β : ℂ) : FrobAlg α β ≃ₗ[ℂ] (Fin 4 → ℂ) where
  toFun u := ![u.c0, u.c1, u.c2, u.c3]
  map_add' u v := by ext i; fin_cases i <;> rfl
  map_smul' r u := by ext i; fin_cases i <;> rfl
  invFun f := ⟨f 0, f 1, f 2, f 3⟩
  left_inv u := by cases u; rfl
  right_inv f := by ext i; fin_cases i <;> rfl

instance {α β : ℂ} : Module.Finite ℂ (FrobAlg α β) :=
  Module.Finite.equiv (toFin4 α β).symm

def fx (α β : ℂ) : FrobAlg α β := ⟨0, 1, 0, 0⟩
def fy (α β : ℂ) : FrobAlg α β := ⟨0, 0, 1, 0⟩
def fz (α β : ℂ) : FrobAlg α β := ⟨0, 0, 0, 1⟩

lemma decomp {α β : ℂ} (u : FrobAlg α β) :
    u = u.c0 • 1 + u.c1 • fx α β + u.c2 • fy α β + u.c3 • fz α β := by
  rw [eq_iff]; simp [fx, fy, fz]

def radSubmodule (α β : ℂ) : Submodule ℂ (FrobAlg α β) where
  carrier := {u | u.c0 = 0}
  zero_mem' := rfl
  add_mem' := fun {u v} hu hv => by
    change u.c0 = 0 at hu; change v.c0 = 0 at hv
    change (u + v).c0 = 0; simp [hu, hv]
  smul_mem' := fun r {u} hu => by
    change u.c0 = 0 at hu
    change (r • u).c0 = 0; simp [hu]

def frobQuiver (α β : ℂ) : AdmissibleBoundQuiver ℂ (FrobAlg α β) where
  V := Unit
  Arr := Fin 2
  src _ := ()
  dst _ := ()
  e _ := 1
  arr := ![fx α β, fy α β]
  e_ne_zero _ := by
    intro h0
    have := congr_arg FrobAlg.c0 h0
    simp at this
  e_mul u v := by cases u; cases v; simp
  e_sum := by simp
  arr_compat a := by simp
  generates := by
    rw [eq_top_iff]
    intro u _
    have hx : fx α β ∈ Algebra.adjoin ℂ (Set.range (fun _ : Unit => (1 : FrobAlg α β)) ∪
        Set.range ![fx α β, fy α β]) :=
      Algebra.subset_adjoin (Or.inr ⟨0, rfl⟩)
    have hy : fy α β ∈ Algebra.adjoin ℂ (Set.range (fun _ : Unit => (1 : FrobAlg α β)) ∪
        Set.range ![fx α β, fy α β]) :=
      Algebra.subset_adjoin (Or.inr ⟨1, rfl⟩)
    have hz : fz α β = fx α β * fy α β := by rw [eq_iff]; simp [fx, fy, fz]
    rw [decomp u, hz]
    exact add_mem (add_mem (add_mem
      (Subalgebra.smul_mem _ (one_mem _) _)
      (Subalgebra.smul_mem _ hx _))
      (Subalgebra.smul_mem _ hy _))
      (Subalgebra.smul_mem _ (mul_mem hx hy) _)
  rad := radSubmodule α β
  rad_mem_arr a := by fin_cases a <;> rfl
  rad_mul_left x y hy := by change (x * y).c0 = 0; simp [show y.c0 = 0 from hy]
  rad_mul_right x y hx := by change (x * y).c0 = 0; simp [show x.c0 = 0 from hx]
  rad_nilpotent := by
    refine ⟨3, by norm_num, fun f hf => ?_⟩
    have h0 : (f 0).c0 = 0 := hf 0
    have h1 : (f 1).c0 = 0 := hf 1
    have h2 : (f 2).c0 = 0 := hf 2
    change f 0 * (f 1 * (f 2 * 1)) = 0
    rw [eq_iff]; simp [h0, h1, h2]
  arr_indep_mod_radSq := by
    rintro c ⟨n, x, y, hx, hy, hsum⟩ a
    have h1 : (∑ i : Fin n, x i * y i).c1 = 0 := by
      have hc1 : ∀ s : Finset (Fin n), (∑ i ∈ s, x i * y i).c1 = ∑ i ∈ s, (x i * y i).c1 := by
        intro s; induction s using Finset.induction_on with
        | empty => rfl
        | insert i s his ih => simp [Finset.sum_insert his, ih]
      rw [hc1]
      exact Finset.sum_eq_zero fun i _ => by
        simp [show (x i).c0 = 0 from hx i, show (y i).c0 = 0 from hy i]
    have h2 : (∑ i : Fin n, x i * y i).c2 = 0 := by
      have hc2 : ∀ s : Finset (Fin n), (∑ i ∈ s, x i * y i).c2 = ∑ i ∈ s, (x i * y i).c2 := by
        intro s; induction s using Finset.induction_on with
        | empty => rfl
        | insert i s his ih => simp [Finset.sum_insert his, ih]
      rw [hc2]
      exact Finset.sum_eq_zero fun i _ => by
        simp [show (x i).c0 = 0 from hx i, show (y i).c0 = 0 from hy i]
    rw [Fin.sum_univ_two] at hsum
    fin_cases a
    · have := congr_arg FrobAlg.c1 hsum
      simpa [fx, fy, h1] using this
    · have := congr_arg FrobAlg.c2 hsum
      simpa [fx, fy, h2] using this

def regRep (α β : ℂ) : FrobAlg α β →ₐ[ℂ] Matrix (Fin 4) (Fin 4) ℂ where
  toFun u :=
    !![u.c0, 0, 0, 0;
       u.c1, u.c0, 0, 0;
       u.c2, 0, u.c0, 0;
       u.c3, α * u.c1, u.c1 + β * u.c2, u.c0]
  map_one' := by ext i j; fin_cases i <;> fin_cases j <;> simp
  map_mul' u v := by
    ext i j
    fin_cases i <;> fin_cases j <;> (simp [Matrix.mul_apply, Fin.sum_univ_four]; try ring)
  map_zero' := by ext i j; fin_cases i <;> fin_cases j <;> simp
  map_add' u v := by
    ext i j; fin_cases i <;> fin_cases j <;> (simp; try ring)
  commutes' r := by
    ext i j; fin_cases i <;> fin_cases j <;> simp [Algebra.algebraMap_eq_smul_one]

lemma regRep_mulVec {α β : ℂ} (u v : FrobAlg α β) :
    (regRep α β u).mulVec (toFin4 α β v) = toFin4 α β (u * v) := by
  ext i
  fin_cases i <;> (simp [regRep, toFin4, Matrix.mulVec, dotProduct, Fin.sum_univ_four]; try ring)

lemma regRep_indec (α β : ℂ) : IsIndecomposableRep ℂ (FrobAlg α β) 4 (regRep α β) := by
  refine ⟨by norm_num, ?_⟩
  intro E hE hcomm
  let w : FrobAlg α β := (toFin4 α β).symm (E.mulVec (toFin4 α β 1))
  have hEw : ∀ u : FrobAlg α β, E.mulVec (toFin4 α β u) = toFin4 α β (u * w) := by
    intro u
    have h1 : toFin4 α β u = (regRep α β u).mulVec (toFin4 α β 1) := by
      rw [regRep_mulVec, mul_one]
    rw [h1, Matrix.mulVec_mulVec, hcomm u, ← Matrix.mulVec_mulVec]
    have hw : E.mulVec (toFin4 α β 1) = toFin4 α β w := ((toFin4 α β).apply_symm_apply _).symm
    rw [hw, regRep_mulVec]
  have hww : w * w = w := by
    apply (toFin4 α β).injective
    have h1w : E.mulVec (toFin4 α β 1) = toFin4 α β w := by rw [hEw 1, one_mul]
    rw [← hEw w, ← h1w, Matrix.mulVec_mulVec, hE, h1w]
  have hw0 : w.c0 = 0 ∨ w.c0 = 1 := by
    have : w.c0 * (w.c0 - 1) = 0 := by
      have hc0 := congr_arg FrobAlg.c0 hww
      simp at hc0; linear_combination hc0
    rcases mul_eq_zero.mp this with h | h
    · exact Or.inl h
    · exact Or.inr (sub_eq_zero.mp h)
  have h2c : (2 * w.c0 - 1) ≠ 0 := by
    rcases hw0 with h | h <;> (rw [h]; norm_num)
  have hw1 : w.c1 = 0 := by
    have hc1 := congr_arg FrobAlg.c1 hww
    simp at hc1
    have : (2 * w.c0 - 1) * w.c1 = 0 := by linear_combination hc1
    exact (mul_eq_zero.mp this).resolve_left h2c
  have hw2 : w.c2 = 0 := by
    have hc2 := congr_arg FrobAlg.c2 hww
    simp at hc2
    have : (2 * w.c0 - 1) * w.c2 = 0 := by linear_combination hc2
    exact (mul_eq_zero.mp this).resolve_left h2c
  have hw3 : w.c3 = 0 := by
    have hc3 := congr_arg FrobAlg.c3 hww
    simp [hw1, hw2] at hc3
    have : (2 * w.c0 - 1) * w.c3 = 0 := by linear_combination hc3
    exact (mul_eq_zero.mp this).resolve_left h2c
  rcases hw0 with h0 | h1'
  · left
    have hwz : w = 0 := by rw [eq_iff]; simp [h0, hw1, hw2, hw3]
    apply Matrix.ext_of_mulVec_single
    intro j
    have := hEw ((toFin4 α β).symm (Pi.single j 1))
    rw [(toFin4 α β).apply_symm_apply, hwz, mul_zero, map_zero] at this
    rw [Matrix.zero_mulVec]
    exact this
  · right
    have hwo : w = 1 := by rw [eq_iff]; simp [h1', hw1, hw2, hw3]
    apply Matrix.ext_of_mulVec_single
    intro j
    have := hEw ((toFin4 α β).symm (Pi.single j 1))
    rw [(toFin4 α β).apply_symm_apply, hwo, mul_one, (toFin4 α β).apply_symm_apply] at this
    rw [Matrix.one_mulVec]
    exact this

lemma not_allIndecOverPrimeField {α β : ℂ}
    (hindep : ∀ lam : ℂ, ¬ (α ∈ Subfield.closure ({lam} : Set ℂ) ∧
      β ∈ Subfield.closure ({lam} : Set ℂ))) :
    ¬ AllIndecOverPrimeFieldLambda ℂ (FrobAlg α β) (frobQuiver α β) := by
  intro hall
  obtain ⟨P, lam, hP⟩ := hall 4 (regRep α β) (regRep_indec α β)
  let K : Subfield ℂ := Subfield.closure ({lam} : Set ℂ)
  let Pm : Matrix (Fin 4) (Fin 4) ℂ := (P : Matrix (Fin 4) (Fin 4) ℂ)
  let Pi : Matrix (Fin 4) (Fin 4) ℂ :=
    ((P⁻¹ : (Matrix (Fin 4) (Fin 4) ℂ)ˣ) : Matrix (Fin 4) (Fin 4) ℂ)
  let X : Matrix (Fin 4) (Fin 4) ℂ := Pm * regRep α β (fx α β) * Pi
  let Y : Matrix (Fin 4) (Fin 4) ℂ := Pm * regRep α β (fy α β) * Pi
  have hXmem : ∀ r c, X r c ∈ K := fun r c => hP (0 : Fin 2) r c
  have hYmem : ∀ r c, Y r c ∈ K := fun r c => hP (1 : Fin 2) r c
  have hmul_mem : ∀ (M N : Matrix (Fin 4) (Fin 4) ℂ),
      (∀ r c, M r c ∈ K) → (∀ r c, N r c ∈ K) → ∀ r c, (M * N) r c ∈ K := by
    intro M N hM hN r c
    rw [Matrix.mul_apply]
    exact K.toSubring.sum_mem fun k _ => K.mul_mem (hM r k) (hN k c)
  have hconj_mul : ∀ u v : FrobAlg α β,
      (Pm * regRep α β u * Pi) * (Pm * regRep α β v * Pi) = Pm * regRep α β (u * v) * Pi := by
    intro u v
    have hPiPm : Pi * Pm = 1 := P.inv_mul
    calc (Pm * regRep α β u * Pi) * (Pm * regRep α β v * Pi)
        = Pm * regRep α β u * (Pi * Pm) * regRep α β v * Pi := by simp [Matrix.mul_assoc]
      _ = Pm * (regRep α β u * regRep α β v) * Pi := by rw [hPiPm]; simp [Matrix.mul_assoc]
      _ = Pm * regRep α β (u * v) * Pi := by rw [map_mul]
  have hXX : X * X = α • (X * Y) := by
    rw [hconj_mul, hconj_mul]
    have h1 : fx α β * fx α β = α • (fx α β * fy α β) := by rw [eq_iff]; simp [fx, fy]
    rw [h1, map_smul, Matrix.mul_smul, Matrix.smul_mul]
  have hYY : Y * Y = β • (X * Y) := by
    rw [hconj_mul, hconj_mul]
    have h1 : fy α β * fy α β = β • (fx α β * fy α β) := by rw [eq_iff]; simp [fx, fy]
    rw [h1, map_smul, Matrix.mul_smul, Matrix.smul_mul]
  have hXY_ne : X * Y ≠ 0 := by
    rw [hconj_mul]
    intro h0
    have hPiPm : Pi * Pm = 1 := P.inv_mul
    have hreg : regRep α β (fx α β * fy α β) = 0 := by
      have : Pi * (Pm * regRep α β (fx α β * fy α β) * Pi) * Pm = 0 := by rw [h0]; simp
      calc regRep α β (fx α β * fy α β)
          = (Pi * Pm) * regRep α β (fx α β * fy α β) * (Pi * Pm) := by
              rw [hPiPm]; simp
        _ = Pi * (Pm * regRep α β (fx α β * fy α β) * Pi) * Pm := by simp [Matrix.mul_assoc]
        _ = 0 := this
    have := congr_fun (congr_fun hreg 3) 0
    simp [regRep, fx, fy] at this
  have hex : ∃ r c : Fin 4, (X * Y) r c ≠ 0 := by
    by_contra h
    push Not at h
    apply hXY_ne; ext r c; exact h r c
  rcases hex with ⟨r, c, hrc⟩
  have hαK : α ∈ K := by
    have h1 := congr_fun (congr_fun hXX r) c
    simp only [Matrix.smul_apply, smul_eq_mul] at h1
    have : α = (X * X) r c / (X * Y) r c := by rw [h1, mul_div_cancel_right₀ _ hrc]
    rw [this]
    exact K.div_mem (hmul_mem X X hXmem hXmem r c) (hmul_mem X Y hXmem hYmem r c)
  have hβK : β ∈ K := by
    have h1 := congr_fun (congr_fun hYY r) c
    simp only [Matrix.smul_apply, smul_eq_mul] at h1
    have : β = (Y * Y) r c / (X * Y) r c := by rw [h1, mul_div_cancel_right₀ _ hrc]
    rw [this]
    exact K.div_mem (hmul_mem Y Y hYmem hYmem r c) (hmul_mem X Y hXmem hYmem r c)
  exact hindep lam ⟨hαK, hβK⟩

lemma frob_equiv_of_z_ne_zero {α β : ℂ} (hα : α ≠ 0) (hβ : β ≠ 0) {d : ℕ}
    {ρ : FrobAlg α β →ₐ[ℂ] Matrix (Fin d) (Fin d) ℂ}
    (hind : IsIndecomposableRep ℂ (FrobAlg α β) d ρ) (hz : ρ (fz α β) ≠ 0) :
    ∃ e : FrobAlg α β ≃ₗ[ℂ] (Fin d → ℂ),
      ∀ (a u : FrobAlg α β), (ρ a).mulVec (e u) = e (a * u) := by
  have hexv : ∃ v : Fin d → ℂ, (ρ (fz α β)).mulVec v ≠ 0 := by
    by_contra hall
    push Not at hall
    apply hz
    apply Matrix.ext_of_mulVec_single
    intro j
    rw [Matrix.zero_mulVec]
    exact hall (Pi.single j 1)
  rcases hexv with ⟨v, hv⟩
  let ψ : FrobAlg α β →ₗ[ℂ] (Fin d → ℂ) :=
    { toFun := fun u => (ρ u).mulVec v
      map_add' := fun u w => by simp [map_add, Matrix.add_mulVec]
      map_smul' := fun r u => by simp [map_smul, Matrix.smul_mulVec] }
  have hψ_inj : Function.Injective ψ := by
    rw [injective_iff_map_eq_zero]
    intro u hu
    have hmul : ∀ a : FrobAlg α β, (ρ (a * u)).mulVec v = 0 := fun a => by
      rw [map_mul, ← Matrix.mulVec_mulVec]
      exact (congr_arg (ρ a).mulVec hu).trans (by simp)
    have hc0 : u.c0 = 0 := by
      have h1 := hmul (fz α β)
      have hzu : fz α β * u = u.c0 • fz α β := by rw [eq_iff]; simp [fz]
      rw [hzu, map_smul, Matrix.smul_mulVec] at h1
      exact (smul_eq_zero.mp h1).resolve_right hv
    have hc2 : u.c2 = 0 := by
      have h1 := hmul (fy α β)
      have hyu : fy α β * u = (β * u.c2) • fz α β := by rw [eq_iff]; simp [fy, fz, hc0]
      rw [hyu, map_smul, Matrix.smul_mulVec] at h1
      exact (mul_eq_zero.mp ((smul_eq_zero.mp h1).resolve_right hv)).resolve_left hβ
    have hc1 : u.c1 = 0 := by
      have h1 := hmul (fx α β)
      have hxu : fx α β * u = (α * u.c1) • fz α β := by rw [eq_iff]; simp [fx, fz, hc0, hc2]
      rw [hxu, map_smul, Matrix.smul_mulVec] at h1
      exact (mul_eq_zero.mp ((smul_eq_zero.mp h1).resolve_right hv)).resolve_left hα
    have hc3 : u.c3 = 0 := by
      have hu3 : u = u.c3 • fz α β := by rw [eq_iff]; simp [fz, hc0, hc1, hc2]
      change (ρ u).mulVec v = 0 at hu
      rw [hu3, map_smul, Matrix.smul_mulVec] at hu
      exact (smul_eq_zero.mp hu).resolve_right hv
    rw [eq_iff]; exact ⟨hc0, hc1, hc2, hc3⟩
  let φ : FrobAlg α β →ₗ[ℂ] ℂ :=
    { toFun := fun u => u.c3
      map_add' := fun _ _ => rfl
      map_smul' := fun _ _ => rfl }
  obtain ⟨C, hC⟩ := Submodule.exists_isCompl (LinearMap.range ψ)
  let proj : (Fin d → ℂ) →ₗ[ℂ] LinearMap.range ψ := Submodule.projectionOnto _ _ hC
  let ℓ : (Fin d → ℂ) →ₗ[ℂ] ℂ :=
    φ.comp ((LinearEquiv.ofInjective ψ hψ_inj).symm.toLinearMap.comp proj)
  have hℓψ : ∀ u : FrobAlg α β, ℓ (ψ u) = u.c3 := by
    intro u
    change φ ((LinearEquiv.ofInjective ψ hψ_inj).symm (proj (ψ u))) = u.c3
    have hp : proj (ψ u) = ⟨ψ u, ⟨u, rfl⟩⟩ :=
      Submodule.projectionOnto_apply_left hC ⟨ψ u, ⟨u, rfl⟩⟩
    rw [hp]
    have hsymm : (LinearEquiv.ofInjective ψ hψ_inj).symm ⟨ψ u, ⟨u, rfl⟩⟩ = u := by
      apply (LinearEquiv.ofInjective ψ hψ_inj).injective
      change (LinearEquiv.ofInjective ψ hψ_inj)
        ((LinearEquiv.ofInjective ψ hψ_inj).symm ⟨ψ u, ⟨u, rfl⟩⟩) = ⟨ψ u, ⟨u, rfl⟩⟩
      exact (LinearEquiv.ofInjective ψ hψ_inj).apply_symm_apply _
    rw [hsymm]; rfl
  let Lw : FrobAlg α β → (Fin d → ℂ) →ₗ[ℂ] ℂ := fun a => ℓ.comp (Matrix.toLin' (ρ a))
  let r : (Fin d → ℂ) →ₗ[ℂ] FrobAlg α β :=
    { toFun := fun w =>
        ⟨Lw (fz α β) w,
         α⁻¹ * (Lw (fx α β) w - β⁻¹ * Lw (fy α β) w),
         β⁻¹ * Lw (fy α β) w,
         Lw 1 w⟩
      map_add' := fun w₁ w₂ => by
        rw [eq_iff]; refine ⟨?_, ?_, ?_, ?_⟩ <;> (simp [map_add]; try ring)
      map_smul' := fun s w => by
        rw [eq_iff]; refine ⟨?_, ?_, ?_, ?_⟩ <;> (simp [map_smul]; try ring) }
  have hrψ : ∀ u : FrobAlg α β, r (ψ u) = u := by
    intro u
    have hLw : ∀ a : FrobAlg α β, Lw a (ψ u) = (a * u).c3 := fun a => by
      change ℓ ((ρ a).mulVec ((ρ u).mulVec v)) = (a * u).c3
      rw [Matrix.mulVec_mulVec, ← map_mul]
      exact hℓψ (a * u)
    rw [eq_iff]
    refine ⟨?_, ?_, ?_, ?_⟩
    · change Lw (fz α β) (ψ u) = u.c0; rw [hLw]; simp [fz]
    · change α⁻¹ * (Lw (fx α β) (ψ u) - β⁻¹ * Lw (fy α β) (ψ u)) = u.c1
      rw [hLw, hLw]; simp [fx, fy]; field_simp [hα, hβ]; ring
    · change β⁻¹ * Lw (fy α β) (ψ u) = u.c2
      rw [hLw]; simp [fy]; field_simp [hβ]
    · change Lw 1 (ψ u) = u.c3; rw [hLw]; simp
  have hr_comm : ∀ (b : FrobAlg α β) (w : Fin d → ℂ), r ((ρ b).mulVec w) = b * r w := by
    intro b w
    have hLw : ∀ a : FrobAlg α β, Lw a ((ρ b).mulVec w) = Lw (a * b) w := fun a => by
      change ℓ ((ρ a).mulVec ((ρ b).mulVec w)) = ℓ ((ρ (a * b)).mulVec w)
      rw [Matrix.mulVec_mulVec, ← map_mul]
    have hLw_decomp : ∀ u : FrobAlg α β,
        Lw u w = u.c0 * Lw 1 w + u.c1 * Lw (fx α β) w +
          u.c2 * Lw (fy α β) w + u.c3 * Lw (fz α β) w := fun u => by
      have hlin : (ρ u).mulVec w =
          u.c0 • (ρ 1).mulVec w + u.c1 • (ρ (fx α β)).mulVec w +
          u.c2 • (ρ (fy α β)).mulVec w + u.c3 • (ρ (fz α β)).mulVec w := by
        conv_lhs => rw [decomp u]
        simp only [map_add, map_smul, Matrix.add_mulVec, Matrix.smul_mulVec]
      change ℓ ((ρ u).mulVec w) = _
      rw [hlin, map_add, map_add, map_add, map_smul, map_smul, map_smul, map_smul]
      rfl
    rw [eq_iff]
    refine ⟨?_, ?_, ?_, ?_⟩
    · change Lw (fz α β) ((ρ b).mulVec w) = b.c0 * Lw (fz α β) w
      rw [hLw, hLw_decomp]; simp [fz]
    · change α⁻¹ * (Lw (fx α β) ((ρ b).mulVec w) - β⁻¹ * Lw (fy α β) ((ρ b).mulVec w)) =
        b.c0 * (α⁻¹ * (Lw (fx α β) w - β⁻¹ * Lw (fy α β) w)) + b.c1 * Lw (fz α β) w
      rw [hLw (fx α β), hLw (fy α β), hLw_decomp (fx α β * b), hLw_decomp (fy α β * b)]
      simp only [mul_c0, mul_c1, mul_c2, mul_c3, fx, fy]
      field_simp [hα, hβ]; ring
    · change β⁻¹ * Lw (fy α β) ((ρ b).mulVec w) =
        b.c0 * (β⁻¹ * Lw (fy α β) w) + b.c2 * Lw (fz α β) w
      rw [hLw (fy α β), hLw_decomp (fy α β * b)]
      simp only [mul_c0, mul_c1, mul_c2, mul_c3, fy]
      field_simp [hβ]; ring
    · change Lw 1 ((ρ b).mulVec w) =
        b.c0 * Lw 1 w + b.c3 * Lw (fz α β) w +
          α * b.c1 * (α⁻¹ * (Lw (fx α β) w - β⁻¹ * Lw (fy α β) w)) +
          b.c1 * (β⁻¹ * Lw (fy α β) w) + β * b.c2 * (β⁻¹ * Lw (fy α β) w)
      rw [hLw 1, one_mul, hLw_decomp b]
      field_simp [hα, hβ]; ring
  let E : Matrix (Fin d) (Fin d) ℂ := LinearMap.toMatrix' (ψ.comp r)
  have hE_mulVec : ∀ w : Fin d → ℂ, E.mulVec w = ψ (r w) := fun w => by
    simp [E]
  have hEE : E * E = E := by
    apply Matrix.ext_of_mulVec_single
    intro j
    rw [← Matrix.mulVec_mulVec, hE_mulVec, hE_mulVec, hrψ]
  have hEcomm : ∀ b : FrobAlg α β, E * ρ b = ρ b * E := by
    intro b
    apply Matrix.ext_of_mulVec_single
    intro j
    rw [← Matrix.mulVec_mulVec, ← Matrix.mulVec_mulVec, hE_mulVec, hE_mulVec, hr_comm]
    change (ρ (b * r (Pi.single j 1))).mulVec v = (ρ b).mulVec ((ρ (r (Pi.single j 1))).mulVec v)
    rw [map_mul, Matrix.mulVec_mulVec]
  have hEne0 : E ≠ 0 := by
    intro h0
    have h1 := congr_arg (fun M : Matrix (Fin d) (Fin d) ℂ => M.mulVec (ψ (fz α β))) h0
    rw [hE_mulVec, hrψ, Matrix.zero_mulVec] at h1
    exact hv h1
  have hE1 : E = 1 := (hind.2 E hEE hEcomm).resolve_left hEne0
  have hψ_surj : Function.Surjective ψ := fun w => by
    refine ⟨r w, ?_⟩
    rw [← hE_mulVec, hE1, Matrix.one_mulVec]
  refine ⟨LinearEquiv.ofBijective ψ ⟨hψ_inj, hψ_surj⟩, fun a u => ?_⟩
  change (ρ a).mulVec ((ρ u).mulVec v) = (ρ (a * u)).mulVec v
  rw [Matrix.mulVec_mulVec, ← map_mul]

lemma frob_dim_eq_four_of_z_ne_zero {α β : ℂ} (hα : α ≠ 0) (hβ : β ≠ 0) {d : ℕ}
    {ρ : FrobAlg α β →ₐ[ℂ] Matrix (Fin d) (Fin d) ℂ}
    (hind : IsIndecomposableRep ℂ (FrobAlg α β) d ρ) (hz : ρ (fz α β) ≠ 0) : d = 4 := by
  obtain ⟨e, _⟩ := frob_equiv_of_z_ne_zero hα hβ hind hz
  have h1 := LinearEquiv.finrank_eq ((toFin4 α β).symm.trans e)
  simpa [Module.finrank_pi_fintype] using h1.symm

lemma frob_iso_regRep_of_z_ne_zero {α β : ℂ} (hα : α ≠ 0) (hβ : β ≠ 0)
    {ρ : FrobAlg α β →ₐ[ℂ] Matrix (Fin 4) (Fin 4) ℂ}
    (hind : IsIndecomposableRep ℂ (FrobAlg α β) 4 ρ) (hz : ρ (fz α β) ≠ 0) :
    IsRepIso ℂ (FrobAlg α β) 4 ρ (regRep α β) := by
  obtain ⟨e, he⟩ := frob_equiv_of_z_ne_zero hα hβ hind hz
  let Q : (Fin 4 → ℂ) ≃ₗ[ℂ] (Fin 4 → ℂ) := (toFin4 α β).symm.trans e
  let Pmat : Matrix (Fin 4) (Fin 4) ℂ := LinearMap.toMatrix' Q.symm.toLinearMap
  let Pinv : Matrix (Fin 4) (Fin 4) ℂ := LinearMap.toMatrix' Q.toLinearMap
  have hPQ : Pmat * Pinv = 1 := by
    rw [← LinearMap.toMatrix'_comp]
    have : Q.symm.toLinearMap.comp Q.toLinearMap = LinearMap.id := by ext x; simp
    rw [this, LinearMap.toMatrix'_id]
  have hQP : Pinv * Pmat = 1 := by
    rw [← LinearMap.toMatrix'_comp]
    have : Q.toLinearMap.comp Q.symm.toLinearMap = LinearMap.id := by ext x; simp
    rw [this, LinearMap.toMatrix'_id]
  let P : (Matrix (Fin 4) (Fin 4) ℂ)ˣ := ⟨Pmat, Pinv, hPQ, hQP⟩
  refine ⟨P, fun a => ?_⟩
  apply Matrix.ext_of_mulVec_single
  intro j
  have h1 : ((P : Matrix (Fin 4) (Fin 4) ℂ) * ρ a *
      ((P⁻¹ : (Matrix (Fin 4) (Fin 4) ℂ)ˣ) : Matrix (Fin 4) (Fin 4) ℂ)).mulVec (Pi.single j 1) =
      Q.symm ((ρ a).mulVec (Q (Pi.single j 1))) := by
    change (Pmat * ρ a * Pinv).mulVec (Pi.single j 1) = Q.symm ((ρ a).mulVec (Q (Pi.single j 1)))
    rw [← Matrix.mulVec_mulVec, ← Matrix.mulVec_mulVec]
    have hPinv : Pinv.mulVec (Pi.single j 1) = Q (Pi.single j 1) :=
      LinearMap.toMatrix'_mulVec Q.toLinearMap (Pi.single j 1)
    have hPmat : ∀ w, Pmat.mulVec w = Q.symm w := fun w =>
      LinearMap.toMatrix'_mulVec Q.symm.toLinearMap w
    rw [hPinv, hPmat]
  rw [h1]
  let u := (toFin4 α β).symm (Pi.single j 1)
  have hQu : Q (Pi.single j 1) = e u := rfl
  rw [hQu, he a u]
  have hQsymm : Q.symm (e (a * u)) = toFin4 α β (a * u) := by
    change toFin4 α β (e.symm (e (a * u))) = toFin4 α β (a * u)
    simp
  rw [hQsymm, ← regRep_mulVec]
  simp [u]

end FrobAlg

end MO292268Proof

/-! ## Part 2C: Kronecker matrix-pencil classification and tameness of `FrobAlg α β` -/

namespace MO292268Proof

open OMA.S_mo_292268 FrobAlg
open scoped Matrix

/-- Build a `FrobAlg α β` representation over any `ℂ`-algebra `R` from two square matrices
`X, Y` satisfying `X*X = Y*Y = X*Y = Y*X = 0`. -/
def mkZeroRep {α β : ℂ} {R : Type} [CommRing R] [Algebra ℂ R] {d : ℕ}
    (X Y : Matrix (Fin d) (Fin d) R)
    (hXX : X * X = 0) (hYY : Y * Y = 0) (hXY : X * Y = 0) (hYX : Y * X = 0) :
    FrobAlg α β →ₐ[ℂ] Matrix (Fin d) (Fin d) R where
  toFun u := u.c0 • 1 + u.c1 • X + u.c2 • Y
  map_one' := by simp
  map_mul' u v := by
    simp only [mul_c0, mul_c1, mul_c2, add_mul, mul_add, Matrix.smul_mul, Matrix.mul_smul,
      Matrix.one_mul, Matrix.mul_one, hXX, hYY, hXY, hYX, smul_zero, add_zero,
      add_smul, smul_smul]
    ext i j
    simp only [Matrix.add_apply, Matrix.smul_apply, Matrix.one_apply]
    ring
  map_zero' := by simp
  map_add' u v := by
    simp only [add_c0, add_c1, add_c2, add_smul]
    abel
  commutes' r := by
    change r • (1 : Matrix (Fin d) (Fin d) R) + (0 : ℂ) • X + (0 : ℂ) • Y =
      algebraMap ℂ (Matrix (Fin d) (Fin d) R) r
    simp [Algebra.algebraMap_eq_smul_one]

/-- Build `IsRepIso` from a `ℂ`-linear equivalence `Q` satisfying
`(ρ₁ a).mulVec (Q w) = Q ((ρ₂ a).mulVec w)`. -/
lemma isRepIso_of_equiv {α β : ℂ} {d : ℕ}
    {ρ₁ ρ₂ : FrobAlg α β →ₐ[ℂ] Matrix (Fin d) (Fin d) ℂ}
    (Q : (Fin d → ℂ) ≃ₗ[ℂ] (Fin d → ℂ))
    (hQ : ∀ (a : FrobAlg α β) (w : Fin d → ℂ), (ρ₁ a).mulVec (Q w) = Q ((ρ₂ a).mulVec w)) :
    IsRepIso ℂ (FrobAlg α β) d ρ₁ ρ₂ := by
  let Pmat : Matrix (Fin d) (Fin d) ℂ := LinearMap.toMatrix' Q.symm.toLinearMap
  let Pinv : Matrix (Fin d) (Fin d) ℂ := LinearMap.toMatrix' Q.toLinearMap
  have hPQ : Pmat * Pinv = 1 := by
    rw [← LinearMap.toMatrix'_comp]
    have : Q.symm.toLinearMap.comp Q.toLinearMap = LinearMap.id := by ext x; simp
    rw [this, LinearMap.toMatrix'_id]
  have hQP : Pinv * Pmat = 1 := by
    rw [← LinearMap.toMatrix'_comp]
    have : Q.toLinearMap.comp Q.symm.toLinearMap = LinearMap.id := by ext x; simp
    rw [this, LinearMap.toMatrix'_id]
  refine ⟨⟨Pmat, Pinv, hPQ, hQP⟩, fun a => ?_⟩
  apply Matrix.ext_of_mulVec_single
  intro j
  change (Pmat * ρ₁ a * Pinv).mulVec (Pi.single j 1) = (ρ₂ a).mulVec (Pi.single j 1)
  rw [← Matrix.mulVec_mulVec, ← Matrix.mulVec_mulVec,
    LinearMap.toMatrix'_mulVec, LinearMap.toMatrix'_mulVec]
  change Q.symm ((ρ₁ a).mulVec (Q (Pi.single j 1))) = (ρ₂ a).mulVec (Pi.single j 1)
  rw [hQ, Q.symm_apply_apply]

/-- Build `IsRepIso` between a `z = 0` representation `ρ` and `mkZeroRep X₀ Y₀` from a
`ℂ`-linear equivalence matching `fx` and `fy`. -/
lemma isRepIso_mkZeroRep_of_equiv {α β : ℂ} {d : ℕ}
    {ρ : FrobAlg α β →ₐ[ℂ] Matrix (Fin d) (Fin d) ℂ}
    (hz : ρ (fz α β) = 0)
    {X₀ Y₀ : Matrix (Fin d) (Fin d) ℂ}
    (hXX : X₀ * X₀ = 0) (hYY : Y₀ * Y₀ = 0) (hXY : X₀ * Y₀ = 0) (hYX : Y₀ * X₀ = 0)
    (Q : (Fin d → ℂ) ≃ₗ[ℂ] (Fin d → ℂ))
    (hX : ∀ w, (ρ (fx α β)).mulVec (Q w) = Q (X₀.mulVec w))
    (hY : ∀ w, (ρ (fy α β)).mulVec (Q w) = Q (Y₀.mulVec w)) :
    IsRepIso ℂ (FrobAlg α β) d ρ (mkZeroRep X₀ Y₀ hXX hYY hXY hYX) := by
  apply isRepIso_of_equiv Q
  intro a w
  conv_lhs => rw [decomp a]
  simp only [map_add, map_smul, map_one, hz, smul_zero, add_zero,
    Matrix.add_mulVec, Matrix.smul_mulVec, Matrix.one_mulVec, hX, hY, mkZeroRep,
    AlgHom.coe_mk, RingHom.coe_mk, MonoidHom.coe_mk, OneHom.coe_mk]

/-- Embed a `q × p` Kronecker matrix `M` into a `(p + q) × (p + q)` block matrix mapping
`Fin p → Fin q` (and zero on `Fin q`). -/
def blockMat {R : Type} [CommRing R] {p q : ℕ} (M : Matrix (Fin q) (Fin p) R) :
    Matrix (Fin (p + q)) (Fin (p + q)) R :=
  Matrix.of fun i j =>
    match finSumFinEquiv.symm i, finSumFinEquiv.symm j with
    | Sum.inr r, Sum.inl c => M r c
    | _, _ => 0

lemma blockMat_mul_blockMat {R : Type} [CommRing R] {p q : ℕ}
    (M₁ M₂ : Matrix (Fin q) (Fin p) R) :
    blockMat M₁ * blockMat M₂ = 0 := by
  ext i j
  rw [Matrix.mul_apply, Matrix.zero_apply]
  apply Finset.sum_eq_zero
  intro k _
  simp only [blockMat, Matrix.of_apply]
  cases hk : finSumFinEquiv.symm k <;> simp

lemma blockMat_mulVec_inl {p q : ℕ} (M : Matrix (Fin q) (Fin p) ℂ) (w : Fin p → ℂ) :
    (blockMat M).mulVec (fun k =>
      match finSumFinEquiv.symm k with
      | Sum.inl i => w i
      | Sum.inr _ => 0) =
    (fun k =>
      match finSumFinEquiv.symm k with
      | Sum.inl _ => 0
      | Sum.inr r => M.mulVec w r) := by
  ext k
  simp only [Matrix.mulVec, dotProduct, blockMat, Matrix.of_apply]
  cases hk : finSumFinEquiv.symm k with
  | inl i =>
    simp
  | inr r =>
    rw [← Equiv.sum_comp finSumFinEquiv, Fintype.sum_sum_type]
    simp

lemma blockMat_mulVec_inr {p q : ℕ} (M : Matrix (Fin q) (Fin p) ℂ) (u : Fin q → ℂ) :
    (blockMat M).mulVec (fun k =>
      match finSumFinEquiv.symm k with
      | Sum.inl _ => 0
      | Sum.inr j => u j) = 0 := by
  ext k
  simp only [Matrix.mulVec, dotProduct, blockMat, Matrix.of_apply, Pi.zero_apply]
  apply Finset.sum_eq_zero
  intro x _
  cases finSumFinEquiv.symm k <;> cases finSumFinEquiv.symm x <;> simp

/-- A pair `(X₀, Y₀)` of `q × p` matrices is Kronecker-indecomposable. -/
def IsKronIndec {p q : ℕ} (X₀ Y₀ : Matrix (Fin q) (Fin p) ℂ) : Prop :=
  ∀ (EW : Matrix (Fin p) (Fin p) ℂ) (EU : Matrix (Fin q) (Fin q) ℂ),
    EW * EW = EW → EU * EU = EU → EU * X₀ = X₀ * EW → EU * Y₀ = Y₀ * EW →
    (EW = 0 ∧ EU = 0) ∨ (EW = 1 ∧ EU = 1)

/-- Standard nilpotent Jordan shift matrix `J_p(0)`: sends `e_j ↦ e_{j+1}` for `j + 1 < p`. -/
def shiftMat (p : ℕ) : Matrix (Fin p) (Fin p) ℂ :=
  Matrix.of fun i j => if i.val = j.val + 1 then 1 else 0

/-- Preinjective Kronecker model `I_m` (`p = m + 1`, `q = m`). -/
def kronIX (m : ℕ) : Matrix (Fin m) (Fin (m + 1)) ℂ :=
  Matrix.of fun r c => if c.val = r.val + 1 then 1 else 0

def kronIY (m : ℕ) : Matrix (Fin m) (Fin (m + 1)) ℂ :=
  Matrix.of fun r c => if c.val = r.val then 1 else 0

/-- Preprojective Kronecker model `P_m` (`p = m`, `q = m + 1`), transpose of `I_m`. -/
def kronPX (m : ℕ) : Matrix (Fin (m + 1)) (Fin m) ℂ := (kronIX m)ᵀ
def kronPY (m : ℕ) : Matrix (Fin (m + 1)) (Fin m) ℂ := (kronIY m)ᵀ

/-- Lower unitriangular matrices over `ℂ` are invertible. -/
lemma isUnit_of_lowerUnitriangular {m : ℕ} (H : Matrix (Fin m) (Fin m) ℂ)
    (hdiag : ∀ i : Fin m, H i i = 1) (hzero : ∀ i j : Fin m, i < j → H i j = 0) :
    IsUnit H := by
  rw [Matrix.isUnit_iff_isUnit_det, isUnit_iff_ne_zero]
  intro hdet
  obtain ⟨v, hvne, hv0⟩ := Matrix.exists_mulVec_eq_zero_iff.mpr hdet
  have hex : ∃ n : ℕ, ∃ h : n < m, v ⟨n, h⟩ ≠ 0 := by
    by_contra hall
    push Not at hall
    apply hvne
    ext i
    exact hall i.val i.isLt
  classical
  let k := Nat.find hex
  obtain ⟨hkm, hvk⟩ := Nat.find_spec hex
  have hprev : ∀ j : Fin m, j.val < k → v j = 0 := by
    intro j hj
    by_contra hne
    exact Nat.find_min hex hj ⟨j.isLt, hne⟩
  have hrow := congr_fun hv0 ⟨k, hkm⟩
  simp only [Matrix.mulVec, dotProduct, Pi.zero_apply] at hrow
  rw [Finset.sum_eq_single ⟨k, hkm⟩] at hrow
  · rw [hdiag ⟨k, hkm⟩, one_mul] at hrow
    exact hvk hrow
  · intro j _ hjne
    by_cases hlt : j.val < k
    · rw [hprev j hlt, mul_zero]
    · have hgt : (⟨k, hkm⟩ : Fin m) < j := by
        change k < j.val
        have : j.val ≠ k := fun h => hjne (Fin.ext h)
        omega
      rw [hzero ⟨k, hkm⟩ j hgt, zero_mul]
  · intro h; exact absurd (Finset.mem_univ _) h

/-- Fitting's lemma for a `p × p` matrix over `ℂ`: `ker(T^p)` and `range(T^p)` are
complementary. -/
lemma fitting_isCompl {p : ℕ} (T : Matrix (Fin p) (Fin p) ℂ) :
    IsCompl (LinearMap.ker (Matrix.toLin' (T ^ p)))
      (LinearMap.range (Matrix.toLin' (T ^ p))) := by
  let f : (Fin p → ℂ) →ₗ[ℂ] (Fin p → ℂ) := Matrix.toLin' T
  have hpow : ∀ n : ℕ, Matrix.toLin' (T ^ n) = f ^ n := by
    intro n
    induction n with
    | zero => simp [Matrix.toLin'_one]; rfl
    | succ n ih =>
      rw [pow_succ, Matrix.toLin'_mul, ih, pow_succ]
      rfl
  have hker_mono : ∀ n : ℕ, LinearMap.ker (f ^ n) ≤ LinearMap.ker (f ^ (n + 1)) := by
    intro n x hx
    rw [LinearMap.mem_ker] at hx ⊢
    rw [pow_succ', Module.End.mul_apply, hx, map_zero]
  have hstab : ∃ k : ℕ, k ≤ p ∧ LinearMap.ker (f ^ k) = LinearMap.ker (f ^ (k + 1)) := by
    by_contra hall
    push Not at hall
    have hlt : ∀ n : ℕ, n ≤ p + 1 → n ≤ Module.finrank ℂ (LinearMap.ker (f ^ n)) := by
      intro n hn
      induction n with
      | zero => omega
      | succ n ih =>
        have hlt_sub : LinearMap.ker (f ^ n) < LinearMap.ker (f ^ (n + 1)) :=
          lt_of_le_of_ne (hker_mono n) (hall n (by omega))
        have hfr := Submodule.finrank_lt_finrank_of_lt hlt_sub
        have := ih (by omega)
        omega
    have hbig := hlt (p + 1) (le_refl _)
    have hle : Module.finrank ℂ (LinearMap.ker (f ^ (p + 1))) ≤ p := by
      have := Submodule.finrank_le (LinearMap.ker (f ^ (p + 1)))
      simpa [Module.finrank_pi_fintype] using this
    omega
  obtain ⟨k, hkp, hk⟩ := hstab
  have hker_eq : ∀ n : ℕ, k ≤ n → LinearMap.ker (f ^ n) = LinearMap.ker (f ^ k) := by
    intro n hn
    obtain ⟨r, rfl⟩ := Nat.exists_eq_add_of_le hn
    clear hn
    induction r with
    | zero => simp
    | succ r ih =>
      apply le_antisymm
      · intro x hx
        rw [LinearMap.mem_ker] at hx
        have h1 : f x ∈ LinearMap.ker (f ^ (k + r)) := by
          rw [LinearMap.mem_ker]
          have hpow1 : f ^ (k + (r + 1)) = f ^ (k + r) * f := by
            rw [show k + (r + 1) = (k + r) + 1 by omega, pow_succ]
          rw [hpow1, Module.End.mul_apply] at hx
          exact hx
        rw [ih] at h1
        have h2 : x ∈ LinearMap.ker (f ^ (k + 1)) := by
          rw [LinearMap.mem_ker, pow_succ, Module.End.mul_apply]
          exact LinearMap.mem_ker.mp h1
        rw [← hk] at h2
        exact h2
      · rw [← ih]
        rw [show k + (r + 1) = (k + r) + 1 by omega]
        exact hker_mono (k + r)
  have hdisj : Disjoint (LinearMap.ker (f ^ p)) (LinearMap.range (f ^ p)) := by
    rw [Submodule.disjoint_def]
    rintro _ hx ⟨y, rfl⟩
    have hy : y ∈ LinearMap.ker (f ^ (p + p)) := by
      rw [LinearMap.mem_ker, pow_add, Module.End.mul_apply]
      exact LinearMap.mem_ker.mp hx
    rw [hker_eq (p + p) (by omega), ← hker_eq p hkp] at hy
    exact LinearMap.mem_ker.mp hy
  have hcodisj : Codisjoint (LinearMap.ker (f ^ p)) (LinearMap.range (f ^ p)) := by
    rw [codisjoint_iff]
    apply Submodule.eq_top_of_finrank_eq
    have hsum := Submodule.finrank_sup_add_finrank_inf_eq (LinearMap.ker (f ^ p))
      (LinearMap.range (f ^ p))
    have hinf : LinearMap.ker (f ^ p) ⊓ LinearMap.range (f ^ p) = ⊥ := hdisj.eq_bot
    rw [hinf, finrank_bot, add_zero] at hsum
    have hrk := LinearMap.finrank_range_add_finrank_ker (f ^ p)
    omega
  rw [hpow p]
  exact ⟨hdisj, hcodisj⟩

/-- Indecomposable nilpotent `p × p` matrix over `ℂ` is conjugate to `shiftMat p`. -/
lemma nilpotent_indec_conjugate_shift {p : ℕ} (hp : 0 < p) (N : Matrix (Fin p) (Fin p) ℂ)
    (hnil : N ^ p = 0)
    (hind : ∀ E : Matrix (Fin p) (Fin p) ℂ, E * E = E → E * N = N * E → E = 0 ∨ E = 1) :
    ∃ Q : (Fin p → ℂ) ≃ₗ[ℂ] (Fin p → ℂ),
      ∀ w : Fin p → ℂ, N.mulVec (Q w) = Q ((shiftMat p).mulVec w) := by
  classical
  have hex : ∃ m : ℕ, N ^ m = 0 := ⟨p, hnil⟩
  let m := Nat.find hex
  have hm0 : N ^ m = 0 := Nat.find_spec hex
  have hm_pos : 0 < m := by
    by_contra h0
    have hm_eq : m = 0 := by omega
    rw [hm_eq, pow_zero] at hm0
    have h1 := congr_fun (congr_fun hm0 ⟨0, hp⟩) ⟨0, hp⟩
    simp at h1
  have hm_pred_ne : N ^ (m - 1) ≠ 0 := Nat.find_min hex (by omega)
  have hexv : ∃ v : Fin p → ℂ, (N ^ (m - 1)).mulVec v ≠ 0 := by
    by_contra hall
    push Not at hall
    apply hm_pred_ne
    apply Matrix.ext_of_mulVec_single
    intro j
    rw [Matrix.zero_mulVec]
    exact hall (Pi.single j 1)
  obtain ⟨v, hv⟩ := hexv
  let b : Fin m → (Fin p → ℂ) := fun k => (N ^ k.val).mulVec v
  have hb_indep : LinearIndependent ℂ b := by
    rw [Fintype.linearIndependent_iff]
    intro c hc
    by_contra hne
    have hexk : ∃ n : ℕ, ∃ h : n < m, c ⟨n, h⟩ ≠ 0 := by
      by_contra hall; push Not at hall; apply hne; intro k; exact hall k.val k.isLt
    let k₀ := Nat.find hexk
    obtain ⟨hk₀m, hck₀⟩ := Nat.find_spec hexk
    have hprev : ∀ j : Fin m, j.val < k₀ → c j = 0 := fun j hj => by
      by_contra h; exact Nat.find_min hexk hj ⟨j.isLt, h⟩
    have hmul := congr_arg (N ^ (m - 1 - k₀)).mulVec hc
    rw [Matrix.mulVec_zero, Matrix.mulVec_sum] at hmul
    rw [Finset.sum_eq_single ⟨k₀, hk₀m⟩] at hmul
    · rw [Matrix.mulVec_smul] at hmul
      dsimp only [b] at hmul
      rw [Matrix.mulVec_mulVec, ← pow_add, show m - 1 - k₀ + k₀ = m - 1 by omega] at hmul
      exact hck₀ ((smul_eq_zero.mp hmul).resolve_right hv)
    · intro j _ hjne
      by_cases hlt : j.val < k₀
      · rw [hprev j hlt, zero_smul, Matrix.mulVec_zero]
      · have hge : m ≤ m - 1 - k₀ + j.val := by
          have : j.val ≠ k₀ := fun h => hjne (Fin.ext h)
          omega
        obtain ⟨r, hr⟩ := Nat.exists_eq_add_of_le hge
        rw [Matrix.mulVec_smul]
        dsimp only [b]
        rw [Matrix.mulVec_mulVec, ← pow_add, hr, pow_add, hm0, Matrix.zero_mul,
          Matrix.zero_mulVec, smul_zero]
    · intro h; exact absurd (Finset.mem_univ _) h
  let C : Submodule ℂ (Fin p → ℂ) := Submodule.span ℂ (Set.range b)
  let eC : (Fin m → ℂ) ≃ₗ[ℂ] C :=
    LinearEquiv.ofBijective
      (LinearMap.codRestrict C (Fintype.linearCombination ℂ b) fun f => by
        rw [Fintype.linearCombination_apply]
        exact Submodule.sum_mem _ fun k _ =>
          Submodule.smul_mem _ _ (Submodule.subset_span ⟨k, rfl⟩))
      ⟨fun f g hfg => by
        have h1 : (∑ k : Fin m, f k • b k) = ∑ k : Fin m, g k • b k := congr_arg Subtype.val hfg
        have hsub : (∑ k : Fin m, (f k - g k) • b k) = 0 := by
          simp only [sub_smul, Finset.sum_sub_distrib, h1, sub_self]
        ext k
        exact sub_eq_zero.mp (Fintype.linearIndependent_iff.mp hb_indep _ hsub k),
       fun ⟨x, hx⟩ => by
        rw [Submodule.mem_span_range_iff_exists_fun] at hx
        obtain ⟨f, rfl⟩ := hx
        exact ⟨f, rfl⟩⟩
  obtain ⟨D, hD⟩ := Submodule.exists_isCompl C
  let projC : (Fin p → ℂ) →ₗ[ℂ] C := Submodule.projectionOnto C D hD
  let evalLast : (Fin m → ℂ) →ₗ[ℂ] ℂ := LinearMap.proj ⟨m - 1, by omega⟩
  let ℓ : (Fin p → ℂ) →ₗ[ℂ] ℂ := evalLast.comp (eC.symm.toLinearMap.comp projC)
  have hℓb : ∀ k : Fin m, ℓ (b k) = if k.val = m - 1 then 1 else 0 := by
    intro k
    have hbk : b k ∈ C := Submodule.subset_span ⟨k, rfl⟩
    have hproj : projC (b k) = ⟨b k, hbk⟩ :=
      Submodule.projectionOnto_apply_left hD ⟨b k, hbk⟩
    have heC : eC (Pi.single k (1 : ℂ)) = ⟨b k, hbk⟩ := by
      ext1
      change (∑ i : Fin m, (Pi.single k (1 : ℂ) : Fin m → ℂ) i • b i) = b k
      rw [Finset.sum_eq_single k]
      · simp
      · intro i _ hik; rw [Pi.single_eq_of_ne hik, zero_smul]
      · intro h; exact absurd (Finset.mem_univ k) h
    change evalLast (eC.symm (projC (b k))) = _
    rw [hproj, ← heC, eC.symm_apply_apply]
    change (Pi.single k (1 : ℂ) : Fin m → ℂ) ⟨m - 1, by omega⟩ = _
    by_cases hk : k.val = m - 1
    · have : k = ⟨m - 1, by omega⟩ := Fin.ext hk
      rw [if_pos hk, this, Pi.single_eq_same]
    · have : (⟨m - 1, by omega⟩ : Fin m) ≠ k := fun h => hk (congr_arg Fin.val h).symm
      rw [Pi.single_eq_of_ne this, if_neg hk]
  let R : (Fin p → ℂ) →ₗ[ℂ] (Fin p → ℂ) :=
    { toFun := fun w => ∑ k : Fin m, ℓ ((N ^ (m - 1 - k.val)).mulVec w) • b k
      map_add' := fun w₁ w₂ => by
        simp [Matrix.mulVec_add, map_add, add_smul, Finset.sum_add_distrib]
      map_smul' := fun r w => by
        simp [Matrix.mulVec_smul, map_smul, mul_smul, Finset.smul_sum] }
  have hRb : ∀ j : Fin m, R (b j) = b j := by
    intro j
    change (∑ k : Fin m, ℓ ((N ^ (m - 1 - k.val)).mulVec ((N ^ j.val).mulVec v)) • b k) = b j
    rw [Finset.sum_eq_single j]
    · have hjlt := j.isLt
      rw [Matrix.mulVec_mulVec, ← pow_add, show m - 1 - j.val + j.val = m - 1 by omega]
      change ℓ (b ⟨m - 1, by omega⟩) • b j = b j
      rw [hℓb ⟨m - 1, by omega⟩, if_pos rfl, one_smul]
    · intro k _ hkj
      have hklt := k.isLt; have hjlt := j.isLt
      rw [Matrix.mulVec_mulVec, ← pow_add]
      by_cases hlt : k.val < j.val
      · have hge : m ≤ m - 1 - k.val + j.val := by omega
        obtain ⟨r, hr⟩ := Nat.exists_eq_add_of_le hge
        rw [hr, pow_add, hm0, Matrix.zero_mul, Matrix.zero_mulVec, map_zero, zero_smul]
      · have hlt2 : m - 1 - k.val + j.val < m - 1 := by
          have : k.val ≠ j.val := fun h => hkj (Fin.ext h)
          omega
        change ℓ (b ⟨m - 1 - k.val + j.val, by omega⟩) • b k = 0
        rw [hℓb ⟨m - 1 - k.val + j.val, by omega⟩, if_neg (by dsimp; omega), zero_smul]
    · intro h; exact absurd (Finset.mem_univ j) h
  have hRN : ∀ w : Fin p → ℂ, R (N.mulVec w) = N.mulVec (R w) := by
    intro w
    change (∑ k : Fin m, ℓ ((N ^ (m - 1 - k.val)).mulVec (N.mulVec w)) • b k) =
      N.mulVec (∑ j : Fin m, ℓ ((N ^ (m - 1 - j.val)).mulVec w) • b j)
    rw [Matrix.mulVec_sum]
    have hL : (∑ k : Fin m, ℓ ((N ^ (m - 1 - k.val)).mulVec (N.mulVec w)) • b k) =
        ∑ k : Fin m, if hk : 0 < k.val then
          ℓ ((N ^ (m - k.val)).mulVec w) • b k else 0 := by
      refine Finset.sum_congr rfl fun k _ => ?_
      have hklt := k.isLt
      rw [Matrix.mulVec_mulVec, ← pow_succ]
      by_cases hk : 0 < k.val
      · rw [dif_pos hk, show m - 1 - k.val + 1 = m - k.val by omega]
      · rw [dif_neg hk, show k.val = 0 by omega, show m - 1 - 0 + 1 = m by omega, hm0,
          Matrix.zero_mulVec, map_zero, zero_smul]
    have hR : (∑ j : Fin m, N.mulVec (ℓ ((N ^ (m - 1 - j.val)).mulVec w) • b j)) =
        ∑ j : Fin m, if hj : j.val + 1 < m then
          ℓ ((N ^ (m - 1 - j.val)).mulVec w) • b ⟨j.val + 1, hj⟩ else 0 := by
      refine Finset.sum_congr rfl fun j _ => ?_
      have hjlt := j.isLt
      rw [Matrix.mulVec_smul]
      dsimp only [b]
      rw [Matrix.mulVec_mulVec, ← pow_succ']
      by_cases hj : j.val + 1 < m
      · rw [dif_pos hj]
      · rw [dif_neg hj, show j.val + 1 = m by omega, hm0, Matrix.zero_mulVec, smul_zero]
    rw [hL, hR]
    let f : ℕ → (Fin p → ℂ) := fun t =>
      if ht : t < m then
        if ht0 : 0 < t then ℓ ((N ^ (m - t)).mulVec w) • b ⟨t, ht⟩ else 0
      else 0
    have h1 : (∑ k : Fin m, if hk : 0 < k.val then
        ℓ ((N ^ (m - k.val)).mulVec w) • b k else 0) = ∑ t ∈ Finset.range m, f t := by
      rw [← Fin.sum_univ_eq_sum_range]
      refine Finset.sum_congr rfl fun k _ => ?_
      simp [f, k.isLt]
    have h2 : (∑ j : Fin m, if hj : j.val + 1 < m then
        ℓ ((N ^ (m - 1 - j.val)).mulVec w) • b ⟨j.val + 1, hj⟩ else 0) =
        ∑ t ∈ Finset.range m, f (t + 1) := by
      rw [← Fin.sum_univ_eq_sum_range]
      refine Finset.sum_congr rfl fun j _ => ?_
      have hjlt := j.isLt
      dsimp only [f]
      by_cases hj : j.val + 1 < m
      · rw [dif_pos hj, dif_pos hj, dif_pos (Nat.succ_pos _),
          show m - 1 - j.val = m - (j.val + 1) by omega]
      · rw [dif_neg hj, dif_neg hj]
    rw [h1, h2]
    have hshift := Finset.sum_range_succ' f m
    have hf0 : f 0 = 0 := by simp [f]
    have hfm : f m = 0 := by simp [f]
    have hshift2 := Finset.sum_range_succ f m
    rw [hfm, add_zero] at hshift2
    rw [hf0, add_zero] at hshift
    rw [← hshift2, hshift]
  let E : Matrix (Fin p) (Fin p) ℂ := LinearMap.toMatrix' R
  have hE_mv : ∀ w, E.mulVec w = R w := fun w => LinearMap.toMatrix'_mulVec R w
  have hEE : E * E = E := by
    apply Matrix.ext_of_mulVec_single
    intro j
    rw [← Matrix.mulVec_mulVec, hE_mv, hE_mv]
    change R (∑ k : Fin m, ℓ ((N ^ (m - 1 - k.val)).mulVec (Pi.single j 1)) • b k) = _
    rw [map_sum]
    refine Finset.sum_congr rfl fun k _ => ?_
    rw [map_smul, hRb k]
  have hEN : E * N = N * E := by
    apply Matrix.ext_of_mulVec_single
    intro j
    rw [← Matrix.mulVec_mulVec, ← Matrix.mulVec_mulVec, hE_mv, hE_mv, hRN]
  have hEne0 : E ≠ 0 := by
    intro h0
    have h1 := congr_arg (fun M : Matrix (Fin p) (Fin p) ℂ => M.mulVec (b ⟨m - 1, by omega⟩)) h0
    rw [hE_mv, hRb, Matrix.zero_mulVec] at h1
    exact hv h1
  have hE1 : E = 1 := (hind E hEE hEN).resolve_left hEne0
  have hCtop : C = ⊤ := by
    rw [eq_top_iff]
    intro w _
    have hRw : R w = w := by rw [← hE_mv, hE1, Matrix.one_mulVec]
    rw [← hRw]
    change (∑ k : Fin m, ℓ ((N ^ (m - 1 - k.val)).mulVec w) • b k) ∈ C
    exact Submodule.sum_mem C fun k _ =>
      Submodule.smul_mem C _ (Submodule.subset_span ⟨k, rfl⟩)
  let Q0 : (Fin m → ℂ) ≃ₗ[ℂ] (Fin p → ℂ) :=
    eC.trans ((LinearEquiv.ofEq C ⊤ hCtop).trans Submodule.topEquiv)
  have hmp : m = p := by
    have h1 := LinearEquiv.finrank_eq Q0
    simpa [Module.finrank_pi_fintype] using h1
  let Q : (Fin p → ℂ) ≃ₗ[ℂ] (Fin p → ℂ) :=
    (LinearEquiv.funCongrLeft ℂ ℂ (finCongr hmp)).trans Q0
  refine ⟨Q, fun w => ?_⟩
  have hQ : ∀ x : Fin p → ℂ, Q x = ∑ k : Fin p, x k • b (finCongr hmp.symm k) := fun x => by
    change Q0 (fun i : Fin m => x (finCongr hmp i)) = _
    have hQ0 : ∀ y : Fin m → ℂ, Q0 y = ∑ i : Fin m, y i • b i := fun y => by
      change (∑ i : Fin m, y i • b i) = _
      rfl
    rw [hQ0]
    rw [← Equiv.sum_comp (finCongr hmp.symm)]
    refine Finset.sum_congr rfl fun k _ => ?_
    simp
  rw [hQ, hQ, Matrix.mulVec_sum]
  have hshift_mv : ∀ (x : Fin p → ℂ) (k : Fin p),
      (shiftMat p).mulVec x k = if hk : 0 < k.val then x ⟨k.val - 1, by omega⟩ else 0 := by
    intro x k
    have hklt := k.isLt
    simp only [Matrix.mulVec, dotProduct, shiftMat, Matrix.of_apply]
    by_cases hk : 0 < k.val
    · rw [dif_pos hk, Finset.sum_eq_single ⟨k.val - 1, by omega⟩]
      · rw [if_pos (by dsimp; omega), one_mul]
      · intro j _ hjne
        rw [if_neg (fun h => hjne (Fin.ext (by dsimp at h ⊢; omega))), zero_mul]
      · intro h; exact absurd (Finset.mem_univ _) h
    · rw [dif_neg hk]
      apply Finset.sum_eq_zero
      intro j _
      rw [if_neg (by omega), zero_mul]
  simp_rw [hshift_mv]
  have hL : (∑ k : Fin p, N.mulVec (w k • b (finCongr hmp.symm k))) =
      ∑ j : Fin p, if hj : j.val + 1 < p then
        w j • b (finCongr hmp.symm ⟨j.val + 1, hj⟩) else 0 := by
    refine Finset.sum_congr rfl fun j _ => ?_
    have hjlt := j.isLt
    rw [Matrix.mulVec_smul]
    dsimp only [b]
    rw [Matrix.mulVec_mulVec, ← pow_succ']
    by_cases hj : j.val + 1 < p
    · rw [dif_pos hj]; simp
    · rw [dif_neg hj]
      have hj_eq : (finCongr hmp.symm j).val + 1 = m := by simp; omega
      rw [hj_eq, hm0, Matrix.zero_mulVec, smul_zero]
  rw [hL]
  let g : ℕ → (Fin p → ℂ) := fun t =>
    if ht : t < p then
      if ht0 : 0 < t then w ⟨t - 1, by omega⟩ • b (finCongr hmp.symm ⟨t, ht⟩) else 0
    else 0
  have h1 : (∑ j : Fin p, if hj : j.val + 1 < p then
        w j • b (finCongr hmp.symm ⟨j.val + 1, hj⟩) else 0) =
      ∑ t ∈ Finset.range p, g (t + 1) := by
    rw [← Fin.sum_univ_eq_sum_range]
    refine Finset.sum_congr rfl fun j _ => ?_
    dsimp only [g]
    by_cases hj : j.val + 1 < p
    · rw [dif_pos hj, dif_pos hj, dif_pos (Nat.succ_pos _)]
      congr 2
    · rw [dif_neg hj, dif_neg hj]
  have h2 : (∑ k : Fin p, (if hk : 0 < k.val then w ⟨k.val - 1, by omega⟩ else 0) •
        b (finCongr hmp.symm k)) =
      ∑ t ∈ Finset.range p, g t := by
    rw [← Fin.sum_univ_eq_sum_range]
    refine Finset.sum_congr rfl fun k _ => ?_
    dsimp only [g]
    rw [dif_pos k.isLt]
    by_cases hk : 0 < k.val
    · rw [dif_pos hk, dif_pos hk]
    · rw [dif_neg hk, dif_neg hk, zero_smul]
  rw [h1, h2]
  have hshift := Finset.sum_range_succ' g p
  have hg0 : g 0 = 0 := by simp [g]
  have hgm : g p = 0 := by simp [g]
  have hshift2 := Finset.sum_range_succ g p
  rw [hgm, add_zero] at hshift2
  rw [hg0, add_zero] at hshift
  rw [← hshift2, hshift]

private lemma geom_series_left {p n : ℕ} (M : Matrix (Fin p) (Fin p) ℂ) :
    (1 - M) * ∑ k ∈ Finset.range n, M ^ k = 1 - M ^ n := by
  induction n with
  | zero => simp
  | succ k ih =>
    rw [Finset.sum_range_succ, mul_add, ih, sub_mul, Matrix.one_mul, ← pow_succ']
    abel

private lemma geom_series_right {p n : ℕ} (M : Matrix (Fin p) (Fin p) ℂ) :
    (∑ k ∈ Finset.range n, M ^ k) * (1 - M) = 1 - M ^ n := by
  induction n with
  | zero => simp
  | succ k ih =>
    rw [Finset.sum_range_succ, add_mul, ih, mul_sub, Matrix.mul_one, ← pow_succ]
    abel

/-- Regular case of Kronecker's classification: if `p = q > 0` and some `a • X₀ + b • Y₀` is
invertible, then `(X₀, Y₀)` is equivalent to `(λ • 1 + J_p(0), 1)` or `(1, J_p(0))`. -/
lemma kronecker_regular_case {p : ℕ} (hp : 0 < p) (X₀ Y₀ : Matrix (Fin p) (Fin p) ℂ)
    (hind : IsKronIndec X₀ Y₀)
    (hreg : ∃ a b : ℂ, IsUnit (a • X₀ + b • Y₀)) :
    (∃ (lam : ℂ) (QW QU : (Fin p → ℂ) ≃ₗ[ℂ] (Fin p → ℂ)),
      (∀ w, X₀.mulVec (QW w) = QU ((lam • (1 : Matrix (Fin p) (Fin p) ℂ) + shiftMat p).mulVec w)) ∧
      (∀ w, Y₀.mulVec (QW w) = QU w)) ∨
    (∃ (QW QU : (Fin p → ℂ) ≃ₗ[ℂ] (Fin p → ℂ)),
      (∀ w, X₀.mulVec (QW w) = QU w) ∧
      (∀ w, Y₀.mulVec (QW w) = QU ((shiftMat p).mulVec w))) := by
  have hfit_nil : ∀ (Z : Matrix (Fin p) (Fin p) ℂ) (T : Matrix (Fin p) (Fin p) ℂ),
      IsUnit Z →
      (∀ E : Matrix (Fin p) (Fin p) ℂ, E * T = T * E →
        Z * E * (Z.det⁻¹ • Z.adjugate) * X₀ = X₀ * E ∧
        Z * E * (Z.det⁻¹ • Z.adjugate) * Y₀ = Y₀ * E) →
      LinearMap.ker (Matrix.toLin' T) ≠ ⊥ → T ^ p = 0 := by
    intro Z T hZ hcomm hker_ne
    have hcomp := fitting_isCompl T
    let proj : (Fin p → ℂ) →ₗ[ℂ] LinearMap.ker (Matrix.toLin' (T ^ p)) :=
      Submodule.projectionOnto _ _ hcomp
    let eLin : (Fin p → ℂ) →ₗ[ℂ] (Fin p → ℂ) :=
      (LinearMap.ker (Matrix.toLin' (T ^ p))).subtype.comp proj
    let E : Matrix (Fin p) (Fin p) ℂ := LinearMap.toMatrix' eLin
    have hE_mv : ∀ w, E.mulVec w = eLin w := fun w => LinearMap.toMatrix'_mulVec eLin w
    have hEE : E * E = E := by
      apply Matrix.ext_of_mulVec_single; intro j
      rw [← Matrix.mulVec_mulVec, hE_mv, hE_mv]
      exact congr_arg Subtype.val
        (Submodule.projectionOnto_apply_left hcomp (proj (Pi.single j (1 : ℂ))))
    have hET : E * T = T * E := by
      apply Matrix.ext_of_mulVec_single; intro j
      rw [← Matrix.mulVec_mulVec, ← Matrix.mulVec_mulVec, hE_mv, hE_mv]
      let x : Fin p → ℂ := Pi.single j (1 : ℂ)
      let x₁ : (Fin p → ℂ) := eLin x
      let x₂ : (Fin p → ℂ) := x - x₁
      have hx₁_mem : x₁ ∈ LinearMap.ker (Matrix.toLin' (T ^ p)) := (proj x).2
      have hx₂_mem : x₂ ∈ LinearMap.range (Matrix.toLin' (T ^ p)) := by
        have htop : x ∈ LinearMap.ker (Matrix.toLin' (T ^ p)) ⊔
            LinearMap.range (Matrix.toLin' (T ^ p)) := by
          rw [hcomp.codisjoint.eq_top]; trivial
        rw [Submodule.mem_sup] at htop
        rcases htop with ⟨k, hk, r, hr, hkr⟩
        have hek : eLin k = k :=
          congr_arg Subtype.val (Submodule.projectionOnto_apply_left hcomp ⟨k, hk⟩)
        have her : eLin r = 0 :=
          congr_arg Subtype.val (Submodule.projectionOnto_apply_right hcomp ⟨r, hr⟩)
        have hx2_eq : x₂ = r := by
          change x - eLin x = r
          rw [← hkr, map_add, hek, her, add_zero, add_sub_cancel_left]
        rw [hx2_eq]; exact hr
      have hTx₁ : T.mulVec x₁ ∈ LinearMap.ker (Matrix.toLin' (T ^ p)) := by
        rw [LinearMap.mem_ker, Matrix.toLin'_apply, Matrix.mulVec_mulVec, ← pow_succ, pow_succ',
          ← Matrix.mulVec_mulVec]
        have := LinearMap.mem_ker.mp hx₁_mem
        rw [Matrix.toLin'_apply] at this
        rw [this, Matrix.mulVec_zero]
      have hTx₂ : T.mulVec x₂ ∈ LinearMap.range (Matrix.toLin' (T ^ p)) := by
        rcases hx₂_mem with ⟨y, hy⟩
        refine ⟨T.mulVec y, ?_⟩
        rw [Matrix.toLin'_apply] at hy ⊢
        rw [← hy, Matrix.mulVec_mulVec, Matrix.mulVec_mulVec, ← pow_succ, pow_succ']
      have hsplit : T.mulVec x = T.mulVec x₁ + T.mulVec x₂ := by
        have : x = x₁ + x₂ := by simp [x₂]
        rw [this, Matrix.mulVec_add]
      rw [hsplit, map_add]
      have h1 : eLin (T.mulVec x₁) = T.mulVec x₁ :=
        congr_arg Subtype.val (Submodule.projectionOnto_apply_left hcomp ⟨_, hTx₁⟩)
      have h2 : eLin (T.mulVec x₂) = 0 :=
        congr_arg Subtype.val (Submodule.projectionOnto_apply_right hcomp ⟨_, hTx₂⟩)
      rw [h1, h2, add_zero]
    have hZdet : Z.det ≠ 0 := (Matrix.isUnit_iff_isUnit_det Z).mp hZ |>.ne_zero
    let Zi : Matrix (Fin p) (Fin p) ℂ := Z.det⁻¹ • Z.adjugate
    have hZZi : Z * Zi = 1 := by
      simp [Zi, Matrix.mul_adjugate, hZdet]
    have hZiZ : Zi * Z = 1 := by
      simp [Zi, Matrix.adjugate_mul, hZdet]
    let EU : Matrix (Fin p) (Fin p) ℂ := Z * E * Zi
    have hEUEU : EU * EU = EU := by
      calc EU * EU = Z * E * (Zi * Z) * E * Zi := by simp [EU, Matrix.mul_assoc]
        _ = Z * (E * E) * Zi := by rw [hZiZ]; simp [Matrix.mul_assoc]
        _ = EU := by rw [hEE]
    obtain ⟨hEX, hEY⟩ := hcomm E hET
    have hEne0 : E ≠ 0 := by
      intro h0
      apply hker_ne
      rw [Submodule.eq_bot_iff]
      intro w hw
      have hwp : w ∈ LinearMap.ker (Matrix.toLin' (T ^ p)) := by
        rw [LinearMap.mem_ker, Matrix.toLin'_apply] at hw ⊢
        have hTp : T ^ p = T ^ (p - 1) * T := by
          rw [← pow_succ, Nat.sub_add_cancel hp]
        rw [hTp, ← Matrix.mulVec_mulVec, hw, Matrix.mulVec_zero]
      have hew : eLin w = w :=
        congr_arg Subtype.val (Submodule.projectionOnto_apply_left hcomp ⟨w, hwp⟩)
      have := congr_arg (fun M : Matrix (Fin p) (Fin p) ℂ => M.mulVec w) h0
      rw [hE_mv, hew, Matrix.zero_mulVec] at this
      exact this
    have hE1 : E = 1 := ((hind E EU hEE hEUEU hEX hEY).resolve_left (fun h => hEne0 h.1)).1
    apply Matrix.ext_of_mulVec_single; intro j
    rw [Matrix.zero_mulVec]
    have h1 : eLin (Pi.single j 1) = Pi.single j 1 := by
      rw [← hE_mv, hE1, Matrix.one_mulVec]
    have hmem : Pi.single j (1 : ℂ) ∈ LinearMap.ker (Matrix.toLin' (T ^ p)) := by
      rw [← h1]; exact (proj (Pi.single j 1)).2
    exact LinearMap.mem_ker.mp hmem
  by_cases hY : IsUnit Y₀
  · left
    have hYdet : Y₀.det ≠ 0 := (Matrix.isUnit_iff_isUnit_det Y₀).mp hY |>.ne_zero
    let Yi : Matrix (Fin p) (Fin p) ℂ := Y₀.det⁻¹ • Y₀.adjugate
    have hYYi : Y₀ * Yi = 1 := by simp [Yi, Matrix.mul_adjugate, hYdet]
    have hYiY : Yi * Y₀ = 1 := by simp [Yi, Matrix.adjugate_mul, hYdet]
    let T : Matrix (Fin p) (Fin p) ℂ := Yi * X₀
    have : Nontrivial (Fin p → ℂ) :=
      ⟨⟨Pi.single ⟨0, hp⟩ 1, 0, fun h => by
        have := congr_fun h ⟨0, hp⟩; simp at this⟩⟩
    obtain ⟨lam, hlam⟩ := Module.End.exists_eigenvalue (Matrix.toLin' T)
    let N : Matrix (Fin p) (Fin p) ℂ := T - lam • 1
    have hkerN : LinearMap.ker (Matrix.toLin' N) ≠ ⊥ := by
      obtain ⟨v, hv⟩ := hlam.exists_hasEigenvector
      intro hbot
      apply hv.2
      have h1 : T.mulVec v = lam • v := Module.End.mem_eigenspace_iff.mp hv.1
      have hmem : v ∈ LinearMap.ker (Matrix.toLin' N) := by
        rw [LinearMap.mem_ker, Matrix.toLin'_apply]
        simp only [N, Matrix.sub_mulVec, Matrix.smul_mulVec, Matrix.one_mulVec, h1, sub_self]
      rw [hbot] at hmem
      exact hmem
    have hcommN : ∀ E : Matrix (Fin p) (Fin p) ℂ, E * N = N * E →
        Y₀ * E * Yi * X₀ = X₀ * E ∧ Y₀ * E * Yi * Y₀ = Y₀ * E := by
      intro E hEN
      have hET : E * T = T * E := by
        have : E * (T - lam • 1) = (T - lam • 1) * E := hEN
        simp only [mul_sub, sub_mul, Matrix.mul_smul, Matrix.smul_mul, Matrix.mul_one,
          Matrix.one_mul] at this
        exact sub_left_inj.mp this
      refine ⟨?_, ?_⟩
      · calc Y₀ * E * Yi * X₀ = Y₀ * (E * T) := by simp [T, Matrix.mul_assoc]
          _ = Y₀ * (T * E) := by rw [hET]
          _ = (Y₀ * Yi) * X₀ * E := by simp [T, Matrix.mul_assoc]
          _ = X₀ * E := by rw [hYYi, Matrix.one_mul]
      · calc Y₀ * E * Yi * Y₀ = Y₀ * E * (Yi * Y₀) := by simp [Matrix.mul_assoc]
          _ = Y₀ * E := by rw [hYiY, Matrix.mul_one]
    have hNnil : N ^ p = 0 := hfit_nil Y₀ N hY hcommN hkerN
    have hNind : ∀ E : Matrix (Fin p) (Fin p) ℂ, E * E = E → E * N = N * E → E = 0 ∨ E = 1 := by
      intro E hEE hEN
      obtain ⟨hEX, hEY⟩ := hcommN E hEN
      have hEUEU : (Y₀ * E * Yi) * (Y₀ * E * Yi) = Y₀ * E * Yi := by
        calc (Y₀ * E * Yi) * (Y₀ * E * Yi) = Y₀ * E * (Yi * Y₀) * E * Yi := by
              simp [Matrix.mul_assoc]
          _ = Y₀ * (E * E) * Yi := by rw [hYiY]; simp [Matrix.mul_assoc]
          _ = Y₀ * E * Yi := by rw [hEE]
      rcases hind E (Y₀ * E * Yi) hEE hEUEU hEX hEY with h | h
      · exact Or.inl h.1
      · exact Or.inr h.1
    obtain ⟨QW, hQW⟩ := nilpotent_indec_conjugate_shift hp N hNnil hNind
    let Yeq : (Fin p → ℂ) ≃ₗ[ℂ] (Fin p → ℂ) :=
      LinearEquiv.ofLinearMap (Matrix.toLin' Y₀) (Matrix.toLin' Yi)
        (LinearMap.ext fun x => by
          simp only [LinearMap.comp_apply, LinearMap.id_apply, Matrix.toLin'_apply,
            Matrix.mulVec_mulVec, hYYi, Matrix.one_mulVec])
        (LinearMap.ext fun x => by
          simp only [LinearMap.comp_apply, LinearMap.id_apply, Matrix.toLin'_apply,
            Matrix.mulVec_mulVec, hYiY, Matrix.one_mulVec])
    refine ⟨lam, QW, QW.trans Yeq, ?_, ?_⟩
    · intro w
      have h1 : N.mulVec (QW w) = QW ((shiftMat p).mulVec w) := hQW w
      have hT : T.mulVec (QW w) =
          QW ((lam • (1 : Matrix (Fin p) (Fin p) ℂ) + shiftMat p).mulVec w) := by
        rw [Matrix.add_mulVec, Matrix.smul_mulVec, Matrix.one_mulVec, map_add, map_smul, ← h1]
        simp [N, Matrix.sub_mulVec, Matrix.smul_mulVec]
      change X₀.mulVec (QW w) = Y₀.mulVec (QW ((lam • 1 + shiftMat p).mulVec w))
      rw [← hT, Matrix.mulVec_mulVec]
      have : Y₀ * T = X₀ := by simp [T, ← Matrix.mul_assoc, hYYi]
      rw [this]
    · intro w; rfl
  · right
    rcases hreg with ⟨a, b, hZ⟩
    let Z : Matrix (Fin p) (Fin p) ℂ := a • X₀ + b • Y₀
    have ha : a ≠ 0 := by
      intro ha0
      rw [ha0, zero_smul, zero_add] at hZ
      have hb : b ≠ 0 := by
        intro hb0; rw [hb0, zero_smul] at hZ
        have := (Matrix.isUnit_iff_isUnit_det (0 : Matrix (Fin p) (Fin p) ℂ)).mp hZ
        have : Nonempty (Fin p) := ⟨⟨0, hp⟩⟩
        rw [Matrix.det_zero] at ‹IsUnit (0 : Matrix (Fin p) (Fin p) ℂ).det›
        exact not_isUnit_zero ‹IsUnit (0 : ℂ)›
      apply hY
      have h1 : Y₀ = b⁻¹ • (b • Y₀) := by rw [smul_smul, inv_mul_cancel₀ hb, one_smul]
      rw [h1]
      exact (Matrix.isUnit_iff_isUnit_det _).mpr (by
        rw [Matrix.det_smul, isUnit_iff_ne_zero]
        exact mul_ne_zero (pow_ne_zero _ (inv_ne_zero hb))
          ((Matrix.isUnit_iff_isUnit_det _).mp hZ).ne_zero)
    have hZdet : Z.det ≠ 0 := (Matrix.isUnit_iff_isUnit_det Z).mp hZ |>.ne_zero
    let Zi : Matrix (Fin p) (Fin p) ℂ := Z.det⁻¹ • Z.adjugate
    have hZZi : Z * Zi = 1 := by simp [Zi, Matrix.mul_adjugate, hZdet]
    have hZiZ : Zi * Z = 1 := by simp [Zi, Matrix.adjugate_mul, hZdet]
    let S : Matrix (Fin p) (Fin p) ℂ := Zi * Y₀
    have hkerS : LinearMap.ker (Matrix.toLin' S) ≠ ⊥ := by
      have hYdet0 : Y₀.det = 0 := by
        by_contra hne; exact hY ((Matrix.isUnit_iff_isUnit_det Y₀).mpr (isUnit_iff_ne_zero.mpr hne))
      obtain ⟨v, hvne, hv0⟩ := Matrix.exists_mulVec_eq_zero_iff.mpr hYdet0
      intro hbot
      apply hvne
      have hmem : v ∈ LinearMap.ker (Matrix.toLin' S) := by
        rw [LinearMap.mem_ker, Matrix.toLin'_apply, ← Matrix.mulVec_mulVec, hv0, Matrix.mulVec_zero]
      rw [hbot] at hmem
      exact hmem
    have hcommS : ∀ E : Matrix (Fin p) (Fin p) ℂ, E * S = S * E →
        Z * E * Zi * X₀ = X₀ * E ∧ Z * E * Zi * Y₀ = Y₀ * E := by
      intro E hES
      have hYeq : Z * E * Zi * Y₀ = Y₀ * E := by
        calc Z * E * Zi * Y₀ = Z * (E * S) := by simp [S, Matrix.mul_assoc]
          _ = Z * (S * E) := by rw [hES]
          _ = (Z * Zi) * Y₀ * E := by simp [S, Matrix.mul_assoc]
          _ = Y₀ * E := by rw [hZZi, Matrix.one_mul]
      have hZeq : Z * E * Zi * Z = Z * E := by
        calc Z * E * Zi * Z = Z * E * (Zi * Z) := by simp [Matrix.mul_assoc]
          _ = Z * E := by rw [hZiZ, Matrix.mul_one]
      have hXeq : Z * E * Zi * X₀ = X₀ * E := by
        have h1 : a • (Z * E * Zi * X₀) + b • (Z * E * Zi * Y₀) = a • (X₀ * E) + b • (Y₀ * E) := by
          have : Z * E * Zi * (a • X₀ + b • Y₀) = (a • X₀ + b • Y₀) * E := hZeq
          simpa [mul_add, add_mul, Matrix.mul_smul, Matrix.smul_mul] using this
        rw [hYeq] at h1
        have h2 : a • (Z * E * Zi * X₀) = a • (X₀ * E) := add_right_cancel h1
        have h3 := congr_arg (a⁻¹ • ·) h2
        simpa [smul_smul, inv_mul_cancel₀ ha] using h3
      exact ⟨hXeq, hYeq⟩
    have hSnil : S ^ p = 0 := hfit_nil Z S hZ hcommS hkerS
    have hXunit : IsUnit X₀ := by
      have h1 : Zi * X₀ = a⁻¹ • (1 - b • S) := by
        have h2 : a • (Zi * X₀) + b • S = 1 := by
          calc a • (Zi * X₀) + b • S = Zi * (a • X₀ + b • Y₀) := by
                simp [S, mul_add]
            _ = 1 := hZiZ
        have h3 : a • (Zi * X₀) = 1 - b • S := eq_sub_of_add_eq h2
        have h4 := congr_arg (a⁻¹ • ·) h3
        simpa [smul_smul, inv_mul_cancel₀ ha] using h4
      let Inv1 : Matrix (Fin p) (Fin p) ℂ := ∑ k ∈ Finset.range p, (b • S) ^ k
      have hInv1 : (1 - b • S) * Inv1 = 1 := by
        rw [geom_series_left, smul_pow, hSnil, smul_zero, sub_zero]
      have hInv1_right : Inv1 * (1 - b • S) = 1 := by
        rw [geom_series_right, smul_pow, hSnil, smul_zero, sub_zero]
      have hZiX : IsUnit (Zi * X₀) := by
        rw [h1]
        refine ⟨⟨a⁻¹ • (1 - b • S), a • Inv1, ?_, ?_⟩, rfl⟩
        · rw [Matrix.smul_mul, Matrix.mul_smul, smul_smul, inv_mul_cancel₀ ha, one_smul, hInv1]
        · rw [Matrix.smul_mul, Matrix.mul_smul, smul_smul, mul_inv_cancel₀ ha, one_smul,
            hInv1_right]
      have hXeq : X₀ = Z * (Zi * X₀) := by rw [← Matrix.mul_assoc, hZZi, Matrix.one_mul]
      rw [hXeq]
      exact hZ.mul hZiX
    have hXdet : X₀.det ≠ 0 := (Matrix.isUnit_iff_isUnit_det X₀).mp hXunit |>.ne_zero
    let Xi : Matrix (Fin p) (Fin p) ℂ := X₀.det⁻¹ • X₀.adjugate
    have hXXi : X₀ * Xi = 1 := by simp [Xi, Matrix.mul_adjugate, hXdet]
    have hXiX : Xi * X₀ = 1 := by simp [Xi, Matrix.adjugate_mul, hXdet]
    let N : Matrix (Fin p) (Fin p) ℂ := Xi * Y₀
    have hkerN : LinearMap.ker (Matrix.toLin' N) ≠ ⊥ := by
      have hYdet0 : Y₀.det = 0 := by
        by_contra hne; exact hY ((Matrix.isUnit_iff_isUnit_det Y₀).mpr (isUnit_iff_ne_zero.mpr hne))
      obtain ⟨v, hvne, hv0⟩ := Matrix.exists_mulVec_eq_zero_iff.mpr hYdet0
      intro hbot
      apply hvne
      have hmem : v ∈ LinearMap.ker (Matrix.toLin' N) := by
        rw [LinearMap.mem_ker, Matrix.toLin'_apply, ← Matrix.mulVec_mulVec, hv0, Matrix.mulVec_zero]
      rw [hbot] at hmem
      exact hmem
    have hcommN : ∀ E : Matrix (Fin p) (Fin p) ℂ, E * N = N * E →
        X₀ * E * Xi * X₀ = X₀ * E ∧ X₀ * E * Xi * Y₀ = Y₀ * E := by
      intro E hEN
      refine ⟨?_, ?_⟩
      · calc X₀ * E * Xi * X₀ = X₀ * E * (Xi * X₀) := by simp [Matrix.mul_assoc]
          _ = X₀ * E := by rw [hXiX, Matrix.mul_one]
      · calc X₀ * E * Xi * Y₀ = X₀ * (E * N) := by simp [N, Matrix.mul_assoc]
          _ = X₀ * (N * E) := by rw [hEN]
          _ = (X₀ * Xi) * Y₀ * E := by simp [N, Matrix.mul_assoc]
          _ = Y₀ * E := by rw [hXXi, Matrix.one_mul]
    have hNnil : N ^ p = 0 := hfit_nil X₀ N hXunit hcommN hkerN
    have hNind : ∀ E : Matrix (Fin p) (Fin p) ℂ, E * E = E → E * N = N * E → E = 0 ∨ E = 1 := by
      intro E hEE hEN
      obtain ⟨hEX, hEY⟩ := hcommN E hEN
      have hEUEU : (X₀ * E * Xi) * (X₀ * E * Xi) = X₀ * E * Xi := by
        calc (X₀ * E * Xi) * (X₀ * E * Xi) = X₀ * E * (Xi * X₀) * E * Xi := by
              simp [Matrix.mul_assoc]
          _ = X₀ * (E * E) * Xi := by rw [hXiX]; simp [Matrix.mul_assoc]
          _ = X₀ * E * Xi := by rw [hEE]
      rcases hind E (X₀ * E * Xi) hEE hEUEU hEX hEY with h | h
      · exact Or.inl h.1
      · exact Or.inr h.1
    obtain ⟨QW, hQW⟩ := nilpotent_indec_conjugate_shift hp N hNnil hNind
    let Xeq : (Fin p → ℂ) ≃ₗ[ℂ] (Fin p → ℂ) :=
      LinearEquiv.ofLinearMap (Matrix.toLin' X₀) (Matrix.toLin' Xi)
        (LinearMap.ext fun x => by
          simp only [LinearMap.comp_apply, LinearMap.id_apply, Matrix.toLin'_apply,
            Matrix.mulVec_mulVec, hXXi, Matrix.one_mulVec])
        (LinearMap.ext fun x => by
          simp only [LinearMap.comp_apply, LinearMap.id_apply, Matrix.toLin'_apply,
            Matrix.mulVec_mulVec, hXiX, Matrix.one_mulVec])
    refine ⟨QW, QW.trans Xeq, ?_, ?_⟩
    · intro w; rfl
    · intro w
      change Y₀.mulVec (QW w) = X₀.mulVec (QW ((shiftMat p).mulVec w))
      rw [← hQW w, Matrix.mulVec_mulVec]
      have : X₀ * N = Y₀ := by simp [N, ← Matrix.mul_assoc, hXXi]
      rw [this]

/-- Existence of a polynomial kernel chain for a singular Kronecker pencil with `p ≥ q`. -/
lemma exists_kron_chain {p q : ℕ} (hq : 0 < q) (X₀ Y₀ : Matrix (Fin q) (Fin p) ℂ)
    (hsing : q < p ∨ ∃ h : q = p, ∀ t : ℂ,
      ((h ▸ X₀ : Matrix (Fin p) (Fin p) ℂ) - t • (h ▸ Y₀ : Matrix (Fin p) (Fin p) ℂ)).det = 0) :
    ∃ (m : ℕ) (v : Fin (m + 1) → (Fin p → ℂ)),
      v ⟨m, Nat.lt_succ_self m⟩ ≠ 0 ∧
      X₀.mulVec (v 0) = 0 ∧
      (∀ j : Fin m, X₀.mulVec (v j.succ) = Y₀.mulVec (v j.castSucc)) ∧
      Y₀.mulVec (v ⟨m, Nat.lt_succ_self m⟩) = 0 := by
  have hpoly : ∃ (N : ℕ) (v : Fin (N + 1) → (Fin p → ℂ)),
      v ≠ 0 ∧ X₀.mulVec (v 0) = 0 ∧
      (∀ j : Fin N, X₀.mulVec (v j.succ) = Y₀.mulVec (v j.castSucc)) ∧
      Y₀.mulVec (v ⟨N, Nat.lt_succ_self N⟩) = 0 := by
    rcases hsing with hlt | ⟨rfl, hdet⟩
    · let N : ℕ := 2 * q
      let φ : (Fin (N + 1) → (Fin p → ℂ)) →ₗ[ℂ] (Fin (N + 2) → (Fin q → ℂ)) :=
        { toFun := fun v j =>
            (if hj : j.val < N + 1 then X₀.mulVec (v ⟨j.val, hj⟩) else 0) -
            (if hj0 : 0 < j.val then Y₀.mulVec (v ⟨j.val - 1, by omega⟩) else 0)
          map_add' := fun v₁ v₂ => by
            ext j i
            simp only [Pi.add_apply, Pi.sub_apply]
            by_cases hj : j.val < N + 1 <;> by_cases hj0 : 0 < j.val
            · simp only [dif_pos hj, dif_pos hj0, Matrix.mulVec_add, Pi.add_apply]; ring
            · simp only [dif_pos hj, dif_neg hj0, Matrix.mulVec_add, Pi.add_apply, Pi.zero_apply]
              ring
            · simp only [dif_neg hj, dif_pos hj0, Matrix.mulVec_add, Pi.add_apply, Pi.zero_apply]
              ring
            · simp only [dif_neg hj, dif_neg hj0, Pi.zero_apply]; ring
          map_smul' := fun r v => by
            ext j i
            simp only [Pi.smul_apply, Pi.sub_apply, RingHom.id_apply, smul_eq_mul]
            by_cases hj : j.val < N + 1 <;> by_cases hj0 : 0 < j.val
            · simp only [dif_pos hj, dif_pos hj0, Matrix.mulVec_smul, Pi.smul_apply, smul_eq_mul]
              ring
            · simp only [dif_pos hj, dif_neg hj0, Matrix.mulVec_smul, Pi.smul_apply, Pi.zero_apply,
                smul_eq_mul]
              ring
            · simp only [dif_neg hj, dif_pos hj0, Matrix.mulVec_smul, Pi.smul_apply, Pi.zero_apply,
                smul_eq_mul]
              ring
            · simp only [dif_neg hj, dif_neg hj0, Pi.zero_apply]; ring }
      have hdim : Module.finrank ℂ (Fin (N + 2) → (Fin q → ℂ)) <
          Module.finrank ℂ (Fin (N + 1) → (Fin p → ℂ)) := by
        simp only [Module.finrank_pi_fintype, Module.finrank_self, Finset.sum_const,
          Finset.card_univ, Fintype.card_fin, smul_eq_mul, mul_one]
        dsimp only [N]
        nlinarith
      have hker_pos : 0 < Module.finrank ℂ (LinearMap.ker φ) := by
        have h1 := LinearMap.finrank_range_add_finrank_ker φ
        have h2 := Submodule.finrank_le (LinearMap.range φ)
        omega
      obtain ⟨⟨v, hvker⟩, hvne0⟩ := Module.finrank_pos_iff_exists_ne_zero.mp hker_pos
      have hvne : v ≠ 0 := fun h0 => hvne0 (Subtype.ext h0)
      have hφ0 := LinearMap.mem_ker.mp hvker
      refine ⟨N, v, hvne, ?_, ?_, ?_⟩
      · have h0 := congr_fun hφ0 0
        simpa [φ] using h0
      · intro j
        have hj := congr_fun hφ0 ⟨j.val + 1, by omega⟩
        simp only [φ, LinearMap.coe_mk, AddHom.coe_mk, Pi.zero_apply,
          dif_pos (show j.val + 1 < N + 1 by omega),
          dif_pos (Nat.succ_pos j.val), Nat.add_sub_cancel] at hj
        exact sub_eq_zero.mp hj
      · have hlast := congr_fun hφ0 ⟨N + 1, by omega⟩
        simp only [φ, LinearMap.coe_mk, AddHom.coe_mk, Pi.zero_apply,
          dif_neg (show ¬ (N + 1 < N + 1) by omega),
          dif_pos (Nat.succ_pos N), Nat.add_sub_cancel, zero_sub, neg_eq_zero] at hlast
        exact hlast
    · let M : Matrix (Fin q) (Fin q) (Polynomial ℂ) :=
        X₀.map Polynomial.C - (Polynomial.X : Polynomial ℂ) • Y₀.map Polynomial.C
      have hMdet : M.det = 0 := by
        apply Polynomial.funext
        intro t
        rw [Polynomial.eval_zero, ← Polynomial.coe_evalRingHom, RingHom.map_det]
        have hmap : M.map (Polynomial.evalRingHom t) = X₀ - t • Y₀ := by
          ext i j
          simp only [M, Matrix.map_apply, Matrix.sub_apply, Matrix.smul_apply,
            Polynomial.coe_evalRingHom, smul_eq_mul, Polynomial.eval_sub, Polynomial.eval_mul,
            Polynomial.eval_X, Polynomial.eval_C]
        change (M.map (Polynomial.evalRingHom t)).det = 0
        rw [hmap]
        exact hdet t
      let M_rat : Matrix (Fin q) (Fin q) (RatFunc ℂ) :=
        M.map (algebraMap (Polynomial ℂ) (RatFunc ℂ))
      have hMrat_det : M_rat.det = 0 := by
        change ((algebraMap (Polynomial ℂ) (RatFunc ℂ)).mapMatrix M).det = 0
        rw [← RingHom.map_det, hMdet, map_zero]
      obtain ⟨w, hwne, hw0⟩ := Matrix.exists_mulVec_eq_zero_iff.mpr hMrat_det
      let sec : Fin q → Polynomial ℂ × nonZeroDivisors (Polynomial ℂ) := fun i =>
        IsLocalization.sec (nonZeroDivisors (Polynomial ℂ)) (w i)
      let D : Polynomial ℂ := ∏ j : Fin q, ((sec j).2 : Polynomial ℂ)
      have hDne : D ≠ 0 := Finset.prod_ne_zero_iff.mpr fun j _ =>
        mem_nonZeroDivisors_iff_ne_zero.mp (sec j).2.2
      let vpoly : Fin q → Polynomial ℂ := fun i =>
        (sec i).1 * ∏ j ∈ Finset.univ.erase i, ((sec j).2 : Polynomial ℂ)
      have hv_alg : ∀ i : Fin q,
          algebraMap (Polynomial ℂ) (RatFunc ℂ) (vpoly i) =
            algebraMap (Polynomial ℂ) (RatFunc ℂ) D * w i := by
        intro i
        have hsec : algebraMap (Polynomial ℂ) (RatFunc ℂ) ((sec i).2 : Polynomial ℂ) * w i =
            algebraMap (Polynomial ℂ) (RatFunc ℂ) (sec i).1 := by
          have := IsLocalization.sec_spec' (nonZeroDivisors (Polynomial ℂ)) (w i)
          simpa [sec, mul_comm] using this.symm
        have hDfac : D = ((sec i).2 : Polynomial ℂ) *
            ∏ j ∈ Finset.univ.erase i, ((sec j).2 : Polynomial ℂ) :=
          (Finset.mul_prod_erase Finset.univ (fun j => ((sec j).2 : Polynomial ℂ))
            (Finset.mem_univ i)).symm
        have hmul : algebraMap (Polynomial ℂ) (RatFunc ℂ) (vpoly i) =
            algebraMap (Polynomial ℂ) (RatFunc ℂ) (sec i).1 *
              algebraMap (Polynomial ℂ) (RatFunc ℂ)
                (∏ j ∈ Finset.univ.erase i, ((sec j).2 : Polynomial ℂ)) := by
          simp [vpoly, map_mul]
        rw [hmul, ← hsec, hDfac, map_mul]
        ring
      have hinj : Function.Injective (algebraMap (Polynomial ℂ) (RatFunc ℂ)) :=
        IsFractionRing.injective (Polynomial ℂ) (RatFunc ℂ)
      have hvpoly_ne : vpoly ≠ 0 := by
        intro h0
        apply hwne
        ext i
        have h1 := hv_alg i
        rw [h0, Pi.zero_apply, map_zero] at h1
        have hDal : algebraMap (Polynomial ℂ) (RatFunc ℂ) D ≠ 0 := by
          intro hD0; exact hDne (hinj (hD0.trans (map_zero _).symm))
        exact (mul_eq_zero.mp h1.symm).resolve_left hDal
      have hMv : M.mulVec vpoly = 0 := by
        funext i
        apply hinj
        rw [Pi.zero_apply, map_zero, Matrix.mulVec, dotProduct, map_sum]
        have h1 : (∑ j : Fin q, algebraMap (Polynomial ℂ) (RatFunc ℂ) (M i j * vpoly j)) =
            algebraMap (Polynomial ℂ) (RatFunc ℂ) D * (M_rat.mulVec w i) := by
          rw [Matrix.mulVec, dotProduct, Finset.mul_sum]
          refine Finset.sum_congr rfl fun j _ => ?_
          rw [map_mul, hv_alg j]
          change M_rat i j * (algebraMap (Polynomial ℂ) (RatFunc ℂ) D * w j) =
            algebraMap (Polynomial ℂ) (RatFunc ℂ) D * (M_rat i j * w j)
          ring
        rw [h1, hw0, Pi.zero_apply, mul_zero]
      let N : ℕ := Finset.univ.sup fun i : Fin q => (vpoly i).natDegree
      let v : Fin (N + 1) → (Fin q → ℂ) := fun k i => (vpoly i).coeff k.val
      have hv_ne : v ≠ 0 := by
        intro h0
        apply hvpoly_ne
        ext i n
        rw [Pi.zero_apply, Polynomial.coeff_zero]
        by_cases hn : n < N + 1
        · exact congr_fun (congr_fun h0 ⟨n, hn⟩) i
        · apply Polynomial.coeff_eq_zero_of_natDegree_lt
          have hle : (vpoly i).natDegree ≤ N :=
            Finset.le_sup (f := fun j : Fin q => (vpoly j).natDegree) (Finset.mem_univ i)
          omega
      have hcoeff_eq : ∀ n : ℕ,
          X₀.mulVec (fun i => (vpoly i).coeff n) -
            (if 0 < n then Y₀.mulVec (fun i => (vpoly i).coeff (n - 1)) else 0) = 0 := by
        intro n
        ext r
        have h0 := congr_arg (fun f : Polynomial ℂ => f.coeff n) (congr_fun hMv r)
        simp only [Matrix.mulVec, dotProduct, Pi.zero_apply, Polynomial.coeff_zero,
          Polynomial.finsetSum_coeff, M, Matrix.sub_apply, Matrix.smul_apply, Matrix.map_apply,
          sub_mul, smul_mul_assoc, Polynomial.coeff_sub, Polynomial.coeff_C_mul] at h0
        cases n with
        | zero =>
          simp only [Matrix.mulVec, dotProduct, Pi.sub_apply, Pi.zero_apply, lt_irrefl,
            ↓reduceIte, sub_zero]
          simpa [Polynomial.coeff_X_mul] using h0
        | succ n =>
          simp only [Matrix.mulVec, dotProduct, Pi.sub_apply, Pi.zero_apply, Nat.succ_pos,
            ↓reduceIte, Nat.add_sub_cancel, ← Finset.sum_sub_distrib]
          simpa [Polynomial.coeff_C_mul] using h0
      refine ⟨N, v, hv_ne, ?_, ?_, ?_⟩
      · have h0 := hcoeff_eq 0
        simpa [v] using h0
      · intro j
        have hj := hcoeff_eq (j.val + 1)
        simp only [Nat.succ_pos, ↓reduceIte, Nat.add_sub_cancel] at hj
        exact sub_eq_zero.mp hj
      · have hlast := hcoeff_eq (N + 1)
        have hv0_top : (fun i => (vpoly i).coeff (N + 1)) = 0 := by
          ext i
          apply Polynomial.coeff_eq_zero_of_natDegree_lt
          have hle : (vpoly i).natDegree ≤ N :=
            Finset.le_sup (f := fun j : Fin q => (vpoly j).natDegree) (Finset.mem_univ i)
          omega
        simp only [hv0_top, Matrix.mulVec_zero, Nat.succ_pos, ↓reduceIte, Nat.add_sub_cancel,
          zero_sub, neg_eq_zero] at hlast
        exact hlast
  obtain ⟨N, v, hvne, hv0, hvstep, hvlast⟩ := hpoly
  classical
  let nz : Finset (Fin (N + 1)) := Finset.univ.filter fun k : Fin (N + 1) => v k ≠ 0
  have hnz_ne : nz.Nonempty := by
    by_contra hempty
    rw [Finset.not_nonempty_iff_eq_empty] at hempty
    apply hvne
    ext k i
    have hk : k ∉ nz := by rw [hempty]; exact Finset.notMem_empty _
    simp only [nz, Finset.mem_filter, Finset.mem_univ, true_and] at hk
    push Not at hk
    exact congr_fun hk i
  let mFin : Fin (N + 1) := nz.max' hnz_ne
  let m : ℕ := mFin.val
  have hm_lt : m < N + 1 := mFin.isLt
  have hvm_ne : v ⟨m, hm_lt⟩ ≠ 0 := (Finset.mem_filter.mp (Finset.max'_mem nz hnz_ne)).2
  have hgt_zero : ∀ k : Fin (N + 1), m < k.val → v k = 0 := by
    intro k hk
    by_contra hne
    have hmem : k ∈ nz := by simp [nz, hne]
    have hle : k ≤ mFin := Finset.le_max' nz k hmem
    have : k.val ≤ m := hle
    omega
  refine ⟨m, fun k => v ⟨k.val, by omega⟩, hvm_ne, hv0, fun j => hvstep ⟨j.val, by omega⟩, ?_⟩
  by_cases hmeq : m = N
  · have hmN : (⟨m, hm_lt⟩ : Fin (N + 1)) = ⟨N, Nat.lt_succ_self N⟩ := Fin.ext hmeq
    change Y₀.mulVec (v ⟨m, hm_lt⟩) = 0
    rw [hmN]
    exact hvlast
  · have hsucc_lt : m + 1 < N + 1 := by omega
    have hm_ltN : m < N := by omega
    have hstep := hvstep ⟨m, hm_ltN⟩
    have hnext0 : v ⟨m + 1, hsucc_lt⟩ = 0 := hgt_zero ⟨m + 1, hsucc_lt⟩ (Nat.lt_succ_self m)
    change Y₀.mulVec (v ⟨m, hm_lt⟩) = 0
    have hcast : (⟨m, hm_ltN⟩ : Fin N).castSucc = ⟨m, hm_lt⟩ := Fin.ext rfl
    have hsucc : (⟨m, hm_ltN⟩ : Fin N).succ = ⟨m + 1, hsucc_lt⟩ := Fin.ext rfl
    rw [← hcast, ← hstep, hsucc, hnext0, Matrix.mulVec_zero]

/-- Existence of dual retraction functionals `ψ : Fin m → (Fin q → ℂ) →ₗ[ℂ] ℂ` for a
minimal-degree Kronecker kernel chain `(m, v)`. -/
private lemma kron_exists_retract_forms {p q m : ℕ} (hm_pos : 0 < m)
    (X₀ Y₀ : Matrix (Fin q) (Fin p) ℂ)
    (v : Fin (m + 1) → (Fin p → ℂ))
    (hvm : v ⟨m, Nat.lt_succ_self m⟩ ≠ 0)
    (_hv0 : X₀.mulVec (v 0) = 0)
    (hvstep : ∀ j : Fin m, X₀.mulVec (v j.succ) = Y₀.mulVec (v j.castSucc))
    (hvlast : Y₀.mulVec (v ⟨m, Nat.lt_succ_self m⟩) = 0)
    (hmin : ¬ ∃ w : Fin ((m - 1) + 1) → (Fin p → ℂ),
      w ⟨m - 1, Nat.lt_succ_self _⟩ ≠ 0 ∧
      X₀.mulVec (w 0) = 0 ∧
      (∀ j : Fin (m - 1), X₀.mulVec (w j.succ) = Y₀.mulVec (w j.castSucc)) ∧
      Y₀.mulVec (w ⟨m - 1, Nat.lt_succ_self _⟩) = 0) :
    ∃ ψ : Fin m → ((Fin q → ℂ) →ₗ[ℂ] ℂ),
      (∀ (j : Fin (m - 1)) (z : Fin p → ℂ),
        ψ ⟨j.val, by omega⟩ (X₀.mulVec z) = ψ ⟨j.val + 1, by omega⟩ (Y₀.mulVec z)) ∧
      ψ ⟨0, hm_pos⟩ (Y₀.mulVec (v (⟨0, hm_pos⟩ : Fin m).castSucc)) = 1 ∧
      (∀ k : Fin m, 0 < k.val → ψ ⟨0, hm_pos⟩ (Y₀.mulVec (v k.castSucc)) = 0) := by
  classical
  let u : Fin m → (Fin q → ℂ) := fun j => Y₀.mulVec (v j.castSucc)
  have hXu : ∀ j : Fin m, X₀.mulVec (v j.succ) = u j := fun j => hvstep j
  let L : (Fin (m - 1) → (Fin p → ℂ)) →ₗ[ℂ] (Fin m → (Fin q → ℂ)) :=
    { toFun := fun z j =>
        (if hj : j.val < m - 1 then X₀.mulVec (z ⟨j.val, hj⟩) else 0) -
        (if hj0 : 0 < j.val then Y₀.mulVec (z ⟨j.val - 1, by omega⟩) else 0)
      map_add' := fun z₁ z₂ => by
        ext j i
        simp only [Pi.add_apply, Pi.sub_apply]
        by_cases hj : j.val < m - 1 <;> by_cases hj0 : 0 < j.val
        · simp only [dif_pos hj, dif_pos hj0, Matrix.mulVec_add, Pi.add_apply]; ring
        · simp only [dif_pos hj, dif_neg hj0, Matrix.mulVec_add, Pi.add_apply, Pi.zero_apply]; ring
        · simp only [dif_neg hj, dif_pos hj0, Matrix.mulVec_add, Pi.add_apply, Pi.zero_apply]; ring
        · simp only [dif_neg hj, dif_neg hj0, Pi.zero_apply]; ring
      map_smul' := fun r z => by
        ext j i
        simp only [Pi.smul_apply, Pi.sub_apply, RingHom.id_apply, smul_eq_mul]
        by_cases hj : j.val < m - 1 <;> by_cases hj0 : 0 < j.val
        · simp only [dif_pos hj, dif_pos hj0, Matrix.mulVec_smul, Pi.smul_apply, smul_eq_mul]; ring
        · simp only [dif_pos hj, dif_neg hj0, Matrix.mulVec_smul, Pi.smul_apply, Pi.zero_apply,
            smul_eq_mul]; ring
        · simp only [dif_neg hj, dif_pos hj0, Matrix.mulVec_smul, Pi.smul_apply, Pi.zero_apply,
            smul_eq_mul]; ring
        · simp only [dif_neg hj, dif_neg hj0, Pi.zero_apply]; ring }
  let Sspan : Submodule ℂ (Fin m → (Fin q → ℂ)) :=
    Submodule.span ℂ (Set.range fun k : Fin (m - 1) =>
      Pi.single (⟨0, hm_pos⟩ : Fin m) (u ⟨k.val + 1, by omega⟩))
  let Ssub : Submodule ℂ (Fin m → (Fin q → ℂ)) := LinearMap.range L ⊔ Sspan
  have hnot_mem : Pi.single (⟨0, hm_pos⟩ : Fin m) (u ⟨0, hm_pos⟩) ∉ Ssub := by
    intro hmem
    rw [Submodule.mem_sup] at hmem
    rcases hmem with ⟨_, ⟨z, rfl⟩, y, hy, heq⟩
    rw [Submodule.mem_span_range_iff_exists_fun] at hy
    obtain ⟨c, rfl⟩ := hy
    let w : Fin m → (Fin p → ℂ) := fun j =>
      v j.succ - (if hj : j.val < m - 1 then z ⟨j.val, hj⟩ else 0) -
      ∑ k : Fin (m - 1),
        c k • (if hjk : j.val + k.val + 1 < m then v ⟨j.val + k.val + 2, by omega⟩ else 0)
    have hwm_eq : w ⟨m - 1, by omega⟩ = v ⟨m, Nat.lt_succ_self m⟩ := by
      dsimp only [w]
      rw [dif_neg (show ¬ (m - 1 < m - 1) by omega), sub_zero]
      have hsum0 : (∑ k : Fin (m - 1),
          c k • (if hjk : (m - 1) + k.val + 1 < m then
            v ⟨(m - 1) + k.val + 2, by omega⟩ else 0)) = 0 := by
        apply Finset.sum_eq_zero; intro k _
        rw [dif_neg (by omega), smul_zero]
      rw [hsum0, sub_zero]
      congr 1; apply Fin.ext; simp; omega
    have hwm_ne : w ⟨m - 1, by omega⟩ ≠ 0 := by rw [hwm_eq]; exact hvm
    have hw0 : X₀.mulVec (w ⟨0, hm_pos⟩) = 0 := by
      have h0 := congr_fun heq ⟨0, hm_pos⟩
      simp only [Pi.add_apply, Pi.single_eq_same, Finset.sum_apply, Pi.smul_apply] at h0
      dsimp only [w]
      rw [Matrix.mulVec_sub, Matrix.mulVec_sub, Matrix.mulVec_sum]
      have hA : X₀.mulVec (v (⟨0, hm_pos⟩ : Fin m).succ) = u ⟨0, hm_pos⟩ := hXu ⟨0, hm_pos⟩
      have hB : X₀.mulVec (if hj : 0 < m - 1 then z ⟨0, hj⟩ else 0) = L z ⟨0, hm_pos⟩ := by
        by_cases hj : 0 < m - 1 <;> simp [L, hj]
      have hC : (∑ k : Fin (m - 1),
          X₀.mulVec (c k • (if hjk : 0 + k.val + 1 < m then
            v ⟨0 + k.val + 2, by omega⟩ else 0))) =
          ∑ k : Fin (m - 1), c k • u ⟨k.val + 1, by omega⟩ := by
        refine Finset.sum_congr rfl fun k _ => ?_
        rw [dif_pos (by omega), Matrix.mulVec_smul]
        congr 1
        have hidx : (⟨0 + k.val + 2, by omega⟩ : Fin (m + 1)) =
            (⟨k.val + 1, by omega⟩ : Fin m).succ := Fin.ext (by dsimp; omega)
        rw [hidx]
        exact hXu ⟨k.val + 1, by omega⟩
      rw [hA, hB, hC]
      have h0' : L z ⟨0, hm_pos⟩ + ∑ k : Fin (m - 1), c k • u ⟨k.val + 1, by omega⟩ =
          u ⟨0, hm_pos⟩ := by
        simpa [Pi.single_eq_same] using h0
      rw [← h0']; abel
    have hwstep : ∀ j : Fin (m - 1),
        X₀.mulVec (w ⟨j.val + 1, by omega⟩) = Y₀.mulVec (w ⟨j.val, by omega⟩) := by
      intro j
      have hj := congr_fun heq ⟨j.val + 1, by omega⟩
      have hne0 : (⟨j.val + 1, by omega⟩ : Fin m) ≠ ⟨0, hm_pos⟩ := by
        intro h; have := congr_arg Fin.val h; simp at this
      have hLz : L z ⟨j.val + 1, by omega⟩ = 0 := by
        simp only [Pi.add_apply, Pi.single_eq_of_ne hne0, Finset.sum_apply, Pi.smul_apply,
          smul_zero, Finset.sum_const_zero, add_zero] at hj
        exact hj
      apply sub_eq_zero.mp
      dsimp only [w]
      rw [Matrix.mulVec_sub, Matrix.mulVec_sub, Matrix.mulVec_sub, Matrix.mulVec_sub,
        Matrix.mulVec_sum, Matrix.mulVec_sum]
      have h1 : X₀.mulVec (v (⟨j.val + 1, by omega⟩ : Fin m).succ) -
          Y₀.mulVec (v (⟨j.val, by omega⟩ : Fin m).succ) = 0 := by
        have := hvstep ⟨j.val + 1, by omega⟩
        rw [sub_eq_zero]; exact this
      have h2 : X₀.mulVec (if h : j.val + 1 < m - 1 then z ⟨j.val + 1, h⟩ else 0) -
          Y₀.mulVec (if h : j.val < m - 1 then z ⟨j.val, h⟩ else 0) = 0 := by
        rw [dif_pos j.isLt]
        have : L z ⟨j.val + 1, by omega⟩ =
            (if h : j.val + 1 < m - 1 then X₀.mulVec (z ⟨j.val + 1, h⟩) else 0) -
              Y₀.mulVec (z j) := by
          simp [L]
        by_cases h : j.val + 1 < m - 1
        · rw [dif_pos h]; rw [dif_pos h] at this; rw [← this, hLz]
        · rw [dif_neg h, Matrix.mulVec_zero]; rw [dif_neg h] at this; rw [← this, hLz]
      have h3 : (∑ k : Fin (m - 1),
          X₀.mulVec (c k • (if hjk : (j.val + 1) + k.val + 1 < m then
            v ⟨(j.val + 1) + k.val + 2, by omega⟩ else 0))) -
          (∑ k : Fin (m - 1),
          Y₀.mulVec (c k • (if hjk : j.val + k.val + 1 < m then
            v ⟨j.val + k.val + 2, by omega⟩ else 0))) = 0 := by
        rw [← Finset.sum_sub_distrib]
        apply Finset.sum_eq_zero; intro k _
        rw [Matrix.mulVec_smul, Matrix.mulVec_smul, ← smul_sub]
        by_cases h1' : (j.val + 1) + k.val + 1 < m
        · have h2' : j.val + k.val + 1 < m := by omega
          rw [dif_pos h1', dif_pos h2']
          have hstep := hvstep ⟨j.val + k.val + 2, by omega⟩
          have hA : (⟨(j.val + 1) + k.val + 2, by omega⟩ : Fin (m + 1)) =
              (⟨j.val + k.val + 2, by omega⟩ : Fin m).succ := Fin.ext (by dsimp; omega)
          have hB : (⟨j.val + k.val + 2, by omega⟩ : Fin (m + 1)) =
              (⟨j.val + k.val + 2, by omega⟩ : Fin m).castSucc := Fin.ext rfl
          rw [hA, hB, hstep, sub_self, smul_zero]
        · by_cases h2' : j.val + k.val + 1 < m
          · rw [dif_neg h1', dif_pos h2', Matrix.mulVec_zero, zero_sub]
            have hidx : (⟨j.val + k.val + 2, by omega⟩ : Fin (m + 1)) =
                ⟨m, Nat.lt_succ_self m⟩ := Fin.ext (by dsimp; omega)
            rw [hidx, hvlast, neg_zero, smul_zero]
          · rw [dif_neg h1', dif_neg h2', Matrix.mulVec_zero, Matrix.mulVec_zero,
              sub_self, smul_zero]
      calc (X₀.mulVec (v (⟨j.val + 1, by omega⟩ : Fin m).succ) -
              X₀.mulVec (if h : j.val + 1 < m - 1 then z ⟨j.val + 1, h⟩ else 0) -
              ∑ k : Fin (m - 1), X₀.mulVec (c k • (if hjk : (j.val + 1) + k.val + 1 < m then
                v ⟨(j.val + 1) + k.val + 2, by omega⟩ else 0))) -
            (Y₀.mulVec (v (⟨j.val, by omega⟩ : Fin m).succ) -
              Y₀.mulVec (if h : j.val < m - 1 then z ⟨j.val, h⟩ else 0) -
              ∑ k : Fin (m - 1), Y₀.mulVec (c k • (if hjk : j.val + k.val + 1 < m then
                v ⟨j.val + k.val + 2, by omega⟩ else 0)))
          = (X₀.mulVec (v (⟨j.val + 1, by omega⟩ : Fin m).succ) -
              Y₀.mulVec (v (⟨j.val, by omega⟩ : Fin m).succ)) -
            (X₀.mulVec (if h : j.val + 1 < m - 1 then z ⟨j.val + 1, h⟩ else 0) -
              Y₀.mulVec (if h : j.val < m - 1 then z ⟨j.val, h⟩ else 0)) -
            ((∑ k : Fin (m - 1), X₀.mulVec (c k • (if hjk : (j.val + 1) + k.val + 1 < m then
                v ⟨(j.val + 1) + k.val + 2, by omega⟩ else 0))) -
             (∑ k : Fin (m - 1), Y₀.mulVec (c k • (if hjk : j.val + k.val + 1 < m then
                v ⟨j.val + k.val + 2, by omega⟩ else 0)))) := by abel
        _ = 0 := by rw [h1, h2, h3]; simp
    have hwlast : Y₀.mulVec (w ⟨m - 1, by omega⟩) = 0 := by rw [hwm_eq]; exact hvlast
    exact hmin ⟨fun j => w ⟨j.val, by omega⟩, hwm_ne, hw0, hwstep, hwlast⟩
  let u0vec : Fin m → (Fin q → ℂ) := Pi.single ⟨0, hm_pos⟩ (u ⟨0, hm_pos⟩)
  let Tsub : Submodule ℂ (Fin m → (Fin q → ℂ)) := Ssub ⊔ Submodule.span ℂ {u0vec}
  obtain ⟨D, hD⟩ := Submodule.exists_isCompl Tsub
  have hdisj : Disjoint Ssub (Submodule.span ℂ {u0vec}) := by
    rw [Submodule.disjoint_def]
    intro x hxS hxU
    rw [Submodule.mem_span_singleton] at hxU
    rcases hxU with ⟨r, rfl⟩
    by_cases hr : r = 0
    · simp [hr]
    · exfalso; apply hnot_mem
      have := Ssub.smul_mem r⁻¹ hxS
      rwa [smul_smul, inv_mul_cancel₀ hr, one_smul] at this
  have hcomp_full : IsCompl (Submodule.span ℂ {u0vec}) (Ssub ⊔ D) := by
    refine ⟨?_, ?_⟩
    · rw [Submodule.disjoint_def]
      intro x hxU hxSD
      rw [Submodule.mem_sup] at hxSD
      rcases hxSD with ⟨s, hs, d, hd, rfl⟩
      have hd_mem : d ∈ Tsub := by
        have h1 : s + d ∈ Tsub := (le_sup_right : Submodule.span ℂ {u0vec} ≤ Tsub) hxU
        have h2 : s ∈ Tsub := (le_sup_left : Ssub ≤ Tsub) hs
        simpa using Tsub.sub_mem h1 h2
      have hd0 : d = 0 := Submodule.disjoint_def.mp hD.disjoint d hd_mem hd
      rw [hd0, add_zero] at hxU ⊢
      exact Submodule.disjoint_def.mp hdisj s hs hxU
    · rw [codisjoint_iff]
      calc Submodule.span ℂ {u0vec} ⊔ (Ssub ⊔ D)
          = (Ssub ⊔ Submodule.span ℂ {u0vec}) ⊔ D := by
              rw [sup_comm (Submodule.span _ _) (Ssub ⊔ D), sup_assoc, sup_comm D, ← sup_assoc]
        _ = ⊤ := hD.codisjoint.eq_top
  let projU0 : (Fin m → (Fin q → ℂ)) →ₗ[ℂ] Submodule.span ℂ {u0vec} :=
    Submodule.projectionOnto _ _ hcomp_full
  have hu0_ne : u0vec ≠ 0 := by
    intro h0; apply hnot_mem; change u0vec ∈ Ssub; rw [h0]; exact Ssub.zero_mem
  let coordU0 : Submodule.span ℂ {u0vec} →ₗ[ℂ] ℂ :=
    (LinearEquiv.toSpanNonzeroSingleton ℂ _ u0vec hu0_ne).symm.toLinearMap
  let Ψ : (Fin m → (Fin q → ℂ)) →ₗ[ℂ] ℂ := coordU0.comp projU0
  have hΨ_u0 : Ψ u0vec = 1 := by
    change coordU0 (projU0 u0vec) = 1
    have hmem : u0vec ∈ Submodule.span ℂ {u0vec} := Submodule.subset_span rfl
    rw [Submodule.projectionOnto_apply_left hcomp_full ⟨u0vec, hmem⟩]
    have h1 : (LinearEquiv.toSpanNonzeroSingleton ℂ _ u0vec hu0_ne) 1 = ⟨u0vec, hmem⟩ := by
      ext1; simp
    change (LinearEquiv.toSpanNonzeroSingleton ℂ _ u0vec hu0_ne).symm ⟨u0vec, hmem⟩ = 1
    rw [← h1, LinearEquiv.symm_apply_apply]
  have hΨ_Ssub : ∀ x ∈ Ssub, Ψ x = 0 := by
    intro x hx
    change coordU0 (projU0 x) = 0
    have hmem : x ∈ Ssub ⊔ D := (le_sup_left : Ssub ≤ Ssub ⊔ D) hx
    rw [Submodule.projectionOnto_apply_right hcomp_full ⟨x, hmem⟩, map_zero]
  let ψ : Fin m → ((Fin q → ℂ) →ₗ[ℂ] ℂ) := fun j =>
    Ψ.comp (LinearMap.single ℂ (fun _ : Fin m => Fin q → ℂ) j)
  refine ⟨ψ, ?_, hΨ_u0, ?_⟩
  · intro j z
    have hjlt := j.isLt
    have hj_m : j.val < m := by omega
    have hj1_m : j.val + 1 < m := by omega
    have hLz : L (Pi.single j z) =
        Pi.single ⟨j.val, hj_m⟩ (X₀.mulVec z) -
          Pi.single ⟨j.val + 1, hj1_m⟩ (Y₀.mulVec z) := by
      ext k i
      simp only [L, LinearMap.coe_mk, AddHom.coe_mk, Pi.sub_apply]
      by_cases h1 : k.val = j.val
      · have hk1 : k = ⟨j.val, hj_m⟩ := Fin.ext h1
        subst hk1
        have hk2 : (⟨j.val, hj_m⟩ : Fin m) ≠ ⟨j.val + 1, hj1_m⟩ := fun h => by
          have := congr_arg Fin.val h; dsimp at this; omega
        rw [dif_pos hjlt, Pi.single_eq_same, Pi.single_eq_same, Pi.single_eq_of_ne hk2]
        by_cases h0 : 0 < j.val
        · rw [dif_pos h0, Pi.single_eq_of_ne (show (⟨j.val - 1, by omega⟩ : Fin (m - 1)) ≠ j from
            fun h => by have := congr_arg Fin.val h; dsimp at this; omega), Matrix.mulVec_zero]
        · rw [dif_neg h0]
      · by_cases h2 : k.val = j.val + 1
        · have hk2 : k = ⟨j.val + 1, hj1_m⟩ := Fin.ext h2
          subst hk2
          have hk1 : (⟨j.val + 1, hj1_m⟩ : Fin m) ≠ ⟨j.val, hj_m⟩ := fun h => by
            have := congr_arg Fin.val h; dsimp at this; omega
          rw [Pi.single_eq_of_ne hk1, Pi.single_eq_same, dif_pos (Nat.succ_pos j.val)]
          have hj2 : (⟨j.val + 1 - 1, by omega⟩ : Fin (m - 1)) = j := Fin.ext (by simp)
          rw [hj2, Pi.single_eq_same]
          by_cases hlt : j.val + 1 < m - 1
          · rw [dif_pos hlt, Pi.single_eq_of_ne (show (⟨j.val + 1, hlt⟩ : Fin (m - 1)) ≠ j from
              fun h => by have := congr_arg Fin.val h; dsimp at this; omega), Matrix.mulVec_zero]
          · rw [dif_neg hlt]
        · have hk1 : k ≠ ⟨j.val, hj_m⟩ := fun h => h1 (congr_arg Fin.val h)
          have hk2 : k ≠ ⟨j.val + 1, hj1_m⟩ := fun h => h2 (congr_arg Fin.val h)
          rw [Pi.single_eq_of_ne hk1, Pi.single_eq_of_ne hk2]
          have hne_prev : ∀ h0 : 0 < k.val, (⟨k.val - 1, by omega⟩ : Fin (m - 1)) ≠ j := by
            intro h0 h; have := congr_arg Fin.val h; dsimp at this; omega
          by_cases hlt : k.val < m - 1
          · rw [dif_pos hlt, Pi.single_eq_of_ne (show (⟨k.val, hlt⟩ : Fin (m - 1)) ≠ j from
              fun h => h1 (congr_arg Fin.val h)), Matrix.mulVec_zero]
            by_cases h0 : 0 < k.val
            · rw [dif_pos h0, Pi.single_eq_of_ne (hne_prev h0), Matrix.mulVec_zero]
            · rw [dif_neg h0]
          · rw [dif_neg hlt]
            by_cases h0 : 0 < k.val
            · rw [dif_pos h0, Pi.single_eq_of_ne (hne_prev h0), Matrix.mulVec_zero]
            · rw [dif_neg h0]
    have h0 := hΨ_Ssub (L (Pi.single j z))
      ((le_sup_left : LinearMap.range L ≤ Ssub) ⟨Pi.single j z, rfl⟩)
    rw [hLz, map_sub] at h0
    exact sub_eq_zero.mp h0
  · intro k hk
    have hklt := k.isLt
    have hmem : Pi.single (⟨0, hm_pos⟩ : Fin m) (u k) ∈ Ssub := by
      apply (le_sup_right : Sspan ≤ Ssub)
      apply Submodule.subset_span
      refine ⟨⟨k.val - 1, by omega⟩, ?_⟩
      dsimp only
      congr 2
      exact Fin.ext (by dsimp; omega)
    exact hΨ_Ssub _ hmem

/-- Singular case of Kronecker's classification for `p ≥ q`: an indecomposable singular pencil
with trivial common kernel is isomorphic to `I_m` (forcing `p = m + 1`, `q = m`). -/
lemma kronecker_singular_p_ge_q {p q : ℕ} (hq : 0 < q) (X₀ Y₀ : Matrix (Fin q) (Fin p) ℂ)
    (hind : IsKronIndec X₀ Y₀)
    (hker : ∀ w : Fin p → ℂ, X₀.mulVec w = 0 → Y₀.mulVec w = 0 → w = 0)
    (hsing : q < p ∨ ∃ h : q = p, ∀ t : ℂ,
      ((h ▸ X₀ : Matrix (Fin p) (Fin p) ℂ) - t • (h ▸ Y₀ : Matrix (Fin p) (Fin p) ℂ)).det = 0) :
    ∃ (m : ℕ) (_hp_eq : p = m + 1) (_hq_eq : q = m)
      (QW : (Fin (m + 1) → ℂ) ≃ₗ[ℂ] (Fin p → ℂ))
      (QU : (Fin m → ℂ) ≃ₗ[ℂ] (Fin q → ℂ)),
      (∀ w, X₀.mulVec (QW w) = QU ((kronIX m).mulVec w)) ∧
      (∀ w, Y₀.mulVec (QW w) = QU ((kronIY m).mulVec w)) := by
  classical
  have hex := exists_kron_chain hq X₀ Y₀ hsing
  let m := Nat.find hex
  obtain ⟨v, hvm, hv0, hvstep, hvlast⟩ := Nat.find_spec hex
  have hm_pos : 0 < m := by
    by_contra h0
    have hmeq : m = 0 := by omega
    have h0eq : (⟨m, Nat.lt_succ_self m⟩ : Fin (m + 1)) = 0 := Fin.ext hmeq
    have hv0' : X₀.mulVec (v ⟨m, Nat.lt_succ_self m⟩) = 0 := by rw [h0eq]; exact hv0
    exact hvm (hker (v ⟨m, Nat.lt_succ_self m⟩) hv0' hvlast)
  let u : Fin m → (Fin q → ℂ) := fun j => Y₀.mulVec (v j.castSucc)
  have hXu : ∀ j : Fin m, X₀.mulVec (v j.succ) = u j := fun j => hvstep j
  obtain ⟨ψ, hψ_step, hψ0_u0, hψ0_uk⟩ :=
    kron_exists_retract_forms hm_pos X₀ Y₀ v hvm hv0 hvstep hvlast
      (Nat.find_min hex (show m - 1 < m by omega))
  have htoeplitz : ∀ (j k : Fin m) (hj : j.val + 1 < m) (hk : k.val + 1 < m),
      ψ j (u k) = ψ ⟨j.val + 1, hj⟩ (u ⟨k.val + 1, hk⟩) := by
    intro j k hj hk
    have h1 : u k = X₀.mulVec (v ⟨k.val + 1, by omega⟩) := (hXu k).symm
    have h2 : u ⟨k.val + 1, hk⟩ = Y₀.mulVec (v ⟨k.val + 1, by omega⟩) := rfl
    rw [h1, h2]
    exact hψ_step ⟨j.val, by omega⟩ (v ⟨k.val + 1, by omega⟩)
  let RU : (Fin q → ℂ) →ₗ[ℂ] (Fin m → ℂ) :=
    { toFun := fun z j => ψ j z
      map_add' := fun z₁ z₂ => by ext j; simp
      map_smul' := fun r z => by ext j; simp }
  let RW : (Fin p → ℂ) →ₗ[ℂ] (Fin (m + 1) → ℂ) :=
    { toFun := fun w i =>
        if hi : i.val = 0 then ψ ⟨0, hm_pos⟩ (Y₀.mulVec w)
        else ψ ⟨i.val - 1, by omega⟩ (X₀.mulVec w)
      map_add' := fun w₁ w₂ => by
        ext i
        simp only [Pi.add_apply]
        by_cases hi : i.val = 0
        · simp only [dif_pos hi, Matrix.mulVec_add, map_add]
        · simp only [dif_neg hi, Matrix.mulVec_add, map_add]
      map_smul' := fun r w => by
        ext i
        simp only [Pi.smul_apply, RingHom.id_apply]
        by_cases hi : i.val = 0
        · simp only [dif_pos hi, Matrix.mulVec_smul, map_smul]
        · simp only [dif_neg hi, Matrix.mulVec_smul, map_smul] }
  have hR_X : ∀ w : Fin p → ℂ, RU (X₀.mulVec w) = (kronIX m).mulVec (RW w) := by
    intro w; ext j
    simp only [RU, LinearMap.coe_mk, AddHom.coe_mk, Matrix.mulVec, dotProduct, kronIX,
      Matrix.of_apply]
    rw [Finset.sum_eq_single j.succ]
    · rw [if_pos (by simp), one_mul]
      simp [RW]
    · intro c _ hcne
      rw [if_neg (fun h => hcne (Fin.ext (by simpa using h))), zero_mul]
    · intro h; exact absurd (Finset.mem_univ _) h
  have hR_Y : ∀ w : Fin p → ℂ, RU (Y₀.mulVec w) = (kronIY m).mulVec (RW w) := by
    intro w; ext j
    have hjlt := j.isLt
    simp only [RU, LinearMap.coe_mk, AddHom.coe_mk, Matrix.mulVec, dotProduct, kronIY,
      Matrix.of_apply]
    rw [Finset.sum_eq_single j.castSucc]
    · rw [if_pos (by simp), one_mul]
      simp only [RW, LinearMap.coe_mk, AddHom.coe_mk]
      by_cases hj0 : j.val = 0
      · rw [dif_pos (by simpa using hj0)]
        rw [show j = ⟨0, hm_pos⟩ from Fin.ext hj0]
      · rw [dif_neg (by simpa using hj0)]
        have hst := (hψ_step ⟨j.val - 1, by omega⟩ w).symm
        have hj1 : (⟨j.val - 1 + 1, by omega⟩ : Fin m) = j := Fin.ext (by simp; omega)
        rw [hj1] at hst
        exact hst
    · intro c _ hcne
      rw [if_neg (fun h => hcne (Fin.ext (by simpa using h))), zero_mul]
    · intro h; exact absurd (Finset.mem_univ _) h
  let IW : (Fin (m + 1) → ℂ) →ₗ[ℂ] (Fin p → ℂ) := Fintype.linearCombination ℂ v
  let IU : (Fin m → ℂ) →ₗ[ℂ] (Fin q → ℂ) := Fintype.linearCombination ℂ u
  have hI_X : ∀ c : Fin (m + 1) → ℂ, X₀.mulVec (IW c) = IU ((kronIX m).mulVec c) := by
    intro c
    simp only [IW, IU, Fintype.linearCombination_apply, Matrix.mulVec_sum, Matrix.mulVec_smul]
    have hIX : ∀ j : Fin m, (kronIX m).mulVec c j = c j.succ := fun j => by
      simp only [Matrix.mulVec, dotProduct, kronIX, Matrix.of_apply]
      rw [Finset.sum_eq_single j.succ]
      · simp
      · intro k _ hne; rw [if_neg (fun h => hne (Fin.ext (by simpa using h))), zero_mul]
      · intro h; exact absurd (Finset.mem_univ _) h
    simp_rw [hIX]
    rw [Fin.sum_univ_succ, hv0, smul_zero, zero_add]
    refine Finset.sum_congr rfl fun j _ => ?_
    rw [hXu j]
  have hI_Y : ∀ c : Fin (m + 1) → ℂ, Y₀.mulVec (IW c) = IU ((kronIY m).mulVec c) := by
    intro c
    simp only [IW, IU, Fintype.linearCombination_apply, Matrix.mulVec_sum, Matrix.mulVec_smul]
    have hIY : ∀ j : Fin m, (kronIY m).mulVec c j = c j.castSucc := fun j => by
      simp only [Matrix.mulVec, dotProduct, kronIY, Matrix.of_apply]
      rw [Finset.sum_eq_single j.castSucc]
      · simp
      · intro k _ hne; rw [if_neg (fun h => hne (Fin.ext (by simpa using h))), zero_mul]
      · intro h; exact absurd (Finset.mem_univ _) h
    simp_rw [hIY]
    rw [Fin.sum_univ_castSucc]
    have hlast : v (Fin.last m) = v ⟨m, Nat.lt_succ_self m⟩ := rfl
    rw [hlast, hvlast, smul_zero, add_zero]
  let H : Matrix (Fin m) (Fin m) ℂ := LinearMap.toMatrix' (RU.comp IU)
  let Htilde : Matrix (Fin (m + 1)) (Fin (m + 1)) ℂ := LinearMap.toMatrix' (RW.comp IW)
  have hH_entry : ∀ j k : Fin m, H j k = ψ j (u k) := by
    intro j k
    have hIU : IU (Pi.single k 1) = u k := by simp [IU, Fintype.linearCombination_apply]
    simp only [H, LinearMap.toMatrix'_apply, LinearMap.comp_apply, hIU, RU,
      LinearMap.coe_mk, AddHom.coe_mk]
  have hH_diag_zero : ∀ j k : Fin m, j ≤ k →
      H j k = if j = k then 1 else 0 := by
    intro j k hjk
    rw [hH_entry j k]
    have hshift : ∀ (t : ℕ) (a b : Fin m), a.val = t → a ≤ b →
        ψ a (u b) = ψ ⟨0, hm_pos⟩ (u ⟨b.val - t, by omega⟩) := by
      intro t
      induction t with
      | zero =>
        intro a b ha _
        have ha0 : a = ⟨0, hm_pos⟩ := Fin.ext ha
        have hb : (⟨b.val - 0, by omega⟩ : Fin m) = b := Fin.ext (by simp)
        rw [ha0, hb]
      | succ t ih =>
        intro a b ha hab
        have halt := a.isLt; have hblt := b.isLt
        have hle_ab : t + 1 ≤ b.val := by rw [← ha]; exact hab
        have hstep := htoeplitz ⟨t, by omega⟩ ⟨b.val - 1, by omega⟩
          (by dsimp; omega) (by dsimp; omega)
        have ha' : (⟨t + 1, by omega⟩ : Fin m) = a := Fin.ext ha.symm
        have hb' : (⟨b.val - 1 + 1, by omega⟩ : Fin m) = b := Fin.ext (by simp; omega)
        rw [ha', hb'] at hstep
        rw [← hstep, ih ⟨t, by omega⟩ ⟨b.val - 1, by omega⟩ rfl (by change t ≤ b.val - 1; omega)]
        congr 2; apply Fin.ext; simp; omega
    rw [hshift j.val j k rfl hjk]
    by_cases heq : j = k
    · subst heq; rw [if_pos rfl]
      have h0 : (⟨j.val - j.val, by omega⟩ : Fin m) = ⟨0, hm_pos⟩ := Fin.ext (by simp)
      rw [h0]; exact hψ0_u0
    · rw [if_neg heq]
      apply hψ0_uk
      have hlt : j.val < k.val := lt_of_le_of_ne hjk (fun h => heq (Fin.ext h))
      simp; omega
  have hH_unit : IsUnit H :=
    isUnit_of_lowerUnitriangular H
      (fun j => by simpa using hH_diag_zero j j (le_refl _))
      (fun j k hjk => by simpa [ne_of_lt hjk] using hH_diag_zero j k (le_of_lt hjk))
  have hHt_entry : ∀ i k : Fin (m + 1), Htilde i k = RW (v k) i := by
    intro i k
    have hIW : IW (Pi.single k 1) = v k := by simp [IW, Fintype.linearCombination_apply]
    simp only [Htilde, LinearMap.toMatrix'_apply, LinearMap.comp_apply, hIW]
  have hHt_unit : IsUnit Htilde := by
    apply isUnit_of_lowerUnitriangular
    · intro i
      rw [hHt_entry i i]
      simp only [RW, LinearMap.coe_mk, AddHom.coe_mk]
      by_cases hi0 : i.val = 0
      · rw [dif_pos hi0]
        have hi : i = (⟨0, hm_pos⟩ : Fin m).castSucc := Fin.ext hi0
        rw [hi]; exact hψ0_u0
      · rw [dif_neg hi0]
        have hi : i = (⟨i.val - 1, by omega⟩ : Fin m).succ := Fin.ext (by simp; omega)
        rw [hi, hXu]
        have := hH_diag_zero ⟨i.val - 1, by omega⟩ ⟨i.val - 1, by omega⟩ (le_refl _)
        rw [hH_entry, if_pos rfl] at this
        exact this
    · intro i k hik
      rw [hHt_entry i k]
      simp only [RW, LinearMap.coe_mk, AddHom.coe_mk]
      by_cases hi0 : i.val = 0
      · rw [dif_pos hi0]
        by_cases hkm : k.val = m
        · have hk : k = ⟨m, Nat.lt_succ_self m⟩ := Fin.ext hkm
          rw [hk, hvlast, map_zero]
        · have hkpos : 0 < k.val := by change i.val < k.val at hik; omega
          have hk : k = (⟨k.val, by omega⟩ : Fin m).castSucc := Fin.ext rfl
          rw [hk]
          exact hψ0_uk ⟨k.val, by omega⟩ hkpos
      · rw [dif_neg hi0]
        have hk : k = (⟨k.val - 1, by omega⟩ : Fin m).succ := Fin.ext (by
          change i.val < k.val at hik; simp; omega)
        rw [hk, hXu]
        have hlt : (⟨i.val - 1, by omega⟩ : Fin m) < ⟨k.val - 1, by omega⟩ := by
          change i.val - 1 < k.val - 1; change i.val < k.val at hik; omega
        have := hH_diag_zero ⟨i.val - 1, by omega⟩ ⟨k.val - 1, by omega⟩ (le_of_lt hlt)
        rw [hH_entry, if_neg (ne_of_lt hlt)] at this
        exact this
  let Hi : Matrix (Fin m) (Fin m) ℂ := H.det⁻¹ • H.adjugate
  let Hti : Matrix (Fin (m + 1)) (Fin (m + 1)) ℂ := Htilde.det⁻¹ • Htilde.adjugate
  have hHdet : H.det ≠ 0 := (Matrix.isUnit_iff_isUnit_det H).mp hH_unit |>.ne_zero
  have hHtdet : Htilde.det ≠ 0 := (Matrix.isUnit_iff_isUnit_det Htilde).mp hHt_unit |>.ne_zero
  have hHHi : H * Hi = 1 := by simp [Hi, Matrix.mul_adjugate, hHdet]
  have hHiH : Hi * H = 1 := by simp [Hi, Matrix.adjugate_mul, hHdet]
  have hHtHti : Htilde * Hti = 1 := by simp [Hti, Matrix.mul_adjugate, hHtdet]
  have hHtiHt : Hti * Htilde = 1 := by simp [Hti, Matrix.adjugate_mul, hHtdet]
  have hH_IX : H * kronIX m = kronIX m * Htilde := by
    apply Matrix.ext_of_mulVec_single; intro j
    rw [← Matrix.mulVec_mulVec, ← Matrix.mulVec_mulVec]
    have h1 := LinearMap.toMatrix'_mulVec (RU.comp IU) ((kronIX m).mulVec (Pi.single j 1))
    have h2 := LinearMap.toMatrix'_mulVec (RW.comp IW) (Pi.single j 1)
    rw [h1, h2]
    change RU (IU ((kronIX m).mulVec (Pi.single j 1))) =
      (kronIX m).mulVec (RW (IW (Pi.single j 1)))
    rw [← hI_X, hR_X]
  have hH_IY : H * kronIY m = kronIY m * Htilde := by
    apply Matrix.ext_of_mulVec_single; intro j
    rw [← Matrix.mulVec_mulVec, ← Matrix.mulVec_mulVec]
    have h1 := LinearMap.toMatrix'_mulVec (RU.comp IU) ((kronIY m).mulVec (Pi.single j 1))
    have h2 := LinearMap.toMatrix'_mulVec (RW.comp IW) (Pi.single j 1)
    rw [h1, h2]
    change RU (IU ((kronIY m).mulVec (Pi.single j 1))) =
      (kronIY m).mulVec (RW (IW (Pi.single j 1)))
    rw [← hI_Y, hR_Y]
  have hHi_IX : Hi * kronIX m = kronIX m * Hti := by
    calc Hi * kronIX m = Hi * (kronIX m * Htilde) * Hti := by
          simp [Matrix.mul_assoc, hHtHti]
      _ = (Hi * H) * kronIX m * Hti := by rw [← hH_IX]; simp [Matrix.mul_assoc]
      _ = kronIX m * Hti := by rw [hHiH, Matrix.one_mul]
  have hHi_IY : Hi * kronIY m = kronIY m * Hti := by
    calc Hi * kronIY m = Hi * (kronIY m * Htilde) * Hti := by
          simp [Matrix.mul_assoc, hHtHti]
      _ = (Hi * H) * kronIY m * Hti := by rw [← hH_IY]; simp [Matrix.mul_assoc]
      _ = kronIY m * Hti := by rw [hHiH, Matrix.one_mul]
  let EW : Matrix (Fin p) (Fin p) ℂ :=
    LinearMap.toMatrix' (IW.comp ((Matrix.toLin' Hti).comp RW))
  let EU : Matrix (Fin q) (Fin q) ℂ :=
    LinearMap.toMatrix' (IU.comp ((Matrix.toLin' Hi).comp RU))
  have hEW_mv : ∀ w, EW.mulVec w = IW (Hti.mulVec (RW w)) := fun w =>
    LinearMap.toMatrix'_mulVec _ w
  have hEU_mv : ∀ z, EU.mulVec z = IU (Hi.mulVec (RU z)) := fun z =>
    LinearMap.toMatrix'_mulVec _ z
  have hRW_IW : ∀ c, RW (IW c) = Htilde.mulVec c := fun c =>
    (LinearMap.toMatrix'_mulVec (RW.comp IW) c).symm
  have hRU_IU : ∀ c, RU (IU c) = H.mulVec c := fun c =>
    (LinearMap.toMatrix'_mulVec (RU.comp IU) c).symm
  have hEWEW : EW * EW = EW := by
    apply Matrix.ext_of_mulVec_single; intro j
    rw [← Matrix.mulVec_mulVec, hEW_mv, hEW_mv, hRW_IW, Matrix.mulVec_mulVec, hHtiHt,
      Matrix.one_mulVec]
  have hEUEU : EU * EU = EU := by
    apply Matrix.ext_of_mulVec_single; intro j
    rw [← Matrix.mulVec_mulVec, hEU_mv, hEU_mv, hRU_IU, Matrix.mulVec_mulVec, hHiH,
      Matrix.one_mulVec]
  have hEX : EU * X₀ = X₀ * EW := by
    apply Matrix.ext_of_mulVec_single; intro j
    rw [← Matrix.mulVec_mulVec, ← Matrix.mulVec_mulVec, hEU_mv, hEW_mv, hR_X, hI_X,
      Matrix.mulVec_mulVec, Matrix.mulVec_mulVec, hHi_IX]
  have hEY : EU * Y₀ = Y₀ * EW := by
    apply Matrix.ext_of_mulVec_single; intro j
    rw [← Matrix.mulVec_mulVec, ← Matrix.mulVec_mulVec, hEU_mv, hEW_mv, hR_Y, hI_Y,
      Matrix.mulVec_mulVec, Matrix.mulVec_mulVec, hHi_IY]
  have hEWne0 : EW ≠ 0 := by
    intro h0
    have h1 := congr_arg (fun M : Matrix (Fin p) (Fin p) ℂ =>
      M.mulVec (v ⟨m, Nat.lt_succ_self m⟩)) h0
    have hvm_IW : v ⟨m, Nat.lt_succ_self m⟩ = IW (Pi.single ⟨m, Nat.lt_succ_self m⟩ 1) := by
      simp [IW, Fintype.linearCombination_apply]
    rw [hEW_mv, hvm_IW, hRW_IW, Matrix.mulVec_mulVec, hHtiHt, Matrix.one_mulVec, ← hvm_IW,
      Matrix.zero_mulVec] at h1
    exact hvm h1
  have hE1 : EW = 1 ∧ EU = 1 :=
    (hind EW EU hEWEW hEUEU hEX hEY).resolve_left (fun h => hEWne0 h.1)
  let QW : (Fin (m + 1) → ℂ) ≃ₗ[ℂ] (Fin p → ℂ) :=
    LinearEquiv.ofLinearMap IW ((Matrix.toLin' Hti).comp RW)
      (LinearMap.ext fun w => by
        change IW (Hti.mulVec (RW w)) = w
        rw [← hEW_mv, hE1.1, Matrix.one_mulVec])
      (LinearMap.ext fun c => by
        change Hti.mulVec (RW (IW c)) = c
        rw [hRW_IW, Matrix.mulVec_mulVec, hHtiHt, Matrix.one_mulVec])
  let QU : (Fin m → ℂ) ≃ₗ[ℂ] (Fin q → ℂ) :=
    LinearEquiv.ofLinearMap IU ((Matrix.toLin' Hi).comp RU)
      (LinearMap.ext fun z => by
        change IU (Hi.mulVec (RU z)) = z
        rw [← hEU_mv, hE1.2, Matrix.one_mulVec])
      (LinearMap.ext fun c => by
        change Hi.mulVec (RU (IU c)) = c
        rw [hRU_IU, Matrix.mulVec_mulVec, hHiH, Matrix.one_mulVec])
  have hp_eq : p = m + 1 := by
    have := LinearEquiv.finrank_eq QW
    simpa [Module.finrank_pi_fintype] using this.symm
  have hq_eq : q = m := by
    have := LinearEquiv.finrank_eq QU
    simpa [Module.finrank_pi_fintype] using this.symm
  exact ⟨m, hp_eq, hq_eq, QW, QU, hI_X, hI_Y⟩

private noncomputable def frobPhiEven (α β : ℂ) {d p : ℕ} (hd2 : d = p + p) :
    FrobAlg α β →ₐ[ℂ] Matrix (Fin d) (Fin d) (Polynomial ℂ) :=
  let Xpoly : Matrix (Fin p) (Fin p) (Polynomial ℂ) :=
    (Polynomial.X : Polynomial ℂ) • (1 : Matrix (Fin p) (Fin p) (Polynomial ℂ)) +
      (shiftMat p).map Polynomial.C
  let Ypoly : Matrix (Fin p) (Fin p) (Polynomial ℂ) := 1
  hd2 ▸ mkZeroRep (blockMat Xpoly) (blockMat Ypoly)
    (blockMat_mul_blockMat _ _) (blockMat_mul_blockMat _ _)
    (blockMat_mul_blockMat _ _) (blockMat_mul_blockMat _ _)

private lemma evalPolyRep_frobPhiEven (α β : ℂ) {d p : ℕ} (hd2 : d = p + p) (lam : ℂ) :
    evalPolyRep ℂ (FrobAlg α β) d (frobPhiEven α β hd2) lam =
      hd2 ▸ mkZeroRep (blockMat (lam • (1 : Matrix (Fin p) (Fin p) ℂ) + shiftMat p))
        (blockMat (1 : Matrix (Fin p) (Fin p) ℂ))
        (blockMat_mul_blockMat _ _) (blockMat_mul_blockMat _ _)
        (blockMat_mul_blockMat _ _) (blockMat_mul_blockMat _ _) := by
  subst hd2
  ext a i j
  simp only [evalPolyRep, frobPhiEven, AlgHom.comp_apply, AlgHom.mapMatrix_apply,
    Matrix.map_apply, mkZeroRep, AlgHom.coe_mk, RingHom.coe_mk, MonoidHom.coe_mk,
    OneHom.coe_mk, Matrix.add_apply, Matrix.smul_apply, map_add, map_smul]
  have h1 : Polynomial.aeval lam ((1 : Matrix (Fin (p + p)) (Fin (p + p)) (Polynomial ℂ)) i j) =
      (1 : Matrix (Fin (p + p)) (Fin (p + p)) ℂ) i j := by
    by_cases hij : i = j <;> simp [Matrix.one_apply, hij]
  have h2 : Polynomial.aeval lam (blockMat ((Polynomial.X : Polynomial ℂ) •
        (1 : Matrix (Fin p) (Fin p) (Polynomial ℂ)) + (shiftMat p).map Polynomial.C) i j) =
      blockMat (lam • (1 : Matrix (Fin p) (Fin p) ℂ) + shiftMat p) i j := by
    simp only [blockMat, Matrix.of_apply]
    cases finSumFinEquiv.symm i with
    | inl _ => simp
    | inr r =>
      cases finSumFinEquiv.symm j with
      | inl c =>
        by_cases hrc : r = c <;>
          simp [Matrix.add_apply, Matrix.smul_apply, Matrix.map_apply, hrc]
      | inr _ => simp
  have h3 : Polynomial.aeval lam (blockMat (1 : Matrix (Fin p) (Fin p) (Polynomial ℂ)) i j) =
      blockMat (1 : Matrix (Fin p) (Fin p) ℂ) i j := by
    simp only [blockMat, Matrix.of_apply]
    cases finSumFinEquiv.symm i with
    | inl _ => simp
    | inr r =>
      cases finSumFinEquiv.symm j with
      | inl c => by_cases hrc : r = c <;> simp [Matrix.one_apply, hrc]
      | inr _ => simp
  rw [h1, h2, h3]

private def frobEInf (α β : ℂ) {d p : ℕ} (hd2 : d = p + p) :
    FrobAlg α β →ₐ[ℂ] Matrix (Fin d) (Fin d) ℂ :=
  hd2 ▸ mkZeroRep (blockMat (1 : Matrix (Fin p) (Fin p) ℂ)) (blockMat (shiftMat p))
    (blockMat_mul_blockMat _ _) (blockMat_mul_blockMat _ _)
    (blockMat_mul_blockMat _ _) (blockMat_mul_blockMat _ _)

private def frobEI (α β : ℂ) {d p : ℕ} (hd2 : d = (p + 1) + p) :
    FrobAlg α β →ₐ[ℂ] Matrix (Fin d) (Fin d) ℂ :=
  hd2 ▸ mkZeroRep (blockMat (kronIX p)) (blockMat (kronIY p))
    (blockMat_mul_blockMat _ _) (blockMat_mul_blockMat _ _)
    (blockMat_mul_blockMat _ _) (blockMat_mul_blockMat _ _)

private def frobEP (α β : ℂ) {d p : ℕ} (hd2 : d = p + (p + 1)) :
    FrobAlg α β →ₐ[ℂ] Matrix (Fin d) (Fin d) ℂ :=
  hd2 ▸ mkZeroRep (blockMat (kronPX p)) (blockMat (kronPY p))
    (blockMat_mul_blockMat _ _) (blockMat_mul_blockMat _ _)
    (blockMat_mul_blockMat _ _) (blockMat_mul_blockMat _ _)

private def frobETriv (α β : ℂ) (d : ℕ) : FrobAlg α β →ₐ[ℂ] Matrix (Fin d) (Fin d) ℂ :=
  mkZeroRep 0 0 (by simp) (by simp) (by simp) (by simp)

private noncomputable def frobPhiList (α β : ℂ) (d p : ℕ) :
    Fin 1 → (FrobAlg α β →ₐ[ℂ] Matrix (Fin d) (Fin d) (Polynomial ℂ)) := fun _ =>
  if h : d = p + p then frobPhiEven α β h
  else mkZeroRep 0 0 (by simp) (by simp) (by simp) (by simp)

private def frobEList (α β : ℂ) (d p : ℕ) :
    Fin 4 → (FrobAlg α β →ₐ[ℂ] Matrix (Fin d) (Fin d) ℂ) := fun idx =>
  match idx with
  | ⟨0, _⟩ => frobETriv α β d
  | ⟨1, _⟩ => if h : d = 4 then h ▸ regRep α β else frobETriv α β d
  | ⟨2, _⟩ => if h : d = p + p then frobEInf α β h
              else if h2 : d = (p + 1) + p then frobEI α β h2 else frobETriv α β d
  | ⟨3, _⟩ => if h2 : d = p + (p + 1) then frobEP α β h2 else frobETriv α β d

/-- Kronecker-pencil classification step for `z = 0` indecomposable representations of
`FrobAlg α β` with free dimension variables `d, p, pW, qU`. -/
private lemma isTame_frobAlg_kron {α β : ℂ} {d p pW qU : ℕ}
    (hp_def : p = d / 2) (hdim_sum : pW + qU = d)
    (hpW_pos : 0 < pW) (hqU_pos : 0 < qU)
    {ρ : FrobAlg α β →ₐ[ℂ] Matrix (Fin d) (Fin d) ℂ}
    (X₀ Y₀ : Matrix (Fin qU) (Fin pW) ℂ)
    (hKronInd : IsKronIndec X₀ Y₀)
    (hker0 : ∀ w : Fin pW → ℂ, X₀.mulVec w = 0 → Y₀.mulVec w = 0 → w = 0)
    (hrange_top : ∀ z : Fin qU → ℂ, X₀ᵀ.mulVec z = 0 → Y₀ᵀ.mulVec z = 0 → z = 0)
    (hLift : ∀ {p' q' : ℕ} (hd' : d = p' + q')
      (X₁ Y₁ : Matrix (Fin q') (Fin p') ℂ)
      (QW : (Fin p' → ℂ) ≃ₗ[ℂ] (Fin pW → ℂ))
      (QU : (Fin q' → ℂ) ≃ₗ[ℂ] (Fin qU → ℂ)),
      (∀ w, X₀.mulVec (QW w) = QU (X₁.mulVec w)) →
      (∀ w, Y₀.mulVec (QW w) = QU (Y₁.mulVec w)) →
      IsRepIso ℂ (FrobAlg α β) d ρ
        (hd' ▸ mkZeroRep (blockMat X₁) (blockMat Y₁)
          (blockMat_mul_blockMat _ _) (blockMat_mul_blockMat _ _)
          (blockMat_mul_blockMat _ _) (blockMat_mul_blockMat _ _))) :
    (∃ j : Fin 4, IsRepIso ℂ (FrobAlg α β) d ρ (frobEList α β d p j)) ∨
    (∃ (i : Fin 1) (t : ℂ),
      IsRepIso ℂ (FrobAlg α β) d ρ (evalPolyRep ℂ (FrobAlg α β) d (frobPhiList α β d p i) t)) := by
  by_cases hlt_pq : pW < qU
  · have hKronT : IsKronIndec X₀ᵀ Y₀ᵀ := by
      intro EW EU hEW hEU hEX hEY
      have h1 : EWᵀ * EWᵀ = EWᵀ := by rw [← Matrix.transpose_mul, hEW]
      have h2 : EUᵀ * EUᵀ = EUᵀ := by rw [← Matrix.transpose_mul, hEU]
      have h3 : EWᵀ * X₀ = X₀ * EUᵀ := by
        have := congr_arg Matrix.transpose hEX
        simpa [Matrix.transpose_mul] using this.symm
      have h4 : EWᵀ * Y₀ = Y₀ * EUᵀ := by
        have := congr_arg Matrix.transpose hEY
        simpa [Matrix.transpose_mul] using this.symm
      rcases hKronInd EUᵀ EWᵀ h2 h1 h3 h4 with ⟨hA, hB⟩ | ⟨hA, hB⟩
      · left; exact ⟨by simpa using congr_arg Matrix.transpose hB,
                     by simpa using congr_arg Matrix.transpose hA⟩
      · right; exact ⟨by simpa using congr_arg Matrix.transpose hB,
                      by simpa using congr_arg Matrix.transpose hA⟩
    obtain ⟨m, hq_eq, hp_eq, QUt, QWt, hQX_t, hQY_t⟩ :=
      kronecker_singular_p_ge_q hpW_pos X₀ᵀ Y₀ᵀ hKronT hrange_top (Or.inl hlt_pq)
    have hmp : m = p := by omega
    have hd_eq : d = p + (p + 1) := by omega
    clear hq_eq hp_eq
    subst m
    let M_W : Matrix (Fin pW) (Fin p) ℂ := LinearMap.toMatrix' QWt.toLinearMap
    let M_Wi : Matrix (Fin p) (Fin pW) ℂ := LinearMap.toMatrix' QWt.symm.toLinearMap
    let M_U : Matrix (Fin qU) (Fin (p + 1)) ℂ := LinearMap.toMatrix' QUt.toLinearMap
    let M_Ui : Matrix (Fin (p + 1)) (Fin qU) ℂ := LinearMap.toMatrix' QUt.symm.toLinearMap
    have hMW1 : M_W * M_Wi = 1 := by
      rw [← LinearMap.toMatrix'_comp]
      have : QWt.toLinearMap.comp QWt.symm.toLinearMap = LinearMap.id :=
        LinearMap.ext fun x => QWt.apply_symm_apply x
      rw [this, LinearMap.toMatrix'_id]
    have hMW2 : M_Wi * M_W = 1 := by
      rw [← LinearMap.toMatrix'_comp]
      have : QWt.symm.toLinearMap.comp QWt.toLinearMap = LinearMap.id :=
        LinearMap.ext fun x => QWt.symm_apply_apply x
      rw [this, LinearMap.toMatrix'_id]
    have hMU1 : M_U * M_Ui = 1 := by
      rw [← LinearMap.toMatrix'_comp]
      have : QUt.toLinearMap.comp QUt.symm.toLinearMap = LinearMap.id :=
        LinearMap.ext fun x => QUt.apply_symm_apply x
      rw [this, LinearMap.toMatrix'_id]
    have hMU2 : M_Ui * M_U = 1 := by
      rw [← LinearMap.toMatrix'_comp]
      have : QUt.symm.toLinearMap.comp QUt.toLinearMap = LinearMap.id :=
        LinearMap.ext fun x => QUt.symm_apply_apply x
      rw [this, LinearMap.toMatrix'_id]
    have hX_mat : X₀ᵀ * M_U = M_W * kronIX p := by
      apply Matrix.ext_of_mulVec_single; intro j
      rw [← Matrix.mulVec_mulVec, ← Matrix.mulVec_mulVec,
        LinearMap.toMatrix'_mulVec, LinearMap.toMatrix'_mulVec]
      exact hQX_t (Pi.single j 1)
    have hY_mat : Y₀ᵀ * M_U = M_W * kronIY p := by
      apply Matrix.ext_of_mulVec_single; intro j
      rw [← Matrix.mulVec_mulVec, ← Matrix.mulVec_mulVec,
        LinearMap.toMatrix'_mulVec, LinearMap.toMatrix'_mulVec]
      exact hQY_t (Pi.single j 1)
    have hX_orig : X₀ * M_Wiᵀ = M_Uiᵀ * kronPX p := by
      have h1 := congr_arg Matrix.transpose hX_mat
      simp only [Matrix.transpose_mul, Matrix.transpose_transpose] at h1
      calc X₀ * M_Wiᵀ = (M_Uiᵀ * M_Uᵀ) * X₀ * M_Wiᵀ := by
            rw [← Matrix.transpose_mul, hMU1, Matrix.transpose_one, Matrix.one_mul]
        _ = M_Uiᵀ * (M_Uᵀ * X₀) * M_Wiᵀ := by simp [Matrix.mul_assoc]
        _ = M_Uiᵀ * (kronPX p * M_Wᵀ) * M_Wiᵀ := by rw [h1]; rfl
        _ = M_Uiᵀ * kronPX p * (M_Wᵀ * M_Wiᵀ) := by simp [Matrix.mul_assoc]
        _ = M_Uiᵀ * kronPX p := by
            rw [← Matrix.transpose_mul, hMW2, Matrix.transpose_one, Matrix.mul_one]
    have hY_orig : Y₀ * M_Wiᵀ = M_Uiᵀ * kronPY p := by
      have h1 := congr_arg Matrix.transpose hY_mat
      simp only [Matrix.transpose_mul, Matrix.transpose_transpose] at h1
      calc Y₀ * M_Wiᵀ = (M_Uiᵀ * M_Uᵀ) * Y₀ * M_Wiᵀ := by
            rw [← Matrix.transpose_mul, hMU1, Matrix.transpose_one, Matrix.one_mul]
        _ = M_Uiᵀ * (M_Uᵀ * Y₀) * M_Wiᵀ := by simp [Matrix.mul_assoc]
        _ = M_Uiᵀ * (kronPY p * M_Wᵀ) * M_Wiᵀ := by rw [h1]; rfl
        _ = M_Uiᵀ * kronPY p * (M_Wᵀ * M_Wiᵀ) := by simp [Matrix.mul_assoc]
        _ = M_Uiᵀ * kronPY p := by
            rw [← Matrix.transpose_mul, hMW2, Matrix.transpose_one, Matrix.mul_one]
    let QW : (Fin p → ℂ) ≃ₗ[ℂ] (Fin pW → ℂ) :=
      LinearEquiv.ofLinearMap (Matrix.toLin' M_Wiᵀ) (Matrix.toLin' M_Wᵀ)
        (LinearMap.ext fun w => by
          simp only [LinearMap.comp_apply, LinearMap.id_apply, Matrix.toLin'_apply,
            Matrix.mulVec_mulVec, ← Matrix.transpose_mul, hMW1, Matrix.transpose_one,
            Matrix.one_mulVec])
        (LinearMap.ext fun w => by
          simp only [LinearMap.comp_apply, LinearMap.id_apply, Matrix.toLin'_apply,
            Matrix.mulVec_mulVec, ← Matrix.transpose_mul, hMW2, Matrix.transpose_one,
            Matrix.one_mulVec])
    let QU : (Fin (p + 1) → ℂ) ≃ₗ[ℂ] (Fin qU → ℂ) :=
      LinearEquiv.ofLinearMap (Matrix.toLin' M_Uiᵀ) (Matrix.toLin' M_Uᵀ)
        (LinearMap.ext fun u => by
          simp only [LinearMap.comp_apply, LinearMap.id_apply, Matrix.toLin'_apply,
            Matrix.mulVec_mulVec, ← Matrix.transpose_mul, hMU1, Matrix.transpose_one,
            Matrix.one_mulVec])
        (LinearMap.ext fun u => by
          simp only [LinearMap.comp_apply, LinearMap.id_apply, Matrix.toLin'_apply,
            Matrix.mulVec_mulVec, ← Matrix.transpose_mul, hMU2, Matrix.transpose_one,
            Matrix.one_mulVec])
    left
    refine ⟨⟨3, by norm_num⟩, ?_⟩
    dsimp only [frobEList, frobEP]
    rw [dif_pos hd_eq]
    exact hLift hd_eq (kronPX p) (kronPY p) QW QU
      (fun w => by simp [QW, QU, Matrix.toLin'_apply, Matrix.mulVec_mulVec, hX_orig])
      (fun w => by simp [QW, QU, Matrix.toLin'_apply, Matrix.mulVec_mulVec, hY_orig])
  · by_cases hgt_pq : qU < pW
    · obtain ⟨m, hp_eq, hq_eq, QW, QU, hQX, hQY⟩ :=
        kronecker_singular_p_ge_q hqU_pos X₀ Y₀ hKronInd hker0 (Or.inl hgt_pq)
      have hmp : m = p := by omega
      have hd_eq : d = (p + 1) + p := by omega
      have hne_even : d ≠ p + p := by omega
      clear hp_eq hq_eq
      subst m
      left
      refine ⟨⟨2, by norm_num⟩, ?_⟩
      dsimp only [frobEList, frobEI]
      rw [dif_neg hne_even, dif_pos hd_eq]
      exact hLift hd_eq (kronIX p) (kronIY p) QW QU hQX hQY
    · have heq_pq : qU = pW := by omega
      have hpW_eq_p : pW = p := by omega
      have hd_eq : d = p + p := by omega
      subst qU
      subst pW
      by_cases hall_det : ∀ t : ℂ, (X₀ - t • Y₀).det = 0
      · obtain ⟨m, hp_eq, hq_eq, _, _, _, _⟩ :=
          kronecker_singular_p_ge_q hqU_pos X₀ Y₀ hKronInd hker0 (Or.inr ⟨rfl, hall_det⟩)
        omega
      · push Not at hall_det
        obtain ⟨t₀, ht₀⟩ := hall_det
        have hreg : ∃ a b : ℂ, IsUnit (a • X₀ + b • Y₀) := by
          refine ⟨1, -t₀, ?_⟩
          rw [one_smul, neg_smul, ← sub_eq_add_neg, Matrix.isUnit_iff_isUnit_det]
          exact isUnit_iff_ne_zero.mpr ht₀
        rcases kronecker_regular_case hpW_pos X₀ Y₀ hKronInd hreg with
          ⟨lam, QW0, QU0, hQX0, hQY0⟩ | ⟨QW0, QU0, hQX0, hQY0⟩
        · right
          refine ⟨0, lam, ?_⟩
          dsimp only [frobPhiList]
          rw [dif_pos hd_eq, evalPolyRep_frobPhiEven]
          exact hLift hd_eq (lam • 1 + shiftMat p) 1 QW0 QU0 hQX0
            (fun w => by simpa [Matrix.one_mulVec] using hQY0 w)
        · left
          refine ⟨⟨2, by norm_num⟩, ?_⟩
          dsimp only [frobEList, frobEInf]
          rw [dif_pos hd_eq]
          exact hLift hd_eq 1 (shiftMat p) QW0 QU0
            (fun w => by simpa [Matrix.one_mulVec] using hQX0 w) hQY0

/-- Complete classification of `z = 0` indecomposable representations of `FrobAlg α β`,
proving `IsTame ℂ (FrobAlg α β)` for all `α ≠ 0`, `β ≠ 0`. -/
lemma isTame_frobAlg {α β : ℂ} (hα : α ≠ 0) (hβ : β ≠ 0) :
    IsTame ℂ (FrobAlg α β) := by
  intro d hd
  let p : ℕ := d / 2
  refine ⟨1, frobPhiList α β d p, 4, frobEList α β d p, ?_⟩
  intro ρ hind
  by_cases hz : ρ (fz α β) ≠ 0
  · left
    have hd4 : d = 4 := frob_dim_eq_four_of_z_ne_zero hα hβ hind hz
    refine ⟨⟨1, by norm_num⟩, ?_⟩
    subst hd4
    simpa [frobEList] using frob_iso_regRep_of_z_ne_zero hα hβ hind hz
  · push Not at hz
    let X : Matrix (Fin d) (Fin d) ℂ := ρ (fx α β)
    let Y : Matrix (Fin d) (Fin d) ℂ := ρ (fy α β)
    have hXX : X * X = 0 := by
      change ρ (fx α β) * ρ (fx α β) = 0
      rw [← map_mul, show fx α β * fx α β = α • fz α β by rw [eq_iff]; simp [fx, fz],
        map_smul, hz, smul_zero]
    have hYY : Y * Y = 0 := by
      change ρ (fy α β) * ρ (fy α β) = 0
      rw [← map_mul, show fy α β * fy α β = β • fz α β by rw [eq_iff]; simp [fy, fz],
        map_smul, hz, smul_zero]
    have hXY : X * Y = 0 := by
      change ρ (fx α β) * ρ (fy α β) = 0
      rw [← map_mul, show fx α β * fy α β = fz α β by rw [eq_iff]; simp [fx, fy, fz], hz]
    have hYX : Y * X = 0 := by
      change ρ (fy α β) * ρ (fx α β) = 0
      rw [← map_mul, show fy α β * fx α β = 0 by rw [eq_iff]; simp [fx, fy], map_zero]
    have hcomm_iff : ∀ E : Matrix (Fin d) (Fin d) ℂ,
        E * X = X * E → E * Y = Y * E → ∀ a : FrobAlg α β, E * ρ a = ρ a * E := by
      intro E hEX hEY a
      conv_lhs => rw [decomp a]
      conv_rhs => rw [decomp a]
      simp only [map_add, map_smul, map_one, hz, smul_zero, add_zero, mul_add, add_mul,
        Matrix.mul_smul, Matrix.smul_mul, Matrix.mul_one, Matrix.one_mul]
      rw [hEX, hEY]
    let U : Submodule ℂ (Fin d → ℂ) :=
      LinearMap.range (Matrix.toLin' X) ⊔ LinearMap.range (Matrix.toLin' Y)
    obtain ⟨W, hW₀⟩ := Submodule.exists_isCompl U
    have hW : IsCompl W U := hW₀.symm
    have hU_kill : ∀ u ∈ U, X.mulVec u = 0 ∧ Y.mulVec u = 0 := by
      intro u hu
      rw [Submodule.mem_sup] at hu
      rcases hu with ⟨_, ⟨w₁, rfl⟩, _, ⟨w₂, rfl⟩, rfl⟩
      simp only [Matrix.toLin'_apply, Matrix.mulVec_add, Matrix.mulVec_mulVec,
        hXX, hYY, hXY, hYX, Matrix.zero_mulVec, add_zero, and_self]
    by_cases htriv : ∃ w ∈ W, w ≠ 0 ∧ X.mulVec w = 0 ∧ Y.mulVec w = 0
    · left
      rcases htriv with ⟨w, hwW, hwne, hwX, hwY⟩
      let L1 : Submodule ℂ (Fin d → ℂ) := Submodule.span ℂ {w}
      have hL1W : L1 ≤ W := Submodule.span_le.mpr (Set.singleton_subset_iff.mpr hwW)
      obtain ⟨C', hC'⟩ := Submodule.exists_isCompl (L1.comap W.subtype)
      let H : Submodule ℂ (Fin d → ℂ) := C'.map W.subtype
      have hcomp_triv : IsCompl L1 (H ⊔ U) := by
        refine ⟨?_, ?_⟩
        · rw [Submodule.disjoint_def]
          intro x hxL hxHU
          rw [Submodule.mem_sup] at hxHU
          rcases hxHU with ⟨h, hh, u, hu, rfl⟩
          have hhW : h ∈ W := by rcases hh with ⟨⟨y, hy⟩, _, rfl⟩; exact hy
          have huW : u ∈ W := by
            have : h + u ∈ W := hL1W hxL
            simpa using W.sub_mem this hhW
          have hu0 : u = 0 := Submodule.disjoint_def.mp hW.disjoint u huW hu
          rw [hu0, add_zero] at hxL ⊢
          rcases hh with ⟨⟨y, hy⟩, hyC, rfl⟩
          have hyL : (⟨y, hy⟩ : W) ∈ L1.comap W.subtype := hxL
          have := Submodule.disjoint_def.mp hC'.disjoint ⟨y, hy⟩ hyL hyC
          exact congr_arg Subtype.val this
        · rw [codisjoint_iff]
          have hWU : L1 ⊔ H = W := by
            apply le_antisymm
            · exact sup_le hL1W (by rintro _ ⟨⟨y, hy⟩, _, rfl⟩; exact hy)
            · intro x hxW
              have htop : (⟨x, hxW⟩ : W) ∈ (L1.comap W.subtype) ⊔ C' := by
                rw [hC'.codisjoint.eq_top]; trivial
              rw [Submodule.mem_sup] at htop
              rcases htop with ⟨a, ha, b, hb, hab⟩
              have hx_eq : x = (a : Fin d → ℂ) + (b : Fin d → ℂ) :=
                (congr_arg Subtype.val hab).symm
              rw [hx_eq]
              exact Submodule.add_mem_sup ha ⟨b, hb, rfl⟩
          rw [← sup_assoc, hWU, hW.codisjoint.eq_top]
      let proj1 : (Fin d → ℂ) →ₗ[ℂ] L1 := Submodule.projectionOnto L1 (H ⊔ U) hcomp_triv
      let eLin : (Fin d → ℂ) →ₗ[ℂ] (Fin d → ℂ) := L1.subtype.comp proj1
      let E : Matrix (Fin d) (Fin d) ℂ := LinearMap.toMatrix' eLin
      have hE_mv : ∀ z, E.mulVec z = eLin z := fun z => LinearMap.toMatrix'_mulVec eLin z
      have hEE : E * E = E := by
        apply Matrix.ext_of_mulVec_single; intro j
        rw [← Matrix.mulVec_mulVec, hE_mv, hE_mv]
        exact congr_arg Subtype.val
          (Submodule.projectionOnto_apply_left hcomp_triv (proj1 (Pi.single j 1)))
      have hEX : E * X = X * E := by
        apply Matrix.ext_of_mulVec_single; intro j
        rw [← Matrix.mulVec_mulVec, ← Matrix.mulVec_mulVec, hE_mv, hE_mv]
        have h1 : eLin (X.mulVec (Pi.single j 1)) = 0 := by
          have hmem : X.mulVec (Pi.single j 1) ∈ H ⊔ U :=
            (le_sup_right : U ≤ H ⊔ U) ((le_sup_left : _ ≤ U) ⟨Pi.single j 1, rfl⟩)
          exact congr_arg Subtype.val
            (Submodule.projectionOnto_apply_right hcomp_triv ⟨_, hmem⟩)
        have h2 : X.mulVec (eLin (Pi.single j 1)) = 0 := by
          have hmem := (proj1 (Pi.single j 1)).2
          rw [Submodule.mem_span_singleton] at hmem
          rcases hmem with ⟨r, hr⟩
          change X.mulVec (proj1 (Pi.single j 1) : Fin d → ℂ) = 0
          rw [← hr, Matrix.mulVec_smul, hwX, smul_zero]
        rw [h1, h2]
      have hEY : E * Y = Y * E := by
        apply Matrix.ext_of_mulVec_single; intro j
        rw [← Matrix.mulVec_mulVec, ← Matrix.mulVec_mulVec, hE_mv, hE_mv]
        have h1 : eLin (Y.mulVec (Pi.single j 1)) = 0 := by
          have hmem : Y.mulVec (Pi.single j 1) ∈ H ⊔ U :=
            (le_sup_right : U ≤ H ⊔ U) ((le_sup_right : _ ≤ U) ⟨Pi.single j 1, rfl⟩)
          exact congr_arg Subtype.val
            (Submodule.projectionOnto_apply_right hcomp_triv ⟨_, hmem⟩)
        have h2 : Y.mulVec (eLin (Pi.single j 1)) = 0 := by
          have hmem := (proj1 (Pi.single j 1)).2
          rw [Submodule.mem_span_singleton] at hmem
          rcases hmem with ⟨r, hr⟩
          change Y.mulVec (proj1 (Pi.single j 1) : Fin d → ℂ) = 0
          rw [← hr, Matrix.mulVec_smul, hwY, smul_zero]
        rw [h1, h2]
      have hEne0 : E ≠ 0 := by
        intro h0
        have := congr_arg (fun M : Matrix (Fin d) (Fin d) ℂ => M.mulVec w) h0
        have hw_mem : w ∈ L1 := Submodule.subset_span rfl
        have hew : eLin w = w :=
          congr_arg Subtype.val (Submodule.projectionOnto_apply_left hcomp_triv ⟨w, hw_mem⟩)
        rw [hE_mv, hew, Matrix.zero_mulVec] at this
        exact hwne this
      have hE1 : E = 1 := (hind.2 E hEE (hcomm_iff E hEX hEY)).resolve_left hEne0
      have hX0 : X = 0 := by
        apply Matrix.ext_of_mulVec_single; intro j
        have hmem : Pi.single j (1 : ℂ) ∈ L1 := by
          have : eLin (Pi.single j 1) = Pi.single j 1 := by
            rw [← hE_mv, hE1, Matrix.one_mulVec]
          rw [← this]; exact (proj1 (Pi.single j 1)).2
        rw [Submodule.mem_span_singleton] at hmem
        rcases hmem with ⟨r, hr⟩
        rw [← hr, Matrix.mulVec_smul, hwX, smul_zero, Matrix.zero_mulVec]
      have hY0 : Y = 0 := by
        apply Matrix.ext_of_mulVec_single; intro j
        have hmem : Pi.single j (1 : ℂ) ∈ L1 := by
          have : eLin (Pi.single j 1) = Pi.single j 1 := by
            rw [← hE_mv, hE1, Matrix.one_mulVec]
          rw [← this]; exact (proj1 (Pi.single j 1)).2
        rw [Submodule.mem_span_singleton] at hmem
        rcases hmem with ⟨r, hr⟩
        rw [← hr, Matrix.mulVec_smul, hwY, smul_zero, Matrix.zero_mulVec]
      refine ⟨⟨0, by norm_num⟩, ?_⟩
      dsimp only [frobEList, frobETriv]
      apply isRepIso_mkZeroRep_of_equiv hz _ _ _ _ (LinearEquiv.refl ℂ (Fin d → ℂ))
      · intro z; simp [X] at hX0; rw [hX0, Matrix.zero_mulVec]; simp
      · intro z; simp [Y] at hY0; rw [hY0, Matrix.zero_mulVec]; simp
    · push Not at htriv
      let pW : ℕ := Module.finrank ℂ W
      let qU : ℕ := Module.finrank ℂ U
      have hdim_sum : pW + qU = d := by
        have h1 := Submodule.finrank_sup_add_finrank_inf_eq W U
        rw [hW.codisjoint.eq_top, hW.disjoint.eq_bot, finrank_bot, add_zero] at h1
        simpa [pW, qU, Module.finrank_pi_fintype] using h1.symm
      let bW : (Fin pW → ℂ) ≃ₗ[ℂ] W := (Module.finBasis ℂ W).equivFun.symm
      let bU : (Fin qU → ℂ) ≃ₗ[ℂ] U := (Module.finBasis ℂ U).equivFun.symm
      let eProd : (Fin (pW + qU) → ℂ) ≃ₗ[ℂ] (Fin pW → ℂ) × (Fin qU → ℂ) :=
        { toFun := fun f => (fun i => f (finSumFinEquiv (Sum.inl i)),
                             fun j => f (finSumFinEquiv (Sum.inr j)))
          invFun := fun fg k => match finSumFinEquiv.symm k with
            | Sum.inl i => fg.1 i
            | Sum.inr j => fg.2 j
          left_inv := fun f => by
            ext k; dsimp only
            cases h : finSumFinEquiv.symm k with
            | inl i =>
              dsimp only
              have hk : k = finSumFinEquiv (Sum.inl i) := (finSumFinEquiv.symm_apply_eq).mp h
              rw [← hk]
            | inr j =>
              dsimp only
              have hk : k = finSumFinEquiv (Sum.inr j) := (finSumFinEquiv.symm_apply_eq).mp h
              rw [← hk]
          right_inv := fun fg => by ext i <;> simp
          map_add' := fun _ _ => rfl
          map_smul' := fun _ _ => rfl }
      let eSum : (W × U) ≃ₗ[ℂ] (Fin d → ℂ) := Submodule.prodEquivOfIsCompl W U hW
      let eWU : (Fin (pW + qU) → ℂ) ≃ₗ[ℂ] (Fin d → ℂ) :=
        eProd.trans ((bW.prodCongr bU).trans eSum)
      have heWU_apply : ∀ (w : Fin pW → ℂ) (u : Fin qU → ℂ),
          eWU (eProd.symm (w, u)) = (bW w : Fin d → ℂ) + (bU u : Fin d → ℂ) := by
        intro w u
        simp only [eWU, eSum, LinearEquiv.trans_apply, LinearEquiv.apply_symm_apply,
          LinearEquiv.prodCongr_apply]
        rfl
      have hblock_eProd : ∀ (M : Matrix (Fin qU) (Fin pW) ℂ) (w : Fin pW → ℂ) (u : Fin qU → ℂ),
          (blockMat M).mulVec (eProd.symm (w, u)) = eProd.symm (0, M.mulVec w) := by
        intro M w u
        have hdec : eProd.symm (w, u) = eProd.symm (w, 0) + eProd.symm (0, u) := by
          rw [← map_add]; simp
        rw [hdec, Matrix.mulVec_add]
        have hinl : (blockMat M).mulVec (eProd.symm (w, 0)) = eProd.symm (0, M.mulVec w) :=
          blockMat_mulVec_inl M w
        have hinr : (blockMat M).mulVec (eProd.symm (0, u)) = 0 :=
          blockMat_mulVec_inr M u
        rw [hinl, hinr, add_zero]
      let Xlin : (Fin pW → ℂ) →ₗ[ℂ] (Fin qU → ℂ) :=
        bU.symm.toLinearMap.comp
          (LinearMap.codRestrict U ((Matrix.toLin' X).comp (W.subtype.comp bW.toLinearMap))
            fun w => (le_sup_left : _ ≤ U) ⟨(bW w : Fin d → ℂ), rfl⟩)
      let Ylin : (Fin pW → ℂ) →ₗ[ℂ] (Fin qU → ℂ) :=
        bU.symm.toLinearMap.comp
          (LinearMap.codRestrict U ((Matrix.toLin' Y).comp (W.subtype.comp bW.toLinearMap))
            fun w => (le_sup_right : _ ≤ U) ⟨(bW w : Fin d → ℂ), rfl⟩)
      let X₀ : Matrix (Fin qU) (Fin pW) ℂ := LinearMap.toMatrix' Xlin
      let Y₀ : Matrix (Fin qU) (Fin pW) ℂ := LinearMap.toMatrix' Ylin
      have hX₀_mv : ∀ w : Fin pW → ℂ,
          (bU (X₀.mulVec w) : Fin d → ℂ) = X.mulVec (bW w : Fin d → ℂ) := by
        intro w
        rw [LinearMap.toMatrix'_mulVec Xlin w]
        change (bU (bU.symm ⟨X.mulVec (bW w : Fin d → ℂ), _⟩) : Fin d → ℂ) = _
        rw [bU.apply_symm_apply]
      have hY₀_mv : ∀ w : Fin pW → ℂ,
          (bU (Y₀.mulVec w) : Fin d → ℂ) = Y.mulVec (bW w : Fin d → ℂ) := by
        intro w
        rw [LinearMap.toMatrix'_mulVec Ylin w]
        change (bU (bU.symm ⟨Y.mulVec (bW w : Fin d → ℂ), _⟩) : Fin d → ℂ) = _
        rw [bU.apply_symm_apply]
      have hX_block : ∀ f : Fin (pW + qU) → ℂ,
          X.mulVec (eWU f) = eWU ((blockMat X₀).mulVec f) := by
        intro f
        obtain ⟨⟨w, u⟩, rfl⟩ := eProd.symm.surjective f
        rw [heWU_apply, Matrix.mulVec_add, (hU_kill (bU u) (bU u).2).1, add_zero, ← hX₀_mv,
          hblock_eProd, heWU_apply, map_zero, Submodule.coe_zero, zero_add]
      have hY_block : ∀ f : Fin (pW + qU) → ℂ,
          Y.mulVec (eWU f) = eWU ((blockMat Y₀).mulVec f) := by
        intro f
        obtain ⟨⟨w, u⟩, rfl⟩ := eProd.symm.surjective f
        rw [heWU_apply, Matrix.mulVec_add, (hU_kill (bU u) (bU u).2).2, add_zero, ← hY₀_mv,
          hblock_eProd, heWU_apply, map_zero, Submodule.coe_zero, zero_add]
      have hker0 : ∀ w : Fin pW → ℂ, X₀.mulVec w = 0 → Y₀.mulVec w = 0 → w = 0 := by
        intro w hXw hYw
        by_contra hne
        have hbw_ne : (bW w : Fin d → ℂ) ≠ 0 := by
          intro h0; apply hne; apply bW.injective; rw [map_zero]; exact Subtype.ext h0
        have hXbw : X.mulVec (bW w : Fin d → ℂ) = 0 := by
          rw [← hX₀_mv, hXw, map_zero, Submodule.coe_zero]
        have hYbw : Y.mulVec (bW w : Fin d → ℂ) = 0 := by
          rw [← hY₀_mv, hYw, map_zero, Submodule.coe_zero]
        exact htriv (bW w) (bW w).2 hbw_ne hXbw hYbw
      have hrange_top : ∀ z : Fin qU → ℂ,
          (X₀ᵀ.mulVec z = 0 → Y₀ᵀ.mulVec z = 0 → z = 0) := by
        intro z hXz hYz
        have hdot : ∀ u : Fin qU → ℂ, dotProduct z u = 0 := by
          intro u
          have huU : (bU u : Fin d → ℂ) ∈ U := (bU u).2
          rw [Submodule.mem_sup] at huU
          rcases huU with ⟨_, ⟨v₁, rfl⟩, _, ⟨v₂, rfl⟩, hvu⟩
          let g₁ := eProd (eWU.symm v₁)
          let g₂ := eProd (eWU.symm v₂)
          have hv₁_eq : v₁ = (bW g₁.1 : Fin d → ℂ) + (bU g₁.2 : Fin d → ℂ) := by
            have := heWU_apply g₁.1 g₁.2
            simpa [g₁] using this
          have hv₂_eq : v₂ = (bW g₂.1 : Fin d → ℂ) + (bU g₂.2 : Fin d → ℂ) := by
            have := heWU_apply g₂.1 g₂.2
            simpa [g₂] using this
          have hu_eq : u = X₀.mulVec g₁.1 + Y₀.mulVec g₂.1 := by
            apply bU.injective
            apply Subtype.ext
            rw [map_add, Submodule.coe_add, hX₀_mv, hY₀_mv, ← hvu, Matrix.toLin'_apply,
              Matrix.toLin'_apply, hv₁_eq, hv₂_eq, Matrix.mulVec_add, Matrix.mulVec_add,
              (hU_kill (bU g₁.2) (bU g₁.2).2).1, (hU_kill (bU g₂.2) (bU g₂.2).2).2,
              add_zero, add_zero]
          rw [hu_eq, dotProduct_add, Matrix.dotProduct_mulVec, Matrix.dotProduct_mulVec,
            ← Matrix.mulVec_transpose, ← Matrix.mulVec_transpose, hXz, hYz,
            zero_dotProduct, zero_dotProduct, add_zero]
        ext j
        have := hdot (Pi.single j 1)
        simpa [dotProduct, Pi.single_apply] using this
      have hpW_pos : 0 < pW := by
        by_contra h0
        have hp0 : pW = 0 := by omega
        have hq0 : qU = 0 := by
          by_contra hqne
          have hqpos : 0 < qU := by omega
          have hz0 : (Pi.single (⟨0, hqpos⟩ : Fin qU) (1 : ℂ) : Fin qU → ℂ) = 0 :=
            hrange_top (Pi.single ⟨0, hqpos⟩ 1)
              (by ext i; exact Fin.elim0 (hp0 ▸ i))
              (by ext i; exact Fin.elim0 (hp0 ▸ i))
          have := congr_fun hz0 ⟨0, hqpos⟩; simp at this
        omega
      have hqU_pos : 0 < qU := by
        by_contra h0
        have hq0 : qU = 0 := by omega
        have hw0 : (Pi.single (⟨0, hpW_pos⟩ : Fin pW) (1 : ℂ) : Fin pW → ℂ) = 0 :=
          hker0 (Pi.single ⟨0, hpW_pos⟩ 1)
            (by ext i; exact Fin.elim0 (hq0 ▸ i))
            (by ext i; exact Fin.elim0 (hq0 ▸ i))
        have := congr_fun hw0 ⟨0, hpW_pos⟩; simp at this
      have hKronInd : IsKronIndec X₀ Y₀ := by
        intro EW EU hEW hEU hEX hEY
        let eBlock : (Fin (pW + qU) → ℂ) →ₗ[ℂ] (Fin (pW + qU) → ℂ) :=
          eProd.symm.toLinearMap.comp
            ((LinearMap.prodMap (Matrix.toLin' EW) (Matrix.toLin' EU)).comp eProd.toLinearMap)
        let E : Matrix (Fin d) (Fin d) ℂ :=
          LinearMap.toMatrix' (eWU.toLinearMap.comp (eBlock.comp eWU.symm.toLinearMap))
        have hE_mv : ∀ z, E.mulVec z = eWU (eBlock (eWU.symm z)) := fun z =>
          LinearMap.toMatrix'_mulVec _ z
        have hEE : E * E = E := by
          apply Matrix.ext_of_mulVec_single; intro j
          rw [← Matrix.mulVec_mulVec, hE_mv, hE_mv, eWU.symm_apply_apply]
          congr 1
          obtain ⟨⟨w, u⟩, hwu⟩ := eProd.symm.surjective (eWU.symm (Pi.single j 1))
          rw [← hwu]
          simp [eBlock, Matrix.toLin'_apply, Matrix.mulVec_mulVec, hEW, hEU]
        have hEX_E : E * X = X * E := by
          apply Matrix.ext_of_mulVec_single; intro j
          rw [← Matrix.mulVec_mulVec, ← Matrix.mulVec_mulVec, hE_mv, hE_mv]
          obtain ⟨⟨w, u⟩, hwu⟩ := eProd.symm.surjective (eWU.symm (Pi.single j 1))
          have hj : Pi.single j (1 : ℂ) = eWU (eProd.symm (w, u)) := by
            rw [hwu, eWU.apply_symm_apply]
          rw [hj, eWU.symm_apply_apply, hX_block]
          have hblock_apply : eBlock (eProd.symm (w, u)) =
              eProd.symm (EW.mulVec w, EU.mulVec u) := by
            simp [eBlock, Matrix.toLin'_apply]
          rw [hblock_apply, hX_block, eWU.symm_apply_apply]
          congr 1
          rw [hblock_eProd, hblock_eProd]
          simp [eBlock, Matrix.toLin'_apply, Matrix.mulVec_mulVec, hEX]
        have hEY_E : E * Y = Y * E := by
          apply Matrix.ext_of_mulVec_single; intro j
          rw [← Matrix.mulVec_mulVec, ← Matrix.mulVec_mulVec, hE_mv, hE_mv]
          obtain ⟨⟨w, u⟩, hwu⟩ := eProd.symm.surjective (eWU.symm (Pi.single j 1))
          have hj : Pi.single j (1 : ℂ) = eWU (eProd.symm (w, u)) := by
            rw [hwu, eWU.apply_symm_apply]
          rw [hj, eWU.symm_apply_apply, hY_block]
          have hblock_apply : eBlock (eProd.symm (w, u)) =
              eProd.symm (EW.mulVec w, EU.mulVec u) := by
            simp [eBlock, Matrix.toLin'_apply]
          rw [hblock_apply, hY_block, eWU.symm_apply_apply]
          congr 1
          rw [hblock_eProd, hblock_eProd]
          simp [eBlock, Matrix.toLin'_apply, Matrix.mulVec_mulVec, hEY]
        rcases hind.2 E hEE (hcomm_iff E hEX_E hEY_E) with hE0 | hE1
        · left
          refine ⟨?_, ?_⟩
          · apply Matrix.ext_of_mulVec_single; intro j
            rw [Matrix.zero_mulVec]
            have h1 := congr_arg (fun M : Matrix (Fin d) (Fin d) ℂ =>
              M.mulVec (eWU (eProd.symm (Pi.single j 1, 0)))) hE0
            rw [hE_mv, eWU.symm_apply_apply, Matrix.zero_mulVec] at h1
            have h2 : eBlock (eProd.symm (Pi.single j 1, 0)) = 0 :=
              eWU.injective (h1.trans (map_zero eWU).symm)
            have h3 := congr_arg (fun z => (eProd z).1) h2
            simpa [eBlock, Matrix.toLin'_apply] using h3
          · apply Matrix.ext_of_mulVec_single; intro j
            rw [Matrix.zero_mulVec]
            have h1 := congr_arg (fun M : Matrix (Fin d) (Fin d) ℂ =>
              M.mulVec (eWU (eProd.symm (0, Pi.single j 1)))) hE0
            rw [hE_mv, eWU.symm_apply_apply, Matrix.zero_mulVec] at h1
            have h2 : eBlock (eProd.symm (0, Pi.single j 1)) = 0 :=
              eWU.injective (h1.trans (map_zero eWU).symm)
            have h3 := congr_arg (fun z => (eProd z).2) h2
            simpa [eBlock, Matrix.toLin'_apply] using h3
        · right
          refine ⟨?_, ?_⟩
          · apply Matrix.ext_of_mulVec_single; intro j
            rw [Matrix.one_mulVec]
            have h1 := congr_arg (fun M : Matrix (Fin d) (Fin d) ℂ =>
              M.mulVec (eWU (eProd.symm (Pi.single j 1, 0)))) hE1
            rw [hE_mv, eWU.symm_apply_apply, Matrix.one_mulVec] at h1
            have h2 : eBlock (eProd.symm (Pi.single j 1, 0)) = eProd.symm (Pi.single j 1, 0) :=
              eWU.injective h1
            have h3 := congr_arg (fun z => (eProd z).1) h2
            simpa [eBlock, Matrix.toLin'_apply] using h3
          · apply Matrix.ext_of_mulVec_single; intro j
            rw [Matrix.one_mulVec]
            have h1 := congr_arg (fun M : Matrix (Fin d) (Fin d) ℂ =>
              M.mulVec (eWU (eProd.symm (0, Pi.single j 1)))) hE1
            rw [hE_mv, eWU.symm_apply_apply, Matrix.one_mulVec] at h1
            have h2 : eBlock (eProd.symm (0, Pi.single j 1)) = eProd.symm (0, Pi.single j 1) :=
              eWU.injective h1
            have h3 := congr_arg (fun z => (eProd z).2) h2
            simpa [eBlock, Matrix.toLin'_apply] using h3
      have hLift : ∀ {p' q' : ℕ} (hd' : d = p' + q')
          (X₁ Y₁ : Matrix (Fin q') (Fin p') ℂ)
          (QW : (Fin p' → ℂ) ≃ₗ[ℂ] (Fin pW → ℂ))
          (QU : (Fin q' → ℂ) ≃ₗ[ℂ] (Fin qU → ℂ)),
          (∀ w, X₀.mulVec (QW w) = QU (X₁.mulVec w)) →
          (∀ w, Y₀.mulVec (QW w) = QU (Y₁.mulVec w)) →
          IsRepIso ℂ (FrobAlg α β) d ρ
            (hd' ▸ mkZeroRep (blockMat X₁) (blockMat Y₁)
              (blockMat_mul_blockMat _ _) (blockMat_mul_blockMat _ _)
              (blockMat_mul_blockMat _ _) (blockMat_mul_blockMat _ _)) := by
        intro p' q' hd' X₁ Y₁ QW QU hQX hQY
        subst hd'
        let eProd' : (Fin (p' + q') → ℂ) ≃ₗ[ℂ] (Fin p' → ℂ) × (Fin q' → ℂ) :=
          { toFun := fun f => (fun i => f (finSumFinEquiv (Sum.inl i)),
                               fun j => f (finSumFinEquiv (Sum.inr j)))
            invFun := fun fg k => match finSumFinEquiv.symm k with
              | Sum.inl i => fg.1 i
              | Sum.inr j => fg.2 j
            left_inv := fun f => by
              ext k; dsimp only
              cases h : finSumFinEquiv.symm k with
              | inl i =>
                dsimp only
                have hk : k = finSumFinEquiv (Sum.inl i) := (finSumFinEquiv.symm_apply_eq).mp h
                rw [← hk]
              | inr j =>
                dsimp only
                have hk : k = finSumFinEquiv (Sum.inr j) := (finSumFinEquiv.symm_apply_eq).mp h
                rw [← hk]
            right_inv := fun fg => by ext i <;> simp
            map_add' := fun _ _ => rfl
            map_smul' := fun _ _ => rfl }
        let Qfull : (Fin (p' + q') → ℂ) ≃ₗ[ℂ] (Fin (p' + q') → ℂ) :=
          eProd'.trans ((QW.prodCongr QU).trans (eProd.symm.trans eWU))
        have hblock_eProd' : ∀ (M : Matrix (Fin q') (Fin p') ℂ) (w : Fin p' → ℂ) (u : Fin q' → ℂ),
            (blockMat M).mulVec (eProd'.symm (w, u)) = eProd'.symm (0, M.mulVec w) := by
          intro M w u
          have hdec : eProd'.symm (w, u) = eProd'.symm (w, 0) + eProd'.symm (0, u) := by
            rw [← map_add]; simp
          rw [hdec, Matrix.mulVec_add]
          have hinl : (blockMat M).mulVec (eProd'.symm (w, 0)) = eProd'.symm (0, M.mulVec w) :=
            blockMat_mulVec_inl M w
          have hinr : (blockMat M).mulVec (eProd'.symm (0, u)) = 0 :=
            blockMat_mulVec_inr M u
          rw [hinl, hinr, add_zero]
        have hQf : ∀ (a : Fin p' → ℂ) (b : Fin q' → ℂ),
            Qfull (eProd'.symm (a, b)) = eWU (eProd.symm (QW a, QU b)) := fun a b => by
          simp [Qfull]
        apply isRepIso_mkZeroRep_of_equiv hz _ _ _ _ Qfull
        · intro f
          obtain ⟨⟨w, u⟩, rfl⟩ := eProd'.symm.surjective f
          change X.mulVec (Qfull (eProd'.symm (w, u))) =
            Qfull ((blockMat X₁).mulVec (eProd'.symm (w, u)))
          rw [hQf, hX_block, hblock_eProd, hblock_eProd', hQf, map_zero, hQX]
        · intro f
          obtain ⟨⟨w, u⟩, rfl⟩ := eProd'.symm.surjective f
          change Y.mulVec (Qfull (eProd'.symm (w, u))) =
            Qfull ((blockMat Y₁).mulVec (eProd'.symm (w, u)))
          rw [hQf, hY_block, hblock_eProd, hblock_eProd', hQf, map_zero, hQY]
      exact isTame_frobAlg_kron rfl hdim_sum hpW_pos hqU_pos X₀ Y₀
        hKronInd hker0 hrange_top hLift

/-! ## Part 3: Final Disproof of all three disjuncts of `OMA.S_mo_292268.main` -/

theorem disproof_main :
    ¬ ((∀ (k : Type) [Field k] [IsAlgClosed k]
        (A : Type) [Ring A] [Algebra k A] [Module.Finite k A]
        (Q : AdmissibleBoundQuiver k A),
          IsTame k A ↔ AllIndecOver01Lambda k A Q) ∨
      (∀ (k : Type) [Field k] [IsAlgClosed k]
        (A : Type) [Ring A] [Algebra k A] [Module.Finite k A]
        (Q : AdmissibleBoundQuiver k A),
          IsTame k A ↔ AllIndecOverPrimeFieldLambda k A Q) ∨
      (∀ (k : Type) [Field k] [IsAlgClosed k]
        (A : Type) [Ring A] [Algebra k A] [Module.Finite k A],
          IsTame k A ↔ HasIntrinsicPrimeFieldForm k A)) := by
  rintro (h1 | h2 | h3)
  · obtain ⟨α, β, hα, hβ, hindep⟩ := exists_algIndep_pair
    have h01 : AllIndecOver01Lambda ℂ (FrobAlg α β) (frobQuiver α β) :=
      (h1 ℂ (FrobAlg α β) (frobQuiver α β)).mp (isTame_frobAlg hα hβ)
    apply not_allIndecOverPrimeField hindep
    intro d ρ hind
    obtain ⟨P, lam, hP⟩ := h01 d ρ hind
    refine ⟨P, lam, fun a r c => ?_⟩
    rcases hP a r c with h0 | h1' | hlam
    · rw [h0]; exact (Subfield.closure _).zero_mem
    · rw [h1']; exact (Subfield.closure _).one_mem
    · rw [hlam]; exact Subfield.subset_closure (Set.mem_singleton lam)
  · obtain ⟨α, β, hα, hβ, hindep⟩ := exists_algIndep_pair
    have hF : AllIndecOverPrimeFieldLambda ℂ (FrobAlg α β) (frobQuiver α β) :=
      (h2 ℂ (FrobAlg α β) (frobQuiver α β)).mp (isTame_frobAlg hα hβ)
    exact not_allIndecOverPrimeField hindep hF
  · have htame : IsTame (AlgebraicClosure ℚ) (K3 (AlgebraicClosure ℚ)) :=
      (h3 (AlgebraicClosure ℚ) (K3 (AlgebraicClosure ℚ))).mpr K3.hasIntrinsic_algClosure_rat
    exact K3.not_isTame_K3 htame

end MO292268Proof

theorem OMA.disproof : ¬ (type_of% @OMA.S_mo_292268.main) :=
  MO292268Proof.disproof_main
