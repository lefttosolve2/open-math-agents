import OMAStatements.S_mo_260117

/-!
# Proof of `mo-260117`: Character Theory for Quaternionic Representations of Finite Groups

This file proves `OMA.S_mo_260117.main` in three self-contained parts:
- Part 1: Frobenius-Schur indicator formula, irreducible trichotomy, and vanishing for
  abelian and odd-order groups;
- Part 2: Maschke character decomposition, Brauer's Permutation Lemma, weighted
  involution identity, and exact quaternionic count formula;
- Part 3: Explicit `D₈` vs. `Q₈` character-table-equivalence obstruction.
-/

namespace OMA.Proof_mo_260117

open OMA.S_mo_260117
open scoped Matrix

universe u v

/-! ## Part 1: Frobenius-Schur Classification for Arbitrary Finite Groups -/

section Part1

variable {k : Type u} {G : Type v} {V : Type u}
  [Field k] [Group G] [AddCommGroup V] [Module k V]

/-- Equivalence between `G`-invariant bilinear forms on `V` and intertwiners `ρ → ρ.dual`. -/
def invBilinEquivIntertwining (ρ : Representation k G V) :
    invBilinSubmodule ρ ≃ₗ[k] Representation.IntertwiningMap ρ ρ.dual where
  toFun B :=
    { toLinearMap := B.1
      isIntertwining' := fun g => by
        ext v w
        have h := B.2 g v (ρ g⁻¹ w)
        simp only [LinearMap.comp_apply, Representation.dual_apply, Module.Dual.transpose_apply]
        have hinv : ρ g (ρ g⁻¹ w) = w := by
          rw [← Module.End.mul_apply, ← map_mul, mul_inv_cancel, map_one, Module.End.one_apply]
        rw [hinv] at h
        exact h }
  map_add' _ _ := rfl
  map_smul' _ _ := rfl
  invFun f :=
    ⟨f.toLinearMap, fun g v w => by
      have h := LinearMap.congr_fun (LinearMap.congr_fun (f.isIntertwining' g) v) (ρ g w)
      simp only [LinearMap.comp_apply, Representation.dual_apply, Module.Dual.transpose_apply] at h
      have hinv : ρ g⁻¹ (ρ g w) = w := by
        rw [← Module.End.mul_apply, ← map_mul, inv_mul_cancel, map_one, Module.End.one_apply]
      rw [hinv] at h
      exact h⟩
  left_inv _ := rfl
  right_inv _ := rfl

/-- Congruence representation of `G` on `Matrix (Fin n) (Fin n) k` induced by a finite basis `e`:
`g · A = (M g)ᵀ * A * (M g)` where `M g = toMatrix e e (ρ g⁻¹)`. -/
noncomputable def matBilinRep {n : Nat} (ρ : Representation k G V) (e : Module.Basis (Fin n) k V) :
    Representation k G (Matrix (Fin n) (Fin n) k) where
  toFun g :=
    let M := LinearMap.toMatrix e e (ρ g⁻¹)
    { toFun := fun A => Mᵀ * A * M
      map_add' := fun A₁ A₂ => by simp only [Matrix.mul_add, Matrix.add_mul]
      map_smul' := fun c A => by simp only [Matrix.mul_smul, Matrix.smul_mul, RingHom.id_apply] }
  map_one' := by
    ext A i j
    simp only [inv_one, map_one, LinearMap.toMatrix_one, Matrix.transpose_one,
      Matrix.one_mul, Matrix.mul_one, LinearMap.coe_mk, AddHom.coe_mk, Module.End.one_apply]
  map_mul' g₁ g₂ := by
    ext A i j
    simp only [mul_inv_rev, map_mul, LinearMap.toMatrix_mul, Matrix.transpose_mul,
      LinearMap.coe_mk, AddHom.coe_mk, Module.End.mul_apply, Matrix.mul_assoc]

/-- The subspace of symmetric `n × n` matrices over `k`. -/
def symMatSubmodule (k : Type u) (n : Nat) [Field k] :
    Submodule k (Matrix (Fin n) (Fin n) k) where
  carrier := {A | Aᵀ = A}
  add_mem' {A₁ A₂} h₁ h₂ := by
    have h1 : A₁ᵀ = A₁ := h₁
    have h2 : A₂ᵀ = A₂ := h₂
    change (A₁ + A₂)ᵀ = A₁ + A₂
    rw [Matrix.transpose_add, h1, h2]
  zero_mem' := Matrix.transpose_zero
  smul_mem' c {A} h := by
    have hA : Aᵀ = A := h
    change (c • A)ᵀ = c • A
    rw [Matrix.transpose_smul, hA]

/-- The subspace of skew-symmetric `n × n` matrices over `k`. -/
def altMatSubmodule (k : Type u) (n : Nat) [Field k] :
    Submodule k (Matrix (Fin n) (Fin n) k) where
  carrier := {A | Aᵀ = -A}
  add_mem' {A₁ A₂} h₁ h₂ := by
    have h1 : A₁ᵀ = -A₁ := h₁
    have h2 : A₂ᵀ = -A₂ := h₂
    change (A₁ + A₂)ᵀ = -(A₁ + A₂)
    rw [Matrix.transpose_add, h1, h2, neg_add]
  zero_mem' := by
    change (0 : Matrix (Fin n) (Fin n) k)ᵀ = -0
    rw [Matrix.transpose_zero, neg_zero]
  smul_mem' c {A} h := by
    have hA : Aᵀ = -A := h
    change (c • A)ᵀ = -(c • A)
    rw [Matrix.transpose_smul, hA, smul_neg]

/-- Direct `Submodule` of `G`-invariant symmetric `n × n` matrices. -/
noncomputable def invSymMatSubmodule {n : Nat} (ρ : Representation k G V)
    (e : Module.Basis (Fin n) k V) : Submodule k (Matrix (Fin n) (Fin n) k) where
  carrier := {A | (∀ g : G, matBilinRep ρ e g A = A) ∧ Aᵀ = A}
  add_mem' {A₁ A₂} h₁ h₂ :=
    ⟨fun g => by rw [map_add, h₁.1 g, h₂.1 g],
     by simp only [Matrix.transpose_add, h₁.2, h₂.2]⟩
  zero_mem' := ⟨fun g => map_zero _, Matrix.transpose_zero⟩
  smul_mem' c {A} h :=
    ⟨fun g => by rw [map_smul, h.1 g],
     by simp only [Matrix.transpose_smul, h.2]⟩

/-- Direct `Submodule` of `G`-invariant skew-symmetric `n × n` matrices. -/
noncomputable def invAltMatSubmodule {n : Nat} (ρ : Representation k G V)
    (e : Module.Basis (Fin n) k V) : Submodule k (Matrix (Fin n) (Fin n) k) where
  carrier := {A | (∀ g : G, matBilinRep ρ e g A = A) ∧ Aᵀ = -A}
  add_mem' {A₁ A₂} h₁ h₂ :=
    ⟨fun g => by rw [map_add, h₁.1 g, h₂.1 g],
     by simp only [Matrix.transpose_add, h₁.2, h₂.2, neg_add]⟩
  zero_mem' := ⟨fun g => map_zero _, by simp only [Matrix.transpose_zero, neg_zero]⟩
  smul_mem' c {A} h :=
    ⟨fun g => by rw [map_smul, h.1 g],
     by simp only [Matrix.transpose_smul, h.2, smul_neg]⟩

/-- Restriction of `matBilinRep` to symmetric matrices. -/
noncomputable def symMatRep {n : Nat} (ρ : Representation k G V) (e : Module.Basis (Fin n) k V) :
    Representation k G (symMatSubmodule k n) where
  toFun g :=
    { toFun := fun A => ⟨matBilinRep ρ e g A.1, by
        have hA : A.1ᵀ = A.1 := A.2
        change ((LinearMap.toMatrix e e (ρ g⁻¹))ᵀ * A.1 * LinearMap.toMatrix e e (ρ g⁻¹))ᵀ =
          (LinearMap.toMatrix e e (ρ g⁻¹))ᵀ * A.1 * LinearMap.toMatrix e e (ρ g⁻¹)
        rw [Matrix.transpose_mul, Matrix.transpose_mul, Matrix.transpose_transpose, hA,
          Matrix.mul_assoc]⟩
      map_add' := fun _ _ => Subtype.ext (map_add (matBilinRep ρ e g) _ _)
      map_smul' := fun c _ => Subtype.ext (map_smul (matBilinRep ρ e g) c _) }
  map_one' := by
    ext ⟨A, hA⟩ i j
    change (matBilinRep ρ e 1 A) i j = A i j
    rw [map_one, Module.End.one_apply]
  map_mul' g₁ g₂ := by
    ext ⟨A, hA⟩ i j
    change (matBilinRep ρ e (g₁ * g₂) A) i j = (matBilinRep ρ e g₁ (matBilinRep ρ e g₂ A)) i j
    rw [map_mul, Module.End.mul_apply]

/-- Restriction of `matBilinRep` to skew-symmetric matrices. -/
noncomputable def altMatRep {n : Nat} (ρ : Representation k G V) (e : Module.Basis (Fin n) k V) :
    Representation k G (altMatSubmodule k n) where
  toFun g :=
    { toFun := fun A => ⟨matBilinRep ρ e g A.1, by
        have hA : A.1ᵀ = -A.1 := A.2
        change ((LinearMap.toMatrix e e (ρ g⁻¹))ᵀ * A.1 * LinearMap.toMatrix e e (ρ g⁻¹))ᵀ =
          -((LinearMap.toMatrix e e (ρ g⁻¹))ᵀ * A.1 * LinearMap.toMatrix e e (ρ g⁻¹))
        rw [Matrix.transpose_mul, Matrix.transpose_mul, Matrix.transpose_transpose, hA,
          Matrix.neg_mul, Matrix.mul_neg, Matrix.mul_assoc]⟩
      map_add' := fun _ _ => Subtype.ext (map_add (matBilinRep ρ e g) _ _)
      map_smul' := fun c _ => Subtype.ext (map_smul (matBilinRep ρ e g) c _) }
  map_one' := by
    ext ⟨A, hA⟩ i j
    change (matBilinRep ρ e 1 A) i j = A i j
    rw [map_one, Module.End.one_apply]
  map_mul' g₁ g₂ := by
    ext ⟨A, hA⟩ i j
    change (matBilinRep ρ e (g₁ * g₂) A) i j = (matBilinRep ρ e g₁ (matBilinRep ρ e g₂ A)) i j
    rw [map_mul, Module.End.mul_apply]

/-- The matrix transpose linear map on `Matrix (Fin n) (Fin n) k`. -/
def matTransposeLM (k : Type u) (n : Nat) [Field k] :
    Matrix (Fin n) (Fin n) k →ₗ[k] Matrix (Fin n) (Fin n) k where
  toFun A := Aᵀ
  map_add' _ _ := Matrix.transpose_add _ _
  map_smul' _ _ := Matrix.transpose_smul _ _

/-- Splitting `Matrix (Fin n) (Fin n) k ≃ₗ[k] symMatSubmodule × altMatSubmodule`. -/
noncomputable def matSplitEquiv (k : Type u) (n : Nat) [Field k] [CharZero k] :
    Matrix (Fin n) (Fin n) k ≃ₗ[k] symMatSubmodule k n × altMatSubmodule k n where
  toFun A :=
    (⟨(2 : k)⁻¹ • (A + Aᵀ), by
        change ((2 : k)⁻¹ • (A + Aᵀ))ᵀ = (2 : k)⁻¹ • (A + Aᵀ)
        simp only [Matrix.transpose_smul, Matrix.transpose_add, Matrix.transpose_transpose,
          add_comm]⟩,
     ⟨(2 : k)⁻¹ • (A - Aᵀ), by
        change ((2 : k)⁻¹ • (A - Aᵀ))ᵀ = -((2 : k)⁻¹ • (A - Aᵀ))
        simp only [Matrix.transpose_smul, Matrix.transpose_sub, Matrix.transpose_transpose,
          ← smul_neg, neg_sub]⟩)
  map_add' A₁ A₂ := by
    ext i j
    · simp only [Prod.fst_add, Submodule.coe_add, Matrix.smul_apply, Matrix.add_apply,
        Matrix.transpose_apply, smul_eq_mul]
      ring
    · simp only [Prod.snd_add, Submodule.coe_add, Matrix.smul_apply, Matrix.sub_apply,
        Matrix.add_apply, Matrix.transpose_apply, smul_eq_mul]
      ring
  map_smul' c A := by
    ext i j
    · simp only [Prod.smul_fst, SetLike.val_smul, Matrix.smul_apply, Matrix.add_apply,
        Matrix.transpose_apply, smul_eq_mul, RingHom.id_apply]
      ring
    · simp only [Prod.smul_snd, SetLike.val_smul, Matrix.smul_apply, Matrix.sub_apply,
        Matrix.transpose_apply, smul_eq_mul, RingHom.id_apply]
      ring
  invFun p := p.1.1 + p.2.1
  left_inv A := by
    ext i j
    simp only [Matrix.add_apply, Matrix.smul_apply, Matrix.sub_apply, Matrix.transpose_apply,
      smul_eq_mul]
    have h2 : (2 : k) ≠ 0 := two_ne_zero
    field_simp [h2]
    ring
  right_inv p := by
    ext i j
    · simp only [Matrix.smul_apply, Matrix.add_apply, Matrix.transpose_apply, smul_eq_mul]
      have h1 : p.1.1 j i = p.1.1 i j := congr_fun (congr_fun p.1.2 i) j
      have h2 : p.2.1 j i = -p.2.1 i j := congr_fun (congr_fun p.2.2 i) j
      rw [h1, h2]
      have h2ne : (2 : k) ≠ 0 := two_ne_zero
      field_simp [h2ne]
      ring
    · simp only [Matrix.smul_apply, Matrix.sub_apply, Matrix.add_apply, Matrix.transpose_apply,
        smul_eq_mul]
      have h1 : p.1.1 j i = p.1.1 i j := congr_fun (congr_fun p.1.2 i) j
      have h2 : p.2.1 j i = -p.2.1 i j := congr_fun (congr_fun p.2.2 i) j
      rw [h1, h2]
      have h2ne : (2 : k) ≠ 0 := two_ne_zero
      field_simp [h2ne]
      ring

/-- Explicit linear equivalence between `LinearMap.BilinForm k V` and `Matrix (Fin n) (Fin n) k`
associated to a finite basis `e`. -/
noncomputable def bilinEquivMatrix {n : Nat} (e : Module.Basis (Fin n) k V) :
    LinearMap.BilinForm k V ≃ₗ[k] Matrix (Fin n) (Fin n) k where
  toFun B := Matrix.of (fun i j => B (e i) (e j))
  map_add' _ _ := rfl
  map_smul' _ _ := rfl
  invFun M :=
    { toFun := fun v =>
        { toFun := fun w => ∑ i : Fin n, ∑ j : Fin n, e.repr v i * M i j * e.repr w j
          map_add' := fun w₁ w₂ => by
            simp only [map_add, Finsupp.coe_add, Pi.add_apply, mul_add, Finset.sum_add_distrib]
          map_smul' := fun c w => by
            simp only [map_smul, Finsupp.coe_smul, Pi.smul_apply, smul_eq_mul, RingHom.id_apply,
              Finset.mul_sum]
            refine Finset.sum_congr rfl fun i _ => ?_
            refine Finset.sum_congr rfl fun j _ => ?_
            ring }
      map_add' := fun v₁ v₂ => by
        ext w
        simp only [LinearMap.coe_mk, AddHom.coe_mk, LinearMap.add_apply, map_add, Finsupp.coe_add,
          Pi.add_apply, add_mul, Finset.sum_add_distrib]
      map_smul' := fun c v => by
        ext w
        simp only [LinearMap.coe_mk, AddHom.coe_mk, LinearMap.smul_apply, map_smul,
          Finsupp.coe_smul, Pi.smul_apply, smul_eq_mul, RingHom.id_apply, Finset.mul_sum]
        refine Finset.sum_congr rfl fun i _ => ?_
        refine Finset.sum_congr rfl fun j _ => ?_
        ring }
  left_inv B := by
    ext v w
    simp only [LinearMap.coe_mk, AddHom.coe_mk, Matrix.of_apply]
    conv_rhs => rw [← e.sum_repr v, ← e.sum_repr w]
    simp only [map_sum, LinearMap.sum_apply, map_smul, LinearMap.smul_apply, smul_eq_mul]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun j _ => ?_
    ring
  right_inv M := by
    ext i j
    simp only [Matrix.of_apply, LinearMap.coe_mk, AddHom.coe_mk, Module.Basis.repr_self]
    rw [Finset.sum_eq_single i]
    · rw [Finset.sum_eq_single j]
      · simp
      · intro b _ hb
        rw [Finsupp.single_eq_of_ne hb, mul_zero]
      · intro hj; exact (hj (Finset.mem_univ j)).elim
    · intro a _ ha
      rw [Finset.sum_eq_zero]
      intro b _
      rw [Finsupp.single_eq_of_ne ha, zero_mul, zero_mul]
    · intro hi; exact (hi (Finset.mem_univ i)).elim

/-- Compatibility of `bilinEquivMatrix` with `G`-invariance. -/
theorem bilinEquivMatrix_invariant_iff {n : Nat} (ρ : Representation k G V)
    (e : Module.Basis (Fin n) k V) (B : LinearMap.BilinForm k V) :
    IsInvariantBilin ρ B ↔ ∀ g : G, matBilinRep ρ e g (bilinEquivMatrix e B) = bilinEquivMatrix e B := by
  have hact : ∀ (g : G) (i j : Fin n),
      (matBilinRep ρ e g (bilinEquivMatrix e B)) i j = B (ρ g⁻¹ (e i)) (ρ g⁻¹ (e j)) := by
    intro g i j
    change (((LinearMap.toMatrix e e (ρ g⁻¹))ᵀ * Matrix.of (fun a b => B (e a) (e b))) *
      LinearMap.toMatrix e e (ρ g⁻¹)) i j = B (ρ g⁻¹ (e i)) (ρ g⁻¹ (e j))
    conv_rhs => rw [← e.sum_repr (ρ g⁻¹ (e i)), ← e.sum_repr (ρ g⁻¹ (e j))]
    simp only [map_sum, LinearMap.sum_apply, map_smul, LinearMap.smul_apply, smul_eq_mul,
      Matrix.mul_apply, Matrix.transpose_apply, Matrix.of_apply, LinearMap.toMatrix_apply]
    simp_rw [Finset.sum_mul, Finset.mul_sum]
    refine Finset.sum_congr rfl fun b _ => Finset.sum_congr rfl fun a _ => ?_
    ring
  constructor
  · intro hinv g
    ext i j
    rw [hact g i j]
    exact hinv g⁻¹ (e i) (e j)
  · intro hmat g v w
    rw [← e.sum_repr v, ← e.sum_repr w]
    simp only [map_sum, LinearMap.sum_apply, map_smul, LinearMap.smul_apply, smul_eq_mul]
    refine Finset.sum_congr rfl fun j _ => ?_
    refine congr_arg (fun s => e.repr w j * s) (Finset.sum_congr rfl fun i _ => ?_)
    have hij := congr_fun (congr_fun (hmat g⁻¹) i) j
    rw [hact g⁻¹ i j, inv_inv] at hij
    exact congr_arg (fun x => e.repr v i * x) hij

/-- Equivalence between `invSymBilinSubmodule ρ` and `invSymMatSubmodule ρ e`. -/
noncomputable def invSymBilinEquivInvSymMat {n : Nat} (ρ : Representation k G V)
    (e : Module.Basis (Fin n) k V) :
    invSymBilinSubmodule ρ ≃ₗ[k] invSymMatSubmodule ρ e where
  toFun B :=
    ⟨bilinEquivMatrix e B.1,
     (bilinEquivMatrix_invariant_iff ρ e B.1).mp B.2.1,
     by ext i j; exact B.2.2 (e j) (e i)⟩
  map_add' _ _ := rfl
  map_smul' _ _ := rfl
  invFun A :=
    ⟨(bilinEquivMatrix e).symm A.1,
     (bilinEquivMatrix_invariant_iff ρ e _).mpr (fun g => by
       rw [(bilinEquivMatrix e).apply_symm_apply]
       exact A.2.1 g),
     fun v w => by
       change ∑ i : Fin n, ∑ j : Fin n, e.repr v i * A.1 i j * e.repr w j =
         ∑ i : Fin n, ∑ j : Fin n, e.repr w i * A.1 i j * e.repr v j
       rw [Finset.sum_comm]
       refine Finset.sum_congr rfl fun j _ => Finset.sum_congr rfl fun i _ => ?_
       have hsym : A.1 j i = A.1 i j := congr_fun (congr_fun A.2.2 i) j
       rw [hsym]; ring⟩
  left_inv B := Subtype.ext ((bilinEquivMatrix e).symm_apply_apply B.1)
  right_inv A := Subtype.ext ((bilinEquivMatrix e).apply_symm_apply A.1)

/-- Equivalence between `invAltBilinSubmodule ρ` and `invAltMatSubmodule ρ e`. -/
noncomputable def invAltBilinEquivInvAltMat {n : Nat} (ρ : Representation k G V)
    (e : Module.Basis (Fin n) k V) :
    invAltBilinSubmodule ρ ≃ₗ[k] invAltMatSubmodule ρ e where
  toFun B :=
    ⟨bilinEquivMatrix e B.1,
     (bilinEquivMatrix_invariant_iff ρ e B.1).mp B.2.1,
     by ext i j; exact B.2.2 (e j) (e i)⟩
  map_add' _ _ := rfl
  map_smul' _ _ := rfl
  invFun A :=
    ⟨(bilinEquivMatrix e).symm A.1,
     (bilinEquivMatrix_invariant_iff ρ e _).mpr (fun g => by
       rw [(bilinEquivMatrix e).apply_symm_apply]
       exact A.2.1 g),
     fun v w => by
       change ∑ i : Fin n, ∑ j : Fin n, e.repr v i * A.1 i j * e.repr w j =
         -(∑ i : Fin n, ∑ j : Fin n, e.repr w i * A.1 i j * e.repr v j)
       rw [← Finset.sum_neg_distrib, Finset.sum_comm]
       refine Finset.sum_congr rfl fun j _ => ?_
       rw [← Finset.sum_neg_distrib]
       refine Finset.sum_congr rfl fun i _ => ?_
       have halt : A.1 j i = -A.1 i j := congr_fun (congr_fun A.2.2 i) j
       rw [halt]; ring⟩
  left_inv B := Subtype.ext ((bilinEquivMatrix e).symm_apply_apply B.1)
  right_inv A := Subtype.ext ((bilinEquivMatrix e).apply_symm_apply A.1)

/-- Equivalence between `invSymMatSubmodule ρ e` and `(symMatRep ρ e).invariants`. -/
noncomputable def invSymMatEquivRepInvariants {n : Nat} (ρ : Representation k G V)
    (e : Module.Basis (Fin n) k V) :
    invSymMatSubmodule ρ e ≃ₗ[k] (symMatRep ρ e).invariants where
  toFun A := ⟨⟨A.1, A.2.2⟩, fun g => Subtype.ext (A.2.1 g)⟩
  map_add' _ _ := rfl
  map_smul' _ _ := rfl
  invFun A := ⟨A.1.1, fun g => congr_arg Subtype.val (A.2 g), A.1.2⟩
  left_inv _ := rfl
  right_inv _ := rfl

/-- Equivalence between `invAltMatSubmodule ρ e` and `(altMatRep ρ e).invariants`. -/
noncomputable def invAltMatEquivRepInvariants {n : Nat} (ρ : Representation k G V)
    (e : Module.Basis (Fin n) k V) :
    invAltMatSubmodule ρ e ≃ₗ[k] (altMatRep ρ e).invariants where
  toFun A := ⟨⟨A.1, A.2.2⟩, fun g => Subtype.ext (A.2.1 g)⟩
  map_add' _ _ := rfl
  map_smul' _ _ := rfl
  invFun A := ⟨A.1.1, fun g => congr_arg Subtype.val (A.2 g), A.1.2⟩
  left_inv _ := rfl
  right_inv _ := rfl

/-- Equivalence between `invBilinSubmodule ρ` and `(matBilinRep ρ e).invariants`. -/
noncomputable def invBilinEquivMatInvariants {n : Nat} (ρ : Representation k G V)
    (e : Module.Basis (Fin n) k V) :
    invBilinSubmodule ρ ≃ₗ[k] (matBilinRep ρ e).invariants where
  toFun B := ⟨bilinEquivMatrix e B.1, (bilinEquivMatrix_invariant_iff ρ e B.1).mp B.2⟩
  map_add' _ _ := rfl
  map_smul' _ _ := rfl
  invFun A :=
    ⟨(bilinEquivMatrix e).symm A.1,
     (bilinEquivMatrix_invariant_iff ρ e _).mpr (fun g => by
       rw [(bilinEquivMatrix e).apply_symm_apply]
       exact A.2 g)⟩
  left_inv B := Subtype.ext ((bilinEquivMatrix e).symm_apply_apply B.1)
  right_inv A := Subtype.ext ((bilinEquivMatrix e).apply_symm_apply A.1)

/-- Decomposition of `(matBilinRep ρ e).invariants` into `invSymMatSubmodule × invAltMatSubmodule`. -/
noncomputable def matInvariantsSplitEquiv [CharZero k] {n : Nat}
    (ρ : Representation k G V) (e : Module.Basis (Fin n) k V) :
    (matBilinRep ρ e).invariants ≃ₗ[k]
      invSymMatSubmodule ρ e × invAltMatSubmodule ρ e where
  toFun A :=
    let p := matSplitEquiv k n A.1
    (⟨p.1.1, fun g => by
        have hA : matBilinRep ρ e g A.1 = A.1 := A.2 g
        have hAt : matBilinRep ρ e g A.1ᵀ = A.1ᵀ := by
          change (LinearMap.toMatrix e e (ρ g⁻¹))ᵀ * A.1ᵀ * LinearMap.toMatrix e e (ρ g⁻¹) = A.1ᵀ
          have h1 := congr_arg Matrix.transpose hA
          simpa [matBilinRep, Matrix.transpose_mul, Matrix.mul_assoc] using h1
        change matBilinRep ρ e g ((2 : k)⁻¹ • (A.1 + A.1ᵀ)) = (2 : k)⁻¹ • (A.1 + A.1ᵀ)
        rw [map_smul, map_add, hA, hAt],
      p.1.2⟩,
     ⟨p.2.1, fun g => by
        have hA : matBilinRep ρ e g A.1 = A.1 := A.2 g
        have hAt : matBilinRep ρ e g A.1ᵀ = A.1ᵀ := by
          change (LinearMap.toMatrix e e (ρ g⁻¹))ᵀ * A.1ᵀ * LinearMap.toMatrix e e (ρ g⁻¹) = A.1ᵀ
          have h1 := congr_arg Matrix.transpose hA
          simpa [matBilinRep, Matrix.transpose_mul, Matrix.mul_assoc] using h1
        change matBilinRep ρ e g ((2 : k)⁻¹ • (A.1 - A.1ᵀ)) = (2 : k)⁻¹ • (A.1 - A.1ᵀ)
        rw [map_smul, map_sub, hA, hAt],
      p.2.2⟩)
  map_add' A₁ A₂ := by
    have h := (matSplitEquiv k n).map_add A₁.1 A₂.1
    apply Prod.ext
    · exact Subtype.ext (congr_arg (fun q => q.1.1) h)
    · exact Subtype.ext (congr_arg (fun q => q.2.1) h)
  map_smul' c A := by
    have h := (matSplitEquiv k n).map_smul c A.1
    apply Prod.ext
    · exact Subtype.ext (congr_arg (fun q => q.1.1) h)
    · exact Subtype.ext (congr_arg (fun q => q.2.1) h)
  invFun p :=
    ⟨p.1.1 + p.2.1, fun g => by
      rw [map_add, p.1.2.1 g, p.2.2.1 g]⟩
  left_inv A := Subtype.ext ((matSplitEquiv k n).left_inv A.1)
  right_inv p := by
    have h := (matSplitEquiv k n).right_inv (⟨p.1.1, p.1.2.2⟩, ⟨p.2.1, p.2.2.2⟩)
    apply Prod.ext
    · exact Subtype.ext (congr_arg (fun q => q.1.1) h)
    · exact Subtype.ext (congr_arg (fun q => q.2.1) h)

/-- Trace of `matTransposeLM ∘ matBilinRep ρ e g` equals `ρ.character (g⁻¹ * g⁻¹)`. -/
theorem trace_matTranspose_comp_matBilinRep [FiniteDimensional k V]
    (ρ : Representation k G V) (g : G) :
    let e := Module.finBasis k V
    LinearMap.trace k (Matrix (Fin (Module.finrank k V)) (Fin (Module.finrank k V)) k)
      (matTransposeLM k (Module.finrank k V) ∘ₗ matBilinRep ρ e g) =
      ρ.character (g⁻¹ * g⁻¹) := by
  intro e
  let n := Module.finrank k V
  let bM := Matrix.stdBasis k (Fin n) (Fin n)
  rw [LinearMap.trace_eq_matrix_trace k bM]
  simp only [Matrix.trace, Matrix.diag]
  let M : Matrix (Fin n) (Fin n) k := LinearMap.toMatrix e e (ρ g⁻¹)
  have hrepr : ∀ (A : Matrix (Fin n) (Fin n) k) (i j : Fin n),
      bM.repr A (i, j) = A i j := by
    intro A i j
    simp [bM, Matrix.stdBasis]
  have hdiag : ∀ p : Fin n × Fin n,
      (LinearMap.toMatrix bM bM (matTransposeLM k n ∘ₗ matBilinRep ρ e g)) p p =
        M p.1 p.2 * M p.2 p.1 := by
    intro ⟨i, j⟩
    rw [LinearMap.toMatrix_apply, hrepr]
    simp only [bM, LinearMap.comp_apply, Matrix.stdBasis_eq_single,
      matTransposeLM, matBilinRep, LinearMap.coe_mk, AddHom.coe_mk, Matrix.transpose_apply]
    change (Mᵀ * Matrix.single i j (1 : k) * M) j i = M i j * M j i
    simp only [Matrix.mul_apply, Matrix.transpose_apply]
    rw [Finset.sum_eq_single j]
    · rw [Finset.sum_eq_single i]
      · simp only [Matrix.single_apply_same, mul_one]
      · intro a _ ha; simp [ha.symm]
      · intro hi; exact (hi (Finset.mem_univ i)).elim
    · intro b _ hb
      rw [Finset.sum_eq_zero]
      · simp
      · intro a _; simp [hb.symm]
    · intro hj; exact (hj (Finset.mem_univ j)).elim
  change ∑ p : Fin n × Fin n,
    (LinearMap.toMatrix bM bM (matTransposeLM k n ∘ₗ matBilinRep ρ e g)) p p = _
  simp_rw [hdiag]
  rw [Fintype.sum_prod_type]
  have hchar : ρ.character (g⁻¹ * g⁻¹) = Matrix.trace (M * M) := by
    rw [Representation.character, LinearMap.trace_eq_matrix_trace k e]
    congr 1
    rw [map_mul, LinearMap.toMatrix_mul]
  rw [hchar, Matrix.trace]
  simp only [Matrix.diag, Matrix.mul_apply]

/-- Difference of traces of `symMatRep` and `altMatRep` equals `ρ.character (g⁻¹ * g⁻¹)`. -/
theorem symMatRep_sub_altMatRep_character [CharZero k] [FiniteDimensional k V]
    (ρ : Representation k G V) (g : G) :
    let e := Module.finBasis k V
    (symMatRep ρ e).character g - (altMatRep ρ e).character g = ρ.character (g⁻¹ * g⁻¹) := by
  intro e
  let n := Module.finrank k V
  rw [← trace_matTranspose_comp_matBilinRep ρ g]
  let eqv := matSplitEquiv k n
  have hconj : LinearMap.trace k (Matrix (Fin n) (Fin n) k)
        (matTransposeLM k n ∘ₗ matBilinRep ρ e g) =
      LinearMap.trace k (symMatSubmodule k n × altMatSubmodule k n)
        (eqv.conj (matTransposeLM k n ∘ₗ matBilinRep ρ e g)) :=
    (LinearMap.trace_conj' (matTransposeLM k n ∘ₗ matBilinRep ρ e g) eqv).symm
  rw [hconj]
  have hprod : eqv.conj (matTransposeLM k n ∘ₗ matBilinRep ρ e g) =
      LinearMap.prodMap (symMatRep ρ e g) (-(altMatRep ρ e g)) := by
    apply LinearMap.ext
    rintro ⟨A₁, A₂⟩
    have h1 : (matBilinRep ρ e g A₁.1)ᵀ = matBilinRep ρ e g A₁.1 := (symMatRep ρ e g A₁).2
    have h2 : (matBilinRep ρ e g A₂.1)ᵀ = -matBilinRep ρ e g A₂.1 := (altMatRep ρ e g A₂).2
    have hval : matTransposeLM k n (matBilinRep ρ e g (eqv.symm (A₁, A₂))) =
        eqv.symm (symMatRep ρ e g A₁, -(altMatRep ρ e g A₂)) := by
      change (matBilinRep ρ e g (A₁.1 + A₂.1))ᵀ =
        matBilinRep ρ e g A₁.1 + -(matBilinRep ρ e g A₂.1)
      rw [map_add, Matrix.transpose_add, h1, h2]
    change eqv (matTransposeLM k n (matBilinRep ρ e g (eqv.symm (A₁, A₂)))) =
      (symMatRep ρ e g A₁, -(altMatRep ρ e g A₂))
    rw [hval, eqv.apply_symm_apply]
  rw [hprod, LinearMap.trace_prodMap']
  have hneg : -(altMatRep ρ e g) = (-1 : k) • (altMatRep ρ e g) := by
    ext x i j; simp
  rw [hneg, LinearMap.map_smul, smul_eq_mul, neg_one_mul, ← sub_eq_add_neg]
  rfl

/-- Part 1a: General Frobenius-Schur indicator formula for any finite-dimensional representation. -/
theorem frobeniusSchurIndicator_eq_finrank_sub [CharZero k] [Fintype G] [FiniteDimensional k V]
    (ρ : Representation k G V) :
    frobeniusSchurIndicator ρ =
      (Module.finrank k (invSymBilinSubmodule ρ) : k) -
      (Module.finrank k (invAltBilinSubmodule ρ) : k) := by
  let _ : Invertible (Nat.card G : k) := invertibleOfNonzero (by
    rw [Nat.card_eq_fintype_card]
    exact Nat.cast_ne_zero.mpr Fintype.card_ne_zero)
  let e := Module.finBasis k V
  have hinv_sum : ∑ g : G, ρ.character (g * g) = ∑ g : G, ρ.character (g⁻¹ * g⁻¹) :=
    Fintype.sum_equiv (Equiv.inv G) _ _ (fun g => by simp [Equiv.inv_apply])
  rw [frobeniusSchurIndicator, hinv_sum]
  simp_rw [← symMatRep_sub_altMatRep_character ρ]
  rw [Finset.sum_sub_distrib, mul_sub]
  rw [Representation.card_inv_mul_sum_char_eq_finrank (symMatRep ρ e),
      Representation.card_inv_mul_sum_char_eq_finrank (altMatRep ρ e)]
  rw [(invSymBilinEquivInvSymMat ρ e).finrank_eq,
      (invSymMatEquivRepInvariants ρ e).finrank_eq,
      (invAltBilinEquivInvAltMat ρ e).finrank_eq,
      (invAltMatEquivRepInvariants ρ e).finrank_eq]

/-- Dual of an irreducible finite-dimensional representation is irreducible. -/
theorem isIrreducible_dual [FiniteDimensional k V] (ρ : Representation k G V)
    [ρ.IsIrreducible] : ρ.dual.IsIrreducible := by
  have hbot_ne_top : (⊥ : Subrepresentation ρ.dual) ≠ ⊤ := by
    intro hbot
    have hV : Nontrivial V := by
      by_contra h
      rw [not_nontrivial_iff_subsingleton] at h
      have hbotV : (⊥ : Subrepresentation ρ) = ⊤ :=
        Subrepresentation.toSubmodule_injective (by
          ext v; simp [Subsingleton.elim v 0])
      exact (bot_ne_top : (⊥ : Subrepresentation ρ) ≠ ⊤) hbotV
    have hdimV : 0 < Module.finrank k V := Module.finrank_pos
    have hdimD : 0 < Module.finrank k (Module.Dual k V) := by
      rw [(Module.finBasis k V).dualBasis.repr.finrank_eq,
          (Module.finBasis k V).repr.finrank_eq.symm]
      exact hdimV
    have hD : Nontrivial (Module.Dual k V) := Module.finrank_pos_iff.mp hdimD
    obtain ⟨f, hf⟩ := exists_ne (0 : Module.Dual k V)
    have hmem : f ∈ (⊤ : Subrepresentation ρ.dual).toSubmodule := trivial
    rw [← hbot] at hmem
    exact hf hmem
  have : Nontrivial (Subrepresentation ρ.dual) := ⟨⟨⊥, ⊤, hbot_ne_top⟩⟩
  refine ⟨fun S => ?_⟩
  let A : Subrepresentation ρ :=
    { toSubmodule := S.toSubmodule.dualCoannihilator
      apply_mem_toSubmodule := fun g v hv => by
        rw [Submodule.mem_dualCoannihilator] at hv ⊢
        intro f hf
        have hgf : ρ.dual g⁻¹ f ∈ S.toSubmodule := S.apply_mem_toSubmodule g⁻¹ hf
        have h0 := hv (ρ.dual g⁻¹ f) hgf
        simpa [Representation.dual_apply, Module.Dual.transpose_apply] using h0 }
  rcases eq_bot_or_eq_top A with hA | hA
  · right
    apply Subrepresentation.toSubmodule_injective
    have hco : S.toSubmodule.dualCoannihilator = ⊥ := congr_arg Subrepresentation.toSubmodule hA
    have hfin : Module.finrank k S.toSubmodule + Module.finrank k S.toSubmodule.dualCoannihilator =
        Module.finrank k (Module.Dual k V) := by
      have h1 := Subspace.finrank_add_finrank_dualCoannihilator_eq S.toSubmodule
      have h2 : Module.finrank k (Module.Dual k V) = Module.finrank k V := by
        rw [(Module.finBasis k V).dualBasis.repr.finrank_eq,
            (Module.finBasis k V).repr.finrank_eq.symm]
      omega
    rw [hco, finrank_bot, add_zero] at hfin
    exact Submodule.eq_top_of_finrank_eq hfin
  · left
    apply Subrepresentation.toSubmodule_injective
    ext f
    change f ∈ S.toSubmodule ↔ f = 0
    constructor
    · intro hf
      ext v
      have hv : v ∈ A.toSubmodule := by rw [hA]; trivial
      exact (Submodule.mem_dualCoannihilator v).mp hv f hf
    · intro hf; rw [hf]; exact S.toSubmodule.zero_mem

/-- Part 1b: Irreducible Frobenius-Schur trichotomy and dimension bound. -/
theorem irreducible_fs_trichotomy [IsAlgClosed k] [CharZero k] [Fintype G]
    [FiniteDimensional k V] (ρ : Representation k G V) [ρ.IsIrreducible] :
    (frobeniusSchurIndicator ρ = 1 ∨
      frobeniusSchurIndicator ρ = 0 ∨
      frobeniusSchurIndicator ρ = -1) ∧
    (frobeniusSchurIndicator ρ = 1 ↔ IsOrthogonalRep ρ) ∧
    (frobeniusSchurIndicator ρ = -1 ↔ IsQuaternionicRep ρ) ∧
    (frobeniusSchurIndicator ρ = 0 ↔ IsComplexRep ρ) ∧
    Module.finrank k (invBilinSubmodule ρ) ≤ 1 := by
  let _ : Invertible (Nat.card G : k) := invertibleOfNonzero (by
    rw [Nat.card_eq_fintype_card]
    exact Nat.cast_ne_zero.mpr Fintype.card_ne_zero)
  have : ρ.dual.IsIrreducible := isIrreducible_dual ρ
  let e := Module.finBasis k V
  have hsum : Module.finrank k (invSymBilinSubmodule ρ) +
      Module.finrank k (invAltBilinSubmodule ρ) =
      Module.finrank k (invBilinSubmodule ρ) := by
    rw [(invSymBilinEquivInvSymMat ρ e).finrank_eq,
        (invAltBilinEquivInvAltMat ρ e).finrank_eq,
        (invBilinEquivMatInvariants ρ e).finrank_eq,
        (matInvariantsSplitEquiv ρ e).finrank_eq,
        Module.finrank_prod]
  have hle1 : Module.finrank k (invBilinSubmodule ρ) ≤ 1 := by
    rw [(invBilinEquivIntertwining ρ).finrank_eq]
    have hcard := Representation.card_inv_mul_sum_char_mul_char_eq_finrank ρ ρ.dual
    have horth := Representation.char_orthonormal ρ.dual ρ
    rw [horth] at hcard
    split_ifs at hcard
    · have : Module.finrank k (Representation.IntertwiningMap ρ ρ.dual) = 1 := by
        simpa using hcard.symm
      omega
    · have : Module.finrank k (Representation.IntertwiningMap ρ ρ.dual) = 0 := by
        simpa using hcard.symm
      omega
  have hfs := frobeniusSchurIndicator_eq_finrank_sub ρ
  set a := Module.finrank k (invSymBilinSubmodule ρ) with ha_def
  set b := Module.finrank k (invAltBilinSubmodule ρ) with hb_def
  have hab : a + b ≤ 1 := by omega
  have ha_eq : a = Module.finrank k (invSymMatSubmodule ρ e) := by
    rw [ha_def, (invSymBilinEquivInvSymMat ρ e).finrank_eq]
  have hb_eq : b = Module.finrank k (invAltMatSubmodule ρ e) := by
    rw [hb_def, (invAltBilinEquivInvAltMat ρ e).finrank_eq]
  have hOrth : IsOrthogonalRep ρ ↔ 0 < a := by
    rw [ha_eq]
    constructor
    · rintro ⟨B, hB0, hinv, hsym⟩
      have hne : invSymBilinEquivInvSymMat ρ e ⟨B, hinv, hsym⟩ ≠ 0 := by
        intro h0
        have := (invSymBilinEquivInvSymMat ρ e).injective (h0.trans (map_zero _).symm)
        exact hB0 (congr_arg Subtype.val this)
      have : Nontrivial (invSymMatSubmodule ρ e) := ⟨⟨_, 0, hne⟩⟩
      exact Module.finrank_pos
    · intro hpos
      have : Nontrivial (invSymMatSubmodule ρ e) := Module.finrank_pos_iff.mp hpos
      obtain ⟨A, hAne⟩ := exists_ne (0 : invSymMatSubmodule ρ e)
      let B := (invSymBilinEquivInvSymMat ρ e).symm A
      refine ⟨B.1, fun h0 => hAne ?_, B.2.1, B.2.2⟩
      have hB0 : B = 0 := Subtype.ext h0
      have := congr_arg (invSymBilinEquivInvSymMat ρ e) hB0
      simpa [B] using this
  have hQuat : IsQuaternionicRep ρ ↔ 0 < b := by
    rw [hb_eq]
    constructor
    · rintro ⟨B, hB0, hinv, halt⟩
      have hne : invAltBilinEquivInvAltMat ρ e ⟨B, hinv, halt⟩ ≠ 0 := by
        intro h0
        have := (invAltBilinEquivInvAltMat ρ e).injective (h0.trans (map_zero _).symm)
        exact hB0 (congr_arg Subtype.val this)
      have : Nontrivial (invAltMatSubmodule ρ e) := ⟨⟨_, 0, hne⟩⟩
      exact Module.finrank_pos
    · intro hpos
      have : Nontrivial (invAltMatSubmodule ρ e) := Module.finrank_pos_iff.mp hpos
      obtain ⟨A, hAne⟩ := exists_ne (0 : invAltMatSubmodule ρ e)
      let B := (invAltBilinEquivInvAltMat ρ e).symm A
      refine ⟨B.1, fun h0 => hAne ?_, B.2.1, B.2.2⟩
      have hB0 : B = 0 := Subtype.ext h0
      have := congr_arg (invAltBilinEquivInvAltMat ρ e) hB0
      simpa [B] using this
  have hCplx : IsComplexRep ρ ↔ a = 0 ∧ b = 0 := by
    constructor
    · intro h
      have h0 : Module.finrank k (matBilinRep ρ e).invariants = 0 := by
        have : Subsingleton (matBilinRep ρ e).invariants :=
          ⟨fun x y => by
            apply (invBilinEquivMatInvariants ρ e).symm.injective
            apply Subtype.ext
            rw [h _ ((invBilinEquivMatInvariants ρ e).symm x).2,
                h _ ((invBilinEquivMatInvariants ρ e).symm y).2]⟩
        exact Module.finrank_zero_of_subsingleton
      rw [← (invBilinEquivMatInvariants ρ e).finrank_eq] at h0
      omega
    · rintro ⟨ha0, hb0⟩ B hinv
      by_contra hB0
      have hne : invBilinEquivMatInvariants ρ e ⟨B, hinv⟩ ≠ 0 := by
        intro h0
        have := (invBilinEquivMatInvariants ρ e).injective (h0.trans (map_zero _).symm)
        exact hB0 (congr_arg Subtype.val this)
      have : Nontrivial (matBilinRep ρ e).invariants := ⟨⟨_, 0, hne⟩⟩
      have hpos : 0 < Module.finrank k (matBilinRep ρ e).invariants := Module.finrank_pos
      rw [← (invBilinEquivMatInvariants ρ e).finrank_eq] at hpos
      omega
  have hcases : (a = 1 ∧ b = 0) ∨ (a = 0 ∧ b = 1) ∨ (a = 0 ∧ b = 0) := by omega
  have h1ne : (1 : k) ≠ -1 := by
    intro h
    have h2 : (2 : k) = 0 := by linear_combination h
    exact two_ne_zero h2
  have h0ne : (0 : k) ≠ -1 := by
    intro h
    exact one_ne_zero (neg_eq_zero.mp h.symm)
  refine ⟨?_, ?_, ?_, ?_, hle1⟩
  · rcases hcases with ⟨ha, hb⟩ | ⟨ha, hb⟩ | ⟨ha, hb⟩ <;> simp [hfs, ha, hb]
  · rw [hOrth]
    rcases hcases with ⟨ha, hb⟩ | ⟨ha, hb⟩ | ⟨ha, hb⟩ <;> simp [hfs, ha, hb, h1ne.symm]
  · rw [hQuat]
    rcases hcases with ⟨ha, hb⟩ | ⟨ha, hb⟩ | ⟨ha, hb⟩ <;> simp [hfs, ha, hb, h1ne, h0ne]
  · rw [hCplx]
    rcases hcases with ⟨ha, hb⟩ | ⟨ha, hb⟩ | ⟨ha, hb⟩ <;> simp [hfs, ha, hb, h0ne.symm]

/-- Part 1c: Abelian finite groups have no quaternionic irreducible representations. -/
theorem not_isQuaternionic_of_commGroup [IsAlgClosed k] [CharZero k]
    {G : Type v} [CommGroup G] [Fintype G]
    [FiniteDimensional k V] (ρ : Representation k G V) [ρ.IsIrreducible] :
    ¬ IsQuaternionicRep ρ := by
  rintro ⟨B, hB0, _, halt⟩
  have hdim : Module.finrank k V = 1 :=
    Representation.IsIrreducible.finrank_eq_one_of_isMulCommutative ρ
  let e : Module.Basis (Fin 1) k V := (Module.finBasis k V).reindex (finCongr hdim)
  apply hB0
  ext v w
  have hv : v = e.repr v 0 • e 0 := by
    have := (e.sum_repr v).symm
    simpa using this
  have hw : w = e.repr w 0 • e 0 := by
    have := (e.sum_repr w).symm
    simpa using this
  have hzero : B (e 0) (e 0) = 0 := by
    have h := halt (e 0) (e 0)
    have h2 : (2 : k) * B (e 0) (e 0) = 0 := by linear_combination h
    exact (mul_eq_zero.mp h2).resolve_left two_ne_zero
  rw [hv, hw]
  simp [hzero]

/-- Part 1d: Odd-order finite groups have no quaternionic irreducible representations. -/
theorem not_isQuaternionic_of_odd_card [IsAlgClosed k] [CharZero k] [Fintype G]
    [FiniteDimensional k V] (ρ : Representation k G V) [ρ.IsIrreducible]
    (hodd : Odd (Fintype.card G)) : ¬ IsQuaternionicRep ρ := by
  intro hq
  have hfs : frobeniusSchurIndicator ρ = -1 :=
    ((irreducible_fs_trichotomy ρ).2.2.1).mpr hq
  obtain ⟨m, hm⟩ := hodd
  let sqEquiv : G ≃ G :=
    { toFun := fun g => g * g
      invFun := fun g => g ^ (m + 1)
      left_inv := fun g => by
        dsimp only
        have h1 : (g * g) ^ (m + 1) = g ^ (2 * m + 1) * g := by
          rw [← sq, ← pow_mul, show 2 * (m + 1) = (2 * m + 1) + 1 by omega, pow_succ]
        rw [h1, ← hm, pow_card_eq_one, one_mul]
      right_inv := fun g => by
        dsimp only
        have h1 : g ^ (m + 1) * g ^ (m + 1) = g ^ (2 * m + 1) * g := by
          rw [← pow_add, show (m + 1) + (m + 1) = (2 * m + 1) + 1 by omega, pow_succ]
        rw [h1, ← hm, pow_card_eq_one, one_mul] }
  let _ : Invertible (Nat.card G : k) := invertibleOfNonzero (by
    rw [Nat.card_eq_fintype_card]
    exact Nat.cast_ne_zero.mpr Fintype.card_ne_zero)
  have hsum : ∑ g : G, ρ.character (g * g) = ∑ h : G, ρ.character h :=
    Fintype.sum_equiv sqEquiv _ _ (fun _ => rfl)
  have hinv : frobeniusSchurIndicator ρ = (Module.finrank k ρ.invariants : k) := by
    rw [frobeniusSchurIndicator, hsum, Representation.card_inv_mul_sum_char_eq_finrank]
  rw [hinv] at hfs
  have h0 : ((Module.finrank k ρ.invariants + 1 : Nat) : k) = 0 := by
    push_cast; linear_combination hfs
  exact Nat.succ_ne_zero _ (Nat.cast_eq_zero.mp h0)

end Part1

/-! ## Part 2: Complete Character Theory, Brauer's Lemma, and Exact Quaternionic Count -/

section Part2

variable {k : Type u} {G : Type v}
  [Field k] [Group G] [Fintype G]

/-- Maschke splitting: any proper nonzero subrepresentation `U` of a finite-dimensional
representation `ρ` over a field of characteristic zero admits a `G`-invariant complement `W`
with `V ≃ₗ[k] U × W` intertwining the `G`-actions. -/
theorem maschke_split [CharZero k] {V : Type u} [AddCommGroup V] [Module k V] [FiniteDimensional k V]
    (ρ : Representation k G V) (U : Subrepresentation ρ) (hU0 : U ≠ ⊥) (hU1 : U ≠ ⊤) :
    ∃ (W : Subrepresentation ρ) (e : V ≃ₗ[k] U.toSubmodule × W.toSubmodule),
      (∀ (g : G) (v : V),
        e (ρ g v) = (U.toRepresentation g (e v).1, W.toRepresentation g (e v).2)) ∧
      Module.finrank k U.toSubmodule < Module.finrank k V ∧
      Module.finrank k W.toSubmodule < Module.finrank k V := by
  obtain ⟨W₀, hcompl⟩ := Submodule.exists_isCompl U.toSubmodule
  let P₀ : V →ₗ[k] V := U.toSubmodule.subtype ∘ₗ U.toSubmodule.projectionOnto W₀ hcompl
  have hP₀_mem : ∀ v : V, P₀ v ∈ U.toSubmodule := fun v =>
    (U.toSubmodule.projectionOnto W₀ hcompl v).2
  have hP₀_fix : ∀ u : V, u ∈ U.toSubmodule → P₀ u = u := fun u hu => by
    change (U.toSubmodule.projectionOnto W₀ hcompl (⟨u, hu⟩ : U.toSubmodule) : V) = u
    rw [Submodule.projectionOnto_apply_left hcompl ⟨u, hu⟩]
  let P : V →ₗ[k] V := (Nat.card G : k)⁻¹ • ∑ g : G, ρ g ∘ₗ P₀ ∘ₗ ρ g⁻¹
  have hP_mem : ∀ v : V, P v ∈ U.toSubmodule := by
    intro v
    simp only [P, LinearMap.smul_apply, LinearMap.sum_apply, LinearMap.comp_apply]
    exact U.toSubmodule.smul_mem _ (U.toSubmodule.sum_mem fun g _ =>
      U.apply_mem_toSubmodule g (hP₀_mem (ρ g⁻¹ v)))
  have hP_fix : ∀ u : V, u ∈ U.toSubmodule → P u = u := by
    intro u hu
    simp only [P, LinearMap.smul_apply, LinearMap.sum_apply, LinearMap.comp_apply]
    have hterm : ∀ g : G, ρ g (P₀ (ρ g⁻¹ u)) = u := fun g => by
      rw [hP₀_fix _ (U.apply_mem_toSubmodule g⁻¹ hu), ← Module.End.mul_apply, ← map_mul,
        mul_inv_cancel, map_one, Module.End.one_apply]
    simp_rw [hterm, Finset.sum_const, Finset.card_univ, ← Nat.cast_smul_eq_nsmul k, smul_smul,
      ← Nat.card_eq_fintype_card]
    have hcard : (Nat.card G : k) ≠ 0 := by
      rw [Nat.card_eq_fintype_card]
      exact Nat.cast_ne_zero.mpr Fintype.card_ne_zero
    rw [inv_mul_cancel₀ hcard, one_smul]
  have hP_comm : ∀ (h : G) (v : V), ρ h (P v) = P (ρ h v) := by
    intro h v
    simp only [P, LinearMap.smul_apply, LinearMap.sum_apply, LinearMap.comp_apply, map_smul,
      map_sum]
    congr 1
    refine Fintype.sum_equiv (Equiv.mulLeft h) _ _ fun g => ?_
    change ρ h (ρ g (P₀ (ρ g⁻¹ v))) = ρ (h * g) (P₀ (ρ (h * g)⁻¹ (ρ h v)))
    rw [← Module.End.mul_apply (ρ h) (ρ g), ← map_mul]
    congr 2
    rw [← Module.End.mul_apply, ← map_mul, mul_inv_rev, mul_assoc, inv_mul_cancel, mul_one]
  let W : Subrepresentation ρ :=
    { toSubmodule := LinearMap.ker P
      apply_mem_toSubmodule := fun g v hv => by
        rw [LinearMap.mem_ker] at hv ⊢
        rw [← hP_comm, hv, map_zero] }
  let e : V ≃ₗ[k] U.toSubmodule × W.toSubmodule :=
    { toFun := fun v => (⟨P v, hP_mem v⟩, ⟨v - P v, by
        rw [LinearMap.mem_ker, map_sub, hP_fix _ (hP_mem v), sub_self]⟩)
      map_add' := fun v₁ v₂ => by
        apply Prod.ext
        · exact Subtype.ext (map_add P v₁ v₂)
        · apply Subtype.ext; change (v₁ + v₂) - P (v₁ + v₂) = (v₁ - P v₁) + (v₂ - P v₂)
          rw [map_add]; abel
      map_smul' := fun c v => by
        apply Prod.ext
        · exact Subtype.ext (map_smul P c v)
        · apply Subtype.ext; change c • v - P (c • v) = c • (v - P v)
          rw [map_smul, smul_sub]
      invFun := fun p => p.1.1 + p.2.1
      left_inv := fun v => by simp
      right_inv := fun ⟨⟨u, hu⟩, ⟨w, hw⟩⟩ => by
        have hw0 : P w = 0 := hw
        apply Prod.ext
        · apply Subtype.ext; change P (u + w) = u
          rw [map_add, hP_fix u hu, hw0, add_zero]
        · apply Subtype.ext; change (u + w) - P (u + w) = w
          rw [map_add, hP_fix u hu, hw0, add_zero, add_sub_cancel_left] }
  have he_intertwine : ∀ (g : G) (v : V),
      e (ρ g v) = (U.toRepresentation g (e v).1, W.toRepresentation g (e v).2) := by
    intro g v
    apply Prod.ext
    · apply Subtype.ext; exact (hP_comm g v).symm
    · apply Subtype.ext
      change ρ g v - P (ρ g v) = ρ g (v - P v)
      rw [map_sub, hP_comm]
  have hfin_eq : Module.finrank k U.toSubmodule + Module.finrank k W.toSubmodule =
      Module.finrank k V := by
    rw [← Module.finrank_prod, ← e.finrank_eq]
  have hU_pos : 0 < Module.finrank k U.toSubmodule := by
    have hU_ne : U.toSubmodule ≠ ⊥ := fun h => hU0 (Subrepresentation.toSubmodule_injective h)
    obtain ⟨u, hu, hu0⟩ := Submodule.exists_mem_ne_zero_of_ne_bot hU_ne
    have : Nontrivial U.toSubmodule := ⟨⟨⟨u, hu⟩, 0, fun h => hu0 (congr_arg Subtype.val h)⟩⟩
    exact Module.finrank_pos
  have hW_pos : 0 < Module.finrank k W.toSubmodule := by
    have hU_ne : U.toSubmodule ≠ ⊤ := fun h => hU1 (Subrepresentation.toSubmodule_injective h)
    have hW_ne : W.toSubmodule ≠ ⊥ := by
      intro hW0
      apply hU_ne
      ext v
      simp only [Submodule.mem_top, iff_true]
      have hmem : v - P v ∈ W.toSubmodule := by
        rw [LinearMap.mem_ker, map_sub, hP_fix _ (hP_mem v), sub_self]
      rw [hW0, Submodule.mem_bot] at hmem
      have hv : v = P v := sub_eq_zero.mp hmem
      rw [hv]; exact hP_mem v
    obtain ⟨w, hw, hw0⟩ := Submodule.exists_mem_ne_zero_of_ne_bot hW_ne
    have : Nontrivial W.toSubmodule := ⟨⟨⟨w, hw⟩, 0, fun h => hw0 (congr_arg Subtype.val h)⟩⟩
    exact Module.finrank_pos
  exact ⟨W, e, he_intertwine, by omega, by omega⟩

omit [Fintype G] in
/-- Character additivity under Maschke splitting. -/
theorem character_add_of_split {V : Type u} [AddCommGroup V] [Module k V] [FiniteDimensional k V]
    (ρ : Representation k G V) (U W : Subrepresentation ρ)
    (e : V ≃ₗ[k] U.toSubmodule × W.toSubmodule)
    (he : ∀ (g : G) (v : V),
      e (ρ g v) = (U.toRepresentation g (e v).1, W.toRepresentation g (e v).2)) (g : G) :
    ρ.character g = U.toRepresentation.character g + W.toRepresentation.character g := by
  have hconj : e.conj (ρ g) = LinearMap.prodMap (U.toRepresentation g) (W.toRepresentation g) := by
    apply LinearMap.ext; intro p
    have h := he g (e.symm p)
    simpa [LinearEquiv.conj_apply] using h
  rw [Representation.character, ← LinearMap.trace_conj' (ρ g) e, hconj, LinearMap.trace_prodMap']
  rfl

/-- Strong induction decomposition of any finite-dimensional character into a complete irrep system. -/
theorem char_decomp_complete [CharZero k] (S : CompleteIrrepSystem k G) :
    ∀ (n : Nat) (V : Type u) [AddCommGroup V] [Module k V] [FiniteDimensional k V]
      (ρ : Representation k G V), Module.finrank k V = n →
      let _ := S.fintypeι
      ∃ m : S.ι → Nat, ∀ g : G, ρ.character g = ∑ i : S.ι, (m i : k) * systemChar S i g := by
  intro n
  induction n using Nat.strong_induction_on with
  | h n ih =>
    intro V _ _ _ ρ hdim
    let _ := S.fintypeι
    let _ := S.decEqι
    by_cases hn0 : n = 0
    · refine ⟨fun _ => 0, fun g => ?_⟩
      have htr : ρ.character g = 0 := by
        have hempty : IsEmpty (Fin (Module.finrank k V)) := by rw [hdim, hn0]; exact Fin.isEmpty
        rw [Representation.character, LinearMap.trace_eq_matrix_trace k (Module.finBasis k V),
          Matrix.trace]
        exact Finset.sum_eq_zero fun i _ => (hempty.false i).elim
      simp [htr]
    · by_cases hirr : ρ.IsIrreducible
      · obtain ⟨i₀, ⟨φ⟩⟩ := S.complete V ρ
        refine ⟨fun i => if i = i₀ then 1 else 0, fun g => ?_⟩
        let _ := S.addCommGroup i₀
        let _ := S.module i₀
        have hch : ρ.character g = systemChar S i₀ g :=
          (congr_fun (Representation.char_iso φ) g).symm
        rw [hch, Finset.sum_eq_single i₀]
        · simp
        · intro i _ hi; simp [hi]
        · intro hi; exact (hi (Finset.mem_univ i₀)).elim
      · have hnt : Nontrivial (Subrepresentation ρ) := by
          have hpos : 0 < Module.finrank k V := by omega
          have : Nontrivial V := Module.finrank_pos_iff.mp hpos
          obtain ⟨v, hv⟩ := exists_ne (0 : V)
          refine ⟨⟨⊥, ⊤, fun h => hv ?_⟩⟩
          have hmem : v ∈ (⊤ : Subrepresentation ρ).toSubmodule := trivial
          rw [← h] at hmem; exact hmem
        have hex : ∃ U : Subrepresentation ρ, U ≠ ⊥ ∧ U ≠ ⊤ := by
          by_contra hall
          push Not at hall
          apply hirr
          exact ⟨fun U => by by_cases h : U = ⊥; exact Or.inl h; exact Or.inr (hall U h)⟩
        obtain ⟨U, hU0, hU1⟩ := hex
        obtain ⟨W, e, he, hUlt, hWlt⟩ := maschke_split ρ U hU0 hU1
        rw [hdim] at hUlt hWlt
        obtain ⟨m₁, hm₁⟩ := ih (Module.finrank k U.toSubmodule) hUlt U.toSubmodule
          U.toRepresentation rfl
        obtain ⟨m₂, hm₂⟩ := ih (Module.finrank k W.toSubmodule) hWlt W.toSubmodule
          W.toRepresentation rfl
        refine ⟨fun i => m₁ i + m₂ i, fun g => ?_⟩
        rw [character_add_of_split ρ U W e he g, hm₁ g, hm₂ g, ← Finset.sum_add_distrib]
        refine Finset.sum_congr rfl fun i _ => ?_
        push_cast; ring

/-- If `∑ g, f g • S.rep i g = 0` on every irrep `i` in `S`, then `∑ g, f g • ρ g = 0` on every
finite-dimensional representation `ρ`. -/
theorem sum_smul_eq_zero_of_irrep_zero [CharZero k] (S : CompleteIrrepSystem k G) (f : G → k)
    (hf : ∀ i : S.ι, let _ := S.addCommGroup i; let _ := S.module i
      ∑ g : G, f g • (S.rep i) g = 0) :
    ∀ (n : Nat) (V : Type u) [AddCommGroup V] [Module k V] [FiniteDimensional k V]
      (ρ : Representation k G V), Module.finrank k V = n →
      ∑ g : G, f g • ρ g = 0 := by
  intro n
  induction n using Nat.strong_induction_on with
  | h n ih =>
    intro V _ _ _ ρ hdim
    by_cases hn0 : n = 0
    · have : Subsingleton V := Module.finrank_zero_iff.mp (hdim.trans hn0)
      ext v; exact Subsingleton.elim _ _
    · by_cases hirr : ρ.IsIrreducible
      · obtain ⟨i₀, ⟨φ⟩⟩ := S.complete V ρ
        let _ := S.addCommGroup i₀
        let _ := S.module i₀
        ext v
        have h0 := LinearMap.congr_fun (hf i₀) (φ.toLinearEquiv.symm v)
        simp only [LinearMap.sum_apply, LinearMap.smul_apply, LinearMap.zero_apply] at h0 ⊢
        have hstep : ∀ g : G, ρ g v = φ.toLinearEquiv ((S.rep i₀) g (φ.toLinearEquiv.symm v)) := by
          intro g
          have hc := φ.isIntertwining' g
          have h1 := LinearMap.congr_fun hc (φ.toLinearEquiv.symm v)
          simp only [LinearMap.comp_apply, Representation.Equiv.coe_toLinearMap] at h1
          have hinv : φ.toLinearEquiv (φ.toLinearEquiv.symm v) = v :=
            φ.toLinearEquiv.apply_symm_apply v
          change ρ g v = φ.toLinearEquiv ((S.rep i₀) g (φ.toLinearEquiv.symm v))
          calc ρ g v = ρ g (φ.toLinearEquiv (φ.toLinearEquiv.symm v)) := by rw [hinv]
            _ = φ.toLinearEquiv ((S.rep i₀) g (φ.toLinearEquiv.symm v)) := h1.symm
        simp_rw [hstep, ← φ.toLinearEquiv.map_smul]
        rw [← map_sum, h0, map_zero]
      · have hnt : Nontrivial (Subrepresentation ρ) := by
          have hpos : 0 < Module.finrank k V := by omega
          have : Nontrivial V := Module.finrank_pos_iff.mp hpos
          obtain ⟨v, hv⟩ := exists_ne (0 : V)
          refine ⟨⟨⊥, ⊤, fun h => hv ?_⟩⟩
          have hmem : v ∈ (⊤ : Subrepresentation ρ).toSubmodule := trivial
          rw [← h] at hmem; exact hmem
        have hex : ∃ U : Subrepresentation ρ, U ≠ ⊥ ∧ U ≠ ⊤ := by
          by_contra hall
          push Not at hall
          apply hirr
          exact ⟨fun U => by by_cases h : U = ⊥; exact Or.inl h; exact Or.inr (hall U h)⟩
        obtain ⟨U, hU0, hU1⟩ := hex
        obtain ⟨W, e, he, hUlt, hWlt⟩ := maschke_split ρ U hU0 hU1
        rw [hdim] at hUlt hWlt
        have hU := ih (Module.finrank k U.toSubmodule) hUlt U.toSubmodule U.toRepresentation rfl
        have hW := ih (Module.finrank k W.toSubmodule) hWlt W.toSubmodule W.toRepresentation rfl
        ext v
        apply e.injective
        rw [LinearMap.zero_apply, map_zero, LinearMap.sum_apply, map_sum]
        have h1 : ∑ g : G, e ((f g • ρ g) v) =
            ((∑ g : G, f g • U.toRepresentation g) (e v).1,
             (∑ g : G, f g • W.toRepresentation g) (e v).2) := by
          simp only [LinearMap.smul_apply, map_smul, he]
          apply Prod.ext
          · simp only [Prod.fst_sum, Prod.smul_fst, LinearMap.sum_apply, LinearMap.smul_apply]
          · simp only [Prod.snd_sum, Prod.smul_snd, LinearMap.sum_apply, LinearMap.smul_apply]
        rw [h1, hU, hW]
        rfl

/-- Universe-polymorphic regular representation on `Fin (Fintype.card G) → k : Type u`
via an enumeration `e : G ≃ Fin (Fintype.card G)`. -/
def finLeftRegular (k : Type u) (G : Type v) [Field k] [Group G] [Fintype G]
    (e : G ≃ Fin (Fintype.card G)) : Representation k G (Fin (Fintype.card G) → k) where
  toFun g :=
    { toFun := fun f i => f (e (g⁻¹ * e.symm i))
      map_add' := fun _ _ => rfl
      map_smul' := fun _ _ => rfl }
  map_one' := by
    apply LinearMap.ext; intro f; funext i
    simp only [inv_one, one_mul, Equiv.apply_symm_apply, LinearMap.coe_mk, AddHom.coe_mk,
      Module.End.one_apply]
  map_mul' g₁ g₂ := by
    apply LinearMap.ext; intro f; funext i
    simp only [mul_inv_rev, Equiv.symm_apply_apply, mul_assoc, LinearMap.coe_mk, AddHom.coe_mk,
      Module.End.mul_apply]

/-- Character of `finLeftRegular`: `|G|` at `1` and `0` elsewhere. -/
theorem finLeftRegular_character [DecidableEq G] (e : G ≃ Fin (Fintype.card G)) (g : G) :
    (finLeftRegular k G e).character g =
      if g = 1 then (Fintype.card G : k) else 0 := by
  let b := Pi.basisFun k (Fin (Fintype.card G))
  rw [Representation.character, LinearMap.trace_eq_matrix_trace k b]
  simp only [Matrix.trace, Matrix.diag]
  have hdiag : ∀ i : Fin (Fintype.card G),
      (LinearMap.toMatrix b b (finLeftRegular k G e g)) i i =
        if g = 1 then 1 else 0 := by
    intro i
    rw [LinearMap.toMatrix_apply]
    simp only [b, Pi.basisFun_repr, Pi.basisFun_apply, finLeftRegular]
    by_cases hg : g = 1
    · subst hg; simp
    · have hne : e (g⁻¹ * e.symm i) ≠ i := by
        intro heq
        have h1 : g⁻¹ * e.symm i = e.symm i := by
          have := congr_arg e.symm heq
          simpa using this
        have h2 : g⁻¹ = 1 := mul_right_cancel (h1.trans (one_mul _).symm)
        exact hg (inv_eq_one.mp h2)
      simp [hg, hne]
  simp_rw [hdiag]
  by_cases hg : g = 1
  · simp [hg]
  · simp [hg]

/-- Regular representation character expansion: `∑ i, dim(Vᵢ) · χᵢ(g) = |G| · δ_{g, 1}`. -/
theorem sum_dim_mul_systemChar [IsAlgClosed k] [CharZero k] [DecidableEq G] (S : CompleteIrrepSystem k G) (g : G) :
    let _ := S.fintypeι
    ∑ i : S.ι, (systemDim S i : k) * systemChar S i g =
      if g = 1 then (Fintype.card G : k) else 0 := by
  dsimp only
  let _ := S.fintypeι
  let _ := S.decEqι
  let _ : Invertible (Nat.card G : k) := invertibleOfNonzero (by
    rw [Nat.card_eq_fintype_card]
    exact Nat.cast_ne_zero.mpr Fintype.card_ne_zero)
  let eG : G ≃ Fin (Fintype.card G) := Fintype.equivFin G
  obtain ⟨m, hm⟩ := char_decomp_complete S (Module.finrank k (Fin (Fintype.card G) → k))
    (Fin (Fintype.card G) → k) (finLeftRegular k G eG) rfl
  have hm_eq : ∀ j : S.ι, (m j : k) = (systemDim S j : k) := by
    intro j
    let _ := S.addCommGroup j
    let _ := S.module j
    let _ := S.finDim j
    let _ := S.irred j
    have h1 : (Nat.card G : k)⁻¹ * ∑ h : G,
        (finLeftRegular k G eG).character h * systemChar S j h⁻¹ =
        (systemDim S j : k) := by
      simp_rw [finLeftRegular_character]
      rw [Finset.sum_eq_single (1 : G)]
      · simp only [↓reduceIte, inv_one, systemChar, Representation.char_one, systemDim]
        rw [Nat.card_eq_fintype_card, ← mul_assoc,
          inv_mul_cancel₀ (Nat.cast_ne_zero.mpr Fintype.card_ne_zero), one_mul]
      · intro h _ hh; simp [hh]
      · intro h1; exact (h1 (Finset.mem_univ (1 : G))).elim
    have h2 : (Nat.card G : k)⁻¹ * ∑ h : G,
        (finLeftRegular k G eG).character h * systemChar S j h⁻¹ = (m j : k) := by
      simp_rw [hm, Finset.sum_mul]
      rw [Finset.sum_comm, Finset.mul_sum]
      rw [Finset.sum_eq_single j]
      · have hmul : (Nat.card G : k)⁻¹ * ∑ h : G, (m j : k) * systemChar S j h * systemChar S j h⁻¹ =
            (m j : k) * ((Nat.card G : k)⁻¹ * ∑ h : G, systemChar S j h * systemChar S j h⁻¹) := by
          rw [Finset.mul_sum, Finset.mul_sum, Finset.mul_sum]
          refine Finset.sum_congr rfl fun h _ => by ring
        rw [hmul]
        have horth := Representation.char_orthonormal (S.rep j) (S.rep j)
        have hne : Nonempty ((S.rep j).Equiv (S.rep j)) := ⟨Representation.Equiv.refl (S.rep j)⟩
        simp only [hne, ↓reduceIte] at horth
        change (m j : k) * ((Nat.card G : k)⁻¹ * ∑ h : G, (S.rep j).character h * (S.rep j).character h⁻¹) = _
        rw [horth, mul_one]
      · intro i _ hij
        let _ := S.addCommGroup i
        let _ := S.module i
        let _ := S.finDim i
        let _ := S.irred i
        have hmul : (Nat.card G : k)⁻¹ * ∑ h : G, (m i : k) * systemChar S i h * systemChar S j h⁻¹ =
            (m i : k) * ((Nat.card G : k)⁻¹ * ∑ h : G, systemChar S i h * systemChar S j h⁻¹) := by
          rw [Finset.mul_sum, Finset.mul_sum, Finset.mul_sum]
          refine Finset.sum_congr rfl fun h _ => by ring
        rw [hmul]
        have horth := Representation.char_orthonormal (S.rep i) (S.rep j)
        have hne : ¬ Nonempty ((S.rep j).Equiv (S.rep i)) := fun h =>
          hij (S.pairwise_noniso j i h).symm
        simp only [hne, ↓reduceIte] at horth
        change (m i : k) * ((Nat.card G : k)⁻¹ * ∑ h : G, (S.rep i).character h * (S.rep j).character h⁻¹) = 0
        rw [horth, mul_zero]
      · intro hj; exact (hj (Finset.mem_univ j)).elim
    exact h2.symm.trans h1
  have hreg := hm g
  rw [finLeftRegular_character] at hreg
  rw [hreg]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [hm_eq i]

/-- Weighted Frobenius-Schur involution identity:
`∑ i, ν₂(Rᵢ) · dim(Rᵢ) = #{g ∈ G : g² = 1}`. -/
theorem weighted_fs_involution_identity [IsAlgClosed k] [CharZero k] (S : CompleteIrrepSystem k G) :
    let _ := S.fintypeι
    ∑ i : S.ι, systemFSIndicator S i * (systemDim S i : k) = (involutionCount G : k) := by
  classical
  dsimp only
  let _ := S.fintypeι
  have h1 : ∑ i : S.ι, systemFSIndicator S i * (systemDim S i : k) =
      (Nat.card G : k)⁻¹ * ∑ g : G, ∑ i : S.ι, (systemDim S i : k) * systemChar S i (g * g) := by
    simp only [systemFSIndicator, frobeniusSchurIndicator, systemChar]
    conv_rhs => rw [Finset.sum_comm, Finset.mul_sum]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [Finset.mul_sum, Finset.sum_mul, Finset.mul_sum]
    refine Finset.sum_congr rfl fun g _ => by ring
  rw [h1]
  simp_rw [sum_dim_mul_systemChar S]
  rw [Finset.sum_ite, Finset.sum_const_zero, add_zero, Finset.sum_const, nsmul_eq_mul,
    Nat.card_eq_fintype_card, ← mul_assoc, mul_comm ((Fintype.card G : k)⁻¹),
    mul_assoc, inv_mul_cancel₀ (Nat.cast_ne_zero.mpr Fintype.card_ne_zero), mul_one]
  congr 1
  rw [involutionCount, Nat.card_eq_fintype_card, Fintype.card_subtype]

/-- Helper: `systemChar S i` is constant on conjugacy classes. -/
theorem systemChar_eq_of_conjClass_eq (S : CompleteIrrepSystem k G) (i : S.ι) {g₁ g₂ : G}
    (h : ConjClasses.mk g₁ = ConjClasses.mk g₂) :
    systemChar S i g₁ = systemChar S i g₂ := by
  have hconj : IsConj g₁ g₂ := ConjClasses.mk_eq_mk_iff_isConj.mp h
  obtain ⟨c, hc⟩ := hconj
  have heq : g₂ = (c : G) * g₁ * (c : G)⁻¹ := eq_mul_inv_of_mul_eq hc.symm
  rw [heq]
  let _ := S.addCommGroup i
  let _ := S.module i
  exact (Representation.char_conj (S.rep i) g₁ (c : G)).symm

/-- Helper: summing a class function over `G` equals weighting by conjugacy class sizes. -/
theorem sum_classFun_eq_sum_conjClasses (f : G → k)
    (hf : ∀ g₁ g₂ : G, ConjClasses.mk g₁ = ConjClasses.mk g₂ → f g₁ = f g₂)
    [Fintype (ConjClasses G)] [DecidableEq (ConjClasses G)] :
    ∑ g : G, f g = ∑ c : ConjClasses G, (conjClassCard G c : k) * f (Quotient.out c) := by
  have hfiber : ∑ g : G, f g =
      ∑ c : ConjClasses G, ∑ g ∈ Finset.univ.filter (fun x : G => ConjClasses.mk x = c), f g := by
    rw [Finset.sum_fiberwise_of_maps_to (fun _ _ => Finset.mem_univ _)]
  rw [hfiber]
  refine Finset.sum_congr rfl fun c _ => ?_
  have hconst : ∀ g ∈ Finset.univ.filter (fun x : G => ConjClasses.mk x = c),
      f g = f (Quotient.out c) := by
    intro g hg
    rw [Finset.mem_filter] at hg
    exact hf g (Quotient.out c) (hg.2.trans (Quotient.out_eq c).symm)
  rw [Finset.sum_congr rfl hconst, Finset.sum_const, nsmul_eq_mul]
  congr 1
  rw [conjClassCard, Nat.card_eq_fintype_card, Fintype.card_subtype]

/-- Part 2: Complete character theory for any finite group `G` and complete irrep system `S`. -/
theorem complete_irrep_system_theory [IsAlgClosed k] [CharZero k] (S : CompleteIrrepSystem k G) :
    let _ := S.fintypeι
    orthCount S + quatCount S + complexCount S = Fintype.card S.ι ∧
    Fintype.card S.ι = Nat.card (ConjClasses G) ∧
    orthCount S + quatCount S = realConjClassCount G ∧
    (∑ i : S.ι, systemFSIndicator S i * (systemDim S i : k) = (involutionCount G : k)) ∧
    ((2 * quatCount S : k) =
      (realConjClassCount G : k) -
      (Nat.card G : k)⁻¹ * ∑ g : G, ∑ i : S.ι, systemChar S i (g * g)) := by
  classical
  dsimp only
  let _ := S.fintypeι
  let _ := S.decEqι
  let _ : Invertible (Nat.card G : k) := invertibleOfNonzero (by
    rw [Nat.card_eq_fintype_card]
    exact Nat.cast_ne_zero.mpr Fintype.card_ne_zero)
  have : Finite (ConjClasses G) := Finite.of_surjective ConjClasses.mk ConjClasses.mk_surjective
  let _ : Fintype (ConjClasses G) := Fintype.ofFinite (ConjClasses G)
  -- Step 1: Partition of `S.ι` into orthogonal, quaternionic, and complex irreps
  have htri : ∀ i : S.ι,
      let _ := S.addCommGroup i; let _ := S.module i
      (systemFSIndicator S i = 1 ∨ systemFSIndicator S i = 0 ∨ systemFSIndicator S i = -1) ∧
      (systemFSIndicator S i = 1 ↔ IsOrthogonalRep (S.rep i)) ∧
      (systemFSIndicator S i = -1 ↔ IsQuaternionicRep (S.rep i)) ∧
      (systemFSIndicator S i = 0 ↔ IsComplexRep (S.rep i)) := fun i => by
    let _ := S.addCommGroup i; let _ := S.module i; let _ := S.finDim i; let _ := S.irred i
    have h := irreducible_fs_trichotomy (S.rep i)
    exact ⟨h.1, h.2.1, h.2.2.1, h.2.2.2.1⟩
  have h1ne : (1 : k) ≠ -1 := fun h => two_ne_zero (α := k) (by linear_combination h)
  have h0ne : (0 : k) ≠ -1 := fun h => one_ne_zero (neg_eq_zero.mp h.symm)
  have hpart : orthCount S + quatCount S + complexCount S = Fintype.card S.ι := by
    rw [orthCount, quatCount, complexCount,
      Nat.card_eq_fintype_card, Nat.card_eq_fintype_card, Nat.card_eq_fintype_card,
      Fintype.card_subtype, Fintype.card_subtype, Fintype.card_subtype]
    have hdisj1 : Disjoint
        (Finset.univ.filter fun i : S.ι =>
          let _ := S.addCommGroup i; let _ := S.module i; IsOrthogonalRep (S.rep i))
        (Finset.univ.filter fun i : S.ι =>
          let _ := S.addCommGroup i; let _ := S.module i; IsQuaternionicRep (S.rep i)) := by
      rw [Finset.disjoint_filter]
      intro i _ ho hq
      have h1 := ((htri i).2.1).mpr ho
      have h2 := ((htri i).2.2.1).mpr hq
      exact h1ne (h1.symm.trans h2)
    have hdisj2 : Disjoint
        ((Finset.univ.filter fun i : S.ι =>
            let _ := S.addCommGroup i; let _ := S.module i; IsOrthogonalRep (S.rep i)) ∪
          (Finset.univ.filter fun i : S.ι =>
            let _ := S.addCommGroup i; let _ := S.module i; IsQuaternionicRep (S.rep i)))
        (Finset.univ.filter fun i : S.ι =>
          let _ := S.addCommGroup i; let _ := S.module i; IsComplexRep (S.rep i)) := by
      rw [Finset.disjoint_left]
      intro i h12 hc
      rw [Finset.mem_filter] at hc
      have h0 := ((htri i).2.2.2).mpr hc.2
      rw [Finset.mem_union, Finset.mem_filter, Finset.mem_filter] at h12
      rcases h12 with ⟨_, ho⟩ | ⟨_, hq⟩
      · exact one_ne_zero (((htri i).2.1).mpr ho |>.symm.trans h0)
      · exact h0ne.symm (((htri i).2.2.1).mpr hq |>.symm.trans h0)
    rw [← Finset.card_union_of_disjoint hdisj1, ← Finset.card_union_of_disjoint hdisj2]
    have hunion : ((Finset.univ.filter fun i : S.ι =>
          let _ := S.addCommGroup i; let _ := S.module i; IsOrthogonalRep (S.rep i)) ∪
        (Finset.univ.filter fun i : S.ι =>
          let _ := S.addCommGroup i; let _ := S.module i; IsQuaternionicRep (S.rep i))) ∪
        (Finset.univ.filter fun i : S.ι =>
          let _ := S.addCommGroup i; let _ := S.module i; IsComplexRep (S.rep i)) = Finset.univ := by
      ext i
      simp only [Finset.mem_union, Finset.mem_filter, Finset.mem_univ, true_and, iff_true]
      rcases (htri i).1 with h1 | h0 | hm1
      · exact Or.inl (Or.inl (((htri i).2.1).mp h1))
      · exact Or.inr (((htri i).2.2.2).mp h0)
      · exact Or.inl (Or.inr (((htri i).2.2.1).mp hm1))
    rw [hunion, Finset.card_univ]
  -- Step 2: Character table matrix `X : Matrix (ConjClasses G) S.ι k` and left inverse `L`
  let X : Matrix (ConjClasses G) S.ι k := fun c i => systemChar S i (Quotient.out c)
  let L : Matrix S.ι (ConjClasses G) k := fun i c =>
    (Nat.card G : k)⁻¹ * (conjClassCard G c : k) * systemChar S i (Quotient.out c)⁻¹
  have hLX : L * X = 1 := by
    ext i j
    rw [Matrix.mul_apply, Matrix.one_apply]
    have hsum : ∑ c : ConjClasses G, L i c * X c j =
        (Nat.card G : k)⁻¹ * ∑ g : G, systemChar S j g * systemChar S i g⁻¹ := by
      rw [sum_classFun_eq_sum_conjClasses (fun g => systemChar S j g * systemChar S i g⁻¹)]
      · rw [Finset.mul_sum]
        refine Finset.sum_congr rfl fun c _ => by simp only [L, X]; ring
      · intro g₁ g₂ h
        have hinv : ConjClasses.mk g₁⁻¹ = ConjClasses.mk g₂⁻¹ := by
          obtain ⟨a, ha⟩ := ConjClasses.mk_eq_mk_iff_isConj.mp h
          refine ConjClasses.mk_eq_mk_iff_isConj.mpr ⟨a, ?_⟩
          have h1 : (a : G) * g₁ = g₂ * (a : G) := ha
          change (a : G) * g₁⁻¹ = g₂⁻¹ * (a : G)
          calc (a : G) * g₁⁻¹ = g₂⁻¹ * (g₂ * (a : G)) * g₁⁻¹ := by group
            _ = g₂⁻¹ * ((a : G) * g₁) * g₁⁻¹ := by rw [← h1]
            _ = g₂⁻¹ * (a : G) := by group
        rw [systemChar_eq_of_conjClass_eq S j h, systemChar_eq_of_conjClass_eq S i hinv]
    rw [hsum]
    let _ := S.addCommGroup i; let _ := S.module i; let _ := S.finDim i; let _ := S.irred i
    let _ := S.addCommGroup j; let _ := S.module j; let _ := S.finDim j; let _ := S.irred j
    have horth := Representation.char_orthonormal (S.rep j) (S.rep i)
    change (Nat.card G : k)⁻¹ * ∑ g : G, (S.rep j).character g * (S.rep i).character g⁻¹ = _
    rw [horth]
    by_cases hij : i = j
    · subst hij
      have hne : Nonempty ((S.rep i).Equiv (S.rep i)) := ⟨Representation.Equiv.refl _⟩
      simp [hne]
    · have hne : ¬ Nonempty ((S.rep i).Equiv (S.rep j)) := fun h => hij (S.pairwise_noniso i j h)
      simp [hij, hne]
  -- Step 3: Trivial left kernel of `X` (`v ᵥ* X = 0 → v = 0`)
  have hX_left_inj : ∀ v : ConjClasses G → k, v ᵥ* X = 0 → v = 0 := by
    intro v hv
    have hcard_pos : ∀ c : ConjClasses G, (conjClassCard G c : k) ≠ 0 := by
      intro c
      apply Nat.cast_ne_zero.mpr
      rw [conjClassCard, Nat.card_eq_fintype_card]
      exact Nat.pos_iff_ne_zero.mp (Fintype.card_pos_iff.mpr ⟨⟨Quotient.out c, Quotient.out_eq c⟩⟩)
    let f : G → k := fun g => v (ConjClasses.mk g) * (conjClassCard G (ConjClasses.mk g) : k)⁻¹
    have hf_class : ∀ g₁ g₂ : G, ConjClasses.mk g₁ = ConjClasses.mk g₂ → f g₁ = f g₂ :=
      fun _ _ h => by simp [f, h]
    have hf_orth : ∀ i : S.ι, ∑ g : G, f g * systemChar S i g = 0 := by
      intro i
      rw [sum_classFun_eq_sum_conjClasses (fun g => f g * systemChar S i g) (fun g₁ g₂ h => by
        rw [hf_class g₁ g₂ h, systemChar_eq_of_conjClass_eq S i h])]
      have hterm : ∀ c : ConjClasses G,
          (conjClassCard G c : k) * (f (Quotient.out c) * systemChar S i (Quotient.out c)) =
            v c * X c i := by
        intro c
        have hout : ConjClasses.mk (Quotient.out c) = c := Quotient.out_eq c
        simp only [f, X, hout]
        rw [mul_comm (v c), ← mul_assoc, ← mul_assoc, mul_inv_cancel₀ (hcard_pos c), one_mul]
      simp_rw [hterm]
      exact congr_fun hv i
    have hf_irrep : ∀ i : S.ι, let _ := S.addCommGroup i; let _ := S.module i
        ∑ g : G, f g • (S.rep i) g = 0 := by
      intro i
      dsimp only
      let _ := S.addCommGroup i; let _ := S.module i; let _ := S.finDim i; let _ := S.irred i
      let T : Representation.IntertwiningMap (S.rep i) (S.rep i) :=
        { toLinearMap := ∑ g : G, f g • (S.rep i) g
          isIntertwining' := fun h => by
            ext x
            simp only [LinearMap.comp_apply, LinearMap.sum_apply, LinearMap.smul_apply, map_sum,
              map_smul]
            let conjE : G ≃ G :=
              { toFun := fun g => h⁻¹ * g * h
                invFun := fun g => h * g * h⁻¹
                left_inv := fun g => by group
                right_inv := fun g => by group }
            refine Fintype.sum_equiv conjE _ _ fun g => ?_
            have hfg : f g = f (h⁻¹ * g * h) := hf_class g (h⁻¹ * g * h)
              (ConjClasses.mk_eq_mk_iff_isConj.mpr (isConj_iff.mpr ⟨h⁻¹, by group⟩))
            change f g • (S.rep i) g ((S.rep i) h x) =
              f (h⁻¹ * g * h) • (S.rep i) h ((S.rep i) (h⁻¹ * g * h) x)
            rw [hfg, ← Module.End.mul_apply, ← map_mul, ← Module.End.mul_apply, ← map_mul]
            congr 3
            group }
      obtain ⟨lam, hlam⟩ :=
        (Representation.IsIrreducible.algebraMap_intertwiningMap_bijective_of_isAlgClosed
          (ρ := S.rep i)).2 T
      have hT_eq : ∑ g : G, f g • (S.rep i) g = lam • LinearMap.id := by
        have h := congr_arg Representation.IntertwiningMap.toLinearMap hlam
        exact h.symm
      have htr : LinearMap.trace k (S.V i) (∑ g : G, f g • (S.rep i) g) =
          lam * (Module.finrank k (S.V i) : k) := by
        rw [hT_eq, map_smul, LinearMap.trace_id, smul_eq_mul]
      have htr0 : LinearMap.trace k (S.V i) (∑ g : G, f g • (S.rep i) g) = 0 := by
        rw [map_sum]
        simp only [map_smul, smul_eq_mul]
        exact hf_orth i
      have hdim_pos : 0 < Module.finrank k (S.V i) := by
        have hnt : Nontrivial (S.V i) := by
          by_contra h
          rw [not_nontrivial_iff_subsingleton] at h
          have hbot : (⊥ : Subrepresentation (S.rep i)) = ⊤ :=
            Subrepresentation.toSubmodule_injective (by ext x; simp [Subsingleton.elim x 0])
          exact (bot_ne_top : (⊥ : Subrepresentation (S.rep i)) ≠ ⊤) hbot
        exact Module.finrank_pos
      have hlam0 : lam = 0 :=
        (mul_eq_zero.mp (htr.symm.trans htr0)).resolve_right
          (Nat.cast_ne_zero.mpr (Nat.pos_iff_ne_zero.mp hdim_pos))
      rw [hT_eq, hlam0, zero_smul]
    let eG : G ≃ Fin (Fintype.card G) := Fintype.equivFin G
    have hf_reg : ∑ g : G, f g • finLeftRegular k G eG g = 0 :=
      sum_smul_eq_zero_of_irrep_zero S f hf_irrep
        (Module.finrank k (Fin (Fintype.card G) → k)) (Fin (Fintype.card G) → k)
        (finLeftRegular k G eG) rfl
    have hf0 : ∀ g : G, f g = 0 := by
      intro g
      have h1 := LinearMap.congr_fun hf_reg (Pi.single (eG 1) (1 : k))
      have hcoeff := congr_fun h1 (eG g)
      simp only [LinearMap.sum_apply, LinearMap.smul_apply, LinearMap.zero_apply,
        Finset.sum_apply, Pi.smul_apply, Pi.zero_apply, smul_eq_mul, finLeftRegular] at hcoeff
      have hcoeff' : ∑ a : G, f a * (Pi.single (M := fun _ => k) (eG 1) (1 : k)) (eG (a⁻¹ * g)) = 0 := by
        simpa using hcoeff
      rw [Finset.sum_eq_single g] at hcoeff'
      · simp at hcoeff'
        exact hcoeff'
      · intro a _ ha
        have hne : eG (a⁻¹ * g) ≠ eG 1 := fun heq => by
          have h2 : a⁻¹ * g = 1 := eG.injective heq
          have hag : a = g := by
            calc a = a * (a⁻¹ * g) := by rw [h2, mul_one]
              _ = g := by group
          exact ha hag
        simp [hne]
      · intro hg; exact (hg (Finset.mem_univ g)).elim
    ext c
    have hfg := hf0 (Quotient.out c)
    have hout : ConjClasses.mk (Quotient.out c) = c := Quotient.out_eq c
    simp only [f, hout, mul_eq_zero, inv_eq_zero] at hfg
    exact hfg.resolve_right (hcard_pos c)
  -- Step 4: `X * L = 1` and `Fintype.card S.ι = Nat.card (ConjClasses G)`
  have hXL : X * L = 1 := by
    have hmul : (X * L - 1 : Matrix (ConjClasses G) (ConjClasses G) k) * X = 0 := by
      rw [Matrix.sub_mul, Matrix.mul_assoc, hLX, Matrix.mul_one, Matrix.one_mul, sub_self]
    ext c₁ c₂
    have hrow : (fun c => (X * L - 1 : Matrix (ConjClasses G) (ConjClasses G) k) c₁ c) ᵥ* X = 0 := by
      ext j
      exact congr_fun (congr_fun hmul c₁) j
    have h0 := congr_fun (hX_left_inj _ hrow) c₂
    exact sub_eq_zero.mp h0
  have hcard_eq : Fintype.card S.ι = Nat.card (ConjClasses G) := by
    rw [Nat.card_eq_fintype_card]
    have h1 : Module.finrank k (S.ι → k) = Module.finrank k (ConjClasses G → k) := by
      let eqv : (S.ι → k) ≃ₗ[k] (ConjClasses G → k) :=
        { toFun := fun w => X.mulVec w
          map_add' := fun _ _ => Matrix.mulVec_add _ _ _
          map_smul' := fun _ _ => Matrix.mulVec_smul _ _ _
          invFun := fun v => L.mulVec v
          left_inv := fun w => by dsimp only; rw [Matrix.mulVec_mulVec, hLX, Matrix.one_mulVec]
          right_inv := fun v => by dsimp only; rw [Matrix.mulVec_mulVec, hXL, Matrix.one_mulVec] }
      exact eqv.finrank_eq
    simpa [Module.finrank_pi] using h1
  -- Step 5: Brauer's Permutation Lemma via `P_inv * X = X * Q_dual`
  let invClass : ConjClasses G → ConjClasses G := fun c => ConjClasses.mk (Quotient.out c)⁻¹
  have hinvClass_mk : ∀ g : G, invClass (ConjClasses.mk g) = ConjClasses.mk g⁻¹ := by
    intro g
    obtain ⟨a, ha⟩ := ConjClasses.mk_eq_mk_iff_isConj.mp (Quotient.out_eq (ConjClasses.mk g))
    refine ConjClasses.mk_eq_mk_iff_isConj.mpr ⟨a, ?_⟩
    have h1 : (a : G) * Quotient.out (ConjClasses.mk g) = g * (a : G) := ha
    change (a : G) * (Quotient.out (ConjClasses.mk g))⁻¹ = g⁻¹ * (a : G)
    calc (a : G) * (Quotient.out (ConjClasses.mk g))⁻¹
        = g⁻¹ * (g * (a : G)) * (Quotient.out (ConjClasses.mk g))⁻¹ := by group
      _ = g⁻¹ * ((a : G) * Quotient.out (ConjClasses.mk g)) * (Quotient.out (ConjClasses.mk g))⁻¹ := by
          rw [← h1]
      _ = g⁻¹ * (a : G) := by group
  have hreal_iff : ∀ c : ConjClasses G, IsRealConjClass c ↔ invClass c = c := by
    intro c
    constructor
    · rintro ⟨g, hg1, hg2⟩
      exact (congr_arg invClass hg1.symm).trans ((hinvClass_mk g).trans hg2)
    · intro h
      exact ⟨Quotient.out c, Quotient.out_eq c, h⟩
  have hdual_ex : ∀ i : S.ι, ∃ j : S.ι,
      let _ := S.addCommGroup i; let _ := S.module i
      let _ := S.addCommGroup j; let _ := S.module j
      Nonempty ((S.rep j).Equiv (S.rep i).dual) := fun i => by
    let _ := S.addCommGroup i; let _ := S.module i; let _ := S.finDim i; let _ := S.irred i
    have : (S.rep i).dual.IsIrreducible := isIrreducible_dual (S.rep i)
    exact S.complete (Module.Dual k (S.V i)) (S.rep i).dual
  let dualIdx : S.ι → S.ι := fun i => Classical.choose (hdual_ex i)
  have hdual_spec : ∀ i : S.ι,
      let _ := S.addCommGroup i; let _ := S.module i
      let _ := S.addCommGroup (dualIdx i); let _ := S.module (dualIdx i)
      Nonempty ((S.rep (dualIdx i)).Equiv (S.rep i).dual) :=
    fun i => Classical.choose_spec (hdual_ex i)
  have hdual_char : ∀ (i : S.ι) (g : G), systemChar S (dualIdx i) g = systemChar S i g⁻¹ := by
    intro i g
    let _ := S.addCommGroup i; let _ := S.module i; let _ := S.finDim i
    let _ := S.addCommGroup (dualIdx i); let _ := S.module (dualIdx i)
    obtain ⟨φ⟩ := hdual_spec i
    have h1 := congr_fun (Representation.char_iso φ) g
    exact h1.trans (Representation.char_dual (S.rep i) g)
  have hdual_fix : ∀ i : S.ι,
      dualIdx i = i ↔
        let _ := S.addCommGroup i; let _ := S.module i
        IsOrthogonalRep (S.rep i) ∨ IsQuaternionicRep (S.rep i) := by
    intro i
    let _ := S.addCommGroup i; let _ := S.module i; let _ := S.finDim i; let _ := S.irred i
    have : (S.rep i).dual.IsIrreducible := isIrreducible_dual (S.rep i)
    constructor
    · intro hfix
      obtain ⟨φ⟩ := hdual_spec i
      rw [hfix] at φ
      have hne : Nonempty ((S.rep i).Equiv (S.rep i).dual) := ⟨φ⟩
      have hcard := Representation.card_inv_mul_sum_char_mul_char_eq_finrank (S.rep i) (S.rep i).dual
      have horth := Representation.char_orthonormal (S.rep i).dual (S.rep i)
      rw [horth] at hcard
      simp only [hne, ↓reduceIte] at hcard
      have hdim1 : Module.finrank k (invBilinSubmodule (S.rep i)) = 1 := by
        rw [(invBilinEquivIntertwining (S.rep i)).finrank_eq]
        simpa using hcard.symm
      rcases (htri i).1 with h1 | h0 | hm1
      · exact Or.inl (((htri i).2.1).mp h1)
      · exfalso
        have hc : IsComplexRep (S.rep i) := ((htri i).2.2.2).mp h0
        have hfs0 : Module.finrank k (invBilinSubmodule (S.rep i)) = 0 := by
          let e := Module.finBasis k (S.V i)
          rw [(invBilinEquivMatInvariants (S.rep i) e).finrank_eq]
          have : Subsingleton (matBilinRep (S.rep i) e).invariants :=
            ⟨fun x y => by
              apply (invBilinEquivMatInvariants (S.rep i) e).symm.injective
              apply Subtype.ext
              rw [hc _ ((invBilinEquivMatInvariants (S.rep i) e).symm x).2,
                  hc _ ((invBilinEquivMatInvariants (S.rep i) e).symm y).2]⟩
          exact Module.finrank_zero_of_subsingleton
        omega
      · exact Or.inr (((htri i).2.2.1).mp hm1)
    · intro hreal
      have hnotc : ¬ IsComplexRep (S.rep i) := by
        intro hc
        rcases hreal with ⟨B, hB0, hinv, _⟩ | ⟨B, hB0, hinv, _⟩ <;> exact hB0 (hc B hinv)
      have hnz : ∃ B : LinearMap.BilinForm k (S.V i), IsInvariantBilin (S.rep i) B ∧ B ≠ 0 := by
        by_contra h
        push Not at h
        exact hnotc h
      obtain ⟨B, hinv, hB0⟩ := hnz
      let f : Representation.IntertwiningMap (S.rep i) (S.rep i).dual :=
        invBilinEquivIntertwining (S.rep i) ⟨B, hinv⟩
      have hf0 : f ≠ 0 := fun h0 =>
        hB0 (congr_arg Subtype.val ((invBilinEquivIntertwining (S.rep i)).injective
          (h0.trans (map_zero _).symm)))
      have hbij := (Representation.IsIrreducible.bijective_or_eq_zero f).resolve_right hf0
      let ψ : (S.rep i).Equiv (S.rep i).dual := f.ofBijective hbij
      let _ := S.addCommGroup (dualIdx i); let _ := S.module (dualIdx i)
      obtain ⟨φ⟩ := hdual_spec i
      exact S.pairwise_noniso (dualIdx i) i ⟨φ.trans ψ.symm⟩
  let P_inv : Matrix (ConjClasses G) (ConjClasses G) k :=
    fun c₁ c₂ => if invClass c₁ = c₂ then 1 else 0
  let Q_dual : Matrix S.ι S.ι k :=
    fun i j => if i = dualIdx j then 1 else 0
  have hPXQ : P_inv * X = X * Q_dual := by
    ext c j
    rw [Matrix.mul_apply, Matrix.mul_apply]
    rw [Finset.sum_eq_single (invClass c)]
    · rw [Finset.sum_eq_single (dualIdx j)]
      · simp only [P_inv, Q_dual, ↓reduceIte, one_mul, mul_one, X]
        have h1 : systemChar S j (Quotient.out (invClass c)) =
            systemChar S j (Quotient.out c)⁻¹ :=
          systemChar_eq_of_conjClass_eq S j (Quotient.out_eq (invClass c))
        rw [h1, hdual_char j (Quotient.out c)]
      · intro i _ hi; simp [Q_dual, hi]
      · intro hj; exact (hj (Finset.mem_univ _)).elim
    · intro c₂ _ hc₂; simp [P_inv, hc₂.symm]
    · intro hc; exact (hc (Finset.mem_univ _)).elim
  have htr_eq : Matrix.trace Q_dual = Matrix.trace P_inv := by
    have hQ : Q_dual = L * P_inv * X := by
      rw [Matrix.mul_assoc, hPXQ, ← Matrix.mul_assoc, hLX, Matrix.one_mul]
    rw [hQ, Matrix.trace_mul_comm (L * P_inv) X, ← Matrix.mul_assoc, hXL, Matrix.one_mul]
  have htr_P : Matrix.trace P_inv = (realConjClassCount G : k) := by
    simp only [Matrix.trace, Matrix.diag, P_inv, Finset.sum_boole]
    congr 1
    rw [realConjClassCount, Nat.card_eq_fintype_card, Fintype.card_subtype]
    congr 1; ext c; simp [hreal_iff]
  have htr_Q : Matrix.trace Q_dual = (orthCount S + quatCount S : k) := by
    simp only [Matrix.trace, Matrix.diag, Q_dual, Finset.sum_boole]
    have hcard_oq : (Finset.univ.filter fun i : S.ι => i = dualIdx i).card =
        orthCount S + quatCount S := by
      rw [orthCount, quatCount, Nat.card_eq_fintype_card, Nat.card_eq_fintype_card,
        Fintype.card_subtype, Fintype.card_subtype]
      have hdisj : Disjoint
          (Finset.univ.filter fun i : S.ι =>
            let _ := S.addCommGroup i; let _ := S.module i; IsOrthogonalRep (S.rep i))
          (Finset.univ.filter fun i : S.ι =>
            let _ := S.addCommGroup i; let _ := S.module i; IsQuaternionicRep (S.rep i)) := by
        rw [Finset.disjoint_filter]
        intro i _ ho hq
        exact h1ne ((((htri i).2.1).mpr ho).symm.trans (((htri i).2.2.1).mpr hq))
      rw [← Finset.card_union_of_disjoint hdisj]
      congr 1; ext i
      simp only [Finset.mem_filter, Finset.mem_union, Finset.mem_univ, true_and]
      rw [eq_comm, hdual_fix i]
    rw [hcard_oq]; push_cast; rfl
  have hbrauer : orthCount S + quatCount S = realConjClassCount G := by
    have hk : ((orthCount S + quatCount S : Nat) : k) = (realConjClassCount G : k) := by
      push_cast; rw [← htr_Q, htr_eq, htr_P]
    exact Nat.cast_injective hk
  -- Step 6: Exact quaternionic count formula
  have hsum_fs : ∑ i : S.ι, systemFSIndicator S i = (orthCount S : k) - (quatCount S : k) := by
    have hsplit : ∑ i : S.ι, systemFSIndicator S i =
        ∑ i : S.ι, ((if let _ := S.addCommGroup i; let _ := S.module i; IsOrthogonalRep (S.rep i)
          then (1 : k) else 0) -
          (if let _ := S.addCommGroup i; let _ := S.module i; IsQuaternionicRep (S.rep i)
          then (1 : k) else 0)) := by
      refine Finset.sum_congr rfl fun i _ => ?_
      rcases (htri i).1 with h1 | h0 | hm1
      · have ho := ((htri i).2.1).mp h1
        have hnq : ¬ (let _ := S.addCommGroup i; let _ := S.module i; IsQuaternionicRep (S.rep i)) :=
          fun hq => h1ne (h1.symm.trans (((htri i).2.2.1).mpr hq))
        simp [h1, ho, hnq]
      · have hno : ¬ (let _ := S.addCommGroup i; let _ := S.module i; IsOrthogonalRep (S.rep i)) :=
          fun ho => one_ne_zero ((((htri i).2.1).mpr ho).symm.trans h0)
        have hnq : ¬ (let _ := S.addCommGroup i; let _ := S.module i; IsQuaternionicRep (S.rep i)) :=
          fun hq => h0ne.symm ((((htri i).2.2.1).mpr hq).symm.trans h0)
        simp [h0, hno, hnq]
      · have hq := ((htri i).2.2.1).mp hm1
        have hno : ¬ (let _ := S.addCommGroup i; let _ := S.module i; IsOrthogonalRep (S.rep i)) :=
          fun ho => h1ne ((((htri i).2.1).mpr ho).symm.trans hm1)
        simp [hm1, hq, hno]
    rw [hsplit, Finset.sum_sub_distrib, Finset.sum_boole, Finset.sum_boole,
      orthCount, quatCount, Nat.card_eq_fintype_card, Nat.card_eq_fintype_card,
      Fintype.card_subtype, Fintype.card_subtype]
  have hquat_formula : (2 * quatCount S : k) =
      (realConjClassCount G : k) -
      (Nat.card G : k)⁻¹ * ∑ g : G, ∑ i : S.ι, systemChar S i (g * g) := by
    have hswap : (Nat.card G : k)⁻¹ * ∑ g : G, ∑ i : S.ι, systemChar S i (g * g) =
        ∑ i : S.ι, systemFSIndicator S i := by
      rw [Finset.sum_comm, Finset.mul_sum]
      rfl
    rw [hswap, hsum_fs]
    have hb : (orthCount S : k) + (quatCount S : k) = (realConjClassCount G : k) := by
      exact_mod_cast hbrauer
    linear_combination hb
  exact ⟨hpart, hcard_eq, hbrauer, weighted_fs_involution_identity S, hquat_formula⟩

end Part2

/-! ## Part 3: Character-Table-Equivalence Obstruction (`D₈` vs. `Q₈`) -/

section Part3

/-- The dihedral group `D₈` of order 8, with elements `s^b r^a` (`r⁴ = s² = 1`, `r s = s r³`). -/
inductive D8 : Type
  | e | r | r2 | r3 | s | sr | sr2 | sr3
  deriving DecidableEq

/-- Explicit equivalence `Fin 8 ≃ D8` giving a computable `Fintype D8`. -/
def d8EquivFin8 : Fin 8 ≃ D8 where
  toFun
    | ⟨0, _⟩ => .e | ⟨1, _⟩ => .r | ⟨2, _⟩ => .r2 | ⟨3, _⟩ => .r3
    | ⟨4, _⟩ => .s | ⟨5, _⟩ => .sr | ⟨6, _⟩ => .sr2 | ⟨7, _⟩ => .sr3
  invFun
    | .e => 0 | .r => 1 | .r2 => 2 | .r3 => 3
    | .s => 4 | .sr => 5 | .sr2 => 6 | .sr3 => 7
  left_inv x := by fin_cases x <;> rfl
  right_inv x := by cases x <;> rfl

instance : Fintype D8 := Fintype.ofEquiv (Fin 8) d8EquivFin8

/-- Multiplication in `D₈`. -/
def D8.mul : D8 → D8 → D8
  | .e, x => x
  | x, .e => x
  | .r, .r => .r2 | .r, .r2 => .r3 | .r, .r3 => .e
  | .r, .s => .sr3 | .r, .sr => .s | .r, .sr2 => .sr | .r, .sr3 => .sr2
  | .r2, .r => .r3 | .r2, .r2 => .e | .r2, .r3 => .r
  | .r2, .s => .sr2 | .r2, .sr => .sr3 | .r2, .sr2 => .s | .r2, .sr3 => .sr
  | .r3, .r => .e | .r3, .r2 => .r | .r3, .r3 => .r2
  | .r3, .s => .sr | .r3, .sr => .sr2 | .r3, .sr2 => .sr3 | .r3, .sr3 => .s
  | .s, .r => .sr | .s, .r2 => .sr2 | .s, .r3 => .sr3
  | .s, .s => .e | .s, .sr => .r | .s, .sr2 => .r2 | .s, .sr3 => .r3
  | .sr, .r => .sr2 | .sr, .r2 => .sr3 | .sr, .r3 => .s
  | .sr, .s => .r3 | .sr, .sr => .e | .sr, .sr2 => .r | .sr, .sr3 => .r2
  | .sr2, .r => .sr3 | .sr2, .r2 => .s | .sr2, .r3 => .sr
  | .sr2, .s => .r2 | .sr2, .sr => .r3 | .sr2, .sr2 => .e | .sr2, .sr3 => .r
  | .sr3, .r => .s | .sr3, .r2 => .sr | .sr3, .r3 => .sr2
  | .sr3, .s => .r | .sr3, .sr => .r2 | .sr3, .sr2 => .r3 | .sr3, .sr3 => .e

/-- Inverse in `D₈`. -/
def D8.inv : D8 → D8
  | .e => .e | .r => .r3 | .r2 => .r2 | .r3 => .r
  | .s => .s | .sr => .sr | .sr2 => .sr2 | .sr3 => .sr3

instance : Group D8 where
  mul := D8.mul
  one := .e
  inv := D8.inv
  mul_assoc := by decide
  one_mul := by decide
  mul_one := by decide
  inv_mul_cancel := by decide

/-- The quaternion group `Q₈` of order 8 (`{±1, ±i, ±j, ±k}`). -/
inductive Q8 : Type
  | p1 | m1 | pi | mi | pj | mj | pk | mk
  deriving DecidableEq

/-- Explicit equivalence `Fin 8 ≃ Q8` giving a computable `Fintype Q8`. -/
def q8EquivFin8 : Fin 8 ≃ Q8 where
  toFun
    | ⟨0, _⟩ => .p1 | ⟨1, _⟩ => .m1 | ⟨2, _⟩ => .pi | ⟨3, _⟩ => .mi
    | ⟨4, _⟩ => .pj | ⟨5, _⟩ => .mj | ⟨6, _⟩ => .pk | ⟨7, _⟩ => .mk
  invFun
    | .p1 => 0 | .m1 => 1 | .pi => 2 | .mi => 3
    | .pj => 4 | .mj => 5 | .pk => 6 | .mk => 7
  left_inv x := by fin_cases x <;> rfl
  right_inv x := by cases x <;> rfl

instance : Fintype Q8 := Fintype.ofEquiv (Fin 8) q8EquivFin8

/-- Multiplication in `Q₈`. -/
def Q8.mul : Q8 → Q8 → Q8
  | .p1, x => x
  | x, .p1 => x
  | .m1, .m1 => .p1 | .m1, .pi => .mi | .m1, .mi => .pi
  | .m1, .pj => .mj | .m1, .mj => .pj | .m1, .pk => .mk | .m1, .mk => .pk
  | .pi, .m1 => .mi | .pi, .pi => .m1 | .pi, .mi => .p1
  | .pi, .pj => .pk | .pi, .mj => .mk | .pi, .pk => .mj | .pi, .mk => .pj
  | .mi, .m1 => .pi | .mi, .pi => .p1 | .mi, .mi => .m1
  | .mi, .pj => .mk | .mi, .mj => .pk | .mi, .pk => .pj | .mi, .mk => .mj
  | .pj, .m1 => .mj | .pj, .pi => .mk | .pj, .mi => .pk
  | .pj, .pj => .m1 | .pj, .mj => .p1 | .pj, .pk => .pi | .pj, .mk => .mi
  | .mj, .m1 => .pj | .mj, .pi => .pk | .mj, .mi => .mk
  | .mj, .pj => .p1 | .mj, .mj => .m1 | .mj, .pk => .mi | .mj, .mk => .pi
  | .pk, .m1 => .mk | .pk, .pi => .pj | .pk, .mi => .mj
  | .pk, .pj => .mi | .pk, .mj => .pi | .pk, .pk => .m1 | .pk, .mk => .p1
  | .mk, .m1 => .pk | .mk, .pi => .mj | .mk, .mi => .pj
  | .mk, .pj => .pi | .mk, .mj => .mi | .mk, .pk => .p1 | .mk, .mk => .m1

/-- Inverse in `Q₈`. -/
def Q8.inv : Q8 → Q8
  | .p1 => .p1 | .m1 => .m1 | .pi => .mi | .mi => .pi
  | .pj => .mj | .mj => .pj | .pk => .mk | .mk => .pk

instance : Group Q8 where
  mul := Q8.mul
  one := .p1
  inv := Q8.inv
  mul_assoc := by decide
  one_mul := by decide
  mul_one := by decide
  inv_mul_cancel := by decide

/-- Conjugacy class index in `D₈` (`{e}`, `{r2}`, `{r,r3}`, `{s,sr2}`, `{sr,sr3}`). -/
def d8ClassIdx : D8 → Fin 5
  | .e => 0 | .r2 => 1 | .r => 2 | .r3 => 2 | .s => 3 | .sr2 => 3 | .sr => 4 | .sr3 => 4

/-- Representative for each conjugacy class of `D₈`. -/
def d8ClassRep : Fin 5 → D8
  | ⟨0, _⟩ => .e | ⟨1, _⟩ => .r2 | ⟨2, _⟩ => .r | ⟨3, _⟩ => .s | ⟨4, _⟩ => .sr

/-- Conjugacy class index in `Q₈` (`{p1}`, `{m1}`, `{pi,mi}`, `{pj,mj}`, `{pk,mk}`). -/
def q8ClassIdx : Q8 → Fin 5
  | .p1 => 0 | .m1 => 1 | .pi => 2 | .mi => 2 | .pj => 3 | .mj => 3 | .pk => 4 | .mk => 4

/-- Representative for each conjugacy class of `Q₈`. -/
def q8ClassRep : Fin 5 → Q8
  | ⟨0, _⟩ => .p1 | ⟨1, _⟩ => .m1 | ⟨2, _⟩ => .pi | ⟨3, _⟩ => .pj | ⟨4, _⟩ => .pk

theorem d8_conj_iff (a b : D8) :
    ConjClasses.mk a = ConjClasses.mk b ↔ d8ClassIdx a = d8ClassIdx b := by
  rw [ConjClasses.mk_eq_mk_iff_isConj, isConj_iff]
  revert a b; decide

theorem q8_conj_iff (a b : Q8) :
    ConjClasses.mk a = ConjClasses.mk b ↔ q8ClassIdx a = q8ClassIdx b := by
  rw [ConjClasses.mk_eq_mk_iff_isConj, isConj_iff]
  revert a b; decide

/-- Explicit equivalence `ConjClasses D₈ ≃ Fin 5`. -/
noncomputable def d8ConjEquiv : ConjClasses D8 ≃ Fin 5 where
  toFun := Quotient.lift d8ClassIdx (fun a b h => (d8_conj_iff a b).mp (Quotient.sound h))
  invFun i := ConjClasses.mk (d8ClassRep i)
  left_inv c := by
    obtain ⟨g, rfl⟩ := ConjClasses.mk_surjective c
    change ConjClasses.mk (d8ClassRep (d8ClassIdx g)) = ConjClasses.mk g
    rw [d8_conj_iff]
    revert g; decide
  right_inv i := by
    change d8ClassIdx (d8ClassRep i) = i
    revert i; decide

/-- Explicit equivalence `ConjClasses Q₈ ≃ Fin 5`. -/
noncomputable def q8ConjEquiv : ConjClasses Q8 ≃ Fin 5 where
  toFun := Quotient.lift q8ClassIdx (fun a b h => (q8_conj_iff a b).mp (Quotient.sound h))
  invFun i := ConjClasses.mk (q8ClassRep i)
  left_inv c := by
    obtain ⟨g, rfl⟩ := ConjClasses.mk_surjective c
    change ConjClasses.mk (q8ClassRep (q8ClassIdx g)) = ConjClasses.mk g
    rw [q8_conj_iff]
    revert g; decide
  right_inv i := by
    change q8ClassIdx (q8ClassRep i) = i
    revert i; decide

theorem d8_realConjClassCount : realConjClassCount D8 = 5 := by
  have hall : ∀ c : ConjClasses D8, IsRealConjClass c := by
    intro c
    obtain ⟨g, rfl⟩ := ConjClasses.mk_surjective c
    refine ⟨g, rfl, ?_⟩
    rw [d8_conj_iff]
    revert g; decide
  rw [realConjClassCount]
  have e1 : {c : ConjClasses D8 // IsRealConjClass c} ≃ ConjClasses D8 :=
    Equiv.subtypeUnivEquiv hall
  rw [Nat.card_congr (e1.trans d8ConjEquiv), Nat.card_eq_fintype_card, Fintype.card_fin]

theorem q8_realConjClassCount : realConjClassCount Q8 = 5 := by
  have hall : ∀ c : ConjClasses Q8, IsRealConjClass c := by
    intro c
    obtain ⟨g, rfl⟩ := ConjClasses.mk_surjective c
    refine ⟨g, rfl, ?_⟩
    rw [q8_conj_iff]
    revert g; decide
  rw [realConjClassCount]
  have e1 : {c : ConjClasses Q8 // IsRealConjClass c} ≃ ConjClasses Q8 :=
    Equiv.subtypeUnivEquiv hall
  rw [Nat.card_congr (e1.trans q8ConjEquiv), Nat.card_eq_fintype_card, Fintype.card_fin]

theorem d8ConjEquiv_mk (g : D8) : d8ConjEquiv (ConjClasses.mk g) = d8ClassIdx g := rfl

theorem q8ConjEquiv_mk (g : Q8) : q8ConjEquiv (ConjClasses.mk g) = q8ClassIdx g := rfl

theorem d8_q8_classCard_eq (c : ConjClasses D8) :
    conjClassCard D8 c = conjClassCard Q8 (q8ConjEquiv.symm (d8ConjEquiv c)) := by
  obtain ⟨g, rfl⟩ := ConjClasses.mk_surjective c
  have hrep : ∀ a : D8, q8ClassIdx (q8ClassRep (d8ClassIdx a)) = d8ClassIdx a := by decide
  have hcard_eq : ∀ a : D8,
      Fintype.card {x : D8 // d8ClassIdx x = d8ClassIdx a} =
      Fintype.card {y : Q8 // q8ClassIdx y = d8ClassIdx a} := by decide
  have hd : conjClassCard D8 (ConjClasses.mk g) =
      Fintype.card {x : D8 // d8ClassIdx x = d8ClassIdx g} := by
    rw [conjClassCard, Nat.card_congr (Equiv.subtypeEquivRight fun x => d8_conj_iff x g),
      Nat.card_eq_fintype_card]
  have hq : conjClassCard Q8 (q8ConjEquiv.symm (d8ConjEquiv (ConjClasses.mk g))) =
      Fintype.card {y : Q8 // q8ClassIdx y = d8ClassIdx g} := by
    have hiff : ∀ y : Q8,
        ConjClasses.mk y = q8ConjEquiv.symm (d8ConjEquiv (ConjClasses.mk g)) ↔
          q8ClassIdx y = d8ClassIdx g := by
      intro y
      change ConjClasses.mk y = ConjClasses.mk (q8ClassRep (d8ClassIdx g)) ↔
        q8ClassIdx y = d8ClassIdx g
      rw [q8_conj_iff, hrep g]
    rw [conjClassCard, Nat.card_congr (Equiv.subtypeEquivRight hiff), Nat.card_eq_fintype_card]
  rw [hd, hq, hcard_eq g]

/-- Dimensions of the 5 irreducible representations of `D₈` and `Q₈`. -/
def irrepDim5 : Fin 5 → Nat
  | ⟨0, _⟩ => 1 | ⟨1, _⟩ => 1 | ⟨2, _⟩ => 1 | ⟨3, _⟩ => 1 | ⟨4, _⟩ => 2

/-- Criterion: if `0 < finrank k V` and `|G|⁻¹ ∑ g, χ(g) χ(g⁻¹) = 1`, then `ρ` is irreducible. -/
theorem isIrreducible_of_char_norm_one {k : Type u} {G : Type v}
    [Field k] [CharZero k] [Group G] [Fintype G]
    {V : Type u} [AddCommGroup V] [Module k V] [FiniteDimensional k V]
    (ρ : Representation k G V) (hpos : 0 < Module.finrank k V)
    (hnorm : (Nat.card G : k)⁻¹ * ∑ g : G, ρ.character g * ρ.character g⁻¹ = 1) :
    ρ.IsIrreducible := by
  let _ : Invertible (Nat.card G : k) := invertibleOfNonzero (by
    rw [Nat.card_eq_fintype_card]
    exact Nat.cast_ne_zero.mpr Fintype.card_ne_zero)
  have hfin1 : Module.finrank k (Representation.IntertwiningMap ρ ρ) = 1 := by
    have hcard := Representation.card_inv_mul_sum_char_mul_char_eq_finrank ρ ρ
    rw [hnorm] at hcard
    simpa using hcard.symm
  have hnt : Nontrivial (Subrepresentation ρ) := by
    have : Nontrivial V := Module.finrank_pos_iff.mp hpos
    obtain ⟨v, hv⟩ := exists_ne (0 : V)
    refine ⟨⟨⊥, ⊤, fun h => hv ?_⟩⟩
    have hmem : v ∈ (⊤ : Subrepresentation ρ).toSubmodule := trivial
    rw [← h] at hmem; exact hmem
  refine ⟨fun U => ?_⟩
  by_cases hU0 : U = ⊥
  · exact Or.inl hU0
  · by_cases hU1 : U = ⊤
    · exact Or.inr hU1
    · exfalso
      obtain ⟨W, e, he, hUlt, _⟩ := maschke_split ρ U hU0 hU1
      let P₁ : Representation.IntertwiningMap ρ ρ :=
        { toLinearMap :=
            { toFun := fun v => e.symm ((e v).1, 0)
              map_add' := fun v₁ v₂ => by
                simp only [map_add, Prod.fst_add]
                rw [← map_add]; congr 1; apply Prod.ext <;> simp
              map_smul' := fun c v => by
                simp only [map_smul, Prod.smul_fst, RingHom.id_apply]
                rw [← map_smul]; congr 1; apply Prod.ext <;> simp }
          isIntertwining' := fun g => by
            ext v
            simp only [LinearMap.comp_apply, LinearMap.coe_mk, AddHom.coe_mk]
            apply e.injective
            rw [e.apply_symm_apply, he g (e.symm ((e v).1, 0)), e.apply_symm_apply, he g v]
            simp }
      let P₂ : Representation.IntertwiningMap ρ ρ :=
        { toLinearMap :=
            { toFun := fun v => e.symm (0, (e v).2)
              map_add' := fun v₁ v₂ => by
                simp only [map_add, Prod.snd_add]
                rw [← map_add]; congr 1; apply Prod.ext <;> simp
              map_smul' := fun c v => by
                simp only [map_smul, Prod.smul_snd, RingHom.id_apply]
                rw [← map_smul]; congr 1; apply Prod.ext <;> simp }
          isIntertwining' := fun g => by
            ext v
            simp only [LinearMap.comp_apply, LinearMap.coe_mk, AddHom.coe_mk]
            apply e.injective
            rw [e.apply_symm_apply, he g (e.symm (0, (e v).2)), e.apply_symm_apply, he g v]
            simp }
      have hU_ne : U.toSubmodule ≠ ⊥ := fun h => hU0 (Subrepresentation.toSubmodule_injective h)
      obtain ⟨u, hu, hu0⟩ := Submodule.exists_mem_ne_zero_of_ne_bot hU_ne
      have hW_ne : W.toSubmodule ≠ ⊥ := by
        intro hW0
        have h0 : Module.finrank k W.toSubmodule = 0 := by
          have : Subsingleton W.toSubmodule := ⟨fun x y => Subtype.ext (by
            have hx : x.1 ∈ (⊥ : Submodule k V) := hW0 ▸ x.2
            have hy : y.1 ∈ (⊥ : Submodule k V) := hW0 ▸ y.2
            rw [Submodule.mem_bot] at hx hy; rw [hx, hy])⟩
          exact Module.finrank_zero_of_subsingleton
        have hsum : Module.finrank k U.toSubmodule + Module.finrank k W.toSubmodule =
            Module.finrank k V := by rw [← Module.finrank_prod, ← e.finrank_eq]
        omega
      obtain ⟨w, hw, hw0⟩ := Submodule.exists_mem_ne_zero_of_ne_bot hW_ne
      let f : (Fin 2 → k) →ₗ[k] Representation.IntertwiningMap ρ ρ :=
        { toFun := fun c => c 0 • P₁ + c 1 • P₂
          map_add' := fun c₁ c₂ => by simp only [Pi.add_apply, add_smul]; abel
          map_smul' := fun r c => by
            simp only [Pi.smul_apply, smul_eq_mul, RingHom.id_apply, smul_add, mul_smul] }
      have hf_inj : Function.Injective f := by
        rw [injective_iff_map_eq_zero]
        intro c hc
        ext i
        fin_cases i
        · have h1 : (f c).toLinearMap (e.symm (⟨u, hu⟩, 0)) = 0 := by rw [hc]; rfl
          have h2 : c 0 • e.symm (⟨u, hu⟩, 0) + c 1 • e.symm (0, (0 : W.toSubmodule)) = 0 := by
            simpa [f, P₁, P₂] using h1
          have h3 := congr_arg (fun x => (e x).1.1) h2
          simp only [map_add, map_smul, map_zero, e.apply_symm_apply, Prod.fst_add, Prod.smul_fst,
            Prod.fst_zero, SetLike.val_smul, ZeroMemClass.coe_zero, smul_zero, add_zero] at h3
          exact (smul_eq_zero.mp h3).resolve_right hu0
        · have h1 : (f c).toLinearMap (e.symm (0, ⟨w, hw⟩)) = 0 := by rw [hc]; rfl
          have h2 : c 0 • e.symm ((0 : U.toSubmodule), 0) + c 1 • e.symm (0, ⟨w, hw⟩) = 0 := by
            simpa [f, P₁, P₂] using h1
          have h3 := congr_arg (fun x => (e x).2.1) h2
          simp only [map_add, map_smul, map_zero, e.apply_symm_apply, Prod.snd_add, Prod.smul_snd,
            Prod.snd_zero, SetLike.val_smul, ZeroMemClass.coe_zero, smul_zero, zero_add] at h3
          exact (smul_eq_zero.mp h3).resolve_right hw0
      have hle : Module.finrank k (Fin 2 → k) ≤
          Module.finrank k (Representation.IntertwiningMap ρ ρ) :=
        LinearMap.finrank_le_finrank_of_injective hf_inj
      rw [Module.finrank_pi, Fintype.card_fin, hfin1] at hle
      omega

/-- Completeness criterion for a 5-irrep system on a group of order 8. -/
theorem complete_of_five_irreps {k : Type u} {G : Type}
    [Field k] [IsAlgClosed k] [CharZero k] [Group G] [Fintype G] [DecidableEq G]
    (hcard : Fintype.card G = 8)
    (rep : ∀ i : Fin 5, Representation k G (Fin (irrepDim5 i) → k))
    (hirr : ∀ i : Fin 5, (rep i).IsIrreducible)
    (hreg : ∀ g : G, ∑ i : Fin 5, (irrepDim5 i : k) * (rep i).character g⁻¹ =
      if g = 1 then 8 else 0)
    (W : Type u) [AddCommGroup W] [Module k W] [FiniteDimensional k W]
    (σ : Representation k G W) [σ.IsIrreducible] :
    ∃ i : Fin 5, Nonempty ((rep i).Equiv σ) := by
  by_contra hnone
  push Not at hnone
  let _ : Invertible (Nat.card G : k) := invertibleOfNonzero (by
    rw [Nat.card_eq_fintype_card, hcard]; norm_num)
  have horth : ∀ i : Fin 5, ∑ g : G, σ.character g * (rep i).character g⁻¹ = 0 := by
    intro i
    let _ := hirr i
    have h := Representation.char_orthonormal σ (rep i)
    rw [if_neg (not_nonempty_iff.mpr (hnone i))] at h
    have hne : (Nat.card G : k)⁻¹ ≠ 0 := inv_ne_zero (by
      rw [Nat.card_eq_fintype_card, hcard]; norm_num)
    exact (mul_eq_zero.mp h).resolve_left hne
  have hsum0 : ∑ g : G, σ.character g *
      (∑ i : Fin 5, (irrepDim5 i : k) * (rep i).character g⁻¹) = 0 := by
    have hswap : ∑ g : G, σ.character g *
        (∑ i : Fin 5, (irrepDim5 i : k) * (rep i).character g⁻¹) =
        ∑ i : Fin 5, (irrepDim5 i : k) * ∑ g : G, σ.character g * (rep i).character g⁻¹ := by
      simp_rw [Finset.mul_sum]
      rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun g _ => by ring
    rw [hswap]
    exact Finset.sum_eq_zero fun i _ => by rw [horth i, mul_zero]
  simp_rw [hreg] at hsum0
  rw [Finset.sum_eq_single (1 : G)] at hsum0
  · simp only [↓reduceIte, Representation.char_one] at hsum0
    have hdim0 : Module.finrank k W = 0 :=
      Nat.cast_eq_zero.mp ((mul_eq_zero.mp hsum0).resolve_right (by norm_num))
    have : Subsingleton W := Module.finrank_zero_iff.mp hdim0
    have hbot : (⊥ : Subrepresentation σ) = ⊤ :=
      Subrepresentation.toSubmodule_injective (by ext x; simp [Subsingleton.elim x 0])
    exact (bot_ne_top : (⊥ : Subrepresentation σ) ≠ ⊤) hbot
  · intro g _ hg; simp [hg]
  · intro h1; exact (h1 (Finset.mem_univ (1 : G))).elim

/-- Build a 1-dimensional representation from a multiplicative character `χ : G → k`. -/
def rep1D {k : Type u} {G : Type} [Field k] [Group G]
    (χ : G → k) (h1 : χ 1 = 1) (hmul : ∀ a b, χ (a * b) = χ a * χ b) :
    Representation k G (Fin 1 → k) where
  toFun g := χ g • LinearMap.id
  map_one' := by rw [h1, one_smul]; rfl
  map_mul' a b := by
    apply LinearMap.ext; intro v; funext i
    simp only [hmul, LinearMap.smul_apply, LinearMap.id_apply, Pi.smul_apply, smul_eq_mul,
      Module.End.mul_apply]
    ring

theorem rep1D_character {k : Type u} {G : Type} [Field k] [Group G]
    (χ : G → k) (h1 : χ 1 = 1) (hmul : ∀ a b, χ (a * b) = χ a * χ b) (g : G) :
    (rep1D χ h1 hmul).character g = χ g := by
  rw [Representation.character]
  change LinearMap.trace k (Fin 1 → k) (χ g • LinearMap.id) = χ g
  rw [map_smul, LinearMap.trace_id, Module.finrank_pi, Fintype.card_fin]
  simp

/-- Any representation on `Fin 1 → k` over a characteristic-zero field is non-quaternionic. -/
theorem not_isQuaternionic_fin1 {k : Type u} {G : Type} [Field k] [CharZero k] [Group G]
    (ρ : Representation k G (Fin 1 → k)) : ¬ IsQuaternionicRep ρ := by
  rintro ⟨B, hB0, _, halt⟩
  apply hB0
  apply LinearMap.ext; intro v
  apply LinearMap.ext; intro w
  have hv : v = v 0 • (fun _ => (1 : k)) := by ext i; fin_cases i; simp
  have hw : w = w 0 • (fun _ => (1 : k)) := by ext i; fin_cases i; simp
  have h0 : B (fun _ => (1 : k)) (fun _ => (1 : k)) = 0 := by
    have h := halt (fun _ => (1 : k)) (fun _ => (1 : k))
    have h2 : (2 : k) * B (fun _ => (1 : k)) (fun _ => (1 : k)) = 0 := by linear_combination h
    exact (mul_eq_zero.mp h2).resolve_left two_ne_zero
  rw [hv, hw]; simp [h0]

/-- Build a 2-dimensional representation from a matrix homomorphism `M : G → Matrix (Fin 2) (Fin 2) k`. -/
def rep2D {k : Type u} {G : Type} [Field k] [Group G]
    (M : G → Matrix (Fin 2) (Fin 2) k) (h1 : M 1 = 1) (hmul : ∀ a b, M (a * b) = M a * M b) :
    Representation k G (Fin 2 → k) where
  toFun g := Matrix.toLin' (M g)
  map_one' := by
    apply LinearMap.ext; intro v
    simp [h1]
  map_mul' a b := by
    apply LinearMap.ext; intro v
    simp [hmul, Matrix.toLin'_apply, Matrix.mulVec_mulVec]

theorem rep2D_character {k : Type u} {G : Type} [Field k] [Group G]
    (M : G → Matrix (Fin 2) (Fin 2) k) (h1 : M 1 = 1) (hmul : ∀ a b, M (a * b) = M a * M b)
    (g : G) :
    (rep2D M h1 hmul).character g = M g 0 0 + M g 1 1 := by
  rw [Representation.character]
  change LinearMap.trace k (Fin 2 → k) (Matrix.toLin' (M g)) = M g 0 0 + M g 1 1
  rw [LinearMap.trace_eq_matrix_trace k (Pi.basisFun k (Fin 2))]
  have hmat : LinearMap.toMatrix (Pi.basisFun k (Fin 2)) (Pi.basisFun k (Fin 2))
      (Matrix.toLin' (M g)) = M g := by
    ext i j
    rw [LinearMap.toMatrix_apply]
    simp [Matrix.toLin'_apply]
  rw [hmat, Matrix.trace, Fin.sum_univ_two]
  rfl

/-! ### Explicit irreps of `D₈` -/

/-- Sign characters of `D₈` valued in `Int`. -/
def d8SignInt : Fin 4 → D8 → Int
  | ⟨0, _⟩, _ => 1
  | ⟨1, _⟩, g => match g with
    | .e | .r | .r2 | .r3 => 1 | _ => -1
  | ⟨2, _⟩, g => match g with
    | .e | .r2 | .s | .sr2 => 1 | _ => -1
  | ⟨3, _⟩, g => match g with
    | .e | .r2 | .sr | .sr3 => 1 | _ => -1

theorem d8SignInt_one (i : Fin 4) : d8SignInt i 1 = 1 := by revert i; decide

theorem d8SignInt_mul (i : Fin 4) (a b : D8) :
    d8SignInt i (a * b) = d8SignInt i a * d8SignInt i b := by revert i a b; decide

/-- 2-dimensional orthogonal matrix representation of `D₈` over `Int`. -/
def d8MatInt : D8 → Matrix (Fin 2) (Fin 2) Int
  | .e => !![1, 0; 0, 1]
  | .r => !![0, -1; 1, 0]
  | .r2 => !![-1, 0; 0, -1]
  | .r3 => !![0, 1; -1, 0]
  | .s => !![1, 0; 0, -1]
  | .sr => !![0, -1; -1, 0]
  | .sr2 => !![-1, 0; 0, 1]
  | .sr3 => !![0, 1; 1, 0]

theorem d8MatInt_one : d8MatInt 1 = 1 := by decide

theorem d8MatInt_mul (a b : D8) : d8MatInt (a * b) = d8MatInt a * d8MatInt b := by
  revert a b; decide

theorem d8MatInt_orth (g : D8) : (d8MatInt g)ᵀ * d8MatInt g = 1 := by
  revert g; decide

/-- The 2-dimensional orthogonal representation of `D₈` over `k`. -/
def d8Rep2D (k : Type u) [Field k] : Representation k D8 (Fin 2 → k) :=
  rep2D (fun g => (d8MatInt g).map (Int.castRingHom k))
    (by
      ext i j
      fin_cases i <;> fin_cases j <;> simp [d8MatInt])
    (fun a b => by
      ext i j
      have h := congr_fun (congr_fun (d8MatInt_mul a b) i) j
      simp only [Matrix.mul_apply, Fin.sum_univ_two] at h ⊢
      simp only [Matrix.map_apply, h, map_add, map_mul])

/-- The 5 irreducible representations of `D₈` over `k`. -/
def d8Rep (k : Type u) [Field k] : ∀ i : Fin 5, Representation k D8 (Fin (irrepDim5 i) → k)
  | ⟨0, _⟩ => rep1D (fun g => (d8SignInt 0 g : k))
      (by simp [d8SignInt_one]) (fun a b => by simp [d8SignInt_mul])
  | ⟨1, _⟩ => rep1D (fun g => (d8SignInt 1 g : k))
      (by simp [d8SignInt_one]) (fun a b => by simp [d8SignInt_mul])
  | ⟨2, _⟩ => rep1D (fun g => (d8SignInt 2 g : k))
      (by simp [d8SignInt_one]) (fun a b => by simp [d8SignInt_mul])
  | ⟨3, _⟩ => rep1D (fun g => (d8SignInt 3 g : k))
      (by simp [d8SignInt_one]) (fun a b => by simp [d8SignInt_mul])
  | ⟨4, _⟩ => d8Rep2D k

/-- Explicit character value of `d8Rep k i` at `g : D8` (via `Int`). -/
def d8CharInt : Fin 5 → D8 → Int
  | ⟨0, _⟩, g => d8SignInt 0 g
  | ⟨1, _⟩, g => d8SignInt 1 g
  | ⟨2, _⟩, g => d8SignInt 2 g
  | ⟨3, _⟩, g => d8SignInt 3 g
  | ⟨4, _⟩, g => d8MatInt g 0 0 + d8MatInt g 1 1

theorem d8Rep_character {k : Type u} [Field k] (i : Fin 5) (g : D8) :
    (d8Rep k i).character g = (d8CharInt i g : k) := by
  fin_cases i
  · dsimp only [d8Rep, d8CharInt]; exact rep1D_character _ _ _ g
  · dsimp only [d8Rep, d8CharInt]; exact rep1D_character _ _ _ g
  · dsimp only [d8Rep, d8CharInt]; exact rep1D_character _ _ _ g
  · dsimp only [d8Rep, d8CharInt]; exact rep1D_character _ _ _ g
  · change (d8Rep2D k).character g = (d8CharInt 4 g : k)
    rw [d8Rep2D, rep2D_character]; simp [d8CharInt]

theorem d8Rep_irred {k : Type u} [Field k] [CharZero k] (i : Fin 5) :
    (d8Rep k i).IsIrreducible := by
  apply isIrreducible_of_char_norm_one
  · rw [Module.finrank_pi, Fintype.card_fin]; fin_cases i <;> decide
  · have hsum : (∑ g : D8, d8CharInt i g * d8CharInt i g⁻¹) = 8 := by revert i; decide
    have hk : ∑ g : D8, (d8Rep k i).character g * (d8Rep k i).character g⁻¹ = (8 : k) := by
      simp_rw [d8Rep_character]
      exact_mod_cast hsum
    rw [hk, Nat.card_eq_fintype_card, show Fintype.card D8 = 8 by decide]
    norm_num

theorem d8Rep_noniso {k : Type u} [Field k] [CharZero k] (i j : Fin 5)
    (h : Nonempty ((d8Rep k i).Equiv (d8Rep k j))) : i = j := by
  obtain ⟨φ⟩ := h
  have hch : ∀ g : D8, d8CharInt i g = d8CharInt j g := fun g => by
    have h1 := congr_fun (Representation.char_iso φ) g
    rw [d8Rep_character, d8Rep_character] at h1
    exact Int.cast_injective h1
  by_contra hne
  have hall : ∀ a b : Fin 5, a ≠ b → ∃ g : D8, d8CharInt a g ≠ d8CharInt b g := by decide
  obtain ⟨g, hg⟩ := hall i j hne
  exact hg (hch g)

/-- The 2-dimensional irrep of `D₈` is orthogonal (preserves the dot product). -/
theorem d8Rep4_orthogonal {k : Type u} [Field k] [CharZero k] :
    IsOrthogonalRep (d8Rep2D k) := by
  let B : LinearMap.BilinForm k (Fin 2 → k) :=
    LinearMap.mk₂ k (fun v w => v 0 * w 0 + v 1 * w 1)
      (fun v₁ v₂ w => by simp only [Pi.add_apply]; ring)
      (fun c v w => by simp only [Pi.smul_apply, smul_eq_mul]; ring)
      (fun v w₁ w₂ => by simp only [Pi.add_apply]; ring)
      (fun c v w => by simp only [Pi.smul_apply, smul_eq_mul]; ring)
  refine ⟨B, ?_, ?_, fun v w => by simp only [B, LinearMap.mk₂_apply]; ring⟩
  · intro h0
    have h1 := LinearMap.congr_fun (LinearMap.congr_fun h0 ![1, 0]) ![1, 0]
    simp [B] at h1
  · intro g v w
    have horth : ((d8MatInt g).map (Int.castRingHom k))ᵀ *
        ((d8MatInt g).map (Int.castRingHom k)) = 1 := by
      cases g <;> ext i j <;> fin_cases i <;> fin_cases j <;>
        simp [d8MatInt, Matrix.mul_apply, Fin.sum_univ_two]
    have hdot : ∀ u₁ u₂ : Fin 2 → k, B u₁ u₂ = dotProduct u₁ u₂ := fun u₁ u₂ => by
      simp [B, dotProduct, Fin.sum_univ_two]
    rw [hdot, hdot]
    change dotProduct (((d8MatInt g).map (Int.castRingHom k)).mulVec v)
      (((d8MatInt g).map (Int.castRingHom k)).mulVec w) = dotProduct v w
    rw [Matrix.dotProduct_mulVec, ← Matrix.vecMul_transpose, Matrix.vecMul_vecMul, horth,
      Matrix.vecMul_one]

/-- Complete irreducible representation system for `D₈`. -/
def d8CompleteSystem (k : Type u) [Field k] [IsAlgClosed k] [CharZero k] :
    CompleteIrrepSystem k D8 where
  ι := Fin 5
  fintypeι := inferInstance
  decEqι := inferInstance
  V i := Fin (irrepDim5 i) → k
  addCommGroup _ := inferInstance
  module _ := inferInstance
  finDim _ := inferInstance
  rep := d8Rep k
  irred := d8Rep_irred
  pairwise_noniso := d8Rep_noniso
  complete W _ _ _ σ _ := by
    apply complete_of_five_irreps (by decide) (d8Rep k) d8Rep_irred
    intro g
    have hZ : ∑ i : Fin 5, (irrepDim5 i : Int) * d8CharInt i g⁻¹ = if g = 1 then 8 else 0 := by
      revert g; decide
    have hk : ∑ i : Fin 5, (irrepDim5 i : k) * (d8Rep k i).character g⁻¹ =
        ((∑ i : Fin 5, (irrepDim5 i : Int) * d8CharInt i g⁻¹ : Int) : k) := by
      simp_rw [d8Rep_character]
      push_cast; rfl
    rw [hk, hZ]
    split_ifs <;> simp

theorem d8_quatCount_eq_zero {k : Type u} [Field k] [IsAlgClosed k] [CharZero k] :
    quatCount (d8CompleteSystem k) = 0 := by
  have hnone : ∀ i : Fin 5, ¬ IsQuaternionicRep (d8Rep k i) := by
    intro i
    fin_cases i
    · exact not_isQuaternionic_fin1 _
    · exact not_isQuaternionic_fin1 _
    · exact not_isQuaternionic_fin1 _
    · exact not_isQuaternionic_fin1 _
    · change ¬ IsQuaternionicRep (d8Rep2D k)
      intro hq
      have : (d8Rep2D k).IsIrreducible := d8Rep_irred (k := k) 4
      have h1 := ((irreducible_fs_trichotomy (d8Rep2D k)).2.1).mpr d8Rep4_orthogonal
      have h2 := ((irreducible_fs_trichotomy (d8Rep2D k)).2.2.1).mpr hq
      have h3 : (2 : k) = 0 := by linear_combination h1.symm.trans h2
      exact two_ne_zero h3
  change Nat.card {i : Fin 5 // IsQuaternionicRep (d8Rep k i)} = 0
  have : IsEmpty {i : Fin 5 // IsQuaternionicRep (d8Rep k i)} := ⟨fun ⟨i, hi⟩ => hnone i hi⟩
  let _ : Fintype {i : Fin 5 // IsQuaternionicRep (d8Rep k i)} := Fintype.ofIsEmpty
  rw [Nat.card_eq_fintype_card]
  exact Fintype.card_eq_zero

/-! ### Explicit irreps of `Q₈` -/

/-- Sign characters of `Q₈` valued in `Int`. -/
def q8SignInt : Fin 4 → Q8 → Int
  | ⟨0, _⟩, _ => 1
  | ⟨1, _⟩, g => match g with
    | .p1 | .m1 | .pi | .mi => 1 | _ => -1
  | ⟨2, _⟩, g => match g with
    | .p1 | .m1 | .pj | .mj => 1 | _ => -1
  | ⟨3, _⟩, g => match g with
    | .p1 | .m1 | .pk | .mk => 1 | _ => -1

theorem q8SignInt_one (i : Fin 4) : q8SignInt i 1 = 1 := by revert i; decide

theorem q8SignInt_mul (i : Fin 4) (a b : Q8) :
    q8SignInt i (a * b) = q8SignInt i a * q8SignInt i b := by revert i a b; decide

/-- Minimal Gaussian integers `ℤ[i]` for decidable verification of the 2D irrep of `Q₈`. -/
structure GaussInt where
  re : Int
  im : Int
  deriving DecidableEq

instance : Zero GaussInt := ⟨⟨0, 0⟩⟩
instance : One GaussInt := ⟨⟨1, 0⟩⟩
instance : Add GaussInt := ⟨fun x y => ⟨x.re + y.re, x.im + y.im⟩⟩
instance : Neg GaussInt := ⟨fun x => ⟨-x.re, -x.im⟩⟩
instance : Mul GaussInt := ⟨fun x y => ⟨x.re * y.re - x.im * y.im, x.re * y.im + x.im * y.re⟩⟩

/-- Ring homomorphism `ℤ[i] → k` sending `i ↦ I` where `I * I = -1`. -/
def gaussEval {k : Type u} [Field k] (I : k) (z : GaussInt) : k :=
  (z.re : k) + (z.im : k) * I

theorem gaussEval_one {k : Type u} [Field k] (I : k) : gaussEval I 1 = 1 := by
  change ((1 : Int) : k) + ((0 : Int) : k) * I = 1
  simp

theorem gaussEval_add {k : Type u} [Field k] (I : k) (x y : GaussInt) :
    gaussEval I (x + y) = gaussEval I x + gaussEval I y := by
  change ((x.re + y.re : Int) : k) + ((x.im + y.im : Int) : k) * I =
    ((x.re : k) + (x.im : k) * I) + ((y.re : k) + (y.im : k) * I)
  push_cast; ring

theorem gaussEval_mul {k : Type u} [Field k] {I : k} (hI : I * I = -1) (x y : GaussInt) :
    gaussEval I (x * y) = gaussEval I x * gaussEval I y := by
  change ((x.re * y.re - x.im * y.im : Int) : k) + ((x.re * y.im + x.im * y.re : Int) : k) * I =
    ((x.re : k) + (x.im : k) * I) * ((y.re : k) + (y.im : k) * I)
  push_cast
  linear_combination -(x.im : k) * (y.im : k) * hI

/-- 2×2 matrix representation of `Q₈` over `ℤ[i]`. -/
def q8MatG : Q8 → Fin 2 → Fin 2 → GaussInt
  | .p1 => ![![⟨1, 0⟩, ⟨0, 0⟩], ![⟨0, 0⟩, ⟨1, 0⟩]]
  | .m1 => ![![⟨-1, 0⟩, ⟨0, 0⟩], ![⟨0, 0⟩, ⟨-1, 0⟩]]
  | .pi => ![![⟨0, 1⟩, ⟨0, 0⟩], ![⟨0, 0⟩, ⟨0, -1⟩]]
  | .mi => ![![⟨0, -1⟩, ⟨0, 0⟩], ![⟨0, 0⟩, ⟨0, 1⟩]]
  | .pj => ![![⟨0, 0⟩, ⟨-1, 0⟩], ![⟨1, 0⟩, ⟨0, 0⟩]]
  | .mj => ![![⟨0, 0⟩, ⟨1, 0⟩], ![⟨-1, 0⟩, ⟨0, 0⟩]]
  | .pk => ![![⟨0, 0⟩, ⟨0, -1⟩], ![⟨0, -1⟩, ⟨0, 0⟩]]
  | .mk => ![![⟨0, 0⟩, ⟨0, 1⟩], ![⟨0, 1⟩, ⟨0, 0⟩]]

theorem q8MatG_mul_entry (a b : Q8) (i j : Fin 2) :
    q8MatG (a * b) i j = q8MatG a i 0 * q8MatG b 0 j + q8MatG a i 1 * q8MatG b 1 j := by
  revert a b i j; decide

theorem q8MatG_det (g : Q8) :
    q8MatG g 0 0 * q8MatG g 1 1 + (- (q8MatG g 0 1 * q8MatG g 1 0)) = 1 := by
  revert g; decide

/-- 2×2 matrix representation of `Q₈` over `k` (using `I : k` with `I * I = -1`). -/
def q8Mat {k : Type u} [Field k] (I : k) (g : Q8) : Matrix (Fin 2) (Fin 2) k :=
  fun i j => gaussEval I (q8MatG g i j)

theorem q8Mat_one {k : Type u} [Field k] (I : k) : q8Mat I 1 = 1 := by
  ext i j; fin_cases i <;> fin_cases j <;>
    simp [q8Mat, q8MatG, gaussEval]

theorem q8Mat_mul {k : Type u} [Field k] {I : k} (hI : I * I = -1) (a b : Q8) :
    q8Mat I (a * b) = q8Mat I a * q8Mat I b := by
  ext i j
  rw [Matrix.mul_apply, Fin.sum_univ_two]
  simp only [q8Mat, q8MatG_mul_entry, gaussEval_add, gaussEval_mul hI]

/-- The 2-dimensional quaternionic representation of `Q₈` over `k`. -/
def q8Rep2D {k : Type u} [Field k] {I : k} (hI : I * I = -1) :
    Representation k Q8 (Fin 2 → k) :=
  rep2D (q8Mat I) (q8Mat_one I) (q8Mat_mul hI)

/-- The 5 irreducible representations of `Q₈` over `k`. -/
def q8Rep {k : Type u} [Field k] {I : k} (hI : I * I = -1) :
    ∀ i : Fin 5, Representation k Q8 (Fin (irrepDim5 i) → k)
  | ⟨0, _⟩ => rep1D (fun g => (q8SignInt 0 g : k))
      (by simp [q8SignInt_one]) (fun a b => by simp [q8SignInt_mul])
  | ⟨1, _⟩ => rep1D (fun g => (q8SignInt 1 g : k))
      (by simp [q8SignInt_one]) (fun a b => by simp [q8SignInt_mul])
  | ⟨2, _⟩ => rep1D (fun g => (q8SignInt 2 g : k))
      (by simp [q8SignInt_one]) (fun a b => by simp [q8SignInt_mul])
  | ⟨3, _⟩ => rep1D (fun g => (q8SignInt 3 g : k))
      (by simp [q8SignInt_one]) (fun a b => by simp [q8SignInt_mul])
  | ⟨4, _⟩ => q8Rep2D hI

/-- Explicit character value of `q8Rep` at `g : Q8` (via `Int`). -/
def q8CharInt : Fin 5 → Q8 → Int
  | ⟨0, _⟩, g => q8SignInt 0 g
  | ⟨1, _⟩, g => q8SignInt 1 g
  | ⟨2, _⟩, g => q8SignInt 2 g
  | ⟨3, _⟩, g => q8SignInt 3 g
  | ⟨4, _⟩, g => match g with | .p1 => 2 | .m1 => -2 | _ => 0

theorem q8Rep_character {k : Type u} [Field k] {I : k} (hI : I * I = -1) (i : Fin 5) (g : Q8) :
    (q8Rep hI i).character g = (q8CharInt i g : k) := by
  fin_cases i
  · dsimp only [q8Rep, q8CharInt]; exact rep1D_character _ _ _ g
  · dsimp only [q8Rep, q8CharInt]; exact rep1D_character _ _ _ g
  · dsimp only [q8Rep, q8CharInt]; exact rep1D_character _ _ _ g
  · dsimp only [q8Rep, q8CharInt]; exact rep1D_character _ _ _ g
  · change (q8Rep2D hI).character g = (q8CharInt 4 g : k)
    rw [q8Rep2D, rep2D_character]
    cases g <;> simp [q8Mat, q8MatG, gaussEval, q8CharInt] <;> ring

theorem q8Rep_irred {k : Type u} [Field k] [CharZero k] {I : k} (hI : I * I = -1) (i : Fin 5) :
    (q8Rep hI i).IsIrreducible := by
  apply isIrreducible_of_char_norm_one
  · rw [Module.finrank_pi, Fintype.card_fin]; fin_cases i <;> decide
  · have hsum : (∑ g : Q8, q8CharInt i g * q8CharInt i g⁻¹) = 8 := by revert i; decide
    have hk : ∑ g : Q8, (q8Rep hI i).character g * (q8Rep hI i).character g⁻¹ = (8 : k) := by
      simp_rw [q8Rep_character]
      exact_mod_cast hsum
    rw [hk, Nat.card_eq_fintype_card, show Fintype.card Q8 = 8 by decide]
    norm_num

theorem q8Rep_noniso {k : Type u} [Field k] [CharZero k] {I : k} (hI : I * I = -1) (i j : Fin 5)
    (h : Nonempty ((q8Rep hI i).Equiv (q8Rep hI j))) : i = j := by
  obtain ⟨φ⟩ := h
  have hch : ∀ g : Q8, q8CharInt i g = q8CharInt j g := fun g => by
    have h1 := congr_fun (Representation.char_iso φ) g
    rw [q8Rep_character, q8Rep_character] at h1
    exact Int.cast_injective h1
  by_contra hne
  have hall : ∀ a b : Fin 5, a ≠ b → ∃ g : Q8, q8CharInt a g ≠ q8CharInt b g := by decide
  obtain ⟨g, hg⟩ := hall i j hne
  exact hg (hch g)

/-- The 2-dimensional irrep of `Q₈` is quaternionic (preserves the symplectic form `v₀w₁ - v₁w₀`). -/
theorem q8Rep4_quaternionic {k : Type u} [Field k] {I : k} (hI : I * I = -1) :
    IsQuaternionicRep (q8Rep2D hI) := by
  let B : LinearMap.BilinForm k (Fin 2 → k) :=
    LinearMap.mk₂ k (fun v w => v 0 * w 1 - v 1 * w 0)
      (fun v₁ v₂ w => by simp only [Pi.add_apply]; ring)
      (fun c v w => by simp only [Pi.smul_apply, smul_eq_mul]; ring)
      (fun v w₁ w₂ => by simp only [Pi.add_apply]; ring)
      (fun c v w => by simp only [Pi.smul_apply, smul_eq_mul]; ring)
  refine ⟨B, ?_, ?_, fun v w => by simp only [B, LinearMap.mk₂_apply]; ring⟩
  · intro h0
    have h1 := LinearMap.congr_fun (LinearMap.congr_fun h0 ![1, 0]) ![0, 1]
    simp [B] at h1
  · intro g v w
    have hdet : q8Mat I g 0 0 * q8Mat I g 1 1 - q8Mat I g 0 1 * q8Mat I g 1 0 = 1 := by
      have h1 := congr_arg (gaussEval I) (q8MatG_det g)
      rw [gaussEval_one, gaussEval_add] at h1
      have hneg : ∀ z : GaussInt, gaussEval I (-z) = -gaussEval I z := fun z => by
        change ((-z.re : Int) : k) + ((-z.im : Int) : k) * I = -((z.re : k) + (z.im : k) * I)
        push_cast; ring
      rw [hneg, gaussEval_mul hI, gaussEval_mul hI] at h1
      change q8Mat I g 0 0 * q8Mat I g 1 1 + -(q8Mat I g 0 1 * q8Mat I g 1 0) = 1 at h1
      linear_combination h1
    change ((q8Mat I g).mulVec v 0) * ((q8Mat I g).mulVec w 1) -
        ((q8Mat I g).mulVec v 1) * ((q8Mat I g).mulVec w 0) = v 0 * w 1 - v 1 * w 0
    simp only [Matrix.mulVec, dotProduct, Fin.sum_univ_two]
    linear_combination (v 0 * w 1 - v 1 * w 0) * hdet

/-- Complete irreducible representation system for `Q₈`. -/
def q8CompleteSystem {k : Type u} [Field k] [IsAlgClosed k] [CharZero k]
    {I : k} (hI : I * I = -1) : CompleteIrrepSystem k Q8 where
  ι := Fin 5
  fintypeι := inferInstance
  decEqι := inferInstance
  V i := Fin (irrepDim5 i) → k
  addCommGroup _ := inferInstance
  module _ := inferInstance
  finDim _ := inferInstance
  rep := q8Rep hI
  irred := q8Rep_irred hI
  pairwise_noniso := q8Rep_noniso hI
  complete W _ _ _ σ _ := by
    apply complete_of_five_irreps (by decide) (q8Rep hI) (q8Rep_irred hI)
    intro g
    have hZ : ∑ i : Fin 5, (irrepDim5 i : Int) * q8CharInt i g⁻¹ = if g = 1 then 8 else 0 := by
      revert g; decide
    have hk : ∑ i : Fin 5, (irrepDim5 i : k) * (q8Rep hI i).character g⁻¹ =
        ((∑ i : Fin 5, (irrepDim5 i : Int) * q8CharInt i g⁻¹ : Int) : k) := by
      simp_rw [q8Rep_character]
      push_cast; rfl
    rw [hk, hZ]
    split_ifs <;> simp

theorem q8_quatCount_eq_one {k : Type u} [Field k] [IsAlgClosed k] [CharZero k]
    {I : k} (hI : I * I = -1) :
    quatCount (q8CompleteSystem hI) = 1 := by
  have hiff : ∀ i : Fin 5, IsQuaternionicRep (q8Rep hI i) ↔ i = 4 := by
    intro i
    fin_cases i
    · exact ⟨fun h => (not_isQuaternionic_fin1 _ h).elim, fun h => by cases h⟩
    · exact ⟨fun h => (not_isQuaternionic_fin1 _ h).elim, fun h => by cases h⟩
    · exact ⟨fun h => (not_isQuaternionic_fin1 _ h).elim, fun h => by cases h⟩
    · exact ⟨fun h => (not_isQuaternionic_fin1 _ h).elim, fun h => by cases h⟩
    · change IsQuaternionicRep (q8Rep2D hI) ↔ (4 : Fin 5) = 4
      simp [q8Rep4_quaternionic hI]
  change Nat.card {i : Fin 5 // IsQuaternionicRep (q8Rep hI i)} = 1
  have e : {i : Fin 5 // IsQuaternionicRep (q8Rep hI i)} ≃ {i : Fin 5 // i = 4} :=
    Equiv.subtypeEquivRight hiff
  rw [Nat.card_congr e, Nat.card_eq_fintype_card, Fintype.card_unique]

/-- `D₈` and `Q₈` have isomorphic character tables (preserving class sizes and inversion). -/
theorem d8_q8_isomorphic_char_table {k : Type u} [Field k] [IsAlgClosed k] [CharZero k]
    {I : k} (hI : I * I = -1) :
    HasIsomorphicCharacterTable (d8CompleteSystem k) (q8CompleteSystem hI) := by
  have hinv1 : ∀ g : D8, d8ClassIdx g⁻¹ = d8ClassIdx g := by decide
  have hinv2 : ∀ g : Q8, q8ClassIdx g⁻¹ = q8ClassIdx g := by decide
  have hchar : ∀ (j : Fin 5) (a : D8) (b : Q8),
      d8ClassIdx a = q8ClassIdx b → d8CharInt j a = q8CharInt j b := by decide
  refine ⟨d8ConjEquiv.trans q8ConjEquiv.symm, Equiv.refl (Fin 5), ?_, ?_, ?_⟩
  · intro c
    exact d8_q8_classCard_eq c
  · intro g₁ g₂ h
    have hidx : d8ClassIdx g₁ = q8ClassIdx g₂ := by
      have h1 := congr_arg q8ConjEquiv h
      simpa [d8ConjEquiv_mk, q8ConjEquiv_mk] using h1
    apply q8ConjEquiv.injective
    simpa [d8ConjEquiv_mk, q8ConjEquiv_mk, hinv1 g₁, hinv2 g₂] using hidx
  · intro i g₁ g₂ h
    have hidx : d8ClassIdx g₁ = q8ClassIdx g₂ := by
      have h1 := congr_arg q8ConjEquiv h
      simpa [d8ConjEquiv_mk, q8ConjEquiv_mk] using h1
    let j : Fin 5 := i
    change (d8Rep k j).character g₁ = (q8Rep hI j).character g₂
    rw [d8Rep_character, q8Rep_character, hchar j g₁ g₂ hidx]

/-- Part 3: Sharp character-table-equivalence obstruction via `D₈` and `Q₈`. -/
theorem char_table_obstruction (k : Type u) [Field k] [IsAlgClosed k] [CharZero k] :
    ∃ (G₁ G₂ : Type) (_ : Group G₁) (_ : Fintype G₁) (_ : Group G₂) (_ : Fintype G₂)
        (S₁ : CompleteIrrepSystem k G₁) (S₂ : CompleteIrrepSystem k G₂),
      Fintype.card G₁ = 8 ∧ Fintype.card G₂ = 8 ∧
      realConjClassCount G₁ = 5 ∧ realConjClassCount G₂ = 5 ∧
      HasIsomorphicCharacterTable S₁ S₂ ∧
      quatCount S₁ = 0 ∧ quatCount S₂ = 1 := by
  have hexI : ∃ I : k, I * I = -1 := by
    have hdeg : (Polynomial.X ^ 2 + 1 : Polynomial k).degree ≠ 0 := by
      rw [Polynomial.degree_add_eq_left_of_degree_lt]
      · simp
      · simp
    obtain ⟨I, hI⟩ := IsAlgClosed.exists_root (Polynomial.X ^ 2 + 1 : Polynomial k) hdeg
    refine ⟨I, ?_⟩
    simp only [Polynomial.IsRoot.def, Polynomial.eval_add, Polynomial.eval_pow,
      Polynomial.eval_X, Polynomial.eval_one] at hI
    rw [sq] at hI
    linear_combination hI
  obtain ⟨I, hI⟩ := hexI
  exact ⟨D8, Q8, inferInstance, inferInstance, inferInstance, inferInstance,
    d8CompleteSystem k, q8CompleteSystem hI,
    by decide, by decide,
    d8_realConjClassCount, q8_realConjClassCount,
    d8_q8_isomorphic_char_table hI,
    d8_quatCount_eq_zero, q8_quatCount_eq_one hI⟩

end Part3

end OMA.Proof_mo_260117

/-- Main solution theorem matching `OMA.S_mo_260117.main`. -/
theorem OMA.solution : type_of% @OMA.S_mo_260117.main := by
  intro k _ _ _
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩
  · intro G _ _ V _ _ _ ρ
    exact OMA.Proof_mo_260117.frobeniusSchurIndicator_eq_finrank_sub ρ
  · intro G _ _ V _ _ _ ρ _
    exact OMA.Proof_mo_260117.irreducible_fs_trichotomy ρ
  · intro G _ _ V _ _ _ ρ _
    exact OMA.Proof_mo_260117.not_isQuaternionic_of_commGroup ρ
  · intro G _ _ V _ _ _ ρ _ hodd
    exact OMA.Proof_mo_260117.not_isQuaternionic_of_odd_card ρ hodd
  · intro G _ _ S
    exact OMA.Proof_mo_260117.complete_irrep_system_theory S
  · exact OMA.Proof_mo_260117.char_table_obstruction k
