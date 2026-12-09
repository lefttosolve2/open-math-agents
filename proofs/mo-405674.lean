import OMAStatements.S_mo_405674

/-!
# Disproof of MathOverflow 405674 (Quillen-Suslin for Koszul duals)

We construct an explicit 8-dimensional local symmetric Frobenius Koszul `ℚ`-algebra `A`
(a quadratic algebra on `V = ℚ³` with Hilbert series `(1 + t)³`) whose Koszul dual
`A^!` is the homogenized first Weyl algebra `ℚ[z]⟨x, y⟩ / (xy - yx - z²)`.
Over `A^!`, the unimodular row `(u₁, u₂) = (1 - z + zx, zy)` splits via
`v₁ u₁ + v₂ u₂ = 1`, yielding a finitely generated projective left `A^!`-module
`P = ker (a, b ↦ a u₁ + b u₂)` of rank `1`. Specializing `z ↦ 1` into differential
operators on `ℚ[t]` shows that `P` is not free.
-/

namespace Counterexample405674

open OMA.S_mo_405674

abbrev V3 : Type := Fin 3 → ℚ
def stdE (i : Fin 3) : V3 := Pi.single i 1

def relA : Submodule ℚ (TensorProduct ℚ V3 V3) :=
  Submodule.span ℚ
    ({ stdE 0 ⊗ₜ[ℚ] stdE 0,
       stdE 1 ⊗ₜ[ℚ] stdE 1,
       stdE 0 ⊗ₜ[ℚ] stdE 1 + stdE 1 ⊗ₜ[ℚ] stdE 0,
       stdE 0 ⊗ₜ[ℚ] stdE 2 + stdE 2 ⊗ₜ[ℚ] stdE 0,
       stdE 1 ⊗ₜ[ℚ] stdE 2 + stdE 2 ⊗ₜ[ℚ] stdE 1,
       stdE 2 ⊗ₜ[ℚ] stdE 2 + stdE 0 ⊗ₜ[ℚ] stdE 1 } : Set (TensorProduct ℚ V3 V3))

abbrev AlgA : Type := QuadAlg ℚ V3 relA
abbrev AlgB : Type := KoszulDual ℚ V3 relA

/-! ### Part 1: Explicit 8-dimensional model `ModelA` and isomorphism `AlgA ≃ₐ[ℚ] ModelA` -/

structure ModelA where
  c0 : ℚ
  c1 : ℚ
  c2 : ℚ
  c3 : ℚ
  c4 : ℚ
  c5 : ℚ
  c6 : ℚ
  c7 : ℚ
  deriving DecidableEq

lemma ModelA.eq_of_fields {a b : ModelA}
    (h0 : a.c0 = b.c0) (h1 : a.c1 = b.c1) (h2 : a.c2 = b.c2) (h3 : a.c3 = b.c3)
    (h4 : a.c4 = b.c4) (h5 : a.c5 = b.c5) (h6 : a.c6 = b.c6) (h7 : a.c7 = b.c7) :
    a = b := by
  cases a; cases b; simp_all

instance : Zero ModelA := ⟨⟨0, 0, 0, 0, 0, 0, 0, 0⟩⟩
instance : One ModelA := ⟨⟨1, 0, 0, 0, 0, 0, 0, 0⟩⟩

instance : Add ModelA :=
  ⟨fun a b => ⟨a.c0 + b.c0, a.c1 + b.c1, a.c2 + b.c2, a.c3 + b.c3,
               a.c4 + b.c4, a.c5 + b.c5, a.c6 + b.c6, a.c7 + b.c7⟩⟩

instance : Neg ModelA :=
  ⟨fun a => ⟨-a.c0, -a.c1, -a.c2, -a.c3, -a.c4, -a.c5, -a.c6, -a.c7⟩⟩

instance : Sub ModelA :=
  ⟨fun a b => ⟨a.c0 - b.c0, a.c1 - b.c1, a.c2 - b.c2, a.c3 - b.c3,
               a.c4 - b.c4, a.c5 - b.c5, a.c6 - b.c6, a.c7 - b.c7⟩⟩

instance : SMul ℚ ModelA :=
  ⟨fun q a => ⟨q * a.c0, q * a.c1, q * a.c2, q * a.c3,
               q * a.c4, q * a.c5, q * a.c6, q * a.c7⟩⟩

instance : Mul ModelA :=
  ⟨fun a b =>
    { c0 := a.c0 * b.c0
      c1 := a.c0 * b.c1 + a.c1 * b.c0
      c2 := a.c0 * b.c2 + a.c2 * b.c0
      c3 := a.c0 * b.c3 + a.c3 * b.c0
      c4 := a.c0 * b.c4 + a.c1 * b.c2 - a.c2 * b.c1 - a.c3 * b.c3 + a.c4 * b.c0
      c5 := a.c0 * b.c5 + a.c1 * b.c3 - a.c3 * b.c1 + a.c5 * b.c0
      c6 := a.c0 * b.c6 + a.c2 * b.c3 - a.c3 * b.c2 + a.c6 * b.c0
      c7 := a.c0 * b.c7 + a.c1 * b.c6 - a.c2 * b.c5 + a.c3 * b.c4 +
            a.c4 * b.c3 - a.c5 * b.c2 + a.c6 * b.c1 + a.c7 * b.c0 }⟩

@[simp] lemma zero_c0 : (0 : ModelA).c0 = 0 := rfl
@[simp] lemma zero_c1 : (0 : ModelA).c1 = 0 := rfl
@[simp] lemma zero_c2 : (0 : ModelA).c2 = 0 := rfl
@[simp] lemma zero_c3 : (0 : ModelA).c3 = 0 := rfl
@[simp] lemma zero_c4 : (0 : ModelA).c4 = 0 := rfl
@[simp] lemma zero_c5 : (0 : ModelA).c5 = 0 := rfl
@[simp] lemma zero_c6 : (0 : ModelA).c6 = 0 := rfl
@[simp] lemma zero_c7 : (0 : ModelA).c7 = 0 := rfl
@[simp] lemma one_c0 : (1 : ModelA).c0 = 1 := rfl
@[simp] lemma one_c1 : (1 : ModelA).c1 = 0 := rfl
@[simp] lemma one_c2 : (1 : ModelA).c2 = 0 := rfl
@[simp] lemma one_c3 : (1 : ModelA).c3 = 0 := rfl
@[simp] lemma one_c4 : (1 : ModelA).c4 = 0 := rfl
@[simp] lemma one_c5 : (1 : ModelA).c5 = 0 := rfl
@[simp] lemma one_c6 : (1 : ModelA).c6 = 0 := rfl
@[simp] lemma one_c7 : (1 : ModelA).c7 = 0 := rfl
@[simp] lemma add_c0 (a b : ModelA) : (a + b).c0 = a.c0 + b.c0 := rfl
@[simp] lemma add_c1 (a b : ModelA) : (a + b).c1 = a.c1 + b.c1 := rfl
@[simp] lemma add_c2 (a b : ModelA) : (a + b).c2 = a.c2 + b.c2 := rfl
@[simp] lemma add_c3 (a b : ModelA) : (a + b).c3 = a.c3 + b.c3 := rfl
@[simp] lemma add_c4 (a b : ModelA) : (a + b).c4 = a.c4 + b.c4 := rfl
@[simp] lemma add_c5 (a b : ModelA) : (a + b).c5 = a.c5 + b.c5 := rfl
@[simp] lemma add_c6 (a b : ModelA) : (a + b).c6 = a.c6 + b.c6 := rfl
@[simp] lemma add_c7 (a b : ModelA) : (a + b).c7 = a.c7 + b.c7 := rfl
@[simp] lemma neg_c0 (a : ModelA) : (-a).c0 = -a.c0 := rfl
@[simp] lemma neg_c1 (a : ModelA) : (-a).c1 = -a.c1 := rfl
@[simp] lemma neg_c2 (a : ModelA) : (-a).c2 = -a.c2 := rfl
@[simp] lemma neg_c3 (a : ModelA) : (-a).c3 = -a.c3 := rfl
@[simp] lemma neg_c4 (a : ModelA) : (-a).c4 = -a.c4 := rfl
@[simp] lemma neg_c5 (a : ModelA) : (-a).c5 = -a.c5 := rfl
@[simp] lemma neg_c6 (a : ModelA) : (-a).c6 = -a.c6 := rfl
@[simp] lemma neg_c7 (a : ModelA) : (-a).c7 = -a.c7 := rfl
@[simp] lemma sub_c0 (a b : ModelA) : (a - b).c0 = a.c0 - b.c0 := rfl
@[simp] lemma sub_c1 (a b : ModelA) : (a - b).c1 = a.c1 - b.c1 := rfl
@[simp] lemma sub_c2 (a b : ModelA) : (a - b).c2 = a.c2 - b.c2 := rfl
@[simp] lemma sub_c3 (a b : ModelA) : (a - b).c3 = a.c3 - b.c3 := rfl
@[simp] lemma sub_c4 (a b : ModelA) : (a - b).c4 = a.c4 - b.c4 := rfl
@[simp] lemma sub_c5 (a b : ModelA) : (a - b).c5 = a.c5 - b.c5 := rfl
@[simp] lemma sub_c6 (a b : ModelA) : (a - b).c6 = a.c6 - b.c6 := rfl
@[simp] lemma sub_c7 (a b : ModelA) : (a - b).c7 = a.c7 - b.c7 := rfl
@[simp] lemma smul_c0 (q : ℚ) (a : ModelA) : (q • a).c0 = q * a.c0 := rfl
@[simp] lemma smul_c1 (q : ℚ) (a : ModelA) : (q • a).c1 = q * a.c1 := rfl
@[simp] lemma smul_c2 (q : ℚ) (a : ModelA) : (q • a).c2 = q * a.c2 := rfl
@[simp] lemma smul_c3 (q : ℚ) (a : ModelA) : (q • a).c3 = q * a.c3 := rfl
@[simp] lemma smul_c4 (q : ℚ) (a : ModelA) : (q • a).c4 = q * a.c4 := rfl
@[simp] lemma smul_c5 (q : ℚ) (a : ModelA) : (q • a).c5 = q * a.c5 := rfl
@[simp] lemma smul_c6 (q : ℚ) (a : ModelA) : (q • a).c6 = q * a.c6 := rfl
@[simp] lemma smul_c7 (q : ℚ) (a : ModelA) : (q • a).c7 = q * a.c7 := rfl
@[simp] lemma mul_c0 (a b : ModelA) : (a * b).c0 = a.c0 * b.c0 := rfl
@[simp] lemma mul_c1 (a b : ModelA) : (a * b).c1 = a.c0 * b.c1 + a.c1 * b.c0 := rfl
@[simp] lemma mul_c2 (a b : ModelA) : (a * b).c2 = a.c0 * b.c2 + a.c2 * b.c0 := rfl
@[simp] lemma mul_c3 (a b : ModelA) : (a * b).c3 = a.c0 * b.c3 + a.c3 * b.c0 := rfl
@[simp] lemma mul_c4 (a b : ModelA) :
    (a * b).c4 = a.c0 * b.c4 + a.c1 * b.c2 - a.c2 * b.c1 - a.c3 * b.c3 + a.c4 * b.c0 := rfl
@[simp] lemma mul_c5 (a b : ModelA) :
    (a * b).c5 = a.c0 * b.c5 + a.c1 * b.c3 - a.c3 * b.c1 + a.c5 * b.c0 := rfl
@[simp] lemma mul_c6 (a b : ModelA) :
    (a * b).c6 = a.c0 * b.c6 + a.c2 * b.c3 - a.c3 * b.c2 + a.c6 * b.c0 := rfl
@[simp] lemma mul_c7 (a b : ModelA) :
    (a * b).c7 = a.c0 * b.c7 + a.c1 * b.c6 - a.c2 * b.c5 + a.c3 * b.c4 +
      a.c4 * b.c3 - a.c5 * b.c2 + a.c6 * b.c1 + a.c7 * b.c0 := rfl

instance : Ring ModelA where
  add_assoc a b c := by apply ModelA.eq_of_fields <;> simp <;> ring
  zero_add a := by apply ModelA.eq_of_fields <;> simp
  add_zero a := by apply ModelA.eq_of_fields <;> simp
  add_comm a b := by apply ModelA.eq_of_fields <;> simp <;> ring
  neg_add_cancel a := by apply ModelA.eq_of_fields <;> simp
  sub_eq_add_neg a b := by apply ModelA.eq_of_fields <;> simp <;> ring
  nsmul := nsmulRec
  zsmul := zsmulRec
  mul_assoc a b c := by apply ModelA.eq_of_fields <;> simp <;> ring
  one_mul a := by apply ModelA.eq_of_fields <;> simp
  mul_one a := by apply ModelA.eq_of_fields <;> simp
  zero_mul a := by apply ModelA.eq_of_fields <;> simp
  mul_zero a := by apply ModelA.eq_of_fields <;> simp
  left_distrib a b c := by apply ModelA.eq_of_fields <;> simp <;> ring
  right_distrib a b c := by apply ModelA.eq_of_fields <;> simp <;> ring

instance : Module ℚ ModelA where
  one_smul a := by apply ModelA.eq_of_fields <;> simp
  mul_smul r s a := by apply ModelA.eq_of_fields <;> simp <;> ring
  smul_zero r := by apply ModelA.eq_of_fields <;> simp
  smul_add r a b := by apply ModelA.eq_of_fields <;> simp <;> ring
  add_smul r s a := by apply ModelA.eq_of_fields <;> simp <;> ring
  zero_smul a := by apply ModelA.eq_of_fields <;> simp

instance : Algebra ℚ ModelA :=
  Algebra.ofModule
    (fun r a b => by apply ModelA.eq_of_fields <;> simp <;> ring)
    (fun r a b => by apply ModelA.eq_of_fields <;> simp <;> ring)

def modelAToFun : ModelA ≃ₗ[ℚ] (Fin 8 → ℚ) where
  toFun a i := match i with
    | ⟨0, _⟩ => a.c0 | ⟨1, _⟩ => a.c1 | ⟨2, _⟩ => a.c2 | ⟨3, _⟩ => a.c3
    | ⟨4, _⟩ => a.c4 | ⟨5, _⟩ => a.c5 | ⟨6, _⟩ => a.c6 | ⟨7, _⟩ => a.c7
  invFun f := ⟨f 0, f 1, f 2, f 3, f 4, f 5, f 6, f 7⟩
  left_inv a := by cases a; rfl
  right_inv f := by funext i; fin_cases i <;> rfl
  map_add' a b := by funext i; fin_cases i <;> rfl
  map_smul' q a := by funext i; fin_cases i <;> rfl

instance : FiniteDimensional ℚ ModelA :=
  LinearEquiv.finiteDimensional modelAToFun.symm

def mE1 : ModelA := ⟨0, 1, 0, 0, 0, 0, 0, 0⟩
def mE2 : ModelA := ⟨0, 0, 1, 0, 0, 0, 0, 0⟩
def mE3 : ModelA := ⟨0, 0, 0, 1, 0, 0, 0, 0⟩

lemma isUnit_modelA_iff (a : ModelA) : IsUnit a ↔ a.c0 ≠ 0 := by
  constructor
  · rintro ⟨u, rfl⟩ h0
    have h1 : (u.val * u.inv).c0 = (1 : ModelA).c0 := congrArg ModelA.c0 u.val_inv
    rw [mul_c0, one_c0, h0, zero_mul] at h1
    exact zero_ne_one h1
  · intro h0
    let n : ModelA := ⟨0, a.c1, a.c2, a.c3, a.c4, a.c5, a.c6, a.c7⟩
    let r : ℚ := a.c0⁻¹
    let b : ModelA := r • (1 - r • n + (r ^ 2) • (n * n) - (r ^ 3) • (n * n * n))
    have ha : a = a.c0 • (1 : ModelA) + n := by
      apply ModelA.eq_of_fields <;> simp [n]
    have hmul1 : a * b = 1 := by
      rw [ha]
      apply ModelA.eq_of_fields <;>
        (simp only [add_c0, add_c1, add_c2, add_c3, add_c4, add_c5, add_c6, add_c7,
          sub_c0, sub_c1, sub_c2, sub_c3, sub_c4, sub_c5, sub_c6, sub_c7,
          smul_c0, smul_c1, smul_c2, smul_c3, smul_c4, smul_c5, smul_c6, smul_c7,
          mul_c0, mul_c1, mul_c2, mul_c3, mul_c4, mul_c5, mul_c6, mul_c7,
          one_c0, one_c1, one_c2, one_c3, one_c4, one_c5, one_c6, one_c7, b, n, r];
         field_simp [h0]; ring)
    have hmul2 : b * a = 1 := by
      rw [ha]
      apply ModelA.eq_of_fields <;>
        (simp only [add_c0, add_c1, add_c2, add_c3, add_c4, add_c5, add_c6, add_c7,
          sub_c0, sub_c1, sub_c2, sub_c3, sub_c4, sub_c5, sub_c6, sub_c7,
          smul_c0, smul_c1, smul_c2, smul_c3, smul_c4, smul_c5, smul_c6, smul_c7,
          mul_c0, mul_c1, mul_c2, mul_c3, mul_c4, mul_c5, mul_c6, mul_c7,
          one_c0, one_c1, one_c2, one_c3, one_c4, one_c5, one_c6, one_c7, b, n, r];
         field_simp [h0]; ring)
    exact ⟨⟨a, b, hmul1, hmul2⟩, rfl⟩

lemma isLocalRing_modelA : IsLocalRing ModelA := by
  have : Nontrivial ModelA :=
    ⟨⟨0, 1, by intro h; have := congrArg ModelA.c0 h; norm_num at this⟩⟩
  refine IsLocalRing.of_nonunits_add ?_
  intro a b ha hb hab
  rw [mem_nonunits_iff, isUnit_modelA_iff, not_not] at ha hb
  rw [isUnit_modelA_iff, add_c0, ha, hb, add_zero] at hab
  exact hab rfl

lemma isFrobenius_modelA : IsFrobeniusAlg ℚ ModelA := by
  let f : ModelA →ₗ[ℚ] ℚ :=
    { toFun := fun a => a.c7
      map_add' := fun _ _ => rfl
      map_smul' := fun _ _ => rfl }
  refine ⟨f, ?_, ?_⟩
  · intro a h
    have h0 := h ⟨0, 0, 0, 0, 0, 0, 0, 1⟩
    have h1 := h ⟨0, 0, 0, 0, 0, 0, 1, 0⟩
    have h2 := h ⟨0, 0, 0, 0, 0, 1, 0, 0⟩
    have h3 := h ⟨0, 0, 0, 0, 1, 0, 0, 0⟩
    have h4 := h ⟨0, 0, 0, 1, 0, 0, 0, 0⟩
    have h5 := h ⟨0, 0, 1, 0, 0, 0, 0, 0⟩
    have h6 := h ⟨0, 1, 0, 0, 0, 0, 0, 0⟩
    have h7 := h ⟨1, 0, 0, 0, 0, 0, 0, 0⟩
    simp [f] at h0 h1 h2 h3 h4 h5 h6 h7
    apply ModelA.eq_of_fields <;> simp <;> linarith
  · intro b h
    have h0 := h ⟨0, 0, 0, 0, 0, 0, 0, 1⟩
    have h1 := h ⟨0, 0, 0, 0, 0, 0, 1, 0⟩
    have h2 := h ⟨0, 0, 0, 0, 0, 1, 0, 0⟩
    have h3 := h ⟨0, 0, 0, 0, 1, 0, 0, 0⟩
    have h4 := h ⟨0, 0, 0, 1, 0, 0, 0, 0⟩
    have h5 := h ⟨0, 0, 1, 0, 0, 0, 0, 0⟩
    have h6 := h ⟨0, 1, 0, 0, 0, 0, 0, 0⟩
    have h7 := h ⟨1, 0, 0, 0, 0, 0, 0, 0⟩
    simp [f] at h0 h1 h2 h3 h4 h5 h6 h7
    apply ModelA.eq_of_fields <;> simp <;> linarith

/-! ### Algebra isomorphism `AlgA ≃ₐ[ℚ] ModelA` -/

def v3ToModelA : V3 →ₗ[ℚ] ModelA where
  toFun v := v 0 • mE1 + v 1 • mE2 + v 2 • mE3
  map_add' u v := by apply ModelA.eq_of_fields <;> (simp [mE1, mE2, mE3]; try ring)
  map_smul' q v := by apply ModelA.eq_of_fields <;> (simp [mE1, mE2, mE3]; try ring)

lemma tensorToModelA_relA (x : TensorAlgebra ℚ V3)
    (hx : x ∈ Submodule.map (quadEmb ℚ V3) relA) :
    TensorAlgebra.lift ℚ v3ToModelA x = 0 := by
  rcases hx with ⟨r, hr, rfl⟩
  have hcomp :
      ∀ t : TensorProduct ℚ V3 V3, t ∈ relA →
        TensorAlgebra.lift ℚ v3ToModelA (quadEmb ℚ V3 t) = 0 := by
    intro t ht
    refine Submodule.span_induction ?_ ?_ ?_ ?_ ht
    · intro s hs
      simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at hs
      rcases hs with rfl | rfl | rfl | rfl | rfl | rfl <;>
        · simp [quadEmb, v3ToModelA, stdE, mE1, mE2, mE3]
          apply ModelA.eq_of_fields <;> simp
    · simp
    · intro a b _ _ ha hb; simp [ha, hb]
    · intro q a _ ha; simp [ha]
  exact hcomp r hr

def toModelA : AlgA →ₐ[ℚ] ModelA :=
  RingQuot.liftAlgHom ℚ
    ⟨TensorAlgebra.lift ℚ v3ToModelA, by
      intro x y hxy
      rcases hxy with ⟨hx, rfl⟩
      simp [tensorToModelA_relA x hx]⟩

def mkA : TensorAlgebra ℚ V3 →ₐ[ℚ] AlgA :=
  RingQuot.mkAlgHom ℚ (quadRel ℚ V3 relA)

def gA (i : Fin 3) : AlgA := mkA (TensorAlgebra.ι ℚ (stdE i))

lemma toModelA_gA0 : toModelA (gA 0) = mE1 := by
  simp [toModelA, gA, mkA, v3ToModelA, stdE]

lemma toModelA_gA1 : toModelA (gA 1) = mE2 := by
  simp [toModelA, gA, mkA, v3ToModelA, stdE]

lemma toModelA_gA2 : toModelA (gA 2) = mE3 := by
  simp [toModelA, gA, mkA, v3ToModelA, stdE]

lemma mkA_quadEmb_eq_zero {t : TensorProduct ℚ V3 V3} (ht : t ∈ relA) :
    mkA (quadEmb ℚ V3 t) = 0 := by
  have hrel : quadRel ℚ V3 relA (quadEmb ℚ V3 t) 0 :=
    ⟨⟨t, ht, rfl⟩, rfl⟩
  have h := RingQuot.mkAlgHom_rel ℚ hrel
  simpa [mkA] using h

lemma gA0_mul_gA0 : gA 0 * gA 0 = 0 := by
  have h := mkA_quadEmb_eq_zero (Submodule.subset_span (by simp : stdE 0 ⊗ₜ[ℚ] stdE 0 ∈ _))
  simpa [gA, mkA, quadEmb] using h

lemma gA1_mul_gA1 : gA 1 * gA 1 = 0 := by
  have h := mkA_quadEmb_eq_zero (Submodule.subset_span (by simp : stdE 1 ⊗ₜ[ℚ] stdE 1 ∈ _))
  simpa [gA, mkA, quadEmb] using h

lemma gA1_mul_gA0 : gA 1 * gA 0 = -(gA 0 * gA 1) := by
  have h := mkA_quadEmb_eq_zero
    (Submodule.subset_span (by simp : stdE 0 ⊗ₜ[ℚ] stdE 1 + stdE 1 ⊗ₜ[ℚ] stdE 0 ∈ _))
  simp [mkA, quadEmb] at h
  exact eq_neg_of_add_eq_zero_right h

lemma gA2_mul_gA0 : gA 2 * gA 0 = -(gA 0 * gA 2) := by
  have h := mkA_quadEmb_eq_zero
    (Submodule.subset_span (by simp : stdE 0 ⊗ₜ[ℚ] stdE 2 + stdE 2 ⊗ₜ[ℚ] stdE 0 ∈ _))
  simp [mkA, quadEmb] at h
  exact eq_neg_of_add_eq_zero_right h

lemma gA2_mul_gA1 : gA 2 * gA 1 = -(gA 1 * gA 2) := by
  have h := mkA_quadEmb_eq_zero
    (Submodule.subset_span (by simp : stdE 1 ⊗ₜ[ℚ] stdE 2 + stdE 2 ⊗ₜ[ℚ] stdE 1 ∈ _))
  simp [mkA, quadEmb] at h
  exact eq_neg_of_add_eq_zero_right h

lemma gA2_mul_gA2 : gA 2 * gA 2 = -(gA 0 * gA 1) := by
  have h := mkA_quadEmb_eq_zero
    (Submodule.subset_span (by simp : stdE 2 ⊗ₜ[ℚ] stdE 2 + stdE 0 ⊗ₜ[ℚ] stdE 1 ∈ _))
  simp [mkA, quadEmb] at h
  exact eq_neg_of_add_eq_zero_left h

def fromModelA : ModelA →ₗ[ℚ] AlgA where
  toFun a :=
    a.c0 • (1 : AlgA) + a.c1 • gA 0 + a.c2 • gA 1 + a.c3 • gA 2 +
    a.c4 • (gA 0 * gA 1) + a.c5 • (gA 0 * gA 2) + a.c6 • (gA 1 * gA 2) +
    a.c7 • (gA 0 * gA 1 * gA 2)
  map_add' a b := by
    simp only [add_c0, add_c1, add_c2, add_c3, add_c4, add_c5, add_c6, add_c7, add_smul]
    abel
  map_smul' q a := by
    simp only [smul_c0, smul_c1, smul_c2, smul_c3, smul_c4, smul_c5, smul_c6, smul_c7,
      RingHom.id_apply, smul_add, mul_smul]

lemma toModelA_fromModelA (a : ModelA) : toModelA (fromModelA a) = a := by
  simp only [fromModelA, LinearMap.coe_mk, AddHom.coe_mk, map_add, map_smul, map_one, map_mul,
    toModelA_gA0, toModelA_gA1, toModelA_gA2]
  apply ModelA.eq_of_fields <;> simp [mE1, mE2, mE3]

lemma gA0_mul_fromModelA (a : ModelA) :
    gA 0 * fromModelA a = fromModelA (mE1 * a) := by
  simp only [fromModelA, LinearMap.coe_mk, AddHom.coe_mk, mul_add, Algebra.mul_smul_comm]
  have h1 : gA 0 * (gA 0 * gA 1) = 0 := by rw [← mul_assoc, gA0_mul_gA0, zero_mul]
  have h2 : gA 0 * (gA 0 * gA 2) = 0 := by rw [← mul_assoc, gA0_mul_gA0, zero_mul]
  have h3 : gA 0 * (gA 1 * gA 2) = gA 0 * gA 1 * gA 2 := by rw [mul_assoc]
  have h4 : gA 0 * (gA 0 * gA 1 * gA 2) = 0 := by
    rw [← mul_assoc, ← mul_assoc, gA0_mul_gA0, zero_mul, zero_mul]
  rw [mul_one, gA0_mul_gA0, h1, h2, h3, h4]
  simp [mE1]

lemma algA_neg_mul (x y : AlgA) : (-x) * y = -(x * y) := by
  rw [eq_neg_iff_add_eq_zero, ← add_mul, neg_add_cancel, zero_mul]

lemma algA_mul_neg (x y : AlgA) : x * (-y) = -(x * y) := by
  rw [eq_neg_iff_add_eq_zero, ← mul_add, neg_add_cancel, mul_zero]

lemma gA1_mul_fromModelA (a : ModelA) :
    gA 1 * fromModelA a = fromModelA (mE2 * a) := by
  simp only [fromModelA, LinearMap.coe_mk, AddHom.coe_mk, mul_add, Algebra.mul_smul_comm]
  have h1 : gA 1 * (gA 0 * gA 1) = 0 := by
    calc gA 1 * (gA 0 * gA 1) = (gA 1 * gA 0) * gA 1 := (mul_assoc _ _ _).symm
      _ = (-(gA 0 * gA 1)) * gA 1 := by rw [gA1_mul_gA0]
      _ = -((gA 0 * gA 1) * gA 1) := algA_neg_mul _ _
      _ = -(gA 0 * (gA 1 * gA 1)) := by rw [mul_assoc]
      _ = 0 := by rw [gA1_mul_gA1, mul_zero, neg_zero]
  have h2 : gA 1 * (gA 0 * gA 2) = -(gA 0 * gA 1 * gA 2) := by
    calc gA 1 * (gA 0 * gA 2) = (gA 1 * gA 0) * gA 2 := (mul_assoc _ _ _).symm
      _ = (-(gA 0 * gA 1)) * gA 2 := by rw [gA1_mul_gA0]
      _ = -(gA 0 * gA 1 * gA 2) := algA_neg_mul _ _
  have h3 : gA 1 * (gA 1 * gA 2) = 0 := by rw [← mul_assoc, gA1_mul_gA1, zero_mul]
  have h4 : gA 1 * (gA 0 * gA 1 * gA 2) = 0 := by rw [← mul_assoc, h1, zero_mul]
  rw [mul_one, gA1_mul_gA0, gA1_mul_gA1, h1, h2, h3, h4]
  simp only [mE2, mul_c0, mul_c1, mul_c2, mul_c3, mul_c4, mul_c5, mul_c6, mul_c7,
    zero_mul, one_mul, zero_add, add_zero, sub_zero, zero_sub, zero_smul, smul_zero, smul_neg]
  module

lemma gA2_mul_fromModelA (a : ModelA) :
    gA 2 * fromModelA a = fromModelA (mE3 * a) := by
  simp only [fromModelA, LinearMap.coe_mk, AddHom.coe_mk, mul_add, Algebra.mul_smul_comm]
  have h1 : gA 2 * (gA 0 * gA 1) = gA 0 * gA 1 * gA 2 := by
    calc gA 2 * (gA 0 * gA 1) = (gA 2 * gA 0) * gA 1 := (mul_assoc _ _ _).symm
      _ = (-(gA 0 * gA 2)) * gA 1 := by rw [gA2_mul_gA0]
      _ = -((gA 0 * gA 2) * gA 1) := algA_neg_mul _ _
      _ = -(gA 0 * (gA 2 * gA 1)) := by rw [mul_assoc]
      _ = -(gA 0 * (-(gA 1 * gA 2))) := by rw [gA2_mul_gA1]
      _ = -(-(gA 0 * (gA 1 * gA 2))) := by rw [algA_mul_neg (gA 0)]
      _ = gA 0 * gA 1 * gA 2 := by rw [neg_neg, mul_assoc]
  have h2 : gA 2 * (gA 0 * gA 2) = 0 := by
    calc gA 2 * (gA 0 * gA 2) = (gA 2 * gA 0) * gA 2 := (mul_assoc _ _ _).symm
      _ = (-(gA 0 * gA 2)) * gA 2 := by rw [gA2_mul_gA0]
      _ = -((gA 0 * gA 2) * gA 2) := algA_neg_mul _ _
      _ = -(gA 0 * (gA 2 * gA 2)) := by rw [mul_assoc]
      _ = -(gA 0 * (-(gA 0 * gA 1))) := by rw [gA2_mul_gA2]
      _ = -(-(gA 0 * (gA 0 * gA 1))) := by rw [algA_mul_neg (gA 0)]
      _ = 0 := by rw [neg_neg, ← mul_assoc, gA0_mul_gA0, zero_mul]
  have h3 : gA 2 * (gA 1 * gA 2) = 0 := by
    calc gA 2 * (gA 1 * gA 2) = (gA 2 * gA 1) * gA 2 := (mul_assoc _ _ _).symm
      _ = (-(gA 1 * gA 2)) * gA 2 := by rw [gA2_mul_gA1]
      _ = -((gA 1 * gA 2) * gA 2) := algA_neg_mul _ _
      _ = -(gA 1 * (gA 2 * gA 2)) := by rw [mul_assoc]
      _ = -(gA 1 * (-(gA 0 * gA 1))) := by rw [gA2_mul_gA2]
      _ = -(-(gA 1 * (gA 0 * gA 1))) := by rw [algA_mul_neg (gA 1)]
      _ = (gA 1 * gA 0) * gA 1 := by rw [neg_neg, ← mul_assoc]
      _ = (-(gA 0 * gA 1)) * gA 1 := by rw [gA1_mul_gA0]
      _ = -((gA 0 * gA 1) * gA 1) := algA_neg_mul _ _
      _ = 0 := by rw [mul_assoc, gA1_mul_gA1, mul_zero, neg_zero]
  have h4 : gA 2 * (gA 0 * gA 1 * gA 2) = 0 := by
    have h010 : gA 0 * gA 1 * gA 0 = 0 := by
      calc gA 0 * gA 1 * gA 0 = gA 0 * (gA 1 * gA 0) := mul_assoc _ _ _
        _ = gA 0 * (-(gA 0 * gA 1)) := by rw [gA1_mul_gA0]
        _ = -(gA 0 * (gA 0 * gA 1)) := algA_mul_neg _ _
        _ = 0 := by rw [← mul_assoc, gA0_mul_gA0, zero_mul, neg_zero]
    calc gA 2 * (gA 0 * gA 1 * gA 2) = (gA 2 * (gA 0 * gA 1)) * gA 2 := (mul_assoc _ _ _).symm
      _ = (gA 0 * gA 1 * gA 2) * gA 2 := by rw [h1]
      _ = (gA 0 * gA 1) * (gA 2 * gA 2) := mul_assoc _ _ _
      _ = (gA 0 * gA 1) * (-(gA 0 * gA 1)) := by rw [gA2_mul_gA2]
      _ = -((gA 0 * gA 1) * (gA 0 * gA 1)) := algA_mul_neg _ _
      _ = -((gA 0 * gA 1 * gA 0) * gA 1) := by rw [← mul_assoc]
      _ = 0 := by rw [h010, zero_mul, neg_zero]
  rw [mul_one, gA2_mul_gA0, gA2_mul_gA1, gA2_mul_gA2, h1, h2, h3, h4]
  simp only [mE3, mul_c0, mul_c1, mul_c2, mul_c3, mul_c4, mul_c5, mul_c6, mul_c7,
    zero_mul, one_mul, zero_add, add_zero, sub_zero, zero_sub, zero_smul, smul_zero, smul_neg]
  module

lemma fromModelA_mul (a b : ModelA) :
    fromModelA a * fromModelA b = fromModelA (a * b) := by
  change (a.c0 • (1 : AlgA) + a.c1 • gA 0 + a.c2 • gA 1 + a.c3 • gA 2 +
    a.c4 • (gA 0 * gA 1) + a.c5 • (gA 0 * gA 2) + a.c6 • (gA 1 * gA 2) +
    a.c7 • (gA 0 * gA 1 * gA 2)) * fromModelA b = fromModelA (a * b)
  simp only [add_mul, Algebra.smul_mul_assoc, one_mul, mul_assoc,
    gA0_mul_fromModelA, gA1_mul_fromModelA, gA2_mul_fromModelA, ← map_smul, ← map_add]
  congr 1
  apply ModelA.eq_of_fields <;> simp [mE1, mE2, mE3] <;> ring

lemma fromModelA_surjective : Function.Surjective fromModelA := by
  intro y
  obtain ⟨t, rfl⟩ := RingQuot.mkAlgHom_surjective ℚ (quadRel ℚ V3 relA) y
  change ∃ a, fromModelA a = mkA t
  refine TensorAlgebra.induction (C := fun t => ∃ a, fromModelA a = mkA t) ?_ ?_ ?_ ?_ t
  · intro r
    refine ⟨r • (1 : ModelA), ?_⟩
    simp [fromModelA, Algebra.algebraMap_eq_smul_one]
  · intro v
    have hv : v = v 0 • stdE 0 + v 1 • stdE 1 + v 2 • stdE 2 := by
      funext i; fin_cases i <;> simp [stdE]
    refine ⟨v 0 • mE1 + v 1 • mE2 + v 2 • mE3, ?_⟩
    conv_rhs => rw [hv]
    simp [fromModelA, gA, mE1, mE2, mE3]
  · rintro t₁ t₂ ⟨a₁, ha₁⟩ ⟨a₂, ha₂⟩
    exact ⟨a₁ * a₂, by rw [← fromModelA_mul, ha₁, ha₂, map_mul]⟩
  · rintro t₁ t₂ ⟨a₁, ha₁⟩ ⟨a₂, ha₂⟩
    exact ⟨a₁ + a₂, by rw [map_add, ha₁, ha₂, map_add]⟩

noncomputable def equivModelA : AlgA ≃ₐ[ℚ] ModelA :=
  AlgEquiv.ofBijective toModelA
    ⟨fun x y hxy => by
      obtain ⟨a, rfl⟩ := fromModelA_surjective x
      obtain ⟨b, rfl⟩ := fromModelA_surjective y
      rw [toModelA_fromModelA, toModelA_fromModelA] at hxy
      rw [hxy],
     fun a => ⟨fromModelA a, toModelA_fromModelA a⟩⟩

lemma equivModelA_symm_eq (a : ModelA) : equivModelA.symm a = fromModelA a := by
  apply equivModelA.injective
  rw [equivModelA.apply_symm_apply]
  exact (toModelA_fromModelA a).symm

lemma finiteDimensional_algA : FiniteDimensional ℚ AlgA :=
  LinearEquiv.finiteDimensional equivModelA.toLinearEquiv.symm

lemma isLocalRing_algA : IsLocalRing AlgA := by
  have : Nontrivial ModelA := isLocalRing_modelA.toNontrivial
  have : Nontrivial AlgA := equivModelA.symm.injective.nontrivial
  refine IsLocalRing.of_nonunits_add ?_
  intro a b ha hb
  have ha' : equivModelA a ∈ nonunits ModelA := by
    rw [mem_nonunits_iff] at ha ⊢
    intro hu; exact ha (by simpa using hu.map equivModelA.symm.toRingHom)
  have hb' : equivModelA b ∈ nonunits ModelA := by
    rw [mem_nonunits_iff] at hb ⊢
    intro hu; exact hb (by simpa using hu.map equivModelA.symm.toRingHom)
  have hab' : equivModelA (a + b) ∈ nonunits ModelA := by
    rw [map_add]; exact isLocalRing_modelA.nonunits_add ha' hb'
  rw [mem_nonunits_iff] at hab' ⊢
  intro hu; exact hab' (hu.map equivModelA.toRingHom)

lemma isFrobenius_algA : IsFrobeniusAlg ℚ AlgA := by
  rcases isFrobenius_modelA with ⟨f, hL, hR⟩
  refine ⟨f.comp equivModelA.toLinearMap, ?_, ?_⟩
  · intro a ha
    apply equivModelA.injective
    rw [map_zero]
    apply hL
    intro b
    obtain ⟨b', rfl⟩ := equivModelA.surjective b
    simpa [LinearMap.comp_apply, map_mul] using ha b'
  · intro b hb
    apply equivModelA.injective
    rw [map_zero]
    apply hR
    intro a
    obtain ⟨a', rfl⟩ := equivModelA.surjective a
    simpa [LinearMap.comp_apply, map_mul] using hb a'

/-! ### Part 3: Koszulness of `AlgA` via explicit linear graded free resolution -/

abbrev Triples (m : ℕ) : Type :=
  { t : Fin (m + 1) × Fin (m + 1) × Fin (m + 1) // t.1.val + t.2.1.val + t.2.2.val = m }

abbrev WSpace (i : ℕ) : Type := Triples (i + 1) → ℚ

def mkT {m : ℕ} (a b c : ℕ) (h : a + b + c = m) : Triples m :=
  ⟨(⟨a, by omega⟩, ⟨b, by omega⟩, ⟨c, by omega⟩), h⟩

lemma mkT_eq {m a b c a' b' c' : ℕ} (h : a + b + c = m) (h' : a' + b' + c' = m)
    (ha : a = a') (hb : b = b') (hc : c = c') :
    mkT a b c h = mkT a' b' c' h' := by
  subst ha; subst hb; subst hc; rfl

lemma triple_eq_mkT {m : ℕ} (t : Triples m) :
    t = mkT t.1.1.val t.1.2.1.val t.1.2.2.val t.2 := by
  rcases t with ⟨⟨⟨a, ha⟩, ⟨b, hb⟩, ⟨c, hc⟩⟩, hsum⟩
  rfl

def lx (m : ℕ) : (Triples (m + 1) → ℚ) →ₗ[ℚ] (Triples m → ℚ) where
  toFun φ t :=
    φ (mkT t.1.1.val t.1.2.1.val (t.1.2.2.val + 1) (by have := t.2; omega)) +
    if h : 1 ≤ t.1.2.1.val then
      (t.1.2.1.val : ℚ) *
        φ (mkT (t.1.1.val + 2) (t.1.2.1.val - 1) t.1.2.2.val (by have := t.2; omega))
    else 0
  map_add' φ ψ := by
    funext t
    by_cases h : 1 ≤ t.1.2.1.val
    · simp [h]; ring
    · simp [h]
  map_smul' q φ := by
    funext t
    by_cases h : 1 ≤ t.1.2.1.val
    · simp [h]; ring
    · simp [h]

def ly (m : ℕ) : (Triples (m + 1) → ℚ) →ₗ[ℚ] (Triples m → ℚ) where
  toFun φ t := φ (mkT t.1.1.val (t.1.2.1.val + 1) t.1.2.2.val (by have := t.2; omega))
  map_add' _ _ := rfl
  map_smul' _ _ := rfl

def lz (m : ℕ) : (Triples (m + 1) → ℚ) →ₗ[ℚ] (Triples m → ℚ) where
  toFun φ t := φ (mkT (t.1.1.val + 1) t.1.2.1.val t.1.2.2.val (by have := t.2; omega))
  map_add' _ _ := rfl
  map_smul' _ _ := rfl

lemma lx_mkT (m : ℕ) (φ : Triples (m + 1) → ℚ) (a b c : ℕ) (h : a + b + c = m) :
    lx m φ (mkT a b c h) =
      φ (mkT a b (c + 1) (by omega)) +
      if hb : 1 ≤ b then (b : ℚ) * φ (mkT (a + 2) (b - 1) c (by omega)) else 0 := rfl

lemma ly_mkT (m : ℕ) (φ : Triples (m + 1) → ℚ) (a b c : ℕ) (h : a + b + c = m) :
    ly m φ (mkT a b c h) = φ (mkT a (b + 1) c (by omega)) := rfl

lemma lz_mkT (m : ℕ) (φ : Triples (m + 1) → ℚ) (a b c : ℕ) (h : a + b + c = m) :
    lz m φ (mkT a b c h) = φ (mkT (a + 1) b c (by omega)) := rfl

lemma funext_triples {m : ℕ} {f g : Triples m → ℚ}
    (h : ∀ (a b c : ℕ) (hs : a + b + c = m), f (mkT a b c hs) = g (mkT a b c hs)) :
    f = g := by
  funext t
  rw [triple_eq_mkT t]
  exact h _ _ _ t.2

lemma ly_lx_sub_lx_ly (m : ℕ) (φ : Triples (m + 2) → ℚ) :
    ly m (lx (m + 1) φ) - lx m (ly (m + 1) φ) = lz m (lz (m + 1) φ) := by
  apply funext_triples; intro a b c hs
  simp only [Pi.sub_apply, ly_mkT, lx_mkT, lz_mkT, show 1 ≤ b + 1 by omega, ↓reduceDIte]
  by_cases hb : 1 ≤ b
  · simp only [hb, ↓reduceDIte]
    have h1 : @mkT (m + 2) (a + 2) (b + 1 - 1) c (by omega) =
              @mkT (m + 2) (a + 2) b c (by omega) :=
      mkT_eq _ _ rfl (by omega) rfl
    have h2 : @mkT (m + 2) (a + 2) (b - 1 + 1) c (by omega) =
              @mkT (m + 2) (a + 2) b c (by omega) :=
      mkT_eq _ _ rfl (by omega) rfl
    have h3 : @mkT (m + 2) (a + 1 + 1) b c (by omega) =
              @mkT (m + 2) (a + 2) b c (by omega) :=
      mkT_eq _ _ (by omega) rfl rfl
    rw [h1, h2, h3]
    push_cast
    ring
  · simp only [hb, ↓reduceDIte]
    have hb0 : b = 0 := by omega
    subst hb0
    have h1 : @mkT (m + 2) (a + 2) (0 + 1 - 1) c (by omega) =
              @mkT (m + 2) (a + 2) 0 c (by omega) :=
      mkT_eq _ _ rfl (by omega) rfl
    have h3 : @mkT (m + 2) (a + 1 + 1) 0 c (by omega) =
              @mkT (m + 2) (a + 2) 0 c (by omega) :=
      mkT_eq _ _ (by omega) rfl rfl
    rw [h1, h3]
    push_cast
    ring

lemma lz_lx_eq_lx_lz (m : ℕ) (φ : Triples (m + 2) → ℚ) :
    lz m (lx (m + 1) φ) = lx m (lz (m + 1) φ) := by
  apply funext_triples; intro a b c hs
  simp only [lz_mkT, lx_mkT]

lemma lz_ly_eq_ly_lz (m : ℕ) (φ : Triples (m + 2) → ℚ) :
    lz m (ly (m + 1) φ) = ly m (lz (m + 1) φ) := rfl

lemma exact_deg0 (m : ℕ) (φ : Triples (m + 1) → ℚ)
    (hx : lx m φ = 0) (hy : ly m φ = 0) (hz : lz m φ = 0) : φ = 0 := by
  apply funext_triples; intro a b c hs
  simp only [Pi.zero_apply]
  by_cases hb : 1 ≤ b
  · have := congrFun hy (mkT a (b - 1) c (by omega))
    rw [ly_mkT, mkT_eq _ hs rfl (by omega) rfl] at this
    exact this
  · by_cases ha : 1 ≤ a
    · have := congrFun hz (mkT (a - 1) b c (by omega))
      rw [lz_mkT, mkT_eq _ hs (by omega) rfl rfl] at this
      exact this
    · have hb0 : b = 0 := by omega
      have ha0 : a = 0 := by omega
      have := congrFun hx (mkT 0 0 (c - 1) (by omega))
      rw [lx_mkT] at this
      simp only [show ¬ (1 ≤ 0) by omega, ↓reduceDIte, add_zero, Pi.zero_apply] at this
      rw [mkT_eq _ hs (by omega) (by omega) (by omega)] at this
      exact this

lemma exact_deg1 (m : ℕ) (φ₁ φ₂ φ₃ : Triples (m + 1) → ℚ)
    (h1 : ly m φ₁ - lx m φ₂ - lz m φ₃ = 0)
    (h2 : lz m φ₁ - lx m φ₃ = 0)
    (h3 : lz m φ₂ - ly m φ₃ = 0) :
    ∃ φ : Triples (m + 2) → ℚ,
      lx (m + 1) φ = φ₁ ∧ ly (m + 1) φ = φ₂ ∧ lz (m + 1) φ = φ₃ := by
  let φ : Triples (m + 2) → ℚ := fun t =>
    if hb : 1 ≤ t.1.2.1.val then
      φ₂ (mkT t.1.1.val (t.1.2.1.val - 1) t.1.2.2.val (by have := t.2; omega))
    else if ha : 1 ≤ t.1.1.val then
      φ₃ (mkT (t.1.1.val - 1) 0 t.1.2.2.val (by have := t.2; omega))
    else
      φ₁ (mkT 0 0 (t.1.2.2.val - 1) (by have := t.2; omega))
  have hφ_b : ∀ (a b c : ℕ) (hs : a + b + c = m + 2) (hb : 1 ≤ b),
      φ (mkT a b c hs) = φ₂ (mkT a (b - 1) c (by omega)) := by
    intro a b c hs hb; simp [φ, mkT, hb]
  have hφ_a : ∀ (a c : ℕ) (hs : a + 0 + c = m + 2) (ha : 1 ≤ a),
      φ (mkT a 0 c hs) = φ₃ (mkT (a - 1) 0 c (by omega)) := by
    intro a c hs ha; simp [φ, mkT, ha]
  have hφ_c : ∀ (c : ℕ) (hs : 0 + 0 + c = m + 2),
      φ (mkT 0 0 c hs) = φ₁ (mkT 0 0 (c - 1) (by omega)) := by
    intro c hs; simp [φ, mkT]
  refine ⟨φ, ?_, ?_, ?_⟩
  · apply funext_triples; intro a b c hs
    rw [lx_mkT]
    by_cases hb : 1 ≤ b
    · simp only [hb, ↓reduceDIte]
      rw [hφ_b a b (c + 1) (by omega) hb]
      by_cases hb2 : 2 ≤ b
      · rw [hφ_b (a + 2) (b - 1) c (by omega) (by omega)]
        have h1v := congrFun h1 (mkT a (b - 1) c (by omega))
        have h3v := congrFun h3 (mkT (a + 1) (b - 2) c (by omega))
        simp only [Pi.sub_apply, Pi.zero_apply, ly_mkT, lx_mkT, lz_mkT,
          show 1 ≤ b - 1 by omega, ↓reduceDIte] at h1v h3v
        rw [mkT_eq _ hs rfl (by omega) rfl] at h1v
        rw [mkT_eq _ (by omega : (a + 2) + (b - 1 - 1) + c = m + 1) (by omega) (by omega) rfl,
            mkT_eq _ (by omega : (a + 1) + (b - 1) + c = m + 1) rfl (by omega) rfl] at h3v
        have hcast : ((b - 1 : ℕ) : ℚ) = (b : ℚ) - 1 := by rw [Nat.cast_sub hb, Nat.cast_one]
        rw [hcast] at h1v
        linarith
      · have hb1 : b = 1 := by omega
        subst hb1
        have hsub : @mkT (m + 2) (a + 2) (1 - 1) c (by omega) =
                    @mkT (m + 2) (a + 2) 0 c (by omega) := rfl
        rw [hsub, hφ_a (a + 2) c (by omega) (by omega)]
        have h1v := congrFun h1 (mkT a 0 c (by omega))
        simp only [Pi.sub_apply, Pi.zero_apply, ly_mkT, lx_mkT, lz_mkT,
          show ¬ (1 ≤ 0) by omega, ↓reduceDIte, add_zero] at h1v
        rw [mkT_eq _ hs rfl (by omega) rfl] at h1v
        rw [mkT_eq _ (by omega : (a + 1) + 0 + c = m + 1) (by omega) rfl rfl]
        push_cast
        linarith
    · have hb0 : b = 0 := by omega
      subst hb0
      simp only [show ¬ (1 ≤ 0) by omega, ↓reduceDIte, add_zero]
      by_cases ha : 1 ≤ a
      · rw [hφ_a a (c + 1) (by omega) ha]
        have h2v := congrFun h2 (mkT (a - 1) 0 c (by omega))
        simp only [Pi.sub_apply, Pi.zero_apply, lx_mkT, lz_mkT,
          show ¬ (1 ≤ 0) by omega, ↓reduceDIte, add_zero] at h2v
        rw [mkT_eq _ hs (by omega) rfl rfl] at h2v
        linarith
      · have ha0 : a = 0 := by omega
        subst ha0
        rw [hφ_c (c + 1) (by omega)]
        exact congrArg φ₁ (mkT_eq _ hs rfl rfl (by omega))
  · apply funext_triples; intro a b c hs
    rw [ly_mkT, hφ_b a (b + 1) c (by omega) (by omega)]
    exact congrArg φ₂ (mkT_eq _ hs rfl (by omega) rfl)
  · apply funext_triples; intro a b c hs
    rw [lz_mkT]
    by_cases hb : 1 ≤ b
    · rw [hφ_b (a + 1) b c (by omega) hb]
      have h3v := congrFun h3 (mkT a (b - 1) c (by omega))
      simp only [Pi.sub_apply, Pi.zero_apply, ly_mkT, lz_mkT] at h3v
      rw [mkT_eq _ hs rfl (by omega) rfl] at h3v
      linarith
    · have hb0 : b = 0 := by omega
      subst hb0
      rw [hφ_a (a + 1) c (by omega) (by omega)]
      exact congrArg φ₃ (mkT_eq _ hs (by omega) rfl rfl)

lemma exact_deg2 (m : ℕ) (ψ₁ ψ₂ ψ₃ : Triples (m + 1) → ℚ)
    (h : lz m ψ₁ - ly m ψ₂ + lx m ψ₃ = 0) :
    ∃ φ₁ φ₂ φ₃ : Triples (m + 2) → ℚ,
      ly (m + 1) φ₁ - lx (m + 1) φ₂ - lz (m + 1) φ₃ = ψ₁ ∧
      lz (m + 1) φ₁ - lx (m + 1) φ₃ = ψ₂ ∧
      lz (m + 1) φ₂ - ly (m + 1) φ₃ = ψ₃ := by
  let φ₃ : Triples (m + 2) → ℚ := 0
  let φ₂ : Triples (m + 2) → ℚ := fun t =>
    if ha : 1 ≤ t.1.1.val then
      ψ₃ (mkT (t.1.1.val - 1) t.1.2.1.val t.1.2.2.val (by have := t.2; omega))
    else 0
  let φ₁ : Triples (m + 2) → ℚ := fun t =>
    if ha : 1 ≤ t.1.1.val then
      ψ₂ (mkT (t.1.1.val - 1) t.1.2.1.val t.1.2.2.val (by have := t.2; omega))
    else if hb : 1 ≤ t.1.2.1.val then
      ψ₁ (mkT 0 (t.1.2.1.val - 1) t.1.2.2.val (by have := t.2; omega)) +
      if hb2 : 2 ≤ t.1.2.1.val then
        ((t.1.2.1.val - 1 : ℕ) : ℚ) *
          ψ₃ (mkT 1 (t.1.2.1.val - 2) t.1.2.2.val (by have := t.2; omega))
      else 0
    else 0
  have h2_a : ∀ (a b c : ℕ) (hs : a + b + c = m + 2) (ha : 1 ≤ a),
      φ₂ (mkT a b c hs) = ψ₃ (mkT (a - 1) b c (by omega)) := by
    intro a b c hs ha; simp [φ₂, mkT, ha]
  have h2_0 : ∀ (b c : ℕ) (hs : 0 + b + c = m + 2), φ₂ (mkT 0 b c hs) = 0 := by
    intro b c hs; simp [φ₂, mkT]
  have h1_a : ∀ (a b c : ℕ) (hs : a + b + c = m + 2) (ha : 1 ≤ a),
      φ₁ (mkT a b c hs) = ψ₂ (mkT (a - 1) b c (by omega)) := by
    intro a b c hs ha; simp [φ₁, mkT, ha]
  have h1_0b : ∀ (b c : ℕ) (hs : 0 + b + c = m + 2) (hb : 1 ≤ b),
      φ₁ (mkT 0 b c hs) =
        ψ₁ (mkT 0 (b - 1) c (by omega)) +
        if hb2 : 2 ≤ b then ((b - 1 : ℕ) : ℚ) * ψ₃ (mkT 1 (b - 2) c (by omega)) else 0 := by
    intro b c hs hb; simp [φ₁, mkT, hb]
  refine ⟨φ₁, φ₂, φ₃, ?_, ?_, ?_⟩
  · apply funext_triples; intro a b c hs
    simp only [Pi.sub_apply, ly_mkT, lx_mkT, lz_mkT, φ₃, Pi.zero_apply, sub_zero]
    by_cases ha : 1 ≤ a
    · rw [h1_a a (b + 1) c (by omega) ha, h2_a a b (c + 1) (by omega) ha]
      have hv := congrFun h (mkT (a - 1) b c (by omega))
      simp only [Pi.add_apply, Pi.sub_apply, Pi.zero_apply, lz_mkT, ly_mkT, lx_mkT] at hv
      rw [mkT_eq _ hs (by omega) rfl rfl] at hv
      by_cases hb : 1 ≤ b
      · simp only [hb, ↓reduceDIte] at hv ⊢
        rw [h2_a (a + 2) (b - 1) c (by omega) (by omega)]
        rw [mkT_eq _ (by omega : (a - 1 + 2) + (b - 1) + c = m + 1) (by omega) rfl rfl]
        linarith
      · simp only [hb, ↓reduceDIte, add_zero] at hv ⊢
        linarith
    · have ha0 : a = 0 := by omega
      subst ha0
      rw [h1_0b (b + 1) c (by omega) (by omega), h2_0 b (c + 1) (by omega)]
      rw [mkT_eq _ hs rfl (by omega) rfl]
      by_cases hb : 1 ≤ b
      · simp only [hb, show 2 ≤ b + 1 by omega, ↓reduceDIte, zero_add]
        rw [h2_a (0 + 2) (b - 1) c (by omega) (by omega)]
        have he1 : @mkT (m + 1) 1 (b + 1 - 2) c (by omega) =
                   @mkT (m + 1) 1 (b - 1) c (by omega) :=
          mkT_eq _ _ rfl (by omega) rfl
        have he2 : @mkT (m + 1) (0 + 2 - 1) (b - 1) c (by omega) =
                   @mkT (m + 1) 1 (b - 1) c (by omega) :=
          mkT_eq _ _ (by omega) rfl rfl
        rw [he1, he2]
        have hsub : b + 1 - 1 = b := by omega
        rw [hsub]
        ring
      · simp only [hb, show ¬ (2 ≤ b + 1) by omega, ↓reduceDIte, add_zero, sub_zero]
  · apply funext_triples; intro a b c hs
    simp only [Pi.sub_apply, lz_mkT, lx_mkT, φ₃, Pi.zero_apply, mul_zero]
    rw [h1_a (a + 1) b c (by omega) (by omega), mkT_eq _ hs (by omega) rfl rfl]
    split_ifs <;> ring
  · apply funext_triples; intro a b c hs
    simp only [Pi.sub_apply, lz_mkT, ly_mkT, φ₃, Pi.zero_apply, sub_zero]
    rw [h2_a (a + 1) b c (by omega) (by omega), mkT_eq _ hs (by omega) rfl rfl]

lemma exact_deg3 (m : ℕ) (χ : Triples (m + 1) → ℚ) :
    ∃ ψ₁ ψ₂ ψ₃ : Triples (m + 2) → ℚ,
      lz (m + 1) ψ₁ - ly (m + 1) ψ₂ + lx (m + 1) ψ₃ = χ := by
  let ψ₁ : Triples (m + 2) → ℚ := fun t =>
    if ha : 1 ≤ t.1.1.val then
      χ (mkT (t.1.1.val - 1) t.1.2.1.val t.1.2.2.val (by have := t.2; omega))
    else 0
  have h1_a : ∀ (a b c : ℕ) (hs : a + b + c = m + 2) (ha : 1 ≤ a),
      ψ₁ (mkT a b c hs) = χ (mkT (a - 1) b c (by omega)) := by
    intro a b c hs ha; simp [ψ₁, mkT, ha]
  refine ⟨ψ₁, 0, 0, ?_⟩
  apply funext_triples; intro a b c hs
  simp only [Pi.add_apply, Pi.sub_apply, lz_mkT, ly_mkT, lx_mkT, Pi.zero_apply, mul_zero, sub_zero]
  rw [h1_a (a + 1) b c (by omega) (by omega), mkT_eq _ hs (by omega) rfl rfl]
  split_ifs <;> ring

/-! ### Assembling the linear graded free resolution of `ℚ` over `AlgA` -/

def extendAlgALinear {W M : Type} [AddCommGroup W] [Module ℚ W]
    [AddCommMonoid M] [Module AlgA M] [Module ℚ M] [IsScalarTower ℚ AlgA M]
    (f : W →ₗ[ℚ] M) : TensorProduct ℚ AlgA W →ₗ[AlgA] M :=
  let inner (a : AlgA) : W →ₗ[ℚ] M :=
    { toFun := fun w => a • f w
      map_add' := fun w₁ w₂ => by rw [map_add, smul_add]
      map_smul' := fun q w => by
        dsimp only [RingHom.id_apply]
        rw [map_smul, ← algebraMap_smul AlgA q (f w), ← smul_assoc, smul_eq_mul,
          ← Algebra.commutes q a, ← smul_eq_mul, smul_assoc, algebraMap_smul] }
  let bilin : AlgA →ₗ[ℚ] W →ₗ[ℚ] M :=
    { toFun := inner
      map_add' := fun a₁ a₂ => by apply LinearMap.ext; intro w; exact add_smul a₁ a₂ (f w)
      map_smul' := fun q a => by
        apply LinearMap.ext; intro w
        dsimp only [inner, LinearMap.coe_mk, AddHom.coe_mk, LinearMap.smul_apply, RingHom.id_apply]
        exact smul_assoc q a (f w) }
  let lifted : TensorProduct ℚ AlgA W →ₗ[ℚ] M := TensorProduct.lift bilin
  { toFun := lifted
    map_add' := lifted.map_add
    map_smul' := fun r x => by
      dsimp only [RingHom.id_apply]
      refine TensorProduct.induction_on x ?_ ?_ ?_
      · simp
      · intro a w
        change lifted ((r * a) ⊗ₜ[ℚ] w) = r • lifted (a ⊗ₜ[ℚ] w)
        simp only [lifted, TensorProduct.lift.tmul, bilin, inner, LinearMap.coe_mk, AddHom.coe_mk]
        exact mul_smul r a (f w)
      · intro x₁ x₂ h₁ h₂
        rw [smul_add, map_add, map_add, h₁, h₂, smul_add] }

lemma extendAlgALinear_tmul {W M : Type} [AddCommGroup W] [Module ℚ W]
    [AddCommMonoid M] [Module AlgA M] [Module ℚ M] [IsScalarTower ℚ AlgA M]
    (f : W →ₗ[ℚ] M) (a : AlgA) (w : W) :
    extendAlgALinear f (a ⊗ₜ[ℚ] w) = a • f w := rfl

def koszulF0 : WSpace 0 →ₗ[ℚ] AlgA where
  toFun φ :=
    φ (mkT 0 0 1 (by decide)) • gA 0 +
    φ (mkT 0 1 0 (by decide)) • gA 1 +
    φ (mkT 1 0 0 (by decide)) • gA 2
  map_add' φ ψ := by simp only [Pi.add_apply, add_smul]; abel
  map_smul' q φ := by simp only [Pi.smul_apply, smul_eq_mul, smul_add, mul_smul, RingHom.id_apply]

def koszulD0 : TensorProduct ℚ AlgA (WSpace 0) →ₗ[AlgA] AlgA :=
  extendAlgALinear koszulF0

lemma koszulD0_tmul (a : AlgA) (φ : WSpace 0) :
    koszulD0 (a ⊗ₜ[ℚ] φ) = a * koszulF0 φ := rfl

def koszulF (i : ℕ) : WSpace (i + 1) →ₗ[ℚ] TensorProduct ℚ AlgA (WSpace i) where
  toFun φ :=
    gA 0 ⊗ₜ[ℚ] lx (i + 1) φ + gA 1 ⊗ₜ[ℚ] ly (i + 1) φ + gA 2 ⊗ₜ[ℚ] lz (i + 1) φ
  map_add' φ ψ := by
    simp only [map_add, TensorProduct.tmul_add]
    abel
  map_smul' q φ := by
    simp only [map_smul, TensorProduct.tmul_smul, smul_add, RingHom.id_apply]

def koszulD (i : ℕ) :
    TensorProduct ℚ AlgA (WSpace (i + 1)) →ₗ[AlgA] TensorProduct ℚ AlgA (WSpace i) :=
  letI : IsScalarTower ℚ AlgA (TensorProduct ℚ AlgA (WSpace i)) :=
    IsScalarTower.of_algebraMap_smul fun q x => by
      refine TensorProduct.induction_on x (by simp) ?_ ?_
      · intro a w
        change (algebraMap ℚ AlgA q * a) ⊗ₜ[ℚ] w = (q • a) ⊗ₜ[ℚ] w
        rw [Algebra.smul_def]
      · intro x₁ x₂ h₁ h₂; rw [smul_add, smul_add, h₁, h₂]
  extendAlgALinear (koszulF i)

lemma koszulD_tmul (i : ℕ) (a : AlgA) (φ : WSpace (i + 1)) :
    koszulD i (a ⊗ₜ[ℚ] φ) =
      (a * gA 0) ⊗ₜ[ℚ] lx (i + 1) φ + (a * gA 1) ⊗ₜ[ℚ] ly (i + 1) φ +
      (a * gA 2) ⊗ₜ[ℚ] lz (i + 1) φ := by
  change a • koszulF i φ = _
  simp only [koszulF, LinearMap.coe_mk, AddHom.coe_mk, smul_add]
  rfl

/-- Component equivalence `AlgA ⊗[ℚ] (Triples m → ℚ) ≃ₗ[ℚ] (Fin 8 → Triples m → ℚ)`. -/
def toComp (m : ℕ) : TensorProduct ℚ AlgA (Triples m → ℚ) →ₗ[ℚ] (Fin 8 → Triples m → ℚ) :=
  TensorProduct.lift
    { toFun := fun a =>
        { toFun := fun φ k t => modelAToFun (toModelA a) k * φ t
          map_add' := fun φ ψ => by funext k t; simp [mul_add]
          map_smul' := fun q φ => by funext k t; simp [mul_left_comm] }
      map_add' := fun a b => by
        ext φ k t; simp [map_add, add_mul]
      map_smul' := fun q a => by
        ext φ k t; simp [map_smul, mul_assoc] }

def basisAlgA (k : Fin 8) : AlgA :=
  fromModelA (modelAToFun.symm (Pi.single k 1))

def fromComp (m : ℕ) : (Fin 8 → Triples m → ℚ) →ₗ[ℚ] TensorProduct ℚ AlgA (Triples m → ℚ) where
  toFun F := ∑ k : Fin 8, basisAlgA k ⊗ₜ[ℚ] F k
  map_add' F G := by
    simp only [Pi.add_apply, TensorProduct.tmul_add, Finset.sum_add_distrib]
  map_smul' q F := by
    simp only [Pi.smul_apply, TensorProduct.tmul_smul, Finset.smul_sum, RingHom.id_apply]

lemma toComp_fromComp (m : ℕ) (F : Fin 8 → Triples m → ℚ) :
    toComp m (fromComp m F) = F := by
  funext j t
  simp only [fromComp, LinearMap.coe_mk, AddHom.coe_mk, map_sum, Finset.sum_apply, toComp,
    TensorProduct.lift.tmul, basisAlgA, toModelA_fromModelA, LinearEquiv.apply_symm_apply]
  rw [Finset.sum_eq_single j]
  · simp
  · intro k _ hkj; simp [Pi.single_eq_of_ne (Ne.symm hkj)]
  · intro hj; exact absurd (Finset.mem_univ j) hj

lemma fromComp_toComp (m : ℕ) (x : TensorProduct ℚ AlgA (Triples m → ℚ)) :
    fromComp m (toComp m x) = x := by
  refine TensorProduct.induction_on x ?_ ?_ ?_
  · simp
  · intro a φ
    have ha : a = ∑ k : Fin 8, modelAToFun (toModelA a) k • basisAlgA k := by
      apply equivModelA.injective
      change toModelA a = toModelA _
      simp only [map_sum, map_smul, basisAlgA, toModelA_fromModelA]
      apply modelAToFun.injective
      funext j
      simp only [map_sum, map_smul, Finset.sum_apply, Pi.smul_apply, smul_eq_mul,
        LinearEquiv.apply_symm_apply]
      rw [Finset.sum_eq_single j]
      · simp
      · intro k _ hkj; simp [Pi.single_eq_of_ne (Ne.symm hkj)]
      · intro hj; exact absurd (Finset.mem_univ j) hj
    simp only [fromComp, toComp, LinearMap.coe_mk, AddHom.coe_mk, TensorProduct.lift.tmul]
    conv_rhs => rw [ha]
    rw [TensorProduct.sum_tmul]
    refine Finset.sum_congr rfl fun k _ => ?_
    rw [TensorProduct.smul_tmul]
    rfl
  · intro x₁ x₂ h₁ h₂
    rw [map_add, map_add, h₁, h₂]

def diffComp (m : ℕ) (F : Fin 8 → Triples (m + 1) → ℚ) : Fin 8 → Triples m → ℚ
  | ⟨0, _⟩ => 0
  | ⟨1, _⟩ => lx m (F 0)
  | ⟨2, _⟩ => ly m (F 0)
  | ⟨3, _⟩ => lz m (F 0)
  | ⟨4, _⟩ => ly m (F 1) - lx m (F 2) - lz m (F 3)
  | ⟨5, _⟩ => lz m (F 1) - lx m (F 3)
  | ⟨6, _⟩ => lz m (F 2) - ly m (F 3)
  | ⟨7, _⟩ => lz m (F 4) - ly m (F 5) + lx m (F 6)

lemma diffComp_comp_zero (m : ℕ) (G : Fin 8 → Triples (m + 2) → ℚ) :
    diffComp m (diffComp (m + 1) G) = 0 := by
  funext k
  fin_cases k
  · rfl
  · simp [diffComp]
  · simp [diffComp]
  · simp [diffComp]
  · simp only [diffComp, Pi.zero_apply]
    rw [ly_lx_sub_lx_ly, sub_self]
  · simp only [diffComp, Pi.zero_apply]
    rw [lz_lx_eq_lx_lz, sub_self]
  · simp only [diffComp, Pi.zero_apply]
    rw [lz_ly_eq_ly_lz, sub_self]
  · simp only [diffComp, Pi.zero_apply, map_sub]
    have h1 := lz_ly_eq_ly_lz m (G 1)
    have h2 := lz_lx_eq_lx_lz m (G 2)
    have h3 := ly_lx_sub_lx_ly m (G 3)
    funext t
    have h1t := congrFun h1 t
    have h2t := congrFun h2 t
    have h3t := congrFun h3 t
    simp only [Pi.sub_apply, Pi.add_apply, Pi.zero_apply] at h1t h2t h3t ⊢
    linarith

lemma exact_diffComp (m : ℕ) (F : Fin 8 → Triples (m + 1) → ℚ)
    (hF : diffComp m F = 0) :
    ∃ G : Fin 8 → Triples (m + 2) → ℚ, diffComp (m + 1) G = F := by
  have h1 : lx m (F 0) = 0 := congrFun hF 1
  have h2 : ly m (F 0) = 0 := congrFun hF 2
  have h3 : lz m (F 0) = 0 := congrFun hF 3
  have h4 : ly m (F 1) - lx m (F 2) - lz m (F 3) = 0 := congrFun hF 4
  have h5 : lz m (F 1) - lx m (F 3) = 0 := congrFun hF 5
  have h6 : lz m (F 2) - ly m (F 3) = 0 := congrFun hF 6
  have h7 : lz m (F 4) - ly m (F 5) + lx m (F 6) = 0 := congrFun hF 7
  have hF0 : F 0 = 0 := exact_deg0 m (F 0) h1 h2 h3
  obtain ⟨g0, hg0x, hg0y, hg0z⟩ := exact_deg1 m (F 1) (F 2) (F 3) h4 h5 h6
  obtain ⟨g1, g2, g3, hg4, hg5, hg6⟩ := exact_deg2 m (F 4) (F 5) (F 6) h7
  obtain ⟨g4, g5, g6, hg7⟩ := exact_deg3 m (F 7)
  let G : Fin 8 → Triples (m + 2) → ℚ := fun k => match k with
    | ⟨0, _⟩ => g0 | ⟨1, _⟩ => g1 | ⟨2, _⟩ => g2 | ⟨3, _⟩ => g3
    | ⟨4, _⟩ => g4 | ⟨5, _⟩ => g5 | ⟨6, _⟩ => g6 | ⟨7, _⟩ => 0
  refine ⟨G, ?_⟩
  funext k; fin_cases k
  · exact hF0.symm
  · exact hg0x
  · exact hg0y
  · exact hg0z
  · exact hg4
  · exact hg5
  · exact hg6
  · exact hg7

lemma toComp_koszulD (i : ℕ) (x : TensorProduct ℚ AlgA (WSpace (i + 1))) :
    toComp (i + 1) (koszulD i x) = diffComp (i + 1) (toComp (i + 2) x) := by
  refine TensorProduct.induction_on x ?_ ?_ ?_
  · funext k t; fin_cases k <;> simp [diffComp, toComp]
  · intro a φ
    rw [koszulD_tmul]
    funext k t
    have hlx : ∀ q : ℚ, (lx (i + 1)) (fun s => q * φ s) t = q * (lx (i + 1) φ) t :=
      fun q => congrFun ((lx (i + 1)).map_smul q φ) t
    have hly : ∀ q : ℚ, (ly (i + 1)) (fun s => q * φ s) t = q * (ly (i + 1) φ) t :=
      fun q => congrFun ((ly (i + 1)).map_smul q φ) t
    have hlz : ∀ q : ℚ, (lz (i + 1)) (fun s => q * φ s) t = q * (lz (i + 1) φ) t :=
      fun q => congrFun ((lz (i + 1)).map_smul q φ) t
    simp only [map_add, Pi.add_apply, toComp, TensorProduct.lift.tmul, map_mul,
      toModelA_gA0, toModelA_gA1, toModelA_gA2, LinearMap.coe_mk, AddHom.coe_mk]
    fin_cases k <;> (simp [diffComp, modelAToFun, mE1, mE2, mE3, hlx, hly, hlz]; try ring)
  · intro x₁ x₂ h₁ h₂
    rw [map_add, map_add, map_add, h₁, h₂]
    funext k t
    fin_cases k <;> simp [diffComp, map_add] <;> ring

lemma modelAToFun_koszulD0 (x : TensorProduct ℚ AlgA (WSpace 0)) (k : Fin 8) :
    modelAToFun (toModelA (koszulD0 x)) k =
      diffComp 0 (toComp 1 x) k (mkT 0 0 0 rfl) := by
  refine TensorProduct.induction_on x ?_ ?_ ?_
  · fin_cases k <;> simp [diffComp, toComp]
  · intro a φ
    rw [koszulD0_tmul]
    simp only [koszulF0, LinearMap.coe_mk, AddHom.coe_mk, mul_add]
    simp only [map_add, map_mul, map_smul, toModelA_gA0, toModelA_gA1, toModelA_gA2,
      toComp, TensorProduct.lift.tmul, LinearMap.coe_mk, AddHom.coe_mk]
    fin_cases k <;>
      simp [diffComp, modelAToFun, mE1, mE2, mE3, lx_mkT, ly_mkT, lz_mkT] <;> ring
  · intro x₁ x₂ h₁ h₂
    rw [map_add, map_add, map_add, Pi.add_apply, h₁, h₂, map_add]
    fin_cases k <;> simp [diffComp, map_add] <;> ring

lemma isKoszul_algA : IsKoszulQuadAlg ℚ V3 relA := by
  refine ⟨WSpace, inferInstance, inferInstance, inferInstance, koszulD0, koszulD,
    ?_, ?_, ?_, ?_, ?_⟩
  · intro φ
    rw [koszulD0_tmul, one_mul]
    simp only [koszulF0, LinearMap.coe_mk, AddHom.coe_mk]
    refine Submodule.add_mem _ (Submodule.add_mem _ ?_ ?_) ?_
    · exact Submodule.smul_mem _ _ ⟨stdE 0, rfl⟩
    · exact Submodule.smul_mem _ _ ⟨stdE 1, rfl⟩
    · exact Submodule.smul_mem _ _ ⟨stdE 2, rfl⟩
  · apply le_antisymm
    · rintro y ⟨x, rfl⟩
      refine TensorProduct.induction_on x (by simp) ?_ ?_
      · intro a φ
        rw [koszulD0_tmul]
        change a • koszulF0 φ ∈ _
        refine Submodule.smul_mem _ a (Submodule.subset_span ?_)
        simp only [SetLike.mem_coe, koszulF0, LinearMap.coe_mk, AddHom.coe_mk]
        refine Submodule.add_mem _ (Submodule.add_mem _ ?_ ?_) ?_
        · exact Submodule.smul_mem _ _ ⟨stdE 0, rfl⟩
        · exact Submodule.smul_mem _ _ ⟨stdE 1, rfl⟩
        · exact Submodule.smul_mem _ _ ⟨stdE 2, rfl⟩
      · intro x₁ x₂ h₁ h₂; rw [map_add]; exact Submodule.add_mem _ h₁ h₂
    · rw [Submodule.span_le]
      rintro y ⟨v, rfl⟩
      let φ : WSpace 0 := fun t =>
        if t.1.2.2.val = 1 then v 0
        else if t.1.2.1.val = 1 then v 1
        else v 2
      refine ⟨(1 : AlgA) ⊗ₜ[ℚ] φ, ?_⟩
      rw [koszulD0_tmul, one_mul]
      have hv : v = v 0 • stdE 0 + v 1 • stdE 1 + v 2 • stdE 2 := by
        funext i; fin_cases i <;> simp [stdE]
      simp only [koszulF0, φ, mkT, LinearMap.coe_mk, AddHom.coe_mk, ↓reduceIte,
        show (0 : ℕ) ≠ 1 by omega, LinearMap.comp_apply, AlgHom.toLinearMap_apply]
      conv_rhs => rw [hv]
      simp [gA, mkA]
  · intro i φ
    rw [koszulD_tmul, one_mul, one_mul, one_mul]
    refine Submodule.add_mem _ (Submodule.add_mem _ ?_ ?_) ?_
    · exact ⟨⟨gA 0, ⟨stdE 0, rfl⟩⟩ ⊗ₜ[ℚ] lx (i + 1) φ, rfl⟩
    · exact ⟨⟨gA 1, ⟨stdE 1, rfl⟩⟩ ⊗ₜ[ℚ] ly (i + 1) φ, rfl⟩
    · exact ⟨⟨gA 2, ⟨stdE 2, rfl⟩⟩ ⊗ₜ[ℚ] lz (i + 1) φ, rfl⟩
  · ext x
    simp only [LinearMap.mem_range, LinearMap.mem_ker]
    constructor
    · rintro ⟨y, rfl⟩
      apply equivModelA.injective
      apply modelAToFun.injective
      funext k
      rw [map_zero, map_zero, Pi.zero_apply]
      change modelAToFun (toModelA (koszulD0 (koszulD 0 y))) k = 0
      rw [modelAToFun_koszulD0, toComp_koszulD, diffComp_comp_zero]
      rfl
    · intro hx
      have hdiff : diffComp 0 (toComp 1 x) = 0 := by
        funext k t
        have ht : t = mkT 0 0 0 rfl := by
          rcases t with ⟨⟨⟨a, ha⟩, ⟨b, hb⟩, ⟨c, hc⟩⟩, hsum⟩
          dsimp only at hsum
          exact mkT_eq hsum rfl (by omega) (by omega) (by omega)
        rw [ht, ← modelAToFun_koszulD0, hx, map_zero, map_zero]
        rfl
      obtain ⟨G, hG⟩ := exact_diffComp 0 (toComp 1 x) hdiff
      refine ⟨fromComp 2 G, ?_⟩
      rw [← fromComp_toComp 1 (koszulD 0 (fromComp 2 G)), ← fromComp_toComp 1 x]
      congr 1
      rw [toComp_koszulD, toComp_fromComp, hG]
  · intro i
    ext x
    simp only [LinearMap.mem_range, LinearMap.mem_ker]
    constructor
    · rintro ⟨y, rfl⟩
      rw [← fromComp_toComp (i + 1) (koszulD i (koszulD (i + 1) y))]
      rw [toComp_koszulD, toComp_koszulD, diffComp_comp_zero, map_zero]
    · intro hx
      have hdiff : diffComp (i + 1) (toComp (i + 2) x) = 0 := by
        rw [← toComp_koszulD, hx, map_zero]
      obtain ⟨G, hG⟩ := exact_diffComp (i + 1) (toComp (i + 2) x) hdiff
      refine ⟨fromComp (i + 3) G, ?_⟩
      rw [← fromComp_toComp (i + 2) (koszulD (i + 1) (fromComp (i + 3) G)),
          ← fromComp_toComp (i + 2) x]
      congr 1
      rw [toComp_koszulD, toComp_fromComp, hG]

/-! ### Part 2: Non-free finitely generated projective module over `AlgB = A^!` -/

def coord (i : Fin 3) : Module.Dual ℚ V3 := LinearMap.proj i

lemma dual_eq_sum (f : Module.Dual ℚ V3) :
    f = f (stdE 0) • coord 0 + f (stdE 1) • coord 1 + f (stdE 2) • coord 2 := by
  apply LinearMap.ext; intro v
  have hv : v = v 0 • stdE 0 + v 1 • stdE 1 + v 2 • stdE 2 := by
    funext i; fin_cases i <;> simp [stdE]
  conv_lhs => rw [hv]
  simp [coord, stdE, map_add, map_smul, mul_comm]

lemma mem_quadDualRel_iff (ω : TensorProduct ℚ (Module.Dual ℚ V3) (Module.Dual ℚ V3)) :
    ω ∈ quadDualRel ℚ V3 relA ↔
      ∀ r ∈ relA, TensorProduct.dualDistrib ℚ V3 V3 ω r = 0 := by
  simp only [quadDualRel, LinearMap.mem_ker, LinearMap.comp_apply, LinearMap.lcomp_apply,
    LinearMap.ext_iff, LinearMap.zero_apply, Submodule.coe_subtype, Subtype.forall]

lemma dual_tensor_expand (ω : TensorProduct ℚ (Module.Dual ℚ V3) (Module.Dual ℚ V3)) :
    ω = ∑ i : Fin 3, ∑ j : Fin 3,
      (TensorProduct.dualDistrib ℚ V3 V3 ω (stdE i ⊗ₜ[ℚ] stdE j)) •
        (coord i ⊗ₜ[ℚ] coord j) := by
  refine TensorProduct.induction_on ω ?_ ?_ ?_
  · simp
  · intro f g
    conv_lhs => rw [dual_eq_sum f, dual_eq_sum g]
    simp only [Fin.sum_univ_three, TensorProduct.dualDistrib_apply,
      TensorProduct.add_tmul, TensorProduct.tmul_add,
      TensorProduct.smul_tmul, TensorProduct.tmul_smul, smul_add]
    module
  · intro x y hx hy
    conv_lhs => rw [hx, hy]
    simp only [map_add, LinearMap.add_apply, add_smul, Finset.sum_add_distrib]

def relB1 : TensorProduct ℚ (Module.Dual ℚ V3) (Module.Dual ℚ V3) :=
  coord 0 ⊗ₜ[ℚ] coord 1 - coord 1 ⊗ₜ[ℚ] coord 0 - coord 2 ⊗ₜ[ℚ] coord 2
def relB2 : TensorProduct ℚ (Module.Dual ℚ V3) (Module.Dual ℚ V3) :=
  coord 0 ⊗ₜ[ℚ] coord 2 - coord 2 ⊗ₜ[ℚ] coord 0
def relB3 : TensorProduct ℚ (Module.Dual ℚ V3) (Module.Dual ℚ V3) :=
  coord 1 ⊗ₜ[ℚ] coord 2 - coord 2 ⊗ₜ[ℚ] coord 1

lemma relB1_mem : relB1 ∈ quadDualRel ℚ V3 relA := by
  rw [mem_quadDualRel_iff]
  intro r hr
  refine Submodule.span_induction ?_ ?_ ?_ ?_ hr
  · intro s hs
    simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at hs
    rcases hs with rfl | rfl | rfl | rfl | rfl | rfl <;>
      simp [relB1, map_add, map_sub, TensorProduct.dualDistrib_apply, coord, stdE]
  · simp
  · intro a b _ _ ha hb; simp [ha, hb]
  · intro q a _ ha; simp [ha]

lemma relB2_mem : relB2 ∈ quadDualRel ℚ V3 relA := by
  rw [mem_quadDualRel_iff]
  intro r hr
  refine Submodule.span_induction ?_ ?_ ?_ ?_ hr
  · intro s hs
    simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at hs
    rcases hs with rfl | rfl | rfl | rfl | rfl | rfl <;>
      simp [relB2, map_add, map_sub, TensorProduct.dualDistrib_apply, coord, stdE]
  · simp
  · intro a b _ _ ha hb; simp [ha, hb]
  · intro q a _ ha; simp [ha]

lemma relB3_mem : relB3 ∈ quadDualRel ℚ V3 relA := by
  rw [mem_quadDualRel_iff]
  intro r hr
  refine Submodule.span_induction ?_ ?_ ?_ ?_ hr
  · intro s hs
    simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at hs
    rcases hs with rfl | rfl | rfl | rfl | rfl | rfl <;>
      simp [relB3, map_add, map_sub, TensorProduct.dualDistrib_apply, coord, stdE]
  · simp
  · intro a b _ _ ha hb; simp [ha, hb]
  · intro q a _ ha; simp [ha]

lemma quadDualRel_eq_lincomb (ω : TensorProduct ℚ (Module.Dual ℚ V3) (Module.Dual ℚ V3))
    (hω : ω ∈ quadDualRel ℚ V3 relA) :
    let c := fun i j => TensorProduct.dualDistrib ℚ V3 V3 ω (stdE i ⊗ₜ[ℚ] stdE j)
    ω = c 0 1 • relB1 + c 0 2 • relB2 + c 1 2 • relB3 := by
  intro c
  rw [mem_quadDualRel_iff] at hω
  have h00 : c 0 0 = 0 := hω _ (Submodule.subset_span (by simp : stdE 0 ⊗ₜ[ℚ] stdE 0 ∈ _))
  have h11 : c 1 1 = 0 := hω _ (Submodule.subset_span (by simp : stdE 1 ⊗ₜ[ℚ] stdE 1 ∈ _))
  have h01 : c 0 1 + c 1 0 = 0 := by
    have := hω _ (Submodule.subset_span (by simp : stdE 0 ⊗ₜ[ℚ] stdE 1 + stdE 1 ⊗ₜ[ℚ] stdE 0 ∈ _))
    simpa [c, map_add] using this
  have h02 : c 0 2 + c 2 0 = 0 := by
    have := hω _ (Submodule.subset_span (by simp : stdE 0 ⊗ₜ[ℚ] stdE 2 + stdE 2 ⊗ₜ[ℚ] stdE 0 ∈ _))
    simpa [c, map_add] using this
  have h12 : c 1 2 + c 2 1 = 0 := by
    have := hω _ (Submodule.subset_span (by simp : stdE 1 ⊗ₜ[ℚ] stdE 2 + stdE 2 ⊗ₜ[ℚ] stdE 1 ∈ _))
    simpa [c, map_add] using this
  have h22 : c 2 2 + c 0 1 = 0 := by
    have := hω _ (Submodule.subset_span (by simp : stdE 2 ⊗ₜ[ℚ] stdE 2 + stdE 0 ⊗ₜ[ℚ] stdE 1 ∈ _))
    simpa [c, map_add] using this
  have hc10 : c 1 0 = -c 0 1 := by linarith
  have hc20 : c 2 0 = -c 0 2 := by linarith
  have hc21 : c 2 1 = -c 1 2 := by linarith
  have hc22 : c 2 2 = -c 0 1 := by linarith
  conv_lhs => rw [dual_tensor_expand ω]
  simp only [Fin.sum_univ_three, c, h00, h11, hc10, hc20, hc21, hc22, zero_smul,
    relB1, relB2, relB3, smul_sub]
  module

def mkB : TensorAlgebra ℚ (Module.Dual ℚ V3) →ₐ[ℚ] AlgB :=
  RingQuot.mkAlgHom ℚ (quadRel ℚ (Module.Dual ℚ V3) (quadDualRel ℚ V3 relA))

def bX : AlgB := mkB (TensorAlgebra.ι ℚ (coord 0))
def bY : AlgB := mkB (TensorAlgebra.ι ℚ (coord 1))
def bZ : AlgB := mkB (TensorAlgebra.ι ℚ (coord 2))

lemma mkB_quadEmb_eq_zero {ω : TensorProduct ℚ (Module.Dual ℚ V3) (Module.Dual ℚ V3)}
    (hω : ω ∈ quadDualRel ℚ V3 relA) :
    mkB (quadEmb ℚ (Module.Dual ℚ V3) ω) = 0 := by
  have hrel : quadRel ℚ (Module.Dual ℚ V3) (quadDualRel ℚ V3 relA)
      (quadEmb ℚ (Module.Dual ℚ V3) ω) 0 := ⟨⟨ω, hω, rfl⟩, rfl⟩
  simpa [mkB] using RingQuot.mkAlgHom_rel ℚ hrel

lemma bX_bY_comm : bX * bY - bY * bX = bZ * bZ := by
  have h := mkB_quadEmb_eq_zero relB1_mem
  simp only [relB1, map_sub, quadEmb, TensorProduct.lift.tmul, LinearMap.compl₂_apply,
    LinearMap.comp_apply, LinearMap.mul_apply', map_mul] at h
  exact sub_eq_zero.mp h

lemma bX_bZ_comm : bX * bZ = bZ * bX := by
  have h := mkB_quadEmb_eq_zero relB2_mem
  simp only [relB2, map_sub, quadEmb, TensorProduct.lift.tmul, LinearMap.compl₂_apply,
    LinearMap.comp_apply, LinearMap.mul_apply', map_mul] at h
  exact sub_eq_zero.mp h

lemma bY_bZ_comm : bY * bZ = bZ * bY := by
  have h := mkB_quadEmb_eq_zero relB3_mem
  simp only [relB3, map_sub, quadEmb, TensorProduct.lift.tmul, LinearMap.compl₂_apply,
    LinearMap.comp_apply, LinearMap.mul_apply', map_mul] at h
  exact sub_eq_zero.mp h

def liftAlgB {S : Type*} [Ring S] [Algebra ℚ S] (sx sy sz : S)
    (hxy : sx * sy - sy * sx = sz * sz) (hxz : sx * sz = sz * sx) (hyz : sy * sz = sz * sy) :
    AlgB →ₐ[ℚ] S :=
  let φ : Module.Dual ℚ V3 →ₗ[ℚ] S :=
    { toFun := fun f => f (stdE 0) • sx + f (stdE 1) • sy + f (stdE 2) • sz
      map_add' := fun f g => by simp only [LinearMap.add_apply, add_smul]; abel
      map_smul' := fun q f => by
        simp only [LinearMap.smul_apply, smul_eq_mul, smul_add, mul_smul, RingHom.id_apply] }
  RingQuot.liftAlgHom ℚ
    ⟨TensorAlgebra.lift ℚ φ, by
      intro x y hxy'
      rcases hxy' with ⟨⟨ω, hω, rfl⟩, rfl⟩
      rw [map_zero, quadDualRel_eq_lincomb ω hω]
      have hφ0 : φ (coord 0) = sx := by simp [φ, coord, stdE]
      have hφ1 : φ (coord 1) = sy := by simp [φ, coord, stdE]
      have hφ2 : φ (coord 2) = sz := by simp [φ, coord, stdE]
      simp only [map_add, map_smul, map_sub, relB1, relB2, relB3, quadEmb,
        TensorProduct.lift.tmul, LinearMap.compl₂_apply, LinearMap.comp_apply,
        LinearMap.mul_apply', map_mul, TensorAlgebra.lift_ι_apply, hφ0, hφ1, hφ2]
      rw [hxy, hxz, hyz, sub_self, sub_self, sub_self, smul_zero, smul_zero, smul_zero,
        add_zero, add_zero]⟩

lemma liftAlgB_bX {S : Type*} [Ring S] [Algebra ℚ S] (sx sy sz : S)
    (hxy : sx * sy - sy * sx = sz * sz) (hxz : sx * sz = sz * sx) (hyz : sy * sz = sz * sy) :
    liftAlgB sx sy sz hxy hxz hyz bX = sx := by
  simp [liftAlgB, bX, mkB, coord, stdE]

lemma liftAlgB_bY {S : Type*} [Ring S] [Algebra ℚ S] (sx sy sz : S)
    (hxy : sx * sy - sy * sx = sz * sz) (hxz : sx * sz = sz * sx) (hyz : sy * sz = sz * sy) :
    liftAlgB sx sy sz hxy hxz hyz bY = sy := by
  simp [liftAlgB, bY, mkB, coord, stdE]

lemma liftAlgB_bZ {S : Type*} [Ring S] [Algebra ℚ S] (sx sy sz : S)
    (hxy : sx * sy - sy * sx = sz * sz) (hxz : sx * sz = sz * sx) (hyz : sy * sz = sz * sy) :
    liftAlgB sx sy sz hxy hxz hyz bZ = sz := by
  simp [liftAlgB, bZ, mkB, coord, stdE]

def augB : AlgB →ₐ[ℚ] ℚ :=
  liftAlgB (0 : ℚ) 0 0 (by ring) rfl rfl

def bW : AlgB := bZ * (1 - bX)
def bU1 : AlgB := 1 - bW
def bU2 : AlgB := bZ * bY
def bV1 : AlgB := 1 + bW + bW ^ 2 + bW ^ 3 - (1 - bX) ^ 4 * bU2
def bV2 : AlgB := (1 - bX) ^ 4 * bU1

lemma bZ_comm_one_sub_bX : bZ * (1 - bX) = (1 - bX) * bZ := by
  rw [mul_sub, sub_mul, mul_one, one_mul, bX_bZ_comm]

lemma bZ_pow_comm (n : ℕ) : bZ ^ n * (1 - bX) = (1 - bX) * bZ ^ n := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [pow_succ, mul_assoc, bZ_comm_one_sub_bX, ← mul_assoc, ih, mul_assoc]

lemma bW_pow4 : bW ^ 4 = (1 - bX) ^ 4 * bZ ^ 4 := by
  have h1 : ∀ n : ℕ, bW ^ n = (1 - bX) ^ n * bZ ^ n := by
    intro n
    induction n with
    | zero => simp
    | succ n ih =>
      rw [pow_succ, ih, bW, bZ_comm_one_sub_bX, mul_assoc, ← mul_assoc (bZ ^ n),
        bZ_pow_comm n, mul_assoc, ← pow_succ, ← mul_assoc, ← pow_succ]
  exact h1 4

lemma bU1_bU2_comm : bU1 * bU2 - bU2 * bU1 = bZ ^ 4 := by
  have hz_xy : bZ * (bZ * bY) = bZ * bY * bZ := by
    rw [mul_assoc bZ bY bZ, ← bY_bZ_comm, ← mul_assoc]
  have h1 : (bZ * bX) * (bZ * bY) = bZ * (bX * bY) * bZ := by
    calc (bZ * bX) * (bZ * bY) = bZ * ((bX * bZ) * bY) := by simp only [mul_assoc]
      _ = bZ * (bZ * bX * bY) := by rw [bX_bZ_comm]
      _ = bZ * (bX * (bZ * bY)) := by rw [← bX_bZ_comm]; simp only [mul_assoc]
      _ = bZ * (bX * (bY * bZ)) := by rw [bY_bZ_comm]
      _ = bZ * (bX * bY) * bZ := by simp only [mul_assoc]
  have h2 : (bZ * bY) * (bZ * bX) = bZ * (bY * bX) * bZ := by
    calc (bZ * bY) * (bZ * bX) = bZ * ((bY * bZ) * bX) := by simp only [mul_assoc]
      _ = bZ * (bZ * bY * bX) := by rw [bY_bZ_comm]
      _ = bZ * (bY * (bZ * bX)) := by rw [← bY_bZ_comm]; simp only [mul_assoc]
      _ = bZ * (bY * (bX * bZ)) := by rw [bX_bZ_comm]
      _ = bZ * (bY * bX) * bZ := by simp only [mul_assoc]
  have h3 : bU1 * bU2 - bU2 * bU1 = (bZ * bX) * (bZ * bY) - (bZ * bY) * (bZ * bX) := by
    simp only [bU1, bU2, bW, mul_sub, sub_mul, one_mul, mul_one]
    rw [hz_xy]
    abel
  rw [h3, h1, h2, ← sub_mul, ← mul_sub, bX_bY_comm]
  simp only [pow_succ, pow_zero, one_mul, mul_assoc]

lemma bV1_bU1_add_bV2_bU2 : bV1 * bU1 + bV2 * bU2 = 1 := by
  have hgeom : (1 + bW + bW ^ 2 + bW ^ 3) * (1 - bW) = 1 - bW ^ 4 := by
    simp only [mul_sub, add_mul, mul_one, one_mul]
    have h2 : bW * bW = bW ^ 2 := (sq bW).symm
    have h3 : bW ^ 2 * bW = bW ^ 3 := (pow_succ bW 2).symm
    have h4 : bW ^ 3 * bW = bW ^ 4 := (pow_succ bW 3).symm
    rw [h2, h3, h4]
    abel
  have hu1 : bU1 = 1 - bW := rfl
  calc bV1 * bU1 + bV2 * bU2
      = (1 + bW + bW ^ 2 + bW ^ 3) * (1 - bW) - (1 - bX) ^ 4 * bU2 * bU1 +
          (1 - bX) ^ 4 * bU1 * bU2 := by
        simp only [bV1, bV2, sub_mul]; rw [← hu1]
    _ = 1 - (1 - bX) ^ 4 * bZ ^ 4 + (1 - bX) ^ 4 * (bU1 * bU2 - bU2 * bU1) := by
        rw [hgeom, bW_pow4, mul_assoc ((1 - bX) ^ 4) bU2 bU1, mul_assoc ((1 - bX) ^ 4) bU1 bU2,
          mul_sub]
        abel
    _ = 1 := by rw [bU1_bU2_comm, sub_add_cancel]

def phiMap : (AlgB × AlgB) →ₗ[AlgB] AlgB where
  toFun p := p.1 * bU1 + p.2 * bU2
  map_add' p q := by simp only [Prod.fst_add, Prod.snd_add, add_mul]; abel
  map_smul' r p := by
    simp only [Prod.smul_fst, Prod.smul_snd, smul_eq_mul, mul_add, mul_assoc, RingHom.id_apply]

def secMap : AlgB →ₗ[AlgB] (AlgB × AlgB) where
  toFun h := (h * bV1, h * bV2)
  map_add' h₁ h₂ := by ext <;> simp [add_mul]
  map_smul' r h := by ext <;> simp [mul_assoc]

lemma phiMap_secMap (h : AlgB) : phiMap (secMap h) = h := by
  simp only [phiMap, secMap, LinearMap.coe_mk, AddHom.coe_mk, mul_assoc, ← mul_add,
    bV1_bU1_add_bV2_bU2, mul_one]

abbrev ModP : Type := LinearMap.ker phiMap

def projP : (AlgB × AlgB) →ₗ[AlgB] ModP where
  toFun q := ⟨q - secMap (phiMap q), by
    rw [LinearMap.mem_ker, map_sub, phiMap_secMap, sub_self]⟩
  map_add' q₁ q₂ := by
    apply Subtype.ext; simp only [map_add, Submodule.coe_add]; abel
  map_smul' r q := by
    apply Subtype.ext; simp only [map_smul, Submodule.coe_smul_of_tower, smul_sub, RingHom.id_apply]

lemma projP_subtype (p : ModP) : projP p.1 = p := by
  apply Subtype.ext
  have hp : phiMap p.1 = 0 := p.2
  simp [projP, hp]

def equivPB : (ModP × AlgB) ≃ₗ[AlgB] (AlgB × AlgB) where
  toFun x := x.1.1 + secMap x.2
  invFun q := (projP q, phiMap q)
  left_inv x := by
    rcases x with ⟨p, h⟩
    have hp : phiMap p.1 = 0 := p.2
    apply Prod.ext
    · apply Subtype.ext; simp [projP, map_add, hp, phiMap_secMap]
    · simp [map_add, hp, phiMap_secMap]
  right_inv q := by simp [projP]
  map_add' x y := by
    simp only [Prod.fst_add, Prod.snd_add, Submodule.coe_add, map_add]; abel
  map_smul' r x := by
    simp only [Prod.smul_fst, Prod.smul_snd, Submodule.coe_smul_of_tower, map_smul, smul_add,
      RingHom.id_apply]

lemma finite_modP : Module.Finite AlgB ModP := by
  have hsurj : Function.Surjective projP := fun p => ⟨p.1, projP_subtype p⟩
  exact Module.Finite.of_surjective projP hsurj

lemma projective_modP : Module.Projective AlgB ModP :=
  Module.Projective.of_split (LinearMap.ker phiMap).subtype projP
    (by apply LinearMap.ext; intro p; exact projP_subtype p)

/-! ### Step 2E: `ModP` cannot be free over `AlgB` -/

structure QAug where
  val : ℚ

instance : Zero QAug := ⟨⟨0⟩⟩
instance : Add QAug := ⟨fun a b => ⟨a.val + b.val⟩⟩
instance : Neg QAug := ⟨fun a => ⟨-a.val⟩⟩
instance : Sub QAug := ⟨fun a b => ⟨a.val - b.val⟩⟩
instance : SMul ℚ QAug := ⟨fun q a => ⟨q * a.val⟩⟩
instance : SMul AlgB QAug := ⟨fun r a => ⟨augB r * a.val⟩⟩

@[simp] lemma qaug_zero_val : (0 : QAug).val = 0 := rfl
@[simp] lemma qaug_add_val (a b : QAug) : (a + b).val = a.val + b.val := rfl
@[simp] lemma qaug_neg_val (a : QAug) : (-a).val = -a.val := rfl
@[simp] lemma qaug_sub_val (a b : QAug) : (a - b).val = a.val - b.val := rfl
@[simp] lemma qaug_qsmul_val (q : ℚ) (a : QAug) : (q • a).val = q * a.val := rfl
@[simp] lemma qaug_bsmul_val (r : AlgB) (a : QAug) : (r • a).val = augB r * a.val := rfl

lemma QAug.ext_val {a b : QAug} (h : a.val = b.val) : a = b := by
  cases a; cases b; cases h; rfl

instance : AddCommGroup QAug where
  add_assoc a b c := QAug.ext_val (add_assoc _ _ _)
  zero_add a := QAug.ext_val (zero_add _)
  add_zero a := QAug.ext_val (add_zero _)
  add_comm a b := QAug.ext_val (add_comm _ _)
  neg_add_cancel a := QAug.ext_val (neg_add_cancel _)
  sub_eq_add_neg a b := QAug.ext_val (sub_eq_add_neg _ _)
  nsmul := nsmulRec
  zsmul := zsmulRec

instance : Module ℚ QAug where
  one_smul _ := QAug.ext_val (one_mul _)
  mul_smul _ _ _ := QAug.ext_val (mul_assoc _ _ _)
  smul_zero _ := QAug.ext_val (mul_zero _)
  smul_add _ _ _ := QAug.ext_val (mul_add _ _ _)
  add_smul _ _ _ := QAug.ext_val (add_mul _ _ _)
  zero_smul _ := QAug.ext_val (zero_mul _)

instance : Module AlgB QAug where
  one_smul _ := QAug.ext_val (by simp)
  mul_smul _ _ _ := QAug.ext_val (by simp [map_mul, mul_assoc])
  smul_zero _ := QAug.ext_val (by simp)
  smul_add _ _ _ := QAug.ext_val (by simp [mul_add])
  add_smul _ _ _ := QAug.ext_val (by simp [map_add, add_mul])
  zero_smul _ := QAug.ext_val (by simp)

instance : SMulCommClass AlgB ℚ QAug where
  smul_comm _ _ _ := QAug.ext_val (by simp; ring)

def homAlgBQAug : (AlgB →ₗ[AlgB] QAug) ≃ₗ[ℚ] ℚ where
  toFun f := (f 1).val
  invFun q :=
    { toFun := fun r => ⟨augB r * q⟩
      map_add' := fun r s => QAug.ext_val (by simp [map_add, add_mul])
      map_smul' := fun r s => QAug.ext_val (by simp [map_mul, mul_assoc]) }
  left_inv f := by
    apply LinearMap.ext; intro r
    apply QAug.ext_val
    have h := f.map_smul r (1 : AlgB)
    have h1 := congrArg QAug.val h
    simp only [smul_eq_mul, mul_one, qaug_bsmul_val] at h1
    exact h1.symm
  right_inv q := by simp
  map_add' _ _ := rfl
  map_smul' _ _ := rfl

lemma sum_qaug_val {α : Type*} [DecidableEq α] (s : Finset α) (F : α → QAug) :
    (∑ i ∈ s, F i).val = ∑ i ∈ s, (F i).val := by
  induction s using Finset.induction_on with
  | empty => rfl
  | insert a s ha ih =>
    rw [Finset.sum_insert ha, Finset.sum_insert ha, qaug_add_val, ih]

lemma cyclic_of_free_modP (hfree : Module.Free AlgB ModP) :
    ∃ p₀ : ModP, ∀ p : ModP, ∃ c : AlgB, p = c • p₀ := by
  classical
  let ι := Module.Free.ChooseBasisIndex AlgB ModP
  let b : Module.Basis ι AlgB ModP := Module.Free.chooseBasis AlgB ModP
  let invHom (g : ι → ℚ) : ModP →ₗ[AlgB] QAug :=
    { toFun := fun p => ⟨(b.repr p).sum fun i r => augB r * g i⟩
      map_add' := fun p₁ p₂ => QAug.ext_val (by
        change ((b.repr (p₁ + p₂)).sum fun i r => augB r * g i) =
          ((b.repr p₁).sum fun i r => augB r * g i) + ((b.repr p₂).sum fun i r => augB r * g i)
        rw [map_add, Finsupp.sum_add_index' (fun _ => by simp)
          (fun _ _ _ => by simp [map_add, add_mul])])
      map_smul' := fun r p => QAug.ext_val (by
        change ((b.repr (r • p)).sum fun i s => augB s * g i) =
          augB r * ((b.repr p).sum fun i s => augB s * g i)
        rw [map_smul, Finsupp.sum_smul_index' (by intro i; simp), Finsupp.sum, Finsupp.sum,
          Finset.mul_sum]
        refine Finset.sum_congr rfl fun i _ => ?_
        simp [map_mul, mul_assoc]) }
  let eHom : (ModP →ₗ[AlgB] QAug) ≃ₗ[ℚ] (ι → ℚ) :=
    { toFun := fun f i => (f (b i)).val
      invFun := invHom
      left_inv := fun f => by
        apply LinearMap.ext; intro p
        apply QAug.ext_val
        have hp : ((b.repr p).sum fun i r => r • b i) = p := b.linearCombination_repr p
        change ((b.repr p).sum fun i r => augB r * (f (b i)).val) = (f p).val
        conv_rhs => rw [← hp]
        rw [map_finsuppSum, Finsupp.sum, Finsupp.sum, sum_qaug_val]
        refine Finset.sum_congr rfl fun i _ => ?_
        rw [f.map_smul, qaug_bsmul_val]
      right_inv := fun g => by
        funext i
        change ((b.repr (b i)).sum fun j r => augB r * g j) = g i
        rw [b.repr_self, Finsupp.sum_single_index (by simp), map_one, one_mul]
      map_add' := fun _ _ => rfl
      map_smul' := fun _ _ => rfl }
  let eProdHom : ((ModP × AlgB) →ₗ[AlgB] QAug) ≃ₗ[ℚ]
      ((ModP →ₗ[AlgB] QAug) × (AlgB →ₗ[AlgB] QAug)) :=
    { toFun := fun f =>
        (f.comp (LinearMap.inl AlgB ModP AlgB), f.comp (LinearMap.inr AlgB ModP AlgB))
      invFun := fun fg => fg.1.coprod fg.2
      left_inv := fun f => by
        apply LinearMap.ext; rintro ⟨p, r⟩
        change f (p, 0) + f (0, r) = f (p, r)
        rw [← map_add]; simp
      right_inv := fun fg => by
        apply Prod.ext <;> (apply LinearMap.ext; intro x; simp)
      map_add' := fun _ _ => rfl
      map_smul' := fun _ _ => rfl }
  let eProdHom2 : ((AlgB × AlgB) →ₗ[AlgB] QAug) ≃ₗ[ℚ]
      ((AlgB →ₗ[AlgB] QAug) × (AlgB →ₗ[AlgB] QAug)) :=
    { toFun := fun f =>
        (f.comp (LinearMap.inl AlgB AlgB AlgB), f.comp (LinearMap.inr AlgB AlgB AlgB))
      invFun := fun fg => fg.1.coprod fg.2
      left_inv := fun f => by
        apply LinearMap.ext; rintro ⟨p, r⟩
        change f (p, 0) + f (0, r) = f (p, r)
        rw [← map_add]; simp
      right_inv := fun fg => by
        apply Prod.ext <;> (apply LinearMap.ext; intro x; simp)
      map_add' := fun _ _ => rfl
      map_smul' := fun _ _ => rfl }
  let eEquivHom : ((AlgB × AlgB) →ₗ[AlgB] QAug) ≃ₗ[ℚ] ((ModP × AlgB) →ₗ[AlgB] QAug) :=
    { toFun := fun f => f.comp equivPB.toLinearMap
      invFun := fun f => f.comp equivPB.symm.toLinearMap
      left_inv := fun f => by apply LinearMap.ext; intro x; simp
      right_inv := fun f => by apply LinearMap.ext; intro x; simp
      map_add' := fun _ _ => rfl
      map_smul' := fun _ _ => rfl }
  let eFin : ((ι → ℚ) × ℚ) ≃ₗ[ℚ] (ℚ × ℚ) :=
    (eHom.symm.prodCongr homAlgBQAug.symm).trans
      (eProdHom.symm.trans (eEquivHom.symm.trans
        (eProdHom2.trans (homAlgBQAug.prodCongr homAlgBQAug))))
  -- Elementary proof that `ι` has a unique element from `eFin : ((ι → ℚ) × ℚ) ≃ₗ[ℚ] (ℚ × ℚ)`.
  have huniq : ∀ i₁ i₂ : ι, i₁ = i₂ := by
    intro i₁ i₂
    by_contra hne
    let v₁ : ℚ × ℚ := eFin (Pi.single i₁ 1, 0)
    let v₂ : ℚ × ℚ := eFin (Pi.single i₂ 1, 0)
    let v₃ : ℚ × ℚ := eFin (0, 1)
    have hdep : ∃ a₁ a₂ a₃ : ℚ, (a₁ ≠ 0 ∨ a₂ ≠ 0 ∨ a₃ ≠ 0) ∧ a₁ • v₁ + a₂ • v₂ + a₃ • v₃ = 0 := by
      let d12 := v₁.1 * v₂.2 - v₁.2 * v₂.1
      by_cases hd : d12 = 0
      · by_cases h1 : v₁ = 0
        · exact ⟨1, 0, 0, Or.inl one_ne_zero, by simp [h1]⟩
        · by_cases hx : v₁.1 ≠ 0
          · refine ⟨v₂.1, -v₁.1, 0, Or.inr (Or.inl (neg_ne_zero.mpr hx)), ?_⟩
            apply Prod.ext <;> dsimp [d12] at hd ⊢
            · ring
            · have : v₂.1 * v₁.2 - v₁.1 * v₂.2 = -d12 := by dsimp [d12]; ring
              linarith
          · have hx0 : v₁.1 = 0 := not_ne_iff.mp hx
            have hy : v₁.2 ≠ 0 := fun hy => h1 (Prod.ext hx0 hy)
            refine ⟨v₂.2, -v₁.2, 0, Or.inr (Or.inl (neg_ne_zero.mpr hy)), ?_⟩
            apply Prod.ext <;> dsimp [d12] at hd ⊢
            · rw [hx0, zero_mul, zero_sub] at hd
              have hv21 : v₂.1 = 0 := (mul_eq_zero.mp (neg_eq_zero.mp hd)).resolve_left hy
              simp [hx0, hv21]
            · ring
      · refine ⟨v₂.1 * v₃.2 - v₂.2 * v₃.1, v₃.1 * v₁.2 - v₃.2 * v₁.1, d12,
          Or.inr (Or.inr hd), ?_⟩
        apply Prod.ext <;> (dsimp [d12]; ring)
    rcases hdep with ⟨a₁, a₂, a₃, hnz, hsum⟩
    have hpre : a₁ • ((Pi.single i₁ (1 : ℚ) : ι → ℚ), (0 : ℚ)) +
                a₂ • ((Pi.single i₂ (1 : ℚ) : ι → ℚ), (0 : ℚ)) +
                a₃ • ((0 : ι → ℚ), (1 : ℚ)) = 0 := by
      apply eFin.injective
      simpa only [map_add, map_smul, map_zero, v₁, v₂, v₃] using hsum
    have ha1 : a₁ = 0 := by
      have := congrFun (congrArg Prod.fst hpre) i₁
      simpa [Pi.single_eq_same, Pi.single_eq_of_ne hne] using this
    have ha2 : a₂ = 0 := by
      have := congrFun (congrArg Prod.fst hpre) i₂
      simpa [Pi.single_eq_same, Pi.single_eq_of_ne (Ne.symm hne)] using this
    have ha3 : a₃ = 0 := by
      have := congrArg Prod.snd hpre
      simpa using this
    rcases hnz with h | h | h <;> contradiction
  have hnonempty : Nonempty ι := by
    by_contra hemp
    have hzero : ∀ f : ι → ℚ, f = 0 := fun f => funext fun i => (hemp ⟨i⟩).elim
    let w₁ := eFin.symm (1, 0)
    let w₂ := eFin.symm (0, 1)
    have hw : w₂.2 • w₁ - w₁.2 • w₂ = 0 := by
      apply Prod.ext
      · exact hzero _
      · dsimp; ring
    have him : w₂.2 • ((1 : ℚ), (0 : ℚ)) - w₁.2 • ((0 : ℚ), (1 : ℚ)) = 0 := by
      have := congrArg eFin hw
      simpa [w₁, w₂] using this
    have h1 : w₂.2 = 0 := by simpa using congrArg Prod.fst him
    have h2 : w₁.2 = 0 := by simpa using congrArg Prod.snd him
    have hw1 : w₁ = 0 := Prod.ext (hzero _) h2
    have h10 : ((1 : ℚ), (0 : ℚ)) = 0 := by
      have := congrArg eFin hw1; simp [w₁] at this
    exact one_ne_zero (congrArg Prod.fst h10)
  obtain ⟨i₀⟩ := hnonempty
  refine ⟨b i₀, fun p => ⟨b.repr p i₀, ?_⟩⟩
  have hp : ((b.repr p).sum fun i r => r • b i) = p := b.linearCombination_repr p
  conv_lhs => rw [← hp]
  rw [Finsupp.sum]
  by_cases hi₀ : i₀ ∈ (b.repr p).support
  · rw [Finset.sum_eq_single i₀]
    · intro i _ hi; exact absurd (huniq i i₀) hi
    · intro h; exact absurd hi₀ h
  · have h0 : b.repr p i₀ = 0 := Finsupp.notMem_support_iff.mp hi₀
    rw [h0, zero_smul]
    refine Finset.sum_eq_zero fun i hi => ?_
    exact absurd (huniq i i₀ ▸ hi) hi₀

/-! ### Weyl representation and differential operator `t`-degree lemma -/

abbrev WeylEnd : Type := Module.End ℚ (Polynomial ℚ)

noncomputable def opX : WeylEnd := Polynomial.derivative
noncomputable def opY : WeylEnd := LinearMap.mulLeft ℚ Polynomial.X

lemma opX_opY_comm : opX * opY - opY * opX = (1 : WeylEnd) := by
  apply LinearMap.ext; intro p
  simp only [LinearMap.sub_apply, Module.End.mul_apply, Module.End.one_apply, opX, opY,
    LinearMap.mulLeft_apply, Polynomial.derivative_mul, Polynomial.derivative_X, one_mul]
  ring

noncomputable def piWeyl : AlgB →ₐ[ℚ] WeylEnd :=
  liftAlgB opX opY 1
    (by rw [mul_one]; exact opX_opY_comm)
    (by rw [mul_one, one_mul])
    (by rw [mul_one, one_mul])

abbrev DiffOp : Type := ℕ →₀ Polynomial ℚ

noncomputable def repOp : DiffOp →ₗ[ℚ] WeylEnd where
  toFun D := D.sum fun j f => LinearMap.mulLeft ℚ f * opX ^ j
  map_add' D₁ D₂ := by
    rw [Finsupp.sum_add_index']
    · intro j; simp
    · intro j f₁ f₂
      have hmul : LinearMap.mulLeft ℚ (f₁ + f₂) =
          LinearMap.mulLeft ℚ f₁ + LinearMap.mulLeft ℚ f₂ := by
        apply LinearMap.ext; intro p; simp [add_mul]
      rw [hmul, add_mul]
  map_smul' q D := by
    simp only [RingHom.id_apply]
    rw [Finsupp.sum_smul_index' (by intro j; simp), Finsupp.smul_sum]
    refine Finset.sum_congr rfl fun j _ => ?_
    apply LinearMap.ext; intro p
    simp [Module.End.mul_apply, LinearMap.mulLeft_apply]

lemma repOp_single (j : ℕ) (f : Polynomial ℚ) :
    repOp (Finsupp.single j f) = LinearMap.mulLeft ℚ f * opX ^ j := by
  simp [repOp]

lemma opX_pow_apply_X_pow (j k : ℕ) :
    (opX ^ j) (Polynomial.X ^ k : Polynomial ℚ) =
      if j ≤ k then ((k.descFactorial j : ℕ) : Polynomial ℚ) * Polynomial.X ^ (k - j) else 0 := by
  induction j generalizing k with
  | zero =>
    simp [Nat.descFactorial_zero]
  | succ j ih =>
    rw [pow_succ', Module.End.mul_apply, ih]
    by_cases hjk : j ≤ k
    · simp only [hjk, ↓reduceIte, opX, Polynomial.derivative_mul, Polynomial.derivative_natCast,
        zero_mul, zero_add, Polynomial.derivative_X_pow]
      by_cases hjk1 : j + 1 ≤ k
      · simp only [hjk1, ↓reduceIte]
        have hsub : k - j - 1 = k - (j + 1) := by omega
        have hdesc : k.descFactorial (j + 1) = (k - j) * k.descFactorial j :=
          Nat.descFactorial_succ k j
        rw [hsub, hdesc, Nat.cast_mul, Polynomial.C_eq_natCast]
        ring
      · have hkj : k - j = 0 := by omega
        simp [hjk1, hkj]
    · have hjk1 : ¬ (j + 1 ≤ k) := by omega
      simp [hjk, hjk1, opX]

lemma repOp_apply (D : DiffOp) (p : Polynomial ℚ) :
    repOp D p = D.sum fun j f => f * (opX ^ j) p := by
  simp only [repOp, LinearMap.coe_mk, AddHom.coe_mk, Finsupp.sum, LinearMap.sum_apply,
    Module.End.mul_apply, LinearMap.mulLeft_apply]

lemma repOp_injective : Function.Injective repOp := by
  rw [injective_iff_map_eq_zero]
  intro D hD
  have hk : ∀ n : ℕ, D n = 0 := by
    intro n
    induction n using Nat.strong_induction_on with
    | h n ih =>
      have happ := LinearMap.congr_fun hD (Polynomial.X ^ n)
      rw [LinearMap.zero_apply, repOp_apply] at happ
      simp only [opX_pow_apply_X_pow] at happ
      have hsum :
          (D.sum fun j f => f * if j ≤ n then ((n.descFactorial j : ℕ) : Polynomial ℚ) *
            Polynomial.X ^ (n - j) else 0) =
          D n * ((n.factorial : ℕ) : Polynomial ℚ) := by
        rw [Finsupp.sum]
        by_cases hn : n ∈ D.support
        · rw [Finset.sum_eq_single n]
          · simp [Nat.descFactorial_self]
          · intro j hj hjn
            by_cases hle : j ≤ n
            · rw [ih j (lt_of_le_of_ne hle hjn), zero_mul]
            · simp [hle]
          · intro h; exact absurd hn h
        · have hDn : D n = 0 := Finsupp.notMem_support_iff.mp hn
          rw [hDn, zero_mul]
          refine Finset.sum_eq_zero fun j hj => ?_
          by_cases hle : j ≤ n
          · have hjn : j ≠ n := fun heq => hn (heq ▸ hj)
            rw [ih j (lt_of_le_of_ne hle hjn), zero_mul]
          · simp [hle]
      rw [hsum] at happ
      have hfac : ((n.factorial : ℕ) : Polynomial ℚ) ≠ 0 :=
        Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero n)
      exact (mul_eq_zero.mp happ).resolve_right hfac
  exact Finsupp.ext hk

noncomputable def mulXOp : DiffOp →ₗ[ℚ] DiffOp where
  toFun D := D.sum fun j f =>
    Finsupp.single j (Polynomial.derivative f) + Finsupp.single (j + 1) f
  map_add' D₁ D₂ := by
    rw [Finsupp.sum_add_index']
    · intro j; simp
    · intro j f₁ f₂; simp only [map_add, Finsupp.single_add]; abel
  map_smul' q D := by
    simp only [RingHom.id_apply]
    rw [Finsupp.sum_smul_index' (by intro j; simp), Finsupp.smul_sum]
    refine Finset.sum_congr rfl fun j _ => ?_
    simp [map_smul, Finsupp.smul_single]

lemma mulXOp_single (j : ℕ) (f : Polynomial ℚ) :
    mulXOp (Finsupp.single j f) =
      Finsupp.single j (Polynomial.derivative f) + Finsupp.single (j + 1) f := by
  simp [mulXOp]

lemma mulXOp_apply (D : DiffOp) (k : ℕ) :
    mulXOp D k = Polynomial.derivative (D k) + if 1 ≤ k then D (k - 1) else 0 := by
  refine Finsupp.induction D ?_ ?_
  · simp
  · intro j f D' _ _ ih
    rw [map_add, Finsupp.add_apply, Finsupp.add_apply, ih, mulXOp_single]
    simp only [Finsupp.add_apply, Finsupp.single_apply]
    by_cases hkj : j = k
    · subst hkj
      by_cases hk1 : 1 ≤ j
      · simp [hk1, show j ≠ j - 1 by omega]; ring
      · simp [hk1]
    · by_cases hkj1 : j + 1 = k
      · subst hkj1
        simp [show 1 ≤ j + 1 by omega]; ring
      · by_cases hk1 : 1 ≤ k
        · simp [hkj, hkj1, hk1, show j ≠ k - 1 by omega]
        · simp [hkj, hkj1, hk1]

lemma repOp_mulXOp (D : DiffOp) : repOp (mulXOp D) = opX * repOp D := by
  refine Finsupp.induction D ?_ ?_
  · simp
  · intro j f D' _ _ ih
    rw [map_add, map_add, map_add, mul_add, ih, mulXOp_single, map_add, repOp_single,
      repOp_single, repOp_single]
    congr 1
    apply LinearMap.ext; intro p
    simp only [LinearMap.add_apply, Module.End.mul_apply, LinearMap.mulLeft_apply, opX,
      Polynomial.derivative_mul, pow_succ']

noncomputable def mulOpTerm (j : ℕ) (f : Polynomial ℚ) (D : DiffOp) : DiffOp :=
  ((mulXOp ^ j) D).mapRange (fun g => f * g) (mul_zero _)

lemma repOp_mulOpTerm (j : ℕ) (f : Polynomial ℚ) (D : DiffOp) :
    repOp (mulOpTerm j f D) = LinearMap.mulLeft ℚ f * opX ^ j * repOp D := by
  have hmul : ∀ (g : Polynomial ℚ) (E : DiffOp),
      repOp (E.mapRange (fun h => g * h) (mul_zero _)) = LinearMap.mulLeft ℚ g * repOp E := by
    intro g E
    refine Finsupp.induction E ?_ ?_
    · simp
    · intro k h E' _ _ ih
      rw [Finsupp.mapRange_add (fun _ _ => mul_add _ _ _), map_add, map_add, mul_add, ih,
        Finsupp.mapRange_single, repOp_single, repOp_single]
      congr 1
      apply LinearMap.ext; intro p; simp [Module.End.mul_apply, LinearMap.mulLeft_apply]
  have hpow : ∀ (n : ℕ) (E : DiffOp), repOp ((mulXOp ^ n) E) = opX ^ n * repOp E := by
    intro n
    induction n with
    | zero => intro E; simp
    | succ n ih =>
      intro E
      rw [pow_succ', Module.End.mul_apply, repOp_mulXOp, ih, pow_succ', mul_assoc]
  rw [mulOpTerm, hmul, hpow, mul_assoc]

noncomputable def mulDiffOp (D₁ D₂ : DiffOp) : DiffOp :=
  D₁.sum fun j f => mulOpTerm j f D₂

lemma mulOpTerm_zero (j : ℕ) (D : DiffOp) : mulOpTerm j 0 D = 0 := by
  ext k; simp [mulOpTerm]

lemma repOp_mulDiffOp (D₁ D₂ : DiffOp) :
    repOp (mulDiffOp D₁ D₂) = repOp D₁ * repOp D₂ := by
  refine Finsupp.induction D₁ ?_ ?_
  · simp [mulDiffOp]
  · intro j f D' hj hf ih
    have hterm : mulDiffOp (Finsupp.single j f + D') D₂ =
        mulOpTerm j f D₂ + mulDiffOp D' D₂ := by
      simp only [mulDiffOp]
      rw [Finsupp.sum_add_index' (fun k => mulOpTerm_zero k D₂)
        (fun k f₁ f₂ => by ext l; simp [mulOpTerm, add_mul])]
      rw [Finsupp.sum_single_index (mulOpTerm_zero j D₂)]
    rw [hterm, map_add, map_add, add_mul, ih, repOp_mulOpTerm, repOp_single]

lemma piWeyl_mem_range_repOp (b : AlgB) : ∃ D : DiffOp, repOp D = piWeyl b := by
  obtain ⟨t, rfl⟩ := RingQuot.mkAlgHom_surjective ℚ
    (quadRel ℚ (Module.Dual ℚ V3) (quadDualRel ℚ V3 relA)) b
  change ∃ D : DiffOp, repOp D = piWeyl (mkB t)
  refine TensorAlgebra.induction
    (C := fun t => ∃ D : DiffOp, repOp D = piWeyl (mkB t)) ?_ ?_ ?_ ?_ t
  · intro r
    refine ⟨Finsupp.single 0 (Polynomial.C r), ?_⟩
    rw [repOp_single, pow_zero, mul_one, AlgHom.commutes, AlgHom.commutes]
    apply LinearMap.ext; intro p
    simp [Algebra.algebraMap_eq_smul_one, Polynomial.C_mul']
  · intro f
    have hf := dual_eq_sum f
    refine ⟨f (stdE 0) • Finsupp.single 1 1 + f (stdE 1) • Finsupp.single 0 Polynomial.X +
            f (stdE 2) • Finsupp.single 0 1, ?_⟩
    simp only [map_add, map_smul, repOp_single, pow_one, pow_zero, mul_one]
    conv_rhs => rw [hf]
    simp only [map_add, map_smul]
    change f (stdE 0) • (LinearMap.mulLeft ℚ (1 : Polynomial ℚ) * opX) +
           f (stdE 1) • LinearMap.mulLeft ℚ Polynomial.X +
           f (stdE 2) • LinearMap.mulLeft ℚ (1 : Polynomial ℚ) =
           f (stdE 0) • piWeyl bX + f (stdE 1) • piWeyl bY + f (stdE 2) • piWeyl bZ
    rw [show piWeyl bX = opX from liftAlgB_bX _ _ _ _ _ _,
        show piWeyl bY = opY from liftAlgB_bY _ _ _ _ _ _,
        show piWeyl bZ = 1 from liftAlgB_bZ _ _ _ _ _ _]
    have h1 : LinearMap.mulLeft ℚ (1 : Polynomial ℚ) = (1 : WeylEnd) := by
      apply LinearMap.ext; intro p; simp
    rw [h1, one_mul]
    rfl
  · rintro t₁ t₂ ⟨D₁, h₁⟩ ⟨D₂, h₂⟩
    exact ⟨mulDiffOp D₁ D₂, by rw [repOp_mulDiffOp, h₁, h₂, map_mul, map_mul]⟩
  · rintro t₁ t₂ ⟨D₁, h₁⟩ ⟨D₂, h₂⟩
    exact ⟨D₁ + D₂, by rw [map_add, h₁, h₂, map_add, map_add]⟩

/-- Maximum `t`-degree among all coefficients of a differential operator `D`. -/
noncomputable def maxDegT (D : DiffOp) : ℕ :=
  D.support.sup fun j => (D j).natDegree

lemma natDegree_le_maxDegT (D : DiffOp) (j : ℕ) : (D j).natDegree ≤ maxDegT D := by
  by_cases hj : j ∈ D.support
  · exact Finset.le_sup (f := fun j => (D j).natDegree) hj
  · rw [Finsupp.notMem_support_iff.mp hj, Polynomial.natDegree_zero]; exact Nat.zero_le _

/-- `SmallDeg M p` means `p = 0 ∨ p.natDegree < M`. -/
def SmallDeg (M : ℕ) (p : Polynomial ℚ) : Prop :=
  p = 0 ∨ p.natDegree < M

lemma smallDeg_zero (M : ℕ) : SmallDeg M 0 := Or.inl rfl

lemma smallDeg_add {M : ℕ} {p q : Polynomial ℚ} (hp : SmallDeg M p) (hq : SmallDeg M q) :
    SmallDeg M (p + q) := by
  rcases hp with rfl | hp
  · simpa using hq
  · rcases hq with rfl | hq
    · rw [add_zero]; exact Or.inr hp
    · exact Or.inr (lt_of_le_of_lt (Polynomial.natDegree_add_le p q) (max_lt hp hq))

lemma smallDeg_derivative {M : ℕ} {p : Polynomial ℚ} (hp : p.natDegree ≤ M) :
    SmallDeg M (Polynomial.derivative p) := by
  by_cases h0 : p.natDegree = 0
  · left; rw [Polynomial.eq_C_of_natDegree_eq_zero h0, Polynomial.derivative_C]
  · right
    have h1 : (Polynomial.derivative p).natDegree ≤ p.natDegree - 1 :=
      Polynomial.natDegree_derivative_le p
    omega

lemma smallDeg_mul_left {M₁ M₂ : ℕ} {p q : Polynomial ℚ}
    (hp : p.natDegree ≤ M₁) (hq : SmallDeg M₂ q) : SmallDeg (M₁ + M₂) (p * q) := by
  rcases hq with rfl | hq
  · left; simp
  · by_cases hp0 : p = 0
    · left; simp [hp0]
    · right
      calc (p * q).natDegree ≤ p.natDegree + q.natDegree := Polynomial.natDegree_mul_le
        _ < M₁ + M₂ := by omega

lemma smallDeg_mul_right {M₁ M₂ : ℕ} {p q : Polynomial ℚ}
    (hp : SmallDeg M₁ p) (hq : q.natDegree ≤ M₂) : SmallDeg (M₁ + M₂) (p * q) := by
  rw [mul_comm, add_comm]
  exact smallDeg_mul_left hq hp

lemma mulXOp_pow_structure (D : DiffOp) (j₂ : ℕ)
    (hmax : ∀ l, j₂ < l → SmallDeg (maxDegT D) (D l)) (n : ℕ) :
    (∀ k, ((mulXOp ^ n) D k).natDegree ≤ maxDegT D) ∧
    (∀ k, n + j₂ < k → SmallDeg (maxDegT D) ((mulXOp ^ n) D k)) ∧
    SmallDeg (maxDegT D) ((mulXOp ^ n) D (n + j₂) - D j₂) := by
  induction n with
  | zero =>
    refine ⟨fun k => natDegree_le_maxDegT D k, fun k hk => hmax k (by simpa using hk), ?_⟩
    simp [smallDeg_zero]
  | succ n ih =>
    rcases ih with ⟨hdeg, hhi, hmid⟩
    have hstep : ∀ k, (mulXOp ^ (n + 1)) D k =
        Polynomial.derivative ((mulXOp ^ n) D k) +
        if 1 ≤ k then (mulXOp ^ n) D (k - 1) else 0 := by
      intro k
      rw [pow_succ', Module.End.mul_apply, mulXOp_apply]
    refine ⟨?_, ?_, ?_⟩
    · intro k
      rw [hstep k]
      have hd : (Polynomial.derivative ((mulXOp ^ n) D k)).natDegree ≤ maxDegT D :=
        le_trans (Polynomial.natDegree_derivative_le _) (le_trans (Nat.sub_le _ _) (hdeg k))
      refine le_trans (Polynomial.natDegree_add_le _ _) (max_le hd ?_)
      split_ifs
      · exact hdeg (k - 1)
      · simp
    · intro k hk
      rw [hstep k]
      have hd : SmallDeg (maxDegT D) (Polynomial.derivative ((mulXOp ^ n) D k)) :=
        smallDeg_derivative (hdeg k)
      have hk1 : 1 ≤ k := by omega
      simp only [hk1, ↓reduceIte]
      exact smallDeg_add hd (hhi (k - 1) (by omega))
    · rw [hstep (n + 1 + j₂)]
      have hk1 : 1 ≤ n + 1 + j₂ := by omega
      have hsub : n + 1 + j₂ - 1 = n + j₂ := by omega
      simp only [hk1, ↓reduceIte, hsub]
      have heq : Polynomial.derivative ((mulXOp ^ n) D (n + 1 + j₂)) +
          (mulXOp ^ n) D (n + j₂) - D j₂ =
          Polynomial.derivative ((mulXOp ^ n) D (n + 1 + j₂)) +
          ((mulXOp ^ n) D (n + j₂) - D j₂) := by ring
      rw [heq]
      exact smallDeg_add (smallDeg_derivative (hdeg _)) hmid

lemma maxDegT_mul_ge (D₁ D₂ : DiffOp) (h1 : D₁ ≠ 0) (h2 : D₂ ≠ 0) :
    maxDegT D₁ + maxDegT D₂ ≤ maxDegT (mulDiffOp D₁ D₂) := by
  let M₁ := maxDegT D₁
  let M₂ := maxDegT D₂
  have hS1 : (D₁.support.filter fun j => (D₁ j).natDegree = M₁).Nonempty := by
    have hne : D₁.support.Nonempty := Finsupp.support_nonempty_iff.mpr h1
    obtain ⟨j, hj, hjeq⟩ := Finset.exists_mem_eq_sup D₁.support hne (fun j => (D₁ j).natDegree)
    exact ⟨j, Finset.mem_filter.mpr ⟨hj, hjeq.symm⟩⟩
  have hS2 : (D₂.support.filter fun l => (D₂ l).natDegree = M₂).Nonempty := by
    have hne : D₂.support.Nonempty := Finsupp.support_nonempty_iff.mpr h2
    obtain ⟨l, hl, hleq⟩ := Finset.exists_mem_eq_sup D₂.support hne (fun l => (D₂ l).natDegree)
    exact ⟨l, Finset.mem_filter.mpr ⟨hl, hleq.symm⟩⟩
  let j₁ := (D₁.support.filter fun j => (D₁ j).natDegree = M₁).max' hS1
  let j₂ := (D₂.support.filter fun l => (D₂ l).natDegree = M₂).max' hS2
  have hj₁_mem : j₁ ∈ D₁.support := (Finset.mem_filter.mp (Finset.max'_mem _ hS1)).1
  have hj₁_deg : (D₁ j₁).natDegree = M₁ := (Finset.mem_filter.mp (Finset.max'_mem _ hS1)).2
  have hj₂_mem : j₂ ∈ D₂.support := (Finset.mem_filter.mp (Finset.max'_mem _ hS2)).1
  have hj₂_deg : (D₂ j₂).natDegree = M₂ := (Finset.mem_filter.mp (Finset.max'_mem _ hS2)).2
  have hj₁_max : ∀ j, j₁ < j → SmallDeg M₁ (D₁ j) := by
    intro j hj
    by_cases hjs : j ∈ D₁.support
    · right
      have hle := natDegree_le_maxDegT D₁ j
      have hne : (D₁ j).natDegree ≠ M₁ := by
        intro heq
        have hmem : j ∈ D₁.support.filter (fun j => (D₁ j).natDegree = M₁) :=
          Finset.mem_filter.mpr ⟨hjs, heq⟩
        have := Finset.le_max' (D₁.support.filter fun j => (D₁ j).natDegree = M₁) j hmem
        omega
      omega
    · exact Or.inl (Finsupp.notMem_support_iff.mp hjs)
  have hj₂_max : ∀ l, j₂ < l → SmallDeg M₂ (D₂ l) := by
    intro l hl
    by_cases hls : l ∈ D₂.support
    · right
      have hle := natDegree_le_maxDegT D₂ l
      have hne : (D₂ l).natDegree ≠ M₂ := by
        intro heq
        have hmem : l ∈ D₂.support.filter (fun l => (D₂ l).natDegree = M₂) :=
          Finset.mem_filter.mpr ⟨hls, heq⟩
        have := Finset.le_max' (D₂.support.filter fun l => (D₂ l).natDegree = M₂) l hmem
        omega
      omega
    · exact Or.inl (Finsupp.notMem_support_iff.mp hls)
  have hmain_nz : D₁ j₁ * D₂ j₂ ≠ 0 :=
    mul_ne_zero (Finsupp.mem_support_iff.mp hj₁_mem) (Finsupp.mem_support_iff.mp hj₂_mem)
  have hmain_deg : (D₁ j₁ * D₂ j₂).natDegree = M₁ + M₂ := by
    rw [Polynomial.natDegree_mul (Finsupp.mem_support_iff.mp hj₁_mem)
      (Finsupp.mem_support_iff.mp hj₂_mem), hj₁_deg, hj₂_deg]
  have hval : mulDiffOp D₁ D₂ (j₁ + j₂) =
      D₁ j₁ * D₂ j₂ +
      (D₁ j₁ * ((mulXOp ^ j₁) D₂ (j₁ + j₂) - D₂ j₂) +
        ∑ j ∈ D₁.support.erase j₁, D₁ j * (mulXOp ^ j) D₂ (j₁ + j₂)) := by
    simp only [mulDiffOp, Finsupp.sum, Finsupp.finsetSum_apply, mulOpTerm, Finsupp.mapRange_apply]
    rw [← Finset.add_sum_erase _ _ hj₁_mem]
    ring
  have hrem1 : SmallDeg (M₁ + M₂) (D₁ j₁ * ((mulXOp ^ j₁) D₂ (j₁ + j₂) - D₂ j₂)) :=
    smallDeg_mul_left (natDegree_le_maxDegT D₁ j₁)
      (mulXOp_pow_structure D₂ j₂ hj₂_max j₁).2.2
  have hrem2 : SmallDeg (M₁ + M₂)
      (∑ j ∈ D₁.support.erase j₁, D₁ j * (mulXOp ^ j) D₂ (j₁ + j₂)) := by
    have hterm : ∀ j ∈ D₁.support.erase j₁,
        SmallDeg (M₁ + M₂) (D₁ j * (mulXOp ^ j) D₂ (j₁ + j₂)) := by
      intro j hj
      have hne : j ≠ j₁ := (Finset.mem_erase.mp hj).1
      rcases lt_or_gt_of_ne hne with hlt | hgt
      · exact smallDeg_mul_left (natDegree_le_maxDegT D₁ j)
          ((mulXOp_pow_structure D₂ j₂ hj₂_max j).2.1 (j₁ + j₂) (by omega))
      · exact smallDeg_mul_right (hj₁_max j hgt)
          ((mulXOp_pow_structure D₂ j₂ hj₂_max j).1 (j₁ + j₂))
    have hsum_small : ∀ (S : Finset ℕ),
        (∀ j ∈ S, SmallDeg (M₁ + M₂) (D₁ j * (mulXOp ^ j) D₂ (j₁ + j₂))) →
        SmallDeg (M₁ + M₂) (∑ j ∈ S, D₁ j * (mulXOp ^ j) D₂ (j₁ + j₂)) := by
      intro S
      induction S using Finset.induction_on with
      | empty => intro _; simp [smallDeg_zero]
      | insert a s ha ih =>
        intro hS
        rw [Finset.sum_insert ha]
        exact smallDeg_add (hS a (Finset.mem_insert_self a s))
          (ih fun j hj => hS j (Finset.mem_insert_of_mem hj))
    exact hsum_small (D₁.support.erase j₁) hterm
  have hrem : SmallDeg (M₁ + M₂)
      (D₁ j₁ * ((mulXOp ^ j₁) D₂ (j₁ + j₂) - D₂ j₂) +
        ∑ j ∈ D₁.support.erase j₁, D₁ j * (mulXOp ^ j) D₂ (j₁ + j₂)) :=
    smallDeg_add hrem1 hrem2
  have hdeg_eq : (mulDiffOp D₁ D₂ (j₁ + j₂)).natDegree = M₁ + M₂ := by
    rw [hval]
    rcases hrem with hr | hr
    · rw [hr, add_zero, hmain_deg]
    · rw [Polynomial.natDegree_add_eq_left_of_natDegree_lt (by rw [hmain_deg]; exact hr),
        hmain_deg]
  rw [← hdeg_eq]
  exact natDegree_le_maxDegT (mulDiffOp D₁ D₂) (j₁ + j₂)

lemma not_free_modP : ¬ Module.Free AlgB ModP := by
  intro hfree
  obtain ⟨p₀, hp₀⟩ := cyclic_of_free_modP hfree
  -- Two elements `p₁, p₂ ∈ ModP` whose `piWeyl` images have 2nd coords `opX^2` and `opY*opX - 1`
  let q₁ : AlgB × AlgB := (-(bX * bY + 1), bX * bX)
  let q₂ : AlgB × AlgB := (-(bY * bY), bY * bX - 1)
  let p₁ : ModP := projP q₁
  let p₂ : ModP := projP q₂
  have hpiU1 : piWeyl bU1 = opX := by
    simp only [bU1, bW, map_sub, map_one, map_mul,
      show piWeyl bX = opX from liftAlgB_bX _ _ _ _ _ _,
      show piWeyl bZ = 1 from liftAlgB_bZ _ _ _ _ _ _, one_mul, sub_sub_cancel]
  have hpiU2 : piWeyl bU2 = opY := by
    simp only [bU2, map_mul,
      show piWeyl bY = opY from liftAlgB_bY _ _ _ _ _ _,
      show piWeyl bZ = 1 from liftAlgB_bZ _ _ _ _ _ _, one_mul]
  have hpi_phi : ∀ q : AlgB × AlgB, piWeyl (phiMap q) = piWeyl q.1 * opX + piWeyl q.2 * opY := by
    intro q
    simp [phiMap, map_add, map_mul, hpiU1, hpiU2]
  have hphi_q1 : piWeyl (phiMap q₁) = 0 := by
    rw [hpi_phi]
    simp only [q₁, map_neg, map_add, map_mul, map_one,
      show piWeyl bX = opX from liftAlgB_bX _ _ _ _ _ _,
      show piWeyl bY = opY from liftAlgB_bY _ _ _ _ _ _]
    have hcomm : opX * opY = opY * opX + 1 := eq_add_of_sub_eq' opX_opY_comm
    have hn : (-(opX * opY + 1)) * opX = -((opX * opY + 1) * opX) := by
      apply LinearMap.ext; intro r; simp [Module.End.mul_apply]
    calc (-(opX * opY + 1)) * opX + opX * opX * opY
        = -((opX * opY + 1) * opX) + opX * (opX * opY) := by rw [hn, mul_assoc]
      _ = -(opX * opY * opX + opX) + opX * (opY * opX + 1) := by rw [add_mul, one_mul, hcomm]
      _ = 0 := by simp only [mul_add, mul_one, ← mul_assoc]; abel
  have hphi_q2 : piWeyl (phiMap q₂) = 0 := by
    rw [hpi_phi]
    simp only [q₂, map_neg, map_sub, map_mul, map_one,
      show piWeyl bX = opX from liftAlgB_bX _ _ _ _ _ _,
      show piWeyl bY = opY from liftAlgB_bY _ _ _ _ _ _]
    have hcomm : opX * opY = opY * opX + 1 := eq_add_of_sub_eq' opX_opY_comm
    have hn : (-(opY * opY)) * opX = -(opY * opY * opX) := by
      apply LinearMap.ext; intro r; simp [Module.End.mul_apply]
    calc (-(opY * opY)) * opX + (opY * opX - 1) * opY
        = -(opY * opY * opX) + opY * (opX * opY) - opY := by
            rw [hn, sub_mul, one_mul, mul_assoc, mul_assoc]; abel
      _ = -(opY * opY * opX) + opY * (opY * opX + 1) - opY := by rw [hcomm]
      _ = 0 := by simp only [mul_add, mul_one, ← mul_assoc]; abel
  have hp1_snd : piWeyl p₁.1.2 = opX ^ 2 := by
    have hsub : p₁.1.2 = q₁.2 - phiMap q₁ * bV2 := rfl
    rw [hsub, map_sub, map_mul (f := piWeyl) (phiMap q₁) bV2, hphi_q1, zero_mul, sub_zero]
    simp only [q₁, map_mul, show piWeyl bX = opX from liftAlgB_bX _ _ _ _ _ _, sq]
  have hp2_snd : piWeyl p₂.1.2 = opY * opX - 1 := by
    have hsub : p₂.1.2 = q₂.2 - phiMap q₂ * bV2 := rfl
    rw [hsub, map_sub, map_mul (f := piWeyl) (phiMap q₂) bV2, hphi_q2, zero_mul, sub_zero]
    simp only [q₂, map_sub, map_mul, map_one,
      show piWeyl bX = opX from liftAlgB_bX _ _ _ _ _ _,
      show piWeyl bY = opY from liftAlgB_bY _ _ _ _ _ _]
  obtain ⟨c₁, hc₁⟩ := hp₀ p₁
  obtain ⟨c₂, hc₂⟩ := hp₀ p₂
  let g : WeylEnd := piWeyl p₀.1.2
  have hg_X : g Polynomial.X = 0 := by
    have hp0_ker : phiMap p₀.1 = 0 := p₀.2
    have h0 : piWeyl p₀.1.1 * opX + g * opY = 0 := by
      have h := congrArg piWeyl hp0_ker
      rw [hpi_phi, map_zero] at h
      exact h
    have happ := LinearMap.congr_fun h0 (1 : Polynomial ℚ)
    simp only [LinearMap.add_apply, Module.End.mul_apply, LinearMap.zero_apply,
      opX, opY, Polynomial.derivative_one, map_zero, zero_add, LinearMap.mulLeft_apply,
      mul_one] at happ
    exact happ
  have hdiv1 : opX ^ 2 = piWeyl c₁ * g := by
    have h := congrArg (fun p : ModP => piWeyl p.1.2) hc₁
    rw [hp1_snd] at h
    simpa [g, map_mul] using h
  have hdiv2 : opY * opX - 1 = piWeyl c₂ * g := by
    have h := congrArg (fun p : ModP => piWeyl p.1.2) hc₂
    rw [hp2_snd] at h
    simpa [g, map_mul] using h
  obtain ⟨D₁, hD₁⟩ := piWeyl_mem_range_repOp c₁
  obtain ⟨D₂, hD₂⟩ := piWeyl_mem_range_repOp p₀.1.2
  have hE : repOp (mulDiffOp D₁ D₂) = repOp (Finsupp.single 2 1) := by
    rw [repOp_mulDiffOp, hD₁, hD₂, ← hdiv1, repOp_single]
    have h1 : LinearMap.mulLeft ℚ (1 : Polynomial ℚ) = (1 : WeylEnd) := by
      apply LinearMap.ext; intro p; simp
    rw [h1, one_mul]
  have hmul_eq : mulDiffOp D₁ D₂ = Finsupp.single 2 1 := repOp_injective hE
  have hD₁_ne : D₁ ≠ 0 := by
    intro h0; rw [h0, mulDiffOp, Finsupp.sum_zero_index] at hmul_eq
    have := Finsupp.ext_iff.mp hmul_eq 2
    simp at this
  have hD₂_ne : D₂ ≠ 0 := by
    intro h0
    have hg0 : g = 0 := by
      change piWeyl p₀.1.2 = 0
      rw [← hD₂, h0, map_zero]
    rw [hg0, mul_zero] at hdiv1
    have happ := LinearMap.congr_fun hdiv1 (Polynomial.X ^ 2 : Polynomial ℚ)
    rw [opX_pow_apply_X_pow] at happ
    simp at happ
  have hmaxE : maxDegT (Finsupp.single 2 (1 : Polynomial ℚ)) = 0 := by
    simp [maxDegT]
  have hdeg_sum : maxDegT D₁ + maxDegT D₂ ≤ 0 := by
    rw [← hmaxE, ← hmul_eq]
    exact maxDegT_mul_ge D₁ D₂ hD₁_ne hD₂_ne
  have hM1 : maxDegT D₁ = 0 := by omega
  have hM2 : maxDegT D₂ = 0 := by omega
  let toPoly (D : DiffOp) : Polynomial ℚ :=
    D.sum fun j f => Polynomial.C (f.coeff 0) * Polynomial.X ^ j
  have hconst : ∀ (D : DiffOp), maxDegT D = 0 →
      repOp D = Polynomial.aeval opX (toPoly D) := by
    intro D hM
    have hf0 : ∀ j, D j = Polynomial.C ((D j).coeff 0) := by
      intro j
      have hd := natDegree_le_maxDegT D j
      rw [hM, Nat.le_zero] at hd
      exact Polynomial.eq_C_of_natDegree_eq_zero hd
    simp only [repOp, toPoly, LinearMap.coe_mk, AddHom.coe_mk, Finsupp.sum, map_sum, map_mul,
      Polynomial.aeval_C, map_pow, Polynomial.aeval_X]
    refine Finset.sum_congr rfl fun j _ => ?_
    rw [hf0 j]
    apply LinearMap.ext; intro p
    simp [Module.End.mul_apply, LinearMap.mulLeft_apply, Algebra.algebraMap_eq_smul_one,
      Polynomial.C_mul']
  let q : Polynomial ℚ := toPoly D₂
  let p : Polynomial ℚ := toPoly D₁
  have hrep1 : piWeyl c₁ = Polynomial.aeval opX p := by rw [← hD₁, hconst D₁ hM1]
  have hrep2 : g = Polynomial.aeval opX q := by
    change piWeyl p₀.1.2 = Polynomial.aeval opX q
    rw [← hD₂, hconst D₂ hM2]
  have hpq : p * q = Polynomial.X ^ 2 := by
    have hrep_poly : ∀ r : Polynomial ℚ,
        repOp (r.support.sum fun j => Finsupp.single j (Polynomial.C (r.coeff j))) =
        Polynomial.aeval opX r := by
      intro r
      rw [map_sum]
      conv_rhs => rw [r.as_sum_support_C_mul_X_pow]
      simp only [map_sum, map_mul, Polynomial.aeval_C, map_pow, Polynomial.aeval_X, repOp_single]
      refine Finset.sum_congr rfl fun j _ => ?_
      apply LinearMap.ext; intro s
      simp [Module.End.mul_apply, LinearMap.mulLeft_apply, Algebra.algebraMap_eq_smul_one,
        Polynomial.C_mul']
    have haeval :
        Polynomial.aeval opX (p * q) = Polynomial.aeval opX (Polynomial.X ^ 2 : Polynomial ℚ) := by
      rw [map_mul, ← hrep1, ← hrep2, ← hdiv1, map_pow, Polynomial.aeval_X]
    rw [← hrep_poly (p * q), ← hrep_poly (Polynomial.X ^ 2 : Polynomial ℚ)] at haeval
    have hfin := repOp_injective haeval
    ext j
    have hj := Finsupp.ext_iff.mp hfin j
    simp only [Finsupp.finsetSum_apply, Finsupp.single_apply] at hj
    have hcoeff : ∀ r : Polynomial ℚ,
        (∑ k ∈ r.support, if k = j then Polynomial.C (r.coeff k) else 0) =
        Polynomial.C (r.coeff j) := by
      intro r
      by_cases hjs : j ∈ r.support
      · rw [Finset.sum_eq_single j]
        · simp
        · intro k _ hkj; simp [hkj]
        · intro h; exact absurd hjs h
      · rw [Polynomial.notMem_support_iff.mp hjs, map_zero]
        refine Finset.sum_eq_zero fun k hk => ?_
        have hkj : k ≠ j := fun h => hjs (h ▸ hk)
        simp [hkj]
    rw [hcoeff, hcoeff] at hj
    exact Polynomial.C_inj.mp hj
  have hp_ne : p ≠ 0 := by
    intro h; rw [h, zero_mul] at hpq; exact pow_ne_zero 2 Polynomial.X_ne_zero hpq.symm
  have hq_ne : q ≠ 0 := by
    intro h; rw [h, mul_zero] at hpq; exact pow_ne_zero 2 Polynomial.X_ne_zero hpq.symm
  have hdeg_pq : p.natDegree + q.natDegree = 2 := by
    rw [← Polynomial.natDegree_mul hp_ne hq_ne, hpq, Polynomial.natDegree_X_pow]
  have hq_deg_le : q.natDegree ≤ 2 := by omega
  interval_cases hqd : q.natDegree
  · -- deg q = 0: q = C c with c ≠ 0, so g(X) = c * X ≠ 0
    have hqC : q = Polynomial.C (q.coeff 0) := Polynomial.eq_C_of_natDegree_eq_zero hqd
    have hc0 : q.coeff 0 ≠ 0 := by intro h; apply hq_ne; rw [hqC, h, map_zero]
    rw [hrep2, hqC, Polynomial.aeval_C] at hg_X
    simp only [Algebra.algebraMap_eq_smul_one, LinearMap.smul_apply, Module.End.one_apply] at hg_X
    have := congrArg (fun r : Polynomial ℚ => r.coeff 1) hg_X
    simp [hc0] at this
  · -- deg q = 1: p * q = X^2 forces q = C c * X with c ≠ 0, so g(X) = C c ≠ 0
    have hq0 : q.coeff 0 = 0 := by
      have hp0q0 : p.coeff 0 * q.coeff 0 = 0 := by
        have := congrArg (fun r : Polynomial ℚ => r.coeff 0) hpq
        simpa [Polynomial.mul_coeff_zero] using this
      have hp1 : p.natDegree = 1 := by omega
      rcases mul_eq_zero.mp hp0q0 with hp0 | hq0
      · have hpX : p = Polynomial.C (p.coeff 1) * Polynomial.X := by
          ext k
          rcases k with _ | _ | k
          · simp [hp0]
          · simp
          · rw [Polynomial.coeff_eq_zero_of_natDegree_lt (by omega)]
            simp
        have h1 := congrArg (fun r : Polynomial ℚ => r.coeff 1) hpq
        rw [hpX, mul_assoc, Polynomial.coeff_C_mul, Polynomial.coeff_X_mul] at h1
        have hX2 : (Polynomial.X ^ 2 : Polynomial ℚ).coeff 1 = 0 := by
          simp [Polynomial.coeff_X_pow]
        rw [hX2] at h1
        have hp1_ne : p.coeff 1 ≠ 0 := by
          rw [← hp1]; exact Polynomial.leadingCoeff_ne_zero.mpr hp_ne
        exact (mul_eq_zero.mp h1).resolve_left hp1_ne
      · exact hq0
    have hqX : q = Polynomial.C (q.coeff 1) * Polynomial.X := by
      ext k
      rcases k with _ | _ | k
      · simp [hq0]
      · simp
      · have hgt : q.natDegree < k + 2 := by omega
        rw [Polynomial.coeff_eq_zero_of_natDegree_lt hgt]
        simp
    have hc1 : q.coeff 1 ≠ 0 := by
      rw [← hqd]; exact Polynomial.leadingCoeff_ne_zero.mpr hq_ne
    rw [hrep2, hqX, map_mul, Polynomial.aeval_C, Polynomial.aeval_X] at hg_X
    simp only [Module.End.mul_apply, Algebra.algebraMap_eq_smul_one, LinearMap.smul_apply,
      Module.End.one_apply, opX, Polynomial.derivative_X] at hg_X
    have := congrArg (fun r : Polynomial ℚ => r.coeff 0) hg_X
    simp [hc1] at this
  · -- deg q = 2: deg p = 0, so q = C c⁻¹ * X^2, hence g(1) = 0, contradicting (opY*opX-1)(1) = -1
    have hp0 : p.natDegree = 0 := by omega
    have hpC : p = Polynomial.C (p.coeff 0) := Polynomial.eq_C_of_natDegree_eq_zero hp0
    have hpc : p.coeff 0 ≠ 0 := by intro h; apply hp_ne; rw [hpC, h, map_zero]
    have hqX2 : q = Polynomial.C (p.coeff 0)⁻¹ * Polynomial.X ^ 2 := by
      rw [hpC] at hpq
      calc q = Polynomial.C (p.coeff 0)⁻¹ * (Polynomial.C (p.coeff 0) * q) := by
            rw [← mul_assoc, ← map_mul, inv_mul_cancel₀ hpc, map_one, one_mul]
        _ = Polynomial.C (p.coeff 0)⁻¹ * Polynomial.X ^ 2 := by rw [hpq]
    have hg1 : g (1 : Polynomial ℚ) = 0 := by
      rw [hrep2, hqX2, map_mul, map_pow, Polynomial.aeval_C, Polynomial.aeval_X]
      simp [Module.End.mul_apply, sq, opX]
    have happ := LinearMap.congr_fun hdiv2 (1 : Polynomial ℚ)
    simp only [LinearMap.sub_apply, Module.End.mul_apply, Module.End.one_apply, hg1, map_zero,
      opX, opY, Polynomial.derivative_one, zero_sub] at happ
    exact neg_ne_zero.mpr (one_ne_zero : (1 : Polynomial ℚ) ≠ 0) happ

end Counterexample405674

theorem OMA.disproof : ¬ (type_of% @OMA.S_mo_405674.main) := by
  intro h
  exact Counterexample405674.not_free_modP
    (h ℚ Counterexample405674.V3 Counterexample405674.relA
      Counterexample405674.finiteDimensional_algA
      Counterexample405674.isLocalRing_algA
      Counterexample405674.isFrobenius_algA
      Counterexample405674.isKoszul_algA
      Counterexample405674.ModP
      Counterexample405674.finite_modP
      Counterexample405674.projective_modP)
