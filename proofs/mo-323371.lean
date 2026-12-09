import OMAStatements.S_mo_323371

-- Problem: Periodic modules in Frobenius algebras (MathOverflow 323371)
-- Upstream: statements/mo-323371.lean (declaration OMA.S_mo_323371.main)
-- Credit: @tsalderton-source

namespace OMA.Mo323371

open OMA.S_mo_323371

/-!
Counterexample over `ℚ`:
Let `Alg` be the 4-dimensional local Frobenius `ℚ`-algebra `ℚ ⊕ ℚ² ⊕ ℚ·s`
with multiplication on the degree-1 part given by the non-degenerate bilinear form
`B((x₁, y₁), (x₂, y₂)) = x₁ x₂ - x₁ y₂ + y₁ x₂ + 2 y₁ y₂`.
Its left-orthogonal map on `J / J²` is `T (u₁, u₂) = (u₁ + 2 u₂, -u₁ + u₂)`,
whose powers `T^k` have no rational eigenvectors for `k ≥ 1`.
Yet `Alg` has a 4-dimensional indecomposable 1-periodic module `Mod4`
(restriction of scalars of a 2-dimensional eigen-ideal over `ℚ(√-2)`),
while no submodule `N ≤ Alg` is both indecomposable and periodic.
-/

structure Alg where
  c : ℚ
  x : ℚ
  y : ℚ
  s : ℚ

private lemma Alg.ext {a b : Alg} (hc : a.c = b.c) (hx : a.x = b.x) (hy : a.y = b.y)
    (hs : a.s = b.s) : a = b := by
  cases a; cases b; congr

instance : Zero Alg := ⟨⟨0, 0, 0, 0⟩⟩
instance : One Alg := ⟨⟨1, 0, 0, 0⟩⟩
instance : Add Alg := ⟨fun a b => ⟨a.c + b.c, a.x + b.x, a.y + b.y, a.s + b.s⟩⟩
instance : Neg Alg := ⟨fun a => ⟨-a.c, -a.x, -a.y, -a.s⟩⟩
instance : Sub Alg := ⟨fun a b => ⟨a.c - b.c, a.x - b.x, a.y - b.y, a.s - b.s⟩⟩
instance : SMul ℚ Alg := ⟨fun q a => ⟨q * a.c, q * a.x, q * a.y, q * a.s⟩⟩
instance : Mul Alg := ⟨fun a b =>
  ⟨a.c * b.c,
   a.c * b.x + a.x * b.c,
   a.c * b.y + a.y * b.c,
   a.c * b.s + a.s * b.c + a.x * b.x - a.x * b.y + a.y * b.x + 2 * a.y * b.y⟩⟩

private def algNatCast (n : ℕ) : Alg := ⟨n, 0, 0, 0⟩
private def algIntCast (n : ℤ) : Alg := ⟨n, 0, 0, 0⟩

private lemma Alg.zero_c : (0 : Alg).c = 0 := rfl
private lemma Alg.zero_x : (0 : Alg).x = 0 := rfl
private lemma Alg.zero_y : (0 : Alg).y = 0 := rfl
private lemma Alg.zero_s : (0 : Alg).s = 0 := rfl
private lemma Alg.one_c : (1 : Alg).c = 1 := rfl
private lemma Alg.one_x : (1 : Alg).x = 0 := rfl
private lemma Alg.one_y : (1 : Alg).y = 0 := rfl
private lemma Alg.one_s : (1 : Alg).s = 0 := rfl
private lemma Alg.add_c (a b : Alg) : (a + b).c = a.c + b.c := rfl
private lemma Alg.add_x (a b : Alg) : (a + b).x = a.x + b.x := rfl
private lemma Alg.add_y (a b : Alg) : (a + b).y = a.y + b.y := rfl
private lemma Alg.add_s (a b : Alg) : (a + b).s = a.s + b.s := rfl
private lemma Alg.neg_c (a : Alg) : (-a).c = -a.c := rfl
private lemma Alg.neg_x (a : Alg) : (-a).x = -a.x := rfl
private lemma Alg.neg_y (a : Alg) : (-a).y = -a.y := rfl
private lemma Alg.neg_s (a : Alg) : (-a).s = -a.s := rfl
private lemma Alg.sub_c (a b : Alg) : (a - b).c = a.c - b.c := rfl
private lemma Alg.sub_x (a b : Alg) : (a - b).x = a.x - b.x := rfl
private lemma Alg.sub_y (a b : Alg) : (a - b).y = a.y - b.y := rfl
private lemma Alg.sub_s (a b : Alg) : (a - b).s = a.s - b.s := rfl
private lemma Alg.smul_c (q : ℚ) (a : Alg) : (q • a).c = q * a.c := rfl
private lemma Alg.smul_x (q : ℚ) (a : Alg) : (q • a).x = q * a.x := rfl
private lemma Alg.smul_y (q : ℚ) (a : Alg) : (q • a).y = q * a.y := rfl
private lemma Alg.smul_s (q : ℚ) (a : Alg) : (q • a).s = q * a.s := rfl
private lemma Alg.mul_c (a b : Alg) : (a * b).c = a.c * b.c := rfl
private lemma Alg.mul_x (a b : Alg) : (a * b).x = a.c * b.x + a.x * b.c := rfl
private lemma Alg.mul_y (a b : Alg) : (a * b).y = a.c * b.y + a.y * b.c := rfl
private lemma Alg.mul_s (a b : Alg) :
    (a * b).s = a.c * b.s + a.s * b.c + a.x * b.x - a.x * b.y + a.y * b.x + 2 * a.y * b.y := rfl

instance : Ring Alg where
  add_assoc a b c := by apply Alg.ext <;> simp only [Alg.add_c, Alg.add_x, Alg.add_y, Alg.add_s] <;> ring
  zero_add a := by apply Alg.ext <;> simp only [Alg.add_c, Alg.add_x, Alg.add_y, Alg.add_s, Alg.zero_c, Alg.zero_x, Alg.zero_y, Alg.zero_s] <;> ring
  add_zero a := by apply Alg.ext <;> simp only [Alg.add_c, Alg.add_x, Alg.add_y, Alg.add_s, Alg.zero_c, Alg.zero_x, Alg.zero_y, Alg.zero_s] <;> ring
  nsmul := nsmulRec
  add_comm a b := by apply Alg.ext <;> simp only [Alg.add_c, Alg.add_x, Alg.add_y, Alg.add_s] <;> ring
  zsmul := zsmulRec
  neg_add_cancel a := by apply Alg.ext <;> simp only [Alg.add_c, Alg.add_x, Alg.add_y, Alg.add_s, Alg.neg_c, Alg.neg_x, Alg.neg_y, Alg.neg_s, Alg.zero_c, Alg.zero_x, Alg.zero_y, Alg.zero_s] <;> ring
  sub_eq_add_neg a b := by apply Alg.ext <;> simp only [Alg.sub_c, Alg.sub_x, Alg.sub_y, Alg.sub_s, Alg.add_c, Alg.add_x, Alg.add_y, Alg.add_s, Alg.neg_c, Alg.neg_x, Alg.neg_y, Alg.neg_s] <;> ring
  mul_assoc a b c := by apply Alg.ext <;> simp only [Alg.mul_c, Alg.mul_x, Alg.mul_y, Alg.mul_s] <;> ring
  one_mul a := by apply Alg.ext <;> simp only [Alg.mul_c, Alg.mul_x, Alg.mul_y, Alg.mul_s, Alg.one_c, Alg.one_x, Alg.one_y, Alg.one_s] <;> ring
  mul_one a := by apply Alg.ext <;> simp only [Alg.mul_c, Alg.mul_x, Alg.mul_y, Alg.mul_s, Alg.one_c, Alg.one_x, Alg.one_y, Alg.one_s] <;> ring
  left_distrib a b c := by apply Alg.ext <;> simp only [Alg.mul_c, Alg.mul_x, Alg.mul_y, Alg.mul_s, Alg.add_c, Alg.add_x, Alg.add_y, Alg.add_s] <;> ring
  right_distrib a b c := by apply Alg.ext <;> simp only [Alg.mul_c, Alg.mul_x, Alg.mul_y, Alg.mul_s, Alg.add_c, Alg.add_x, Alg.add_y, Alg.add_s] <;> ring
  zero_mul a := by apply Alg.ext <;> simp only [Alg.mul_c, Alg.mul_x, Alg.mul_y, Alg.mul_s, Alg.zero_c, Alg.zero_x, Alg.zero_y, Alg.zero_s] <;> ring
  mul_zero a := by apply Alg.ext <;> simp only [Alg.mul_c, Alg.mul_x, Alg.mul_y, Alg.mul_s, Alg.zero_c, Alg.zero_x, Alg.zero_y, Alg.zero_s] <;> ring
  natCast := algNatCast
  natCast_zero := by apply Alg.ext <;> simp [algNatCast, Alg.zero_c, Alg.zero_x, Alg.zero_y, Alg.zero_s]
  natCast_succ n := by apply Alg.ext <;> simp [algNatCast, Alg.add_c, Alg.add_x, Alg.add_y, Alg.add_s, Alg.one_c, Alg.one_x, Alg.one_y, Alg.one_s]
  intCast := algIntCast
  intCast_ofNat _ := rfl
  intCast_negSucc n := by
    apply Alg.ext
    · change ((Int.negSucc n : ℤ) : ℚ) = -((n + 1 : ℕ) : ℚ); push_cast; ring
    · change (0 : ℚ) = -0; ring
    · change (0 : ℚ) = -0; ring
    · change (0 : ℚ) = -0; ring

private def algMapRingHom : ℚ →+* Alg where
  toFun q := ⟨q, 0, 0, 0⟩
  map_one' := rfl
  map_mul' p q := by apply Alg.ext <;> simp only [Alg.mul_c, Alg.mul_x, Alg.mul_y, Alg.mul_s] <;> ring
  map_zero' := rfl
  map_add' p q := by apply Alg.ext <;> simp only [Alg.add_c, Alg.add_x, Alg.add_y, Alg.add_s] <;> ring

instance : Algebra ℚ Alg where
  algebraMap := algMapRingHom
  commutes' q a := by apply Alg.ext <;> simp only [algMapRingHom, RingHom.coe_mk, MonoidHom.coe_mk, OneHom.coe_mk, Alg.mul_c, Alg.mul_x, Alg.mul_y, Alg.mul_s] <;> ring
  smul_def' q a := by apply Alg.ext <;> simp only [algMapRingHom, RingHom.coe_mk, MonoidHom.coe_mk, OneHom.coe_mk, Alg.mul_c, Alg.mul_x, Alg.mul_y, Alg.mul_s, Alg.smul_c, Alg.smul_x, Alg.smul_y, Alg.smul_s] <;> ring

private def algX : Alg := ⟨0, 1, 0, 0⟩
private def algY : Alg := ⟨0, 0, 1, 0⟩
private def algS : Alg := ⟨0, 0, 0, 1⟩

private def algEquiv : Alg ≃ₗ[ℚ] (Fin 4 → ℚ) where
  toFun a := ![a.c, a.x, a.y, a.s]
  invFun v := ⟨v 0, v 1, v 2, v 3⟩
  left_inv a := by cases a; rfl
  right_inv v := by funext i; fin_cases i <;> rfl
  map_add' a b := by funext i; fin_cases i <;> rfl
  map_smul' q a := by funext i; fin_cases i <;> rfl

instance : Module.Finite ℚ Alg := Module.Finite.equiv algEquiv.symm

private lemma finrank_alg : Module.finrank ℚ Alg = 4 := by
  rw [LinearEquiv.finrank_eq algEquiv, Module.finrank_fin_fun]

private lemma alg_isFrobenius : IsFrobeniusAlgebra ℚ Alg := by
  refine ⟨{ toFun := fun a => a.s, map_add' := fun _ _ => rfl, map_smul' := fun _ _ => rfl }, ?_, ?_⟩
  · intro a ha
    have h1 : (a * ⟨0, 0, 0, 1⟩).s = 0 := ha ⟨0, 0, 0, 1⟩
    have h2 : (a * ⟨1, 0, 0, 0⟩).s = 0 := ha ⟨1, 0, 0, 0⟩
    have h3 : (a * ⟨0, 1, 0, 0⟩).s = 0 := ha ⟨0, 1, 0, 0⟩
    have h4 : (a * ⟨0, 0, 1, 0⟩).s = 0 := ha ⟨0, 0, 1, 0⟩
    simp only [Alg.mul_s] at h1 h2 h3 h4
    apply Alg.ext <;> simp only [Alg.zero_c, Alg.zero_x, Alg.zero_y, Alg.zero_s] <;> linarith
  · intro b hb
    have h1 : (⟨0, 0, 0, 1⟩ * b).s = 0 := hb ⟨0, 0, 0, 1⟩
    have h2 : (⟨1, 0, 0, 0⟩ * b).s = 0 := hb ⟨1, 0, 0, 0⟩
    have h3 : (⟨0, 1, 0, 0⟩ * b).s = 0 := hb ⟨0, 1, 0, 0⟩
    have h4 : (⟨0, 0, 1, 0⟩ * b).s = 0 := hb ⟨0, 0, 1, 0⟩
    simp only [Alg.mul_s] at h1 h2 h3 h4
    apply Alg.ext <;> simp only [Alg.zero_c, Alg.zero_x, Alg.zero_y, Alg.zero_s] <;> linarith

private def invAlg (a : Alg) : Alg :=
  let ic := a.c⁻¹
  ⟨ic, -ic ^ 2 * a.x, -ic ^ 2 * a.y,
   -ic ^ 2 * a.s + ic ^ 3 * (a.x ^ 2 + 2 * a.y ^ 2)⟩

private lemma invAlg_mul {a : Alg} (hc : a.c ≠ 0) : invAlg a * a = 1 := by
  apply Alg.ext
  · simp [invAlg, Alg.mul_c, Alg.one_c, inv_mul_cancel₀ hc]
  · simp only [invAlg, Alg.mul_x, Alg.one_x]; field_simp; ring
  · simp only [invAlg, Alg.mul_y, Alg.one_y]; field_simp; ring
  · simp only [invAlg, Alg.mul_s, Alg.one_s]; field_simp; ring

-- Part 1: The 4-dimensional indecomposable 1-periodic Alg-module Mod4

structure Mod4 where
  t1 : ℚ
  t2 : ℚ
  u1 : ℚ
  u2 : ℚ

private lemma Mod4.ext {m n : Mod4} (h1 : m.t1 = n.t1) (h2 : m.t2 = n.t2)
    (h3 : m.u1 = n.u1) (h4 : m.u2 = n.u2) : m = n := by
  cases m; cases n; congr

instance : Zero Mod4 := ⟨⟨0, 0, 0, 0⟩⟩
instance : Add Mod4 := ⟨fun m n => ⟨m.t1 + n.t1, m.t2 + n.t2, m.u1 + n.u1, m.u2 + n.u2⟩⟩
instance : Neg Mod4 := ⟨fun m => ⟨-m.t1, -m.t2, -m.u1, -m.u2⟩⟩
instance : Sub Mod4 := ⟨fun m n => ⟨m.t1 - n.t1, m.t2 - n.t2, m.u1 - n.u1, m.u2 - n.u2⟩⟩

private lemma Mod4.zero_t1 : (0 : Mod4).t1 = 0 := rfl
private lemma Mod4.zero_t2 : (0 : Mod4).t2 = 0 := rfl
private lemma Mod4.zero_u1 : (0 : Mod4).u1 = 0 := rfl
private lemma Mod4.zero_u2 : (0 : Mod4).u2 = 0 := rfl
private lemma Mod4.add_t1 (m n : Mod4) : (m + n).t1 = m.t1 + n.t1 := rfl
private lemma Mod4.add_t2 (m n : Mod4) : (m + n).t2 = m.t2 + n.t2 := rfl
private lemma Mod4.add_u1 (m n : Mod4) : (m + n).u1 = m.u1 + n.u1 := rfl
private lemma Mod4.add_u2 (m n : Mod4) : (m + n).u2 = m.u2 + n.u2 := rfl
private lemma Mod4.neg_t1 (m : Mod4) : (-m).t1 = -m.t1 := rfl
private lemma Mod4.neg_t2 (m : Mod4) : (-m).t2 = -m.t2 := rfl
private lemma Mod4.neg_u1 (m : Mod4) : (-m).u1 = -m.u1 := rfl
private lemma Mod4.neg_u2 (m : Mod4) : (-m).u2 = -m.u2 := rfl
private lemma Mod4.sub_t1 (m n : Mod4) : (m - n).t1 = m.t1 - n.t1 := rfl
private lemma Mod4.sub_t2 (m n : Mod4) : (m - n).t2 = m.t2 - n.t2 := rfl
private lemma Mod4.sub_u1 (m n : Mod4) : (m - n).u1 = m.u1 - n.u1 := rfl
private lemma Mod4.sub_u2 (m n : Mod4) : (m - n).u2 = m.u2 - n.u2 := rfl

instance : AddCommGroup Mod4 where
  add_assoc a b c := by apply Mod4.ext <;> simp only [Mod4.add_t1, Mod4.add_t2, Mod4.add_u1, Mod4.add_u2] <;> ring
  zero_add a := by apply Mod4.ext <;> simp only [Mod4.add_t1, Mod4.add_t2, Mod4.add_u1, Mod4.add_u2, Mod4.zero_t1, Mod4.zero_t2, Mod4.zero_u1, Mod4.zero_u2] <;> ring
  add_zero a := by apply Mod4.ext <;> simp only [Mod4.add_t1, Mod4.add_t2, Mod4.add_u1, Mod4.add_u2, Mod4.zero_t1, Mod4.zero_t2, Mod4.zero_u1, Mod4.zero_u2] <;> ring
  nsmul := nsmulRec
  add_comm a b := by apply Mod4.ext <;> simp only [Mod4.add_t1, Mod4.add_t2, Mod4.add_u1, Mod4.add_u2] <;> ring
  zsmul := zsmulRec
  neg_add_cancel a := by apply Mod4.ext <;> simp only [Mod4.add_t1, Mod4.add_t2, Mod4.add_u1, Mod4.add_u2, Mod4.neg_t1, Mod4.neg_t2, Mod4.neg_u1, Mod4.neg_u2, Mod4.zero_t1, Mod4.zero_t2, Mod4.zero_u1, Mod4.zero_u2] <;> ring
  sub_eq_add_neg a b := by apply Mod4.ext <;> simp only [Mod4.sub_t1, Mod4.sub_t2, Mod4.sub_u1, Mod4.sub_u2, Mod4.add_t1, Mod4.add_t2, Mod4.add_u1, Mod4.add_u2, Mod4.neg_t1, Mod4.neg_t2, Mod4.neg_u1, Mod4.neg_u2] <;> ring

instance : SMul Alg Mod4 := ⟨fun a m =>
  ⟨a.c * m.t1,
   a.c * m.t2,
   a.c * m.u1 + a.x * (m.t1 - 2 * m.t2) + a.y * (-2 * m.t1 - 2 * m.t2),
   a.c * m.u2 + a.x * (m.t1 + m.t2) + a.y * (m.t1 - 2 * m.t2)⟩⟩

private lemma Mod4.smul_t1 (a : Alg) (m : Mod4) : (a • m).t1 = a.c * m.t1 := rfl
private lemma Mod4.smul_t2 (a : Alg) (m : Mod4) : (a • m).t2 = a.c * m.t2 := rfl
private lemma Mod4.smul_u1 (a : Alg) (m : Mod4) :
    (a • m).u1 = a.c * m.u1 + a.x * (m.t1 - 2 * m.t2) + a.y * (-2 * m.t1 - 2 * m.t2) := rfl
private lemma Mod4.smul_u2 (a : Alg) (m : Mod4) :
    (a • m).u2 = a.c * m.u2 + a.x * (m.t1 + m.t2) + a.y * (m.t1 - 2 * m.t2) := rfl

instance : Module Alg Mod4 where
  one_smul m := by apply Mod4.ext <;> simp only [Mod4.smul_t1, Mod4.smul_t2, Mod4.smul_u1, Mod4.smul_u2, Alg.one_c, Alg.one_x, Alg.one_y] <;> ring
  mul_smul a b m := by
    apply Mod4.ext <;>
      simp only [Mod4.smul_t1, Mod4.smul_t2, Mod4.smul_u1, Mod4.smul_u2, Alg.mul_c, Alg.mul_x, Alg.mul_y] <;> ring
  smul_zero a := by apply Mod4.ext <;> simp only [Mod4.smul_t1, Mod4.smul_t2, Mod4.smul_u1, Mod4.smul_u2, Mod4.zero_t1, Mod4.zero_t2, Mod4.zero_u1, Mod4.zero_u2] <;> ring
  smul_add a m n := by apply Mod4.ext <;> simp only [Mod4.smul_t1, Mod4.smul_t2, Mod4.smul_u1, Mod4.smul_u2, Mod4.add_t1, Mod4.add_t2, Mod4.add_u1, Mod4.add_u2] <;> ring
  add_smul a b m := by apply Mod4.ext <;> simp only [Mod4.smul_t1, Mod4.smul_t2, Mod4.smul_u1, Mod4.smul_u2, Alg.add_c, Alg.add_x, Alg.add_y, Mod4.add_t1, Mod4.add_t2, Mod4.add_u1, Mod4.add_u2] <;> ring
  zero_smul m := by apply Mod4.ext <;> simp only [Mod4.smul_t1, Mod4.smul_t2, Mod4.smul_u1, Mod4.smul_u2, Alg.zero_c, Alg.zero_x, Alg.zero_y, Mod4.zero_t1, Mod4.zero_t2, Mod4.zero_u1, Mod4.zero_u2] <;> ring

private def mod4E1 : Mod4 := ⟨1, 0, 0, 0⟩
private def mod4E2 : Mod4 := ⟨0, 1, 0, 0⟩

private lemma mod4_finite : Module.Finite Alg Mod4 := by
  refine Module.Finite.of_surjective
    ({ toFun := fun p : Alg × Alg => p.1 • mod4E1 + p.2 • mod4E2
       map_add' := fun p q => by simp only [Prod.fst_add, Prod.snd_add, add_smul]; abel
       map_smul' := fun a p => by simp only [Prod.smul_fst, Prod.smul_snd, smul_add, smul_eq_mul, mul_smul, RingHom.id_apply] } :
      (Alg × Alg) →ₗ[Alg] Mod4) ?_
  intro m
  refine ⟨(⟨m.t1, (m.u1 + 2 * m.u2) / 3, (-m.u1 + m.u2) / 3, 0⟩, ⟨m.t2, 0, 0, 0⟩), ?_⟩
  apply Mod4.ext <;>
    simp only [LinearMap.coe_mk, AddHom.coe_mk, Mod4.add_t1, Mod4.add_t2, Mod4.add_u1, Mod4.add_u2,
      Mod4.smul_t1, Mod4.smul_t2, Mod4.smul_u1, Mod4.smul_u2, mod4E1, mod4E2] <;> ring

private lemma mod4_soc_mem_of_top_ne_zero {L : Submodule Alg Mod4} {m : Mod4} (hm : m ∈ L)
    (htop : m.t1 ≠ 0 ∨ m.t2 ≠ 0) (u1 u2 : ℚ) : (⟨0, 0, u1, u2⟩ : Mod4) ∈ L := by
  let D : ℚ := 3 * m.t1 ^ 2 + 6 * m.t2 ^ 2
  have hDpos : 0 < D := by
    rcases htop with h1 | h2
    · nlinarith [sq_pos_of_ne_zero h1, sq_nonneg m.t2]
    · nlinarith [sq_nonneg m.t1, sq_pos_of_ne_zero h2]
  have hD : D ≠ 0 := ne_of_gt hDpos
  let ax : ℚ := ((m.t1 - 2 * m.t2) * u1 + (2 * m.t1 + 2 * m.t2) * u2) / D
  let ay : ℚ := (-(m.t1 + m.t2) * u1 + (m.t1 - 2 * m.t2) * u2) / D
  have hmem : (⟨0, ax, ay, 0⟩ : Alg) • m ∈ L := L.smul_mem _ hm
  have heq : (⟨0, ax, ay, 0⟩ : Alg) • m = ⟨0, 0, u1, u2⟩ := by
    apply Mod4.ext
    · simp only [Mod4.smul_t1]; ring
    · simp only [Mod4.smul_t2]; ring
    · simp only [Mod4.smul_u1]
      have hnum : ((m.t1 - 2 * m.t2) * u1 + (2 * m.t1 + 2 * m.t2) * u2) * (m.t1 - 2 * m.t2) +
          (-(m.t1 + m.t2) * u1 + (m.t1 - 2 * m.t2) * u2) * (-2 * m.t1 - 2 * m.t2) = D * u1 := by
        dsimp [D]; ring
      have h1 : 0 * m.u1 + ax * (m.t1 - 2 * m.t2) + ay * (-2 * m.t1 - 2 * m.t2) = D * u1 / D := by
        dsimp [ax, ay]; rw [← hnum]; ring
      rw [h1, mul_div_cancel_left₀ u1 hD]
    · simp only [Mod4.smul_u2]
      have hnum : ((m.t1 - 2 * m.t2) * u1 + (2 * m.t1 + 2 * m.t2) * u2) * (m.t1 + m.t2) +
          (-(m.t1 + m.t2) * u1 + (m.t1 - 2 * m.t2) * u2) * (m.t1 - 2 * m.t2) = D * u2 := by
        dsimp [D]; ring
      have h2 : 0 * m.u2 + ax * (m.t1 + m.t2) + ay * (m.t1 - 2 * m.t2) = D * u2 / D := by
        dsimp [ax, ay]; rw [← hnum]; ring
      rw [h2, mul_div_cancel_left₀ u2 hD]
  rw [← heq]
  exact hmem

private lemma mod4_indecomposable : IsIndecomposable Alg Mod4 := by
  refine ⟨⟨⟨mod4E1, 0, fun h => by have := congrArg Mod4.t1 h; simp only [mod4E1, Mod4.zero_t1] at this; norm_num at this⟩⟩, ?_⟩
  intro L1 L2 hcompl
  by_cases h1 : ∃ m ∈ L1, m.t1 ≠ 0 ∨ m.t2 ≠ 0
  · by_cases h2 : ∃ n ∈ L2, n.t1 ≠ 0 ∨ n.t2 ≠ 0
    · rcases h1 with ⟨m, hm, hmt⟩
      rcases h2 with ⟨n, hn, hnt⟩
      have s1 : (⟨0, 0, 1, 0⟩ : Mod4) ∈ L1 := mod4_soc_mem_of_top_ne_zero hm hmt 1 0
      have s2 : (⟨0, 0, 1, 0⟩ : Mod4) ∈ L2 := mod4_soc_mem_of_top_ne_zero hn hnt 1 0
      have h0 : (⟨0, 0, 1, 0⟩ : Mod4) ∈ L1 ⊓ L2 := ⟨s1, s2⟩
      rw [hcompl.inf_eq_bot, Submodule.mem_bot] at h0
      have := congrArg Mod4.u1 h0
      simp only [Mod4.zero_u1] at this
      norm_num at this
    · right
      have hL2_top : ∀ n ∈ L2, n.t1 = 0 ∧ n.t2 = 0 := by
        intro n hn
        push_neg at h2
        exact h2 n hn
      rcases h1 with ⟨m, hm, hmt⟩
      have hsub : L2 ≤ L1 := by
        intro n hn
        obtain ⟨ht1, ht2⟩ := hL2_top n hn
        have : n = ⟨0, 0, n.u1, n.u2⟩ := Mod4.ext ht1 ht2 rfl rfl
        rw [this]
        exact mod4_soc_mem_of_top_ne_zero hm hmt n.u1 n.u2
      have hbot : L2 = L1 ⊓ L2 := (inf_eq_right.2 hsub).symm
      rw [hbot, hcompl.inf_eq_bot]
  · left
    have hL1_top : ∀ m ∈ L1, m.t1 = 0 ∧ m.t2 = 0 := by
      intro m hm
      push_neg at h1
      exact h1 m hm
    have he1 : mod4E1 ∈ L1 ⊔ L2 := by rw [hcompl.sup_eq_top]; trivial
    rcases Submodule.mem_sup.1 he1 with ⟨m1, hm1, m2, hm2, hsum⟩
    have hm2_top : m2.t1 ≠ 0 ∨ m2.t2 ≠ 0 := by
      left
      have h10 := (hL1_top m1 hm1).1
      have hs := congrArg Mod4.t1 hsum
      simp only [Mod4.add_t1, mod4E1] at hs
      linarith
    have hsub : L1 ≤ L2 := by
      intro m hm
      obtain ⟨ht1, ht2⟩ := hL1_top m hm
      have : m = ⟨0, 0, m.u1, m.u2⟩ := Mod4.ext ht1 ht2 rfl rfl
      rw [this]
      exact mod4_soc_mem_of_top_ne_zero hm2 hm2_top m.u1 m.u2
    have hbot : L1 = L1 ⊓ L2 := (inf_eq_left.2 hsub).symm
    rw [hbot, hcompl.inf_eq_bot]

private def piMod4 : (Alg × Alg) →ₗ[Alg] Mod4 where
  toFun p := p.1 • mod4E1 + p.2 • mod4E2
  map_add' p q := by simp only [Prod.fst_add, Prod.snd_add, add_smul]; abel
  map_smul' a p := by simp only [Prod.smul_fst, Prod.smul_snd, smul_add, smul_eq_mul, mul_smul, RingHom.id_apply]

private lemma piMod4_surj : Function.Surjective piMod4 := by
  intro m
  refine ⟨(⟨m.t1, (m.u1 + 2 * m.u2) / 3, (-m.u1 + m.u2) / 3, 0⟩, ⟨m.t2, 0, 0, 0⟩), ?_⟩
  apply Mod4.ext <;>
    simp only [piMod4, LinearMap.coe_mk, AddHom.coe_mk, Mod4.add_t1, Mod4.add_t2, Mod4.add_u1, Mod4.add_u2,
      Mod4.smul_t1, Mod4.smul_t2, Mod4.smul_u1, Mod4.smul_u2, mod4E1, mod4E2] <;> ring

private lemma piMod4_superfluous : IsSuperfluous (LinearMap.ker piMod4) := by
  intro L hsup
  have hker : ∀ p ∈ LinearMap.ker piMod4, p.1.c = 0 ∧ p.2.c = 0 := by
    intro p hp
    rw [LinearMap.mem_ker] at hp
    have h1 := congrArg Mod4.t1 hp
    have h2 := congrArg Mod4.t2 hp
    simp only [piMod4, LinearMap.coe_mk, AddHom.coe_mk, Mod4.add_t1, Mod4.add_t2,
      Mod4.smul_t1, Mod4.smul_t2, mod4E1, mod4E2, Mod4.zero_t1, Mod4.zero_t2] at h1 h2
    constructor <;> linarith
  have h10 : ((1 : Alg), (0 : Alg)) ∈ LinearMap.ker piMod4 ⊔ L := by rw [hsup]; trivial
  have h01 : ((0 : Alg), (1 : Alg)) ∈ LinearMap.ker piMod4 ⊔ L := by rw [hsup]; trivial
  rcases Submodule.mem_sup.1 h10 with ⟨k1, hk1, l1, hl1, hs1⟩
  rcases Submodule.mem_sup.1 h01 with ⟨k2, hk2, l2, hl2, hs2⟩
  have hl1_c1 : l1.1.c = 1 := by
    have := congrArg (fun p : Alg × Alg => p.1.c) hs1
    simp only [Prod.fst_add, Alg.add_c, Alg.one_c, (hker k1 hk1).1, zero_add] at this
    exact this
  have hl1_c2 : l1.2.c = 0 := by
    have := congrArg (fun p : Alg × Alg => p.2.c) hs1
    simp only [Prod.snd_add, Alg.add_c, Alg.zero_c, (hker k1 hk1).2, zero_add] at this
    exact this
  have hl2_c1 : l2.1.c = 0 := by
    have := congrArg (fun p : Alg × Alg => p.1.c) hs2
    simp only [Prod.fst_add, Alg.add_c, Alg.zero_c, (hker k2 hk2).1, zero_add] at this
    exact this
  have hl2_c2 : l2.2.c = 1 := by
    have := congrArg (fun p : Alg × Alg => p.2.c) hs2
    simp only [Prod.snd_add, Alg.add_c, Alg.one_c, (hker k2 hk2).2, zero_add] at this
    exact this
  have h1c : l1.1.c ≠ 0 := by rw [hl1_c1]; norm_num
  let l1' : Alg × Alg := invAlg l1.1 • l1
  have hl1' : l1' ∈ L := L.smul_mem _ hl1
  have hl1'_1 : l1'.1 = 1 := invAlg_mul h1c
  have hl1'_2c : l1'.2.c = 0 := by
    change (invAlg l1.1 * l1.2).c = 0
    rw [Alg.mul_c, hl1_c2, mul_zero]
  let l2' : Alg × Alg := l2 - l2.1 • l1'
  have hl2' : l2' ∈ L := L.sub_mem hl2 (L.smul_mem _ hl1')
  have hl2'_1 : l2'.1 = 0 := by
    change l2.1 - l2.1 * l1'.1 = 0
    rw [hl1'_1, mul_one, sub_self]
  have hl2'_2c : l2'.2.c = 1 := by
    change l2.2.c - (l2.1 * l1'.2).c = 1
    rw [Alg.mul_c, hl2_c1, hl1'_2c, mul_zero, sub_zero, hl2_c2]
  have h2c : l2'.2.c ≠ 0 := by rw [hl2'_2c]; norm_num
  have h01_mem : ((0 : Alg), (1 : Alg)) ∈ L := by
    have hmem : invAlg l2'.2 • l2' ∈ L := L.smul_mem _ hl2'
    have heq : invAlg l2'.2 • l2' = ((0 : Alg), (1 : Alg)) := by
      apply Prod.ext
      · change invAlg l2'.2 * l2'.1 = 0; rw [hl2'_1, mul_zero]
      · exact invAlg_mul h2c
    rw [← heq]; exact hmem
  have h10_mem : ((1 : Alg), (0 : Alg)) ∈ L := by
    have hmem : l1' - l1'.2 • ((0 : Alg), (1 : Alg)) ∈ L := L.sub_mem hl1' (L.smul_mem _ h01_mem)
    have heq : l1' - l1'.2 • ((0 : Alg), (1 : Alg)) = ((1 : Alg), (0 : Alg)) := by
      apply Prod.ext
      · change l1'.1 - l1'.2 * 0 = 1; rw [mul_zero, sub_zero, hl1'_1]
      · change l1'.2 - l1'.2 * 1 = 0; rw [mul_one, sub_self]
    rw [← heq]; exact hmem
  rw [eq_top_iff]
  intro p _
  have heq : p = p.1 • ((1 : Alg), (0 : Alg)) + p.2 • ((0 : Alg), (1 : Alg)) := by
    apply Prod.ext
    · change p.1 = p.1 * 1 + p.2 * 0; simp
    · change p.2 = p.1 * 0 + p.2 * 1; simp
  rw [heq]
  exact L.add_mem (L.smul_mem _ h10_mem) (L.smul_mem _ h01_mem)

private lemma mod4_periodic : IsPeriodic Alg (ModuleCat.of Alg Mod4) := by
  apply Relation.TransGen.single
  refine ⟨ModuleCat.of Alg (Alg × Alg), piMod4, ?_, ?_⟩
  · refine ⟨?_, piMod4_surj, piMod4_superfluous⟩
    have e : (Fin 2 → Alg) ≃ₗ[Alg] (Alg × Alg) :=
      { toFun := fun f => (f 0, f 1)
        invFun := fun p => ![p.1, p.2]
        left_inv := fun f => by funext i; fin_cases i <;> rfl
        right_inv := fun p => by cases p; rfl
        map_add' := fun f g => rfl
        map_smul' := fun a f => rfl }
    exact Module.Projective.of_equiv e
  · refine ⟨LinearEquiv.ofLinear
      ({ toFun := fun p : LinearMap.ker piMod4 => ⟨p.1.2.x, -p.1.2.y, p.1.1.s, p.1.2.s⟩
         map_add' := fun p q => by
           apply Mod4.ext <;>
             simp only [Mod4.add_t1, Mod4.add_t2, Mod4.add_u1, Mod4.add_u2,
               Submodule.coe_add, Prod.fst_add, Prod.snd_add, Alg.add_x, Alg.add_y, Alg.add_s] <;> ring
         map_smul' := fun a p => by
           have hp := p.2
           rw [LinearMap.mem_ker] at hp
           have h1 := congrArg Mod4.t1 hp
           have h2 := congrArg Mod4.t2 hp
           have h3 := congrArg Mod4.u1 hp
           have h4 := congrArg Mod4.u2 hp
           simp only [piMod4, LinearMap.coe_mk, AddHom.coe_mk, Mod4.add_t1, Mod4.add_t2, Mod4.add_u1, Mod4.add_u2,
             Mod4.smul_t1, Mod4.smul_t2, Mod4.smul_u1, Mod4.smul_u2, mod4E1, mod4E2,
             Mod4.zero_t1, Mod4.zero_t2, Mod4.zero_u1, Mod4.zero_u2] at h1 h2 h3 h4
           have hc1 : p.1.1.c = 0 := by linarith
           have hc2 : p.1.2.c = 0 := by linarith
           have hx1 : p.1.1.x = 2 * p.1.2.y := by linarith
           have hy1 : p.1.1.y = -p.1.2.x := by linarith
           apply Mod4.ext <;>
             simp only [RingHom.id_apply, Mod4.smul_t1, Mod4.smul_t2, Mod4.smul_u1, Mod4.smul_u2,
               Submodule.coe_smul_of_tower, Prod.smul_fst, Prod.smul_snd, smul_eq_mul,
               Alg.mul_x, Alg.mul_y, Alg.mul_s]
           · rw [hc2]; ring
           · rw [hc2]; ring
           · rw [hc1, hx1, hy1]; ring
           · rw [hc2]; ring } : LinearMap.ker piMod4 →ₗ[Alg] Mod4)
      ({ toFun := fun m : Mod4 =>
           ⟨(⟨0, -2 * m.t2, -m.t1, m.u1⟩, ⟨0, m.t1, -m.t2, m.u2⟩), by
             rw [LinearMap.mem_ker]
             apply Mod4.ext <;>
               simp only [piMod4, LinearMap.coe_mk, AddHom.coe_mk, Mod4.add_t1, Mod4.add_t2, Mod4.add_u1, Mod4.add_u2,
                 Mod4.smul_t1, Mod4.smul_t2, Mod4.smul_u1, Mod4.smul_u2, mod4E1, mod4E2,
                 Mod4.zero_t1, Mod4.zero_t2, Mod4.zero_u1, Mod4.zero_u2] <;>
               ring⟩
         map_add' := fun m n => by
           apply Subtype.ext; apply Prod.ext <;> apply Alg.ext <;>
             simp only [Submodule.coe_add, Prod.fst_add, Prod.snd_add,
               Alg.add_c, Alg.add_x, Alg.add_y, Alg.add_s,
               Mod4.add_t1, Mod4.add_t2, Mod4.add_u1, Mod4.add_u2] <;> ring
         map_smul' := fun a m => by
           apply Subtype.ext; apply Prod.ext <;> apply Alg.ext <;>
             simp only [RingHom.id_apply, Submodule.coe_smul_of_tower, Prod.smul_fst, Prod.smul_snd, smul_eq_mul,
               Alg.mul_c, Alg.mul_x, Alg.mul_y, Alg.mul_s,
               Mod4.smul_t1, Mod4.smul_t2, Mod4.smul_u1, Mod4.smul_u2] <;> ring } :
        Mod4 →ₗ[Alg] LinearMap.ker piMod4)
      (by
        apply LinearMap.ext; intro m
        apply Mod4.ext <;> simp)
      (by
        apply LinearMap.ext; rintro ⟨⟨a, b⟩, hp⟩
        apply Subtype.ext
        rw [LinearMap.mem_ker] at hp
        have h1 := congrArg Mod4.t1 hp
        have h2 := congrArg Mod4.t2 hp
        have h3 := congrArg Mod4.u1 hp
        have h4 := congrArg Mod4.u2 hp
        simp only [piMod4, LinearMap.coe_mk, AddHom.coe_mk, Mod4.add_t1, Mod4.add_t2, Mod4.add_u1, Mod4.add_u2,
          Mod4.smul_t1, Mod4.smul_t2, Mod4.smul_u1, Mod4.smul_u2, mod4E1, mod4E2,
          Mod4.zero_t1, Mod4.zero_t2, Mod4.zero_u1, Mod4.zero_u2] at h1 h2 h3 h4
        apply Prod.ext <;> apply Alg.ext <;> dsimp <;> linarith)⟩

-- Part 2: Radical and projective covers of finite-dimensional Alg-modules

private def qMod (X : Type) [AddCommGroup X] [Module Alg X] : Module ℚ X :=
  Module.compHom X (algebraMap ℚ Alg)

private lemma qMod_smul {X : Type} [AddCommGroup X] [Module Alg X] (q : ℚ) (x : X) :
    @HSMul.hSMul ℚ X X (@instHSMul ℚ X (qMod X).toSMul) q x = (⟨q, 0, 0, 0⟩ : Alg) • x := rfl

private def radSub (X : Type) [AddCommGroup X] [Module Alg X] : Submodule Alg X where
  carrier := {m : X | ∃ u v w : X, algX • u + algY • v + algS • w = m}
  add_mem' := by
    rintro _ _ ⟨u1, v1, w1, rfl⟩ ⟨u2, v2, w2, rfl⟩
    refine ⟨u1 + u2, v1 + v2, w1 + w2, ?_⟩
    simp only [smul_add]; abel
  zero_mem' := ⟨0, 0, 0, by simp⟩
  smul_mem' := by
    rintro a _ ⟨u, v, w, rfl⟩
    refine ⟨(⟨a.c, 0, 0, 0⟩ : Alg) • u, (⟨a.c, 0, 0, 0⟩ : Alg) • v,
      (⟨a.c, 0, 0, 0⟩ : Alg) • w + (⟨a.x + a.y, 0, 0, 0⟩ : Alg) • u +
        (⟨-a.x + 2 * a.y, 0, 0, 0⟩ : Alg) • v, ?_⟩
    have hx : a * algX = algX * ⟨a.c, 0, 0, 0⟩ + algS * ⟨a.x + a.y, 0, 0, 0⟩ := by
      apply Alg.ext <;> simp only [algX, algS, Alg.mul_c, Alg.mul_x, Alg.mul_y, Alg.mul_s, Alg.add_c, Alg.add_x, Alg.add_y, Alg.add_s] <;> ring
    have hy : a * algY = algY * ⟨a.c, 0, 0, 0⟩ + algS * ⟨-a.x + 2 * a.y, 0, 0, 0⟩ := by
      apply Alg.ext <;> simp only [algY, algS, Alg.mul_c, Alg.mul_x, Alg.mul_y, Alg.mul_s, Alg.add_c, Alg.add_x, Alg.add_y, Alg.add_s] <;> ring
    have hs : a * algS = algS * ⟨a.c, 0, 0, 0⟩ := by
      apply Alg.ext <;> simp only [algS, Alg.mul_c, Alg.mul_x, Alg.mul_y, Alg.mul_s] <;> ring
    simp only [smul_add, ← mul_smul, hx, hy, hs, add_smul]
    abel

private lemma smul_mem_radSub {X : Type} [AddCommGroup X] [Module Alg X] {a : Alg} (ha : a.c = 0)
    (x : X) : a • x ∈ radSub X := by
  have heq : a = algX * ⟨a.x, 0, 0, 0⟩ + algY * ⟨a.y, 0, 0, 0⟩ + algS * ⟨a.s, 0, 0, 0⟩ := by
    apply Alg.ext <;> simp only [algX, algY, algS, Alg.mul_c, Alg.mul_x, Alg.mul_y, Alg.mul_s, Alg.add_c, Alg.add_x, Alg.add_y, Alg.add_s] <;> linarith
  refine ⟨(⟨a.x, 0, 0, 0⟩ : Alg) • x, (⟨a.y, 0, 0, 0⟩ : Alg) • x, (⟨a.s, 0, 0, 0⟩ : Alg) • x, ?_⟩
  conv_rhs => rw [heq]
  simp only [add_smul, mul_smul]

private lemma algS_smul_radSub {X : Type} [AddCommGroup X] [Module Alg X] {m : X}
    (hm : m ∈ radSub X) : algS • m = 0 := by
  rcases hm with ⟨u, v, w, rfl⟩
  have h1 : algS * algX = 0 := by apply Alg.ext <;> simp only [algS, algX, Alg.mul_c, Alg.mul_x, Alg.mul_y, Alg.mul_s, Alg.zero_c, Alg.zero_x, Alg.zero_y, Alg.zero_s] <;> ring
  have h2 : algS * algY = 0 := by apply Alg.ext <;> simp only [algS, algY, Alg.mul_c, Alg.mul_x, Alg.mul_y, Alg.mul_s, Alg.zero_c, Alg.zero_x, Alg.zero_y, Alg.zero_s] <;> ring
  have h3 : algS * algS = 0 := by apply Alg.ext <;> simp only [algS, Alg.mul_c, Alg.mul_x, Alg.mul_y, Alg.mul_s, Alg.zero_c, Alg.zero_x, Alg.zero_y, Alg.zero_s] <;> ring
  simp only [smul_add, ← mul_smul, h1, h2, h3, zero_smul, add_zero]

private lemma algX_smul_radSub {X : Type} [AddCommGroup X] [Module Alg X] {m : X}
    (hm : m ∈ radSub X) : ∃ z : X, algX • m = algS • z := by
  rcases hm with ⟨u, v, w, rfl⟩
  refine ⟨u - v, ?_⟩
  have h1 : algX * algX = algS := by apply Alg.ext <;> simp only [algX, algS, Alg.mul_c, Alg.mul_x, Alg.mul_y, Alg.mul_s] <;> ring
  have h2 : algX * algY = -algS := by apply Alg.ext <;> simp only [algX, algY, algS, Alg.mul_c, Alg.mul_x, Alg.mul_y, Alg.mul_s, Alg.neg_c, Alg.neg_x, Alg.neg_y, Alg.neg_s] <;> ring
  have h3 : algX * algS = 0 := by apply Alg.ext <;> simp only [algX, algS, Alg.mul_c, Alg.mul_x, Alg.mul_y, Alg.mul_s, Alg.zero_c, Alg.zero_x, Alg.zero_y, Alg.zero_s] <;> ring
  rw [smul_add, smul_add, ← mul_smul, ← mul_smul, ← mul_smul, h1, h2, h3, neg_smul, zero_smul, add_zero, smul_sub, sub_eq_add_neg]

private lemma algY_smul_radSub {X : Type} [AddCommGroup X] [Module Alg X] {m : X}
    (hm : m ∈ radSub X) : ∃ z : X, algY • m = algS • z := by
  rcases hm with ⟨u, v, w, rfl⟩
  refine ⟨u + (⟨2, 0, 0, 0⟩ : Alg) • v, ?_⟩
  have h1 : algY * algX = algS := by apply Alg.ext <;> simp only [algY, algX, algS, Alg.mul_c, Alg.mul_x, Alg.mul_y, Alg.mul_s] <;> ring
  have h2 : algY * algY = algS * ⟨2, 0, 0, 0⟩ := by apply Alg.ext <;> simp only [algY, algS, Alg.mul_c, Alg.mul_x, Alg.mul_y, Alg.mul_s] <;> ring
  have h3 : algY * algS = 0 := by apply Alg.ext <;> simp only [algY, algS, Alg.mul_c, Alg.mul_x, Alg.mul_y, Alg.mul_s, Alg.zero_c, Alg.zero_x, Alg.zero_y, Alg.zero_s] <;> ring
  simp only [smul_add, ← mul_smul, h1, h2, h3, zero_smul, add_zero]

private lemma algMap_eq_smul_one {X : Type} [AddCommGroup X] [Module Alg X] (a : Alg) (x : X) :
    a • x - (⟨a.c, 0, 0, 0⟩ : Alg) • x ∈ radSub X := by
  have heq : a • x - (⟨a.c, 0, 0, 0⟩ : Alg) • x = (a - ⟨a.c, 0, 0, 0⟩) • x := (sub_smul _ _ _).symm
  rw [heq]
  apply smul_mem_radSub
  simp [Alg.sub_c]

private lemma map_radSub_le {X Y : Type} [AddCommGroup X] [Module Alg X]
    [AddCommGroup Y] [Module Alg Y] (f : X →ₗ[Alg] Y) :
    Submodule.map f (radSub X) ≤ radSub Y := by
  rintro _ ⟨_, ⟨u, v, w, rfl⟩, rfl⟩
  exact ⟨f u, f v, f w, by simp [map_add, map_smul]⟩

private lemma map_radSub_eq_of_equiv {X Y : Type} [AddCommGroup X] [Module Alg X]
    [AddCommGroup Y] [Module Alg Y] (e : X ≃ₗ[Alg] Y) :
    Submodule.map e.toLinearMap (radSub X) = radSub Y := by
  apply le_antisymm (map_radSub_le e.toLinearMap)
  rintro y ⟨u, v, w, rfl⟩
  refine ⟨algX • e.symm u + algY • e.symm v + algS • e.symm w, ⟨e.symm u, e.symm v, e.symm w, rfl⟩, ?_⟩
  simp [map_add, map_smul]

private noncomputable def d0 (X : Type) [AddCommGroup X] [Module Alg X] : ℕ :=
  letI : Module ℚ X := qMod X
  letI : Module ℚ (X ⧸ radSub X) := qMod (X ⧸ radSub X)
  Module.finrank ℚ (X ⧸ radSub X)

private noncomputable def d1 (X : Type) [AddCommGroup X] [Module Alg X] : ℕ :=
  letI : Module ℚ X := qMod X
  letI : Module ℚ (radSub X) := qMod (radSub X)
  Module.finrank ℚ (radSub X)

private noncomputable def qFinrank (X : Type) [AddCommGroup X] [Module Alg X] : ℕ :=
  letI : Module ℚ X := qMod X
  Module.finrank ℚ X

private def qLin {X Y : Type} [AddCommGroup X] [Module Alg X]
    [AddCommGroup Y] [Module Alg Y] (f : X →ₗ[Alg] Y) :
    @LinearMap ℚ ℚ _ _ (RingHom.id ℚ) X Y _ _ (qMod X) (qMod Y) := by
  letI : Module ℚ X := qMod X
  letI : Module ℚ Y := qMod Y
  exact
    { toFun := f
      map_add' := f.map_add
      map_smul' := fun q x => f.map_smul (⟨q, 0, 0, 0⟩ : Alg) x }

private def qLinEquiv {X Y : Type} [AddCommGroup X] [Module Alg X]
    [AddCommGroup Y] [Module Alg Y] (e : X ≃ₗ[Alg] Y) :
    @LinearEquiv ℚ ℚ _ _ (RingHom.id ℚ) (RingHom.id ℚ) _ _ X Y _ _ (qMod X) (qMod Y) := by
  letI : Module ℚ X := qMod X
  letI : Module ℚ Y := qMod Y
  exact
    { toFun := e
      invFun := e.symm
      left_inv := e.left_inv
      right_inv := e.right_inv
      map_add' := e.map_add
      map_smul' := fun q x => e.map_smul (⟨q, 0, 0, 0⟩ : Alg) x }

private lemma qFinrank_eq_of_equiv {X Y : Type} [AddCommGroup X] [Module Alg X]
    [AddCommGroup Y] [Module Alg Y] (e : X ≃ₗ[Alg] Y) :
    qFinrank X = qFinrank Y := by
  letI : Module ℚ X := qMod X
  letI : Module ℚ Y := qMod Y
  exact LinearEquiv.finrank_eq (qLinEquiv e)

private lemma d0_eq_of_equiv {X Y : Type} [AddCommGroup X] [Module Alg X]
    [AddCommGroup Y] [Module Alg Y] (e : X ≃ₗ[Alg] Y) :
    d0 X = d0 Y := by
  let f1 : (X ⧸ radSub X) →ₗ[Alg] (Y ⧸ radSub Y) :=
    Submodule.liftQ (radSub X) ((radSub Y).mkQ.comp e.toLinearMap) (by
      intro x hx
      rw [LinearMap.mem_ker, LinearMap.comp_apply, LinearEquiv.coe_toLinearMap,
        Submodule.mkQ_apply, Submodule.Quotient.mk_eq_zero]
      exact map_radSub_le e.toLinearMap ⟨x, hx, rfl⟩)
  let f2 : (Y ⧸ radSub Y) →ₗ[Alg] (X ⧸ radSub X) :=
    Submodule.liftQ (radSub Y) ((radSub X).mkQ.comp e.symm.toLinearMap) (by
      intro y hy
      rw [LinearMap.mem_ker, LinearMap.comp_apply, LinearEquiv.coe_toLinearMap,
        Submodule.mkQ_apply, Submodule.Quotient.mk_eq_zero]
      exact map_radSub_le e.symm.toLinearMap ⟨y, hy, rfl⟩)
  let eQ : (X ⧸ radSub X) ≃ₗ[Alg] (Y ⧸ radSub Y) :=
    LinearEquiv.ofLinear f1 f2
      (by
        apply Submodule.linearMap_qext
        apply LinearMap.ext; intro y
        simp [f1, f2])
      (by
        apply Submodule.linearMap_qext
        apply LinearMap.ext; intro x
        simp [f1, f2])
  letI : Module ℚ (X ⧸ radSub X) := qMod (X ⧸ radSub X)
  letI : Module ℚ (Y ⧸ radSub Y) := qMod (Y ⧸ radSub Y)
  exact LinearEquiv.finrank_eq (qLinEquiv eQ)

private lemma d1_eq_of_equiv {X Y : Type} [AddCommGroup X] [Module Alg X]
    [AddCommGroup Y] [Module Alg Y] (e : X ≃ₗ[Alg] Y) :
    d1 X = d1 Y := by
  let eR : radSub X ≃ₗ[Alg] radSub Y :=
    e.submoduleMap (radSub X) ≪≫ₗ LinearEquiv.ofEq _ _ (map_radSub_eq_of_equiv e)
  letI : Module ℚ (radSub X) := qMod (radSub X)
  letI : Module ℚ (radSub Y) := qMod (radSub Y)
  exact LinearEquiv.finrank_eq (qLinEquiv eR)

private lemma qFinrank_eq_d0_add_d1 {X : Type} [AddCommGroup X] [Module Alg X]
    (hfin : @Module.Finite ℚ X _ _ (qMod X)) :
    d0 X + d1 X = qFinrank X := by
  letI : Module ℚ X := qMod X
  let R : Submodule ℚ X :=
    { carrier := (radSub X : Set X)
      add_mem' := (radSub X).add_mem'
      zero_mem' := (radSub X).zero_mem'
      smul_mem' := fun q x hx => (radSub X).smul_mem (⟨q, 0, 0, 0⟩ : Alg) hx }
  have h1 : Module.finrank ℚ (X ⧸ R) + Module.finrank ℚ R = Module.finrank ℚ X :=
    Submodule.finrank_quotient_add_finrank R
  have eR : @LinearEquiv ℚ ℚ _ _ (RingHom.id ℚ) (RingHom.id ℚ) _ _ R (radSub X) _ _ _ (qMod (radSub X)) :=
    { toFun := fun x => ⟨x.1, x.2⟩
      invFun := fun x => ⟨x.1, x.2⟩
      left_inv := fun _ => rfl
      right_inv := fun _ => rfl
      map_add' := fun _ _ => rfl
      map_smul' := fun _ _ => rfl }
  have eQ : @LinearEquiv ℚ ℚ _ _ (RingHom.id ℚ) (RingHom.id ℚ) _ _ (X ⧸ R) (X ⧸ radSub X) _ _ _ (qMod (X ⧸ radSub X)) :=
    { toFun := Quotient.lift (Submodule.Quotient.mk (p := radSub X)) (fun a b hab =>
        Quotient.sound hab)
      invFun := Quotient.lift (Submodule.Quotient.mk (p := R)) (fun a b hab =>
        Quotient.sound hab)
      left_inv := fun x => Quotient.inductionOn' x (fun _ => rfl)
      right_inv := fun x => Quotient.inductionOn' x (fun _ => rfl)
      map_add' := fun x y => Quotient.inductionOn₂' x y (fun _ _ => rfl)
      map_smul' := fun q x => Quotient.inductionOn' x (fun _ => rfl) }
  have hd0 : d0 X = Module.finrank ℚ (X ⧸ R) := (LinearEquiv.finrank_eq eQ).symm
  have hd1 : d1 X = Module.finrank ℚ R := (LinearEquiv.finrank_eq eR).symm
  rw [hd0, hd1]
  exact h1

-- Key theorem: every projective cover of a finite-dim Alg-module X is isomorphic to Fin (d0 X) → Alg
private lemma projective_cover_structure {X P : Type} [AddCommGroup X] [Module Alg X]
    [AddCommGroup P] [Module Alg P]
    (hfin : @Module.Finite ℚ X _ _ (qMod X))
    (π : P →ₗ[Alg] X) (hcov : IsProjectiveCover π) :
    ∃ (φ : (Fin (d0 X) → Alg) ≃ₗ[Alg] P),
      ∀ p ∈ LinearMap.ker π, p ∈ radSub P := by
  letI : Module ℚ X := qMod X
  letI : Module ℚ (X ⧸ radSub X) := qMod (X ⧸ radSub X)
  have hfinQ : Module.Finite ℚ (X ⧸ radSub X) := by
    let qmk : X →ₗ[ℚ] (X ⧸ radSub X) := qLin (radSub X).mkQ
    exact Module.Finite.of_surjective qmk (fun y => Submodule.mkQ_surjective (radSub X) y)
  let d := d0 X
  let b : Module.Basis (Fin d) ℚ (X ⧸ radSub X) := Module.finBasis ℚ (X ⧸ radSub X)
  have hliftX : ∀ i : Fin d, ∃ x : X, Submodule.Quotient.mk (p := radSub X) x = b i :=
    fun i => Submodule.mkQ_surjective (radSub X) (b i)
  choose x hx using hliftX
  have hliftP : ∀ i : Fin d, ∃ p : P, π p = x i := fun i => hcov.2.1 (x i)
  choose p hp using hliftP
  let φ : (Fin d → Alg) →ₗ[Alg] P :=
    { toFun := fun f => ∑ i : Fin d, f i • p i
      map_add' := fun f g => by simp only [Pi.add_apply, add_smul, Finset.sum_add_distrib]
      map_smul' := fun a f => by simp only [Pi.smul_apply, smul_eq_mul, mul_smul, Finset.smul_sum, RingHom.id_apply] }
  -- Step 1: every m : X is in range (π ∘ φ) + radSub X
  have hmod : ∀ m : X, ∃ f : Fin d → Alg, m - π (φ f) ∈ radSub X := by
    intro m
    let c : Fin d → ℚ := b.repr (Submodule.Quotient.mk (p := radSub X) m)
    refine ⟨fun i => ⟨c i, 0, 0, 0⟩, ?_⟩
    have hsum : Submodule.Quotient.mk (p := radSub X) (π (φ (fun i => ⟨c i, 0, 0, 0⟩))) =
        Submodule.Quotient.mk (p := radSub X) m := by
      have h1 : π (φ (fun i => ⟨c i, 0, 0, 0⟩)) = ∑ i : Fin d, (⟨c i, 0, 0, 0⟩ : Alg) • x i := by
        simp only [φ, LinearMap.coe_mk, AddHom.coe_mk, map_sum, map_smul, hp]
      rw [h1]
      have h2 : Submodule.Quotient.mk (p := radSub X) (∑ i : Fin d, (⟨c i, 0, 0, 0⟩ : Alg) • x i) =
          ∑ i : Fin d, c i • b i := by
        rw [← Submodule.mkQ_apply, map_sum]
        congr 1; funext i
        rw [map_smul, Submodule.mkQ_apply, hx i]
        rfl
      rw [h2]
      exact b.sum_repr (Submodule.Quotient.mk (p := radSub X) m)
    exact (Submodule.Quotient.eq (radSub X)).1 hsum.symm
  -- Step 2: π ∘ φ is surjective (by 3-step radical nilpotency)
  have hsurj_comp : Function.Surjective (π.comp φ) := by
    intro m
    rcases hmod m with ⟨f0, u0, v0, w0, h0⟩
    -- m - π (φ f0) = algX • u0 + algY • v0 + algS • w0
    rcases hmod u0 with ⟨fu, hru⟩
    rcases hmod v0 with ⟨fv, hrv⟩
    rcases hmod w0 with ⟨fw, hrw⟩
    obtain ⟨zu, hzu⟩ := algX_smul_radSub hru
    obtain ⟨zv, hzv⟩ := algY_smul_radSub hrv
    have hsw : algS • (w0 - π (φ fw)) = 0 := algS_smul_radSub hrw
    rcases hmod zu with ⟨fzu, hrzu⟩
    rcases hmod zv with ⟨fzv, hrzv⟩
    have hszu : algS • (zu - π (φ fzu)) = 0 := algS_smul_radSub hrzu
    have hszv : algS • (zv - π (φ fzv)) = 0 := algS_smul_radSub hrzv
    have hu_eq : algX • u0 = π (φ (algX • fu + algS • fzu)) := by
      have h1 : algX • u0 - algX • π (φ fu) = algS • zu := by rw [← smul_sub, hzu]
      have h2 : algS • zu = algS • π (φ fzu) := sub_eq_zero.1 (by rw [← smul_sub]; exact hszu)
      have h3 : algX • u0 = algX • π (φ fu) + algS • π (φ fzu) := eq_add_of_sub_eq' (h1.trans h2)
      rw [h3, map_add, map_smul, map_smul, map_add, map_smul, map_smul]
    have hv_eq : algY • v0 = π (φ (algY • fv + algS • fzv)) := by
      have h1 : algY • v0 - algY • π (φ fv) = algS • zv := by rw [← smul_sub, hzv]
      have h2 : algS • zv = algS • π (φ fzv) := sub_eq_zero.1 (by rw [← smul_sub]; exact hszv)
      have h3 : algY • v0 = algY • π (φ fv) + algS • π (φ fzv) := eq_add_of_sub_eq' (h1.trans h2)
      rw [h3, map_add, map_smul, map_smul, map_add, map_smul, map_smul]
    have hw_eq : algS • w0 = π (φ (algS • fw)) := by
      have h2 : algS • w0 = algS • π (φ fw) := sub_eq_zero.1 (by rw [← smul_sub]; exact hsw)
      rw [h2, map_smul, map_smul]
    refine ⟨f0 + (algX • fu + algS • fzu) + (algY • fv + algS • fzv) + algS • fw, ?_⟩
    have hsplit : (π.comp φ) (f0 + (algX • fu + algS • fzu) + (algY • fv + algS • fzv) + algS • fw) =
        π (φ f0) + π (φ (algX • fu + algS • fzu)) + π (φ (algY • fv + algS • fzv)) + π (φ (algS • fw)) := by
      simp only [LinearMap.comp_apply, map_add]
    rw [hsplit, ← hu_eq, ← hv_eq, ← hw_eq]
    have hm_eq : m = π (φ f0) + (algX • u0 + algY • v0 + algS • w0) := eq_add_of_sub_eq' h0.symm
    rw [hm_eq]; abel
  -- Step 3: φ is surjective (by superfluousness of ker π)
  have hsurj_φ : Function.Surjective φ := by
    have hsup : LinearMap.ker π ⊔ LinearMap.range φ = ⊤ := by
      rw [eq_top_iff]
      intro q _
      rcases hsurj_comp (π q) with ⟨f, hf⟩
      have hk : q - φ f ∈ LinearMap.ker π := by
        rw [LinearMap.mem_ker, map_sub, sub_eq_zero]; exact hf.symm
      have hq : q = (q - φ f) + φ f := by abel
      rw [hq]
      exact Submodule.add_mem_sup hk ⟨f, rfl⟩
    have htop : LinearMap.range φ = ⊤ := hcov.2.2 (LinearMap.range φ) hsup
    intro q
    have : q ∈ LinearMap.range φ := by rw [htop]; trivial
    exact this
  -- Step 4: Any f with π (φ f) = 0 has (f i).c = 0 for all i
  have hker_c : ∀ f : Fin d → Alg, π (φ f) = 0 → ∀ i : Fin d, (f i).c = 0 := by
    intro f hf
    have hq0 : ∑ i : Fin d, (f i).c • b i = 0 := by
      have h1 : Submodule.Quotient.mk (p := radSub X) (π (φ f)) = 0 := by rw [hf]; rfl
      have h2 : π (φ f) - ∑ i : Fin d, (⟨(f i).c, 0, 0, 0⟩ : Alg) • x i ∈ radSub X := by
        have hpf : π (φ f) = ∑ i : Fin d, f i • x i := by
          simp only [φ, LinearMap.coe_mk, AddHom.coe_mk, map_sum, map_smul, hp]
        rw [hpf, ← Finset.sum_sub_distrib]
        exact Submodule.sum_mem (radSub X) (fun i _ => algMap_eq_smul_one (f i) (x i))
      have h3 : Submodule.Quotient.mk (p := radSub X) (∑ i : Fin d, (⟨(f i).c, 0, 0, 0⟩ : Alg) • x i) = 0 := by
        have := (Submodule.Quotient.eq (radSub X)).2 h2
        rw [h1] at this
        exact this.symm
      have h4 : Submodule.Quotient.mk (p := radSub X) (∑ i : Fin d, (⟨(f i).c, 0, 0, 0⟩ : Alg) • x i) =
          ∑ i : Fin d, (f i).c • b i := by
        rw [← Submodule.mkQ_apply, map_sum]
        congr 1; funext i
        rw [map_smul, Submodule.mkQ_apply, hx i]
        rfl
      exact h4.symm.trans h3
    have hli := Fintype.linearIndependent_iff.1 b.linearIndependent (fun i => (f i).c) hq0
    exact hli
  -- Step 5: φ splits (since P is projective), so ker φ = ⊥ by 3-step nilpotency
  haveI : Module.Projective Alg P := hcov.1
  obtain ⟨ψ, hψ⟩ := Module.projective_lifting_property φ LinearMap.id hsurj_φ
  let e : (Fin d → Alg) →ₗ[Alg] (Fin d → Alg) := LinearMap.id - ψ.comp φ
  have he_ker : ∀ z, φ (e z) = 0 := fun z => by
    simp only [e, LinearMap.sub_apply, LinearMap.id_apply, LinearMap.comp_apply, map_sub]
    have h1 := congrArg (fun M : P →ₗ[Alg] P => M (φ z)) hψ
    simp only [LinearMap.comp_apply, LinearMap.id_apply] at h1
    rw [h1, sub_self]
  have he_fix : ∀ k, φ k = 0 → e k = k := fun k hk => by
    simp [e, hk]
  have hker_c' : ∀ k, φ k = 0 → ∀ i, (k i).c = 0 := fun k hk =>
    hker_c k (by rw [hk, map_zero])
  have hker_decomp : ∀ k, φ k = 0 →
      ∃ k1 k2 k3 : Fin d → Alg, φ k1 = 0 ∧ φ k2 = 0 ∧ φ k3 = 0 ∧
        k = algX • k1 + algY • k2 + algS • k3 := by
    intro k hk
    let u1 : Fin d → Alg := fun i => ⟨(k i).x, 0, 0, 0⟩
    let u2 : Fin d → Alg := fun i => ⟨(k i).y, 0, 0, 0⟩
    let u3 : Fin d → Alg := fun i => ⟨(k i).s, 0, 0, 0⟩
    have hk_eq : k = algX • u1 + algY • u2 + algS • u3 := by
      funext i
      have hc := hker_c' k hk i
      apply Alg.ext <;>
        simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul, u1, u2, u3, algX, algY, algS,
          Alg.mul_c, Alg.mul_x, Alg.mul_y, Alg.mul_s, Alg.add_c, Alg.add_x, Alg.add_y, Alg.add_s] <;> linarith
    refine ⟨e u1, e u2, e u3, he_ker u1, he_ker u2, he_ker u3, ?_⟩
    have := congrArg e hk_eq
    rw [he_fix k hk, map_add, map_add, map_smul, map_smul, map_smul] at this
    exact this
  have hker_xy : ∀ k, φ k = 0 → ∀ i, (k i).x = 0 ∧ (k i).y = 0 := by
    intro k hk i
    rcases hker_decomp k hk with ⟨k1, k2, k3, hk1, hk2, hk3, rfl⟩
    have c1 := hker_c' k1 hk1 i
    have c2 := hker_c' k2 hk2 i
    have c3 := hker_c' k3 hk3 i
    constructor <;>
      simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul, algX, algY, algS,
        Alg.mul_x, Alg.mul_y, Alg.add_x, Alg.add_y] <;> linarith
  have hinj_φ : Function.Injective φ := by
    rw [injective_iff_map_eq_zero]
    intro k hk
    rcases hker_decomp k hk with ⟨k1, k2, k3, hk1, hk2, hk3, rfl⟩
    funext i
    have c1 := hker_c' k1 hk1 i
    have c2 := hker_c' k2 hk2 i
    have c3 := hker_c' k3 hk3 i
    obtain ⟨x1, y1⟩ := hker_xy k1 hk1 i
    obtain ⟨x2, y2⟩ := hker_xy k2 hk2 i
    obtain ⟨x3, y3⟩ := hker_xy k3 hk3 i
    apply Alg.ext <;>
      simp only [Pi.add_apply, Pi.smul_apply, Pi.zero_apply, smul_eq_mul, algX, algY, algS,
        Alg.mul_c, Alg.mul_x, Alg.mul_y, Alg.mul_s, Alg.add_c, Alg.add_x, Alg.add_y, Alg.add_s,
        Alg.zero_c, Alg.zero_x, Alg.zero_y, Alg.zero_s] <;>
      linarith
  refine ⟨LinearEquiv.ofBijective φ ⟨hinj_φ, hsurj_φ⟩, ?_⟩
  intro q hq
  rcases hsurj_φ q with ⟨f, rfl⟩
  have hfc := hker_c f hq
  have hf_mem : f ∈ radSub (Fin d → Alg) := by
    refine ⟨fun i => ⟨(f i).x, 0, 0, 0⟩, fun i => ⟨(f i).y, 0, 0, 0⟩, fun i => ⟨(f i).s, 0, 0, 0⟩, ?_⟩
    funext i
    have hc := hfc i
    apply Alg.ext <;>
      simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul, algX, algY, algS,
        Alg.mul_c, Alg.mul_x, Alg.mul_y, Alg.mul_s, Alg.add_c, Alg.add_x, Alg.add_y, Alg.add_s] <;> linarith
  exact map_radSub_le φ ⟨f, hf_mem, rfl⟩

-- Step invariant for syzygies when algS • X = 0 and d1 X < d0 X

private lemma syzygy_dim_bounds {X Y : Type} [AddCommGroup X] [Module Alg X]
    [AddCommGroup Y] [Module Alg Y]
    (hfinX : @Module.Finite ℚ X _ _ (qMod X))
    (hsyz : IsSyzygy Alg (ModuleCat.of Alg X) (ModuleCat.of Alg Y)) :
    @Module.Finite ℚ Y _ _ (qMod Y) ∧
    (∀ y : Y, algS • y = 0) ∧
    qFinrank Y + qFinrank X = 4 * d0 X ∧
    d1 Y ≤ d0 X := by
  rcases hsyz with ⟨P, π, hcov, ⟨eY⟩⟩
  obtain ⟨φ, hker_rad⟩ := projective_cover_structure hfinX π hcov
  letI : Module ℚ X := qMod X
  letI : Module ℚ Y := qMod Y
  letI : Module ℚ P := qMod P
  letI : Module ℚ (Fin (d0 X) → Alg) := qMod (Fin (d0 X) → Alg)
  -- Check qMod on (Fin d → Alg) matches standard Pi.module ℚ (Fin d → Alg)
  have hfinF : @Module.Finite ℚ (Fin (d0 X) → Alg) _ _ (qMod (Fin (d0 X) → Alg)) := by
    let eF : @LinearEquiv ℚ ℚ _ _ (RingHom.id ℚ) (RingHom.id ℚ) _ _
        (Fin (d0 X) → Alg) (Fin (d0 X) → Fin 4 → ℚ) _ _ (qMod (Fin (d0 X) → Alg)) _ :=
      { toFun := fun f i => algEquiv (f i)
        invFun := fun g i => algEquiv.symm (g i)
        left_inv := fun f => by funext i; exact algEquiv.symm_apply_apply (f i)
        right_inv := fun g => by funext i; exact algEquiv.apply_symm_apply (g i)
        map_add' := fun f g => by funext i j; fin_cases j <;> rfl
        map_smul' := fun q f => by funext i j; fin_cases j <;> simp [qMod_smul, algEquiv, Alg.mul_c, Alg.mul_x, Alg.mul_y, Alg.mul_s] }
    exact Module.Finite.equiv eF.symm
  have hrankF : qFinrank (Fin (d0 X) → Alg) = 4 * d0 X := by
    let eF : @LinearEquiv ℚ ℚ _ _ (RingHom.id ℚ) (RingHom.id ℚ) _ _
        (Fin (d0 X) → Alg) (Fin (d0 X) → Fin 4 → ℚ) _ _ (qMod (Fin (d0 X) → Alg)) _ :=
      { toFun := fun f i => algEquiv (f i)
        invFun := fun g i => algEquiv.symm (g i)
        left_inv := fun f => by funext i; exact algEquiv.symm_apply_apply (f i)
        right_inv := fun g => by funext i; exact algEquiv.apply_symm_apply (g i)
        map_add' := fun f g => by funext i j; fin_cases j <;> rfl
        map_smul' := fun q f => by funext i j; fin_cases j <;> simp [qMod_smul, algEquiv, Alg.mul_c, Alg.mul_x, Alg.mul_y, Alg.mul_s] }
    change Module.finrank ℚ (Fin (d0 X) → Alg) = 4 * d0 X
    rw [LinearEquiv.finrank_eq eF, Module.finrank_pi_fintype]
    simp [Module.finrank_fin_fun, mul_comm]
  have hfinP : Module.Finite ℚ P := Module.Finite.equiv (qLinEquiv φ)
  have hrankP : qFinrank P = 4 * d0 X := (qFinrank_eq_of_equiv φ).symm.trans hrankF
  letI : Module ℚ (LinearMap.ker π) := qMod (LinearMap.ker π)
  -- ker π as a Q-submodule of P
  let KQ : Submodule ℚ P := LinearMap.ker (qLin π)
  have hfinK : Module.Finite ℚ (LinearMap.ker π) := by
    let eK : @LinearEquiv ℚ ℚ _ _ (RingHom.id ℚ) (RingHom.id ℚ) _ _
        KQ (LinearMap.ker π) _ _ _ (qMod (LinearMap.ker π)) :=
      { toFun := fun x => ⟨x.1, LinearMap.mem_ker.2 (LinearMap.mem_ker.1 x.2)⟩
        invFun := fun x => ⟨x.1, LinearMap.mem_ker.2 (LinearMap.mem_ker.1 x.2)⟩
        left_inv := fun _ => rfl
        right_inv := fun _ => rfl
        map_add' := fun _ _ => rfl
        map_smul' := fun _ _ => rfl }
    exact Module.Finite.equiv eK
  have hfinY : Module.Finite ℚ Y := Module.Finite.equiv (qLinEquiv eY)
  have hrank_add : qFinrank Y + qFinrank X = 4 * d0 X := by
    have hrng : LinearMap.range (qLin π) = ⊤ := by
      rw [LinearMap.range_eq_top]; exact fun y => hcov.2.1 y
    have hkn : Module.finrank ℚ (LinearMap.range (qLin π)) + Module.finrank ℚ KQ = Module.finrank ℚ P :=
      LinearMap.finrank_range_add_finrank_ker (qLin π)
    have hr1 : Module.finrank ℚ (LinearMap.range (qLin π)) = Module.finrank ℚ X := by
      rw [hrng]; exact finrank_top ℚ X
    have eK : @LinearEquiv ℚ ℚ _ _ (RingHom.id ℚ) (RingHom.id ℚ) _ _
        KQ (LinearMap.ker π) _ _ _ (qMod (LinearMap.ker π)) :=
      { toFun := fun x => ⟨x.1, LinearMap.mem_ker.2 (LinearMap.mem_ker.1 x.2)⟩
        invFun := fun x => ⟨x.1, LinearMap.mem_ker.2 (LinearMap.mem_ker.1 x.2)⟩
        left_inv := fun _ => rfl
        right_inv := fun _ => rfl
        map_add' := fun _ _ => rfl
        map_smul' := fun _ _ => rfl }
    have hr2 : qFinrank Y = Module.finrank ℚ KQ := by
      rw [← qFinrank_eq_of_equiv eY]
      exact (LinearEquiv.finrank_eq eK).symm
    change qFinrank Y + Module.finrank ℚ X = 4 * d0 X
    rw [hr2, ← hr1]
    have hp4 : Module.finrank ℚ P = 4 * d0 X := hrankP
    omega
  have hS0 : ∀ y : Y, algS • y = 0 := by
    intro y
    have hmem : (eY.symm y).1 ∈ radSub P := hker_rad (eY.symm y).1 (eY.symm y).2
    have h0 : algS • (eY.symm y).1 = 0 := algS_smul_radSub hmem
    have h1 : algS • eY.symm y = 0 := Subtype.ext h0
    have h2 := congrArg eY h1
    simpa [map_smul] using h2
  have hd1 : d1 Y ≤ d0 X := by
    rw [← d1_eq_of_equiv eY]
    -- Map radSub (ker π) injectively into Fin (d0 X) → ℚ via s-coordinates of φ.symm
    letI : Module ℚ (radSub (LinearMap.ker π)) := qMod (radSub (LinearMap.ker π))
    let proj : radSub (LinearMap.ker π) →ₗ[ℚ] (Fin (d0 X) → ℚ) :=
      { toFun := fun r i => (φ.symm r.1.1 i).s
        map_add' := fun r1 r2 => by funext i; simp [map_add, Alg.add_s]
        map_smul' := fun q r => by
          funext i
          change (φ.symm ((⟨q, 0, 0, 0⟩ : Alg) • r.1.1) i).s = q * (φ.symm r.1.1 i).s
          rw [map_smul]
          simp [Alg.mul_s] }
    have hinj : Function.Injective proj := by
      rw [injective_iff_map_eq_zero]
      intro r hr
      apply Subtype.ext; apply Subtype.ext
      apply φ.symm.injective
      simp only [ZeroMemClass.coe_zero, map_zero]
      -- r.1 ∈ radSub (ker π) ⇒ φ.symm r.1.1 ∈ radSub (radSub (Fin d → Alg))
      rcases r.2 with ⟨u, v, w, hruvw⟩
      have hu : u.1 ∈ radSub P := hker_rad u.1 u.2
      have hv : v.1 ∈ radSub P := hker_rad v.1 v.2
      have hw : w.1 ∈ radSub P := hker_rad w.1 w.2
      obtain ⟨zu, hzu⟩ := algX_smul_radSub hu
      obtain ⟨zv, hzv⟩ := algY_smul_radSub hv
      have hsw : algS • w.1 = 0 := algS_smul_radSub hw
      have hr_eq : r.1.1 = algS • (zu + zv) := by
        have hval := congrArg Subtype.val hruvw
        change algX • u.1 + algY • v.1 + algS • w.1 = r.1.1 at hval
        rw [← hval, hzu, hzv, hsw, add_zero, smul_add]
      funext i
      have hsi : (φ.symm r.1.1 i).s = 0 := congrFun hr i
      have h_eq : φ.symm r.1.1 i = algS * φ.symm (zu + zv) i := by
        rw [hr_eq, map_smul]; rfl
      rw [h_eq] at hsi ⊢
      apply Alg.ext
      · simp [algS, Alg.mul_c, Alg.zero_c]
      · simp [algS, Alg.mul_x, Alg.zero_x]
      · simp [algS, Alg.mul_y, Alg.zero_y]
      · exact hsi
    have hle := LinearMap.finrank_le_finrank_of_injective hinj
    rw [Module.finrank_fin_fun] at hle
    exact hle
  exact ⟨hfinY, hS0, hrank_add, hd1⟩

private lemma syzygy_strict_inc {X Y : ModuleCat.{0} Alg}
    (hfinX : @Module.Finite ℚ X _ _ (qMod X))
    (hgt : d1 X < d0 X)
    (hsyz : IsSyzygy Alg X Y) :
    @Module.Finite ℚ Y _ _ (qMod Y) ∧ d1 Y < d0 Y ∧ d0 X < d0 Y := by
  obtain ⟨hfinY, _, hrank_add, hd1⟩ := syzygy_dim_bounds hfinX hsyz
  have hX := qFinrank_eq_d0_add_d1 hfinX
  have hY := qFinrank_eq_d0_add_d1 hfinY
  exact ⟨hfinY, by omega, by omega⟩

private lemma transGen_strict_inc {X Y : ModuleCat.{0} Alg}
    (hfinX : @Module.Finite ℚ X _ _ (qMod X))
    (hgt : d1 X < d0 X)
    (htr : Relation.TransGen (IsSyzygy Alg) X Y) :
    @Module.Finite ℚ Y _ _ (qMod Y) ∧ d1 Y < d0 Y ∧ d0 X < d0 Y := by
  induction htr with
  | single h => exact syzygy_strict_inc hfinX hgt h
  | tail _ hstep ih =>
    obtain ⟨hfinM, hgtM, hltM⟩ := ih
    obtain ⟨hfinZ, hgtZ, hltZ⟩ := syzygy_strict_inc hfinM hgtM hstep
    exact ⟨hfinZ, hgtZ, lt_trans hltM hltZ⟩

private lemma not_periodic_of_d1_lt_d0 {X : ModuleCat.{0} Alg}
    (hfinX : @Module.Finite ℚ X _ _ (qMod X))
    (hgt : d1 X < d0 X) : ¬ IsPeriodic Alg X := by
  intro hper
  obtain ⟨_, _, hlt⟩ := transGen_strict_inc hfinX hgt hper
  exact lt_irrefl _ hlt

-- Projective modules are not periodic (if nontrivial)

private lemma syzygy_of_projective_subsingleton {X Y : ModuleCat.{0} Alg}
    (hproj : Module.Projective Alg X) (hsyz : IsSyzygy Alg X Y) : Subsingleton Y := by
  rcases hsyz with ⟨P, π, hcov, ⟨eY⟩⟩
  obtain ⟨σ, hσ⟩ := Module.projective_lifting_property π LinearMap.id hcov.2.1
  have hsup : LinearMap.ker π ⊔ LinearMap.range σ = ⊤ := by
    rw [eq_top_iff]
    intro p _
    have hk : p - σ (π p) ∈ LinearMap.ker π := by
      rw [LinearMap.mem_ker, map_sub]
      have h1 := congrArg (fun M : X →ₗ[Alg] X => M (π p)) hσ
      simp only [LinearMap.comp_apply, LinearMap.id_apply] at h1
      rw [h1, sub_self]
    have hp : p = (p - σ (π p)) + σ (π p) := by abel
    rw [hp]
    exact Submodule.add_mem_sup hk ⟨π p, rfl⟩
  have htop : LinearMap.range σ = ⊤ := hcov.2.2 (LinearMap.range σ) hsup
  have hker0 : LinearMap.ker π = ⊥ := by
    rw [eq_bot_iff]
    intro p hp
    have : p ∈ LinearMap.range σ := by rw [htop]; trivial
    rcases this with ⟨x, rfl⟩
    have h1 := congrArg (fun M : X →ₗ[Alg] X => M x) hσ
    simp only [LinearMap.comp_apply, LinearMap.id_apply] at h1
    rw [LinearMap.mem_ker.1 hp] at h1
    rw [← h1, map_zero]
    rfl
  refine ⟨fun a b => ?_⟩
  apply eY.symm.injective
  apply Subtype.ext
  have ha : (eY.symm a).1 = 0 := (Submodule.mem_bot Alg).1 (hker0 ▸ (eY.symm a).2)
  have hb : (eY.symm b).1 = 0 := (Submodule.mem_bot Alg).1 (hker0 ▸ (eY.symm b).2)
  rw [ha, hb]

private lemma syzygy_of_subsingleton {X Y : ModuleCat.{0} Alg}
    (hsub : Subsingleton X) (hsyz : IsSyzygy Alg X Y) : Subsingleton Y := by
  rcases hsyz with ⟨P, π, hcov, ⟨eY⟩⟩
  have hker : LinearMap.ker π = ⊤ := by
    rw [eq_top_iff]; intro p _; rw [LinearMap.mem_ker]; exact Subsingleton.elim _ _
  have hbot : (⊥ : Submodule Alg P) = ⊤ := hcov.2.2 ⊥ (by rw [hker, top_sup_eq])
  refine ⟨fun a b => ?_⟩
  apply eY.symm.injective
  apply Subtype.ext
  have ha : (eY.symm a).1 = 0 := (Submodule.mem_bot Alg).1 (by rw [hbot]; trivial)
  have hb : (eY.symm b).1 = 0 := (Submodule.mem_bot Alg).1 (by rw [hbot]; trivial)
  rw [ha, hb]

private lemma transGen_of_projective_subsingleton {X Y : ModuleCat.{0} Alg}
    (hproj : Module.Projective Alg X) (htr : Relation.TransGen (IsSyzygy Alg) X Y) :
    Subsingleton Y := by
  induction htr with
  | single h => exact syzygy_of_projective_subsingleton hproj h
  | tail _ hstep ih => exact syzygy_of_subsingleton ih hstep

private lemma not_periodic_of_projective_nontrivial {X : ModuleCat.{0} Alg}
    (hproj : Module.Projective Alg X) (hnt : Nontrivial X) : ¬ IsPeriodic Alg X := by
  intro hper
  exact not_nontrivial_iff_subsingleton.2 (transGen_of_projective_subsingleton hproj hper) hnt

-- Part 3: The 2-dimensional left ideals and the left-orthogonal map T

private def idealOf (u : ℚ × ℚ) : Submodule Alg Alg where
  carrier := {a : Alg | a.c = 0 ∧ ∃ r : ℚ, a.x = r * u.1 ∧ a.y = r * u.2}
  add_mem' := by
    rintro a b ⟨ha, r1, hx1, hy1⟩ ⟨hb, r2, hx2, hy2⟩
    refine ⟨by simp [Alg.add_c, ha, hb], r1 + r2, ?_, ?_⟩
    · simp only [Alg.add_x, hx1, hx2]; ring
    · simp only [Alg.add_y, hy1, hy2]; ring
  zero_mem' := ⟨rfl, 0, by simp [Alg.zero_x], by simp [Alg.zero_y]⟩
  smul_mem' := by
    rintro a b ⟨hb, r, hx, hy⟩
    refine ⟨by simp [Alg.mul_c, hb], a.c * r, ?_, ?_⟩
    · change a.c * b.x + a.x * b.c = a.c * r * u.1; rw [hb, hx]; ring
    · change a.c * b.y + a.y * b.c = a.c * r * u.2; rw [hb, hy]; ring

private lemma idealOf_finrank {u : ℚ × ℚ} (hu : u ≠ (0, 0)) :
    qFinrank (idealOf u) = 2 := by
  letI : Module ℚ (idealOf u) := qMod (idealOf u)
  have hu_ne : u.1 ≠ 0 ∨ u.2 ≠ 0 := by
    by_contra h; push_neg at h; exact hu (Prod.ext h.1 h.2)
  let e : (Fin 2 → ℚ) ≃ₗ[ℚ] idealOf u :=
    { toFun := fun f => ⟨⟨0, f 0 * u.1, f 0 * u.2, f 1⟩, rfl, f 0, rfl, rfl⟩
      invFun := fun a =>
        if u.1 ≠ 0 then ![a.1.x / u.1, a.1.s] else ![a.1.y / u.2, a.1.s]
      left_inv := fun f => by
        funext i
        split_ifs with h1
        · fin_cases i
          · simp [mul_div_cancel_right₀ _ h1]
          · rfl
        · have h2 : u.2 ≠ 0 := hu_ne.resolve_left h1
          fin_cases i
          · simp [mul_div_cancel_right₀ _ h2]
          · rfl
      right_inv := fun a => by
        rcases a with ⟨a, hac, r, hax, hay⟩
        apply Subtype.ext
        split_ifs with h1
        · apply Alg.ext
          · exact hac.symm
          · simp [hax, mul_div_cancel_right₀ _ h1]
          · simp [hax, hay, mul_div_cancel_right₀ _ h1]
          · rfl
        · have h2 : u.2 ≠ 0 := hu_ne.resolve_left h1
          apply Alg.ext
          · exact hac.symm
          · simp [hax, hay, mul_div_cancel_right₀ _ h2]
          · simp [hay, mul_div_cancel_right₀ _ h2]
          · rfl
      map_add' := fun f g => by
        apply Subtype.ext; apply Alg.ext <;>
          simp only [Submodule.coe_add, Pi.add_apply, Alg.add_c, Alg.add_x, Alg.add_y, Alg.add_s] <;> ring
      map_smul' := fun q f => by
        apply Subtype.ext; apply Alg.ext <;>
          simp only [RingHom.id_apply, Pi.smul_apply, smul_eq_mul, qMod_smul,
            Submodule.coe_smul_of_tower, Alg.mul_c, Alg.mul_x, Alg.mul_y, Alg.mul_s] <;> ring }
  change Module.finrank ℚ (idealOf u) = 2
  rw [← LinearEquiv.finrank_eq e, Module.finrank_fin_fun]

private lemma idealOf_finite {u : ℚ × ℚ} (hu : u ≠ (0, 0)) :
    @Module.Finite ℚ (idealOf u) _ _ (qMod (idealOf u)) := by
  letI : Module ℚ (idealOf u) := qMod (idealOf u)
  let emb : idealOf u →ₗ[ℚ] Alg :=
    { toFun := fun a => a.1
      map_add' := fun _ _ => rfl
      map_smul' := fun q a => by
        change ((⟨q, 0, 0, 0⟩ : Alg) * a.1) = q • a.1
        apply Alg.ext <;>
          simp only [Alg.mul_c, Alg.mul_x, Alg.mul_y, Alg.mul_s, Alg.smul_c, Alg.smul_x, Alg.smul_y, Alg.smul_s] <;> ring }
  exact Module.Finite.of_injective emb Subtype.val_injective

private lemma idealOf_d0 {u : ℚ × ℚ} (hu : u ≠ (0, 0)) : d0 (idealOf u) = 1 := by
  have hfin := idealOf_finite hu
  have hsum := qFinrank_eq_d0_add_d1 hfin
  have h2 := idealOf_finrank hu
  -- Show d1 (idealOf u) = 1: radSub (idealOf u) is spanned by algS
  let sElem : idealOf u := ⟨algS, rfl, 0, by simp [algS], by simp [algS]⟩
  have hs_mem : sElem ∈ radSub (idealOf u) := by
    let gElem : idealOf u := ⟨⟨0, u.1, u.2, 0⟩, rfl, 1, by ring, by ring⟩
    by_cases h1 : u.1 - u.2 ≠ 0
    · refine ⟨(⟨(u.1 - u.2)⁻¹, 0, 0, 0⟩ : Alg) • gElem, 0, 0, ?_⟩
      apply Subtype.ext; apply Alg.ext <;>
        simp only [Submodule.coe_add, Submodule.coe_smul_of_tower, ZeroMemClass.coe_zero, smul_eq_mul,
          sElem, gElem, algX, algY, algS,
          Alg.add_c, Alg.add_x, Alg.add_y, Alg.add_s,
          Alg.mul_c, Alg.mul_x, Alg.mul_y, Alg.mul_s,
          Alg.zero_c, Alg.zero_x, Alg.zero_y, Alg.zero_s]
      · ring
      · ring
      · ring
      · field_simp [h1]; ring
    · have h1eq : u.1 - u.2 = 0 := not_ne_iff.1 h1
      have h2' : u.1 + 2 * u.2 ≠ 0 := by
        intro h2z
        have hu1 : u.1 = 0 := by linarith
        have hu2 : u.2 = 0 := by linarith
        exact hu (Prod.ext hu1 hu2)
      refine ⟨0, (⟨(u.1 + 2 * u.2)⁻¹, 0, 0, 0⟩ : Alg) • gElem, 0, ?_⟩
      apply Subtype.ext; apply Alg.ext <;>
        simp only [Submodule.coe_add, Submodule.coe_smul_of_tower, ZeroMemClass.coe_zero, smul_eq_mul,
          sElem, gElem, algX, algY, algS,
          Alg.add_c, Alg.add_x, Alg.add_y, Alg.add_s,
          Alg.mul_c, Alg.mul_x, Alg.mul_y, Alg.mul_s,
          Alg.zero_c, Alg.zero_x, Alg.zero_y, Alg.zero_s]
      · ring
      · ring
      · ring
      · field_simp [h2']; ring
  have hd1 : d1 (idealOf u) = 1 := by
    letI : Module ℚ (radSub (idealOf u)) := qMod (radSub (idealOf u))
    let eR : ℚ ≃ₗ[ℚ] radSub (idealOf u) :=
      { toFun := fun q => ⟨⟨⟨0, 0, 0, q⟩, rfl, 0, by simp, by simp⟩, by
          have : (⟨⟨0, 0, 0, q⟩, rfl, 0, by simp, by simp⟩ : idealOf u) = (⟨q, 0, 0, 0⟩ : Alg) • sElem := by
            apply Subtype.ext; apply Alg.ext <;>
              simp only [Submodule.coe_smul_of_tower, smul_eq_mul, sElem, algS,
                Alg.mul_c, Alg.mul_x, Alg.mul_y, Alg.mul_s] <;> ring
          rw [this]; exact (radSub (idealOf u)).smul_mem _ hs_mem⟩
        invFun := fun r => r.1.1.s
        left_inv := fun _ => rfl
        right_inv := fun r => by
          rcases r with ⟨⟨a, ha⟩, u1, v1, w1, hruvw⟩
          apply Subtype.ext; apply Subtype.ext
          change (⟨0, 0, 0, a.s⟩ : Alg) = a
          have hval := congrArg Subtype.val hruvw
          change algX * u1.1 + algY * v1.1 + algS * w1.1 = a at hval
          rw [← hval]
          apply Alg.ext <;>
            simp [algX, algY, algS, Alg.add_c, Alg.add_x, Alg.add_y, Alg.add_s,
              Alg.mul_c, Alg.mul_x, Alg.mul_y, Alg.mul_s, u1.2.1, v1.2.1, w1.2.1]
        map_add' := fun p q => by
          apply Subtype.ext; apply Subtype.ext; apply Alg.ext <;>
            simp only [Submodule.coe_add, Alg.add_c, Alg.add_x, Alg.add_y, Alg.add_s] <;> ring
        map_smul' := fun p q => by
          apply Subtype.ext; apply Subtype.ext; apply Alg.ext <;>
            simp only [RingHom.id_apply, smul_eq_mul, qMod_smul, Submodule.coe_smul_of_tower,
              Alg.mul_c, Alg.mul_x, Alg.mul_y, Alg.mul_s] <;> ring }
    change Module.finrank ℚ (radSub (idealOf u)) = 1
    rw [← LinearEquiv.finrank_eq eR, Module.finrank_self]
  omega

private def mapT (u : ℚ × ℚ) : ℚ × ℚ := (u.1 + 2 * u.2, -u.1 + u.2)

private lemma mapT_ne_zero {u : ℚ × ℚ} (hu : u ≠ (0, 0)) : mapT u ≠ (0, 0) := by
  intro h
  have h1 := congrArg Prod.fst h
  have h2 := congrArg Prod.snd h
  dsimp [mapT] at h1 h2
  exact hu (Prod.ext (by linarith) (by linarith))

private lemma syzygy_of_idealOf {u : ℚ × ℚ} (hu : u ≠ (0, 0)) {Y : ModuleCat.{0} Alg}
    (hsyz : IsSyzygy Alg (ModuleCat.of Alg (idealOf u)) Y) :
    Nonempty (Y ≃ₗ[Alg] idealOf (mapT u)) := by
  rcases hsyz with ⟨P, π, hcov, ⟨eY⟩⟩
  obtain ⟨φ, _⟩ := projective_cover_structure (idealOf_finite hu) π hcov
  let e1 : Alg ≃ₗ[Alg] (Fin (d0 (idealOf u)) → Alg) :=
    { toFun := fun a _ => a
      invFun := fun f => f ⟨0, by rw [idealOf_d0 hu]; norm_num⟩
      left_inv := fun _ => rfl
      right_inv := fun f => by
        funext i
        have hi : i = ⟨0, by rw [idealOf_d0 hu]; norm_num⟩ := by
          apply Fin.ext
          have hlt : i.val < 1 := (idealOf_d0 hu) ▸ i.isLt
          dsimp only
          omega
        rw [hi]
      map_add' := fun _ _ => rfl
      map_smul' := fun _ _ => rfl }
  let eP : Alg ≃ₗ[Alg] P := e1.trans φ
  let π' : Alg →ₗ[Alg] idealOf u := π.comp eP.toLinearMap
  have hsurj' : Function.Surjective π' := hcov.2.1.comp eP.surjective
  let w : idealOf u := π' 1
  rcases w.2 with ⟨hwc, r, hwx, hwy⟩
  have hr : r ≠ 0 := by
    intro hr0
    have hwx0 : w.1.x = 0 := by rw [hwx, hr0, zero_mul]
    have hwy0 : w.1.y = 0 := by rw [hwy, hr0, zero_mul]
    let gElem : idealOf u := ⟨⟨0, u.1, u.2, 0⟩, rfl, 1, by ring, by ring⟩
    rcases hsurj' gElem with ⟨a, ha⟩
    have ha' : a • w = gElem := by
      have : π' a = a • π' 1 := by rw [← map_smul, smul_eq_mul, mul_one]
      rw [← this]; exact ha
    have hx := congrArg (fun z : idealOf u => z.1.x) ha'
    have hy := congrArg (fun z : idealOf u => z.1.y) ha'
    change a.c * w.1.x + a.x * w.1.c = u.1 at hx
    change a.c * w.1.y + a.y * w.1.c = u.2 at hy
    simp only [hwc, hwx0, hwy0] at hx hy
    exact hu (Prod.ext (by linarith) (by linarith))
  have hker_eq : LinearMap.ker π' = idealOf (mapT u) := by
    ext a
    rw [LinearMap.mem_ker]
    have hpa : π' a = a • w := by rw [← map_smul, smul_eq_mul, mul_one]
    rw [hpa]
    constructor
    · intro ha0
      have hx := congrArg (fun z : idealOf u => z.1.x) ha0
      have hy := congrArg (fun z : idealOf u => z.1.y) ha0
      have hs := congrArg (fun z : idealOf u => z.1.s) ha0
      change a.c * w.1.x + a.x * w.1.c = 0 at hx
      change a.c * w.1.y + a.y * w.1.c = 0 at hy
      change a.c * w.1.s + a.s * w.1.c + a.x * w.1.x - a.x * w.1.y + a.y * w.1.x + 2 * a.y * w.1.y = 0 at hs
      simp only [hwc, hwx, hwy] at hx hy hs
      have hac : a.c = 0 := by
        by_contra hc
        have hu1 : u.1 = 0 := by
          have : (a.c * r) * u.1 = 0 := by linarith
          exact (mul_eq_zero.1 this).resolve_left (mul_ne_zero hc hr)
        have hu2 : u.2 = 0 := by
          have : (a.c * r) * u.2 = 0 := by linarith
          exact (mul_eq_zero.1 this).resolve_left (mul_ne_zero hc hr)
        exact hu (Prod.ext hu1 hu2)
      rw [hac] at hs
      have horth : a.x * (u.1 - u.2) + a.y * (u.1 + 2 * u.2) = 0 := by
        have : r * (a.x * (u.1 - u.2) + a.y * (u.1 + 2 * u.2)) = 0 := by linarith
        exact (mul_eq_zero.1 this).resolve_left hr
      refine ⟨hac, ?_⟩
      by_cases h2 : u.1 + 2 * u.2 ≠ 0
      · refine ⟨a.x / (u.1 + 2 * u.2), ?_, ?_⟩
        · dsimp [mapT]; field_simp [h2]
        · dsimp [mapT]; field_simp [h2]; linarith
      · have h2eq : u.1 + 2 * u.2 = 0 := not_ne_iff.1 h2
        have h1 : -u.1 + u.2 ≠ 0 := by
          intro h1z; exact hu (Prod.ext (by linarith) (by linarith))
        refine ⟨a.y / (-u.1 + u.2), ?_, ?_⟩
        · dsimp [mapT]; field_simp [h1]; linarith
        · dsimp [mapT]; field_simp [h1]
    · rintro ⟨hac, t, hax, hay⟩
      apply Subtype.ext; apply Alg.ext
      · change a.c * w.1.c = 0; rw [hac, zero_mul]
      · change a.c * w.1.x + a.x * w.1.c = 0; rw [hac, hwc]; ring
      · change a.c * w.1.y + a.y * w.1.c = 0; rw [hac, hwc]; ring
      · change a.c * w.1.s + a.s * w.1.c + a.x * w.1.x - a.x * w.1.y + a.y * w.1.x + 2 * a.y * w.1.y = 0
        rw [hac, hwc, hwx, hwy, hax, hay]
        dsimp [mapT]
        ring
  -- Transport kernel along eP : Alg ≃ P
  let eKer : LinearMap.ker π' ≃ₗ[Alg] LinearMap.ker π :=
    { toFun := fun x => ⟨eP x.1, x.2⟩
      invFun := fun y => ⟨eP.symm y.1, by
        rw [LinearMap.mem_ker]; simp only [π', LinearMap.comp_apply, LinearEquiv.coe_toLinearMap,
          LinearEquiv.apply_symm_apply]; exact y.2⟩
      left_inv := fun x => Subtype.ext (eP.symm_apply_apply x.1)
      right_inv := fun y => Subtype.ext (eP.apply_symm_apply y.1)
      map_add' := fun x y => Subtype.ext (eP.map_add x.1 y.1)
      map_smul' := fun a x => Subtype.ext (eP.map_smul a x.1) }
  exact ⟨eY.symm.trans (eKer.symm.trans (LinearEquiv.ofEq _ _ hker_eq))⟩

private lemma isSyzygy_of_equiv {X X' Y : ModuleCat.{0} Alg} (e : X ≃ₗ[Alg] X')
    (h : IsSyzygy Alg X Y) : IsSyzygy Alg X' Y := by
  rcases h with ⟨P, π, hcov, heY⟩
  refine ⟨P, e.toLinearMap.comp π, ⟨hcov.1, e.surjective.comp hcov.2.1, ?_⟩, ?_⟩
  · have hker : LinearMap.ker (e.toLinearMap.comp π) = LinearMap.ker π := by
      ext p; simp [LinearMap.mem_ker]
    rw [hker]; exact hcov.2.2
  · have hker : LinearMap.ker (e.toLinearMap.comp π) = LinearMap.ker π := by
      ext p; simp [LinearMap.mem_ker]
    rcases heY with ⟨eY⟩
    exact ⟨(LinearEquiv.ofEq _ _ hker).trans eY⟩

private lemma transGen_idealOf {u : ℚ × ℚ} (hu : u ≠ (0, 0)) {Y : ModuleCat.{0} Alg}
    (htr : Relation.TransGen (IsSyzygy Alg) (ModuleCat.of Alg (idealOf u)) Y) :
    ∃ k : ℕ, 1 ≤ k ∧ Nonempty (Y ≃ₗ[Alg] idealOf (mapT^[k] u)) := by
  induction htr with
  | single h =>
    exact ⟨1, le_rfl, syzygy_of_idealOf hu h⟩
  | tail _ hstep ih =>
    rcases ih with ⟨k, hk, ⟨eM⟩⟩
    have hne : mapT^[k] u ≠ (0, 0) := by
      clear hk eM hstep
      induction k with
      | zero => exact hu
      | succ n ihn => rw [Function.iterate_succ_apply']; exact mapT_ne_zero ihn
    have hstep' := isSyzygy_of_equiv (X' := ModuleCat.of Alg (idealOf (mapT^[k] u))) eM hstep
    obtain ⟨eZ⟩ := syzygy_of_idealOf hne hstep'
    refine ⟨k + 1, by omega, ⟨?_⟩⟩
    rw [Function.iterate_succ_apply']
    exact eZ

private lemma idealOf_iso_collinear {u v : ℚ × ℚ} (hu : u ≠ (0, 0)) (hv : v ≠ (0, 0))
    (e : idealOf u ≃ₗ[Alg] idealOf v) : u.1 * v.2 = u.2 * v.1 := by
  let gElem : idealOf u := ⟨⟨0, u.1, u.2, 0⟩, rfl, 1, by ring, by ring⟩
  let sElem : idealOf u := ⟨algS, rfl, 0, by simp [algS], by simp [algS]⟩
  rcases (e gElem).2 with ⟨hgc, c, hgx, hgy⟩
  have hes_ne : e sElem ≠ 0 := by
    intro h0
    have := e.injective (h0.trans (map_zero e).symm)
    have hs := congrArg (fun z : idealOf u => z.1.s) this
    simp only [sElem, algS, ZeroMemClass.coe_zero, Alg.zero_s] at hs
    norm_num at hs
  have hes_xy : (e sElem).1.x = 0 ∧ (e sElem).1.y = 0 := by
    have h1 : algX • e sElem = 0 := by
      rw [← map_smul]
      have : algX • sElem = 0 := by
        apply Subtype.ext; apply Alg.ext <;>
          simp only [Submodule.coe_smul_of_tower, ZeroMemClass.coe_zero, smul_eq_mul,
            algX, sElem, algS, Alg.mul_c, Alg.mul_x, Alg.mul_y, Alg.mul_s,
            Alg.zero_c, Alg.zero_x, Alg.zero_y, Alg.zero_s] <;> ring
      rw [this, map_zero]
    have h2 : algY • e sElem = 0 := by
      rw [← map_smul]
      have : algY • sElem = 0 := by
        apply Subtype.ext; apply Alg.ext <;>
          simp only [Submodule.coe_smul_of_tower, ZeroMemClass.coe_zero, smul_eq_mul,
            algY, sElem, algS, Alg.mul_c, Alg.mul_x, Alg.mul_y, Alg.mul_s,
            Alg.zero_c, Alg.zero_x, Alg.zero_y, Alg.zero_s] <;> ring
      rw [this, map_zero]
    have hs1 := congrArg (fun z : idealOf v => z.1.s) h1
    have hs2 := congrArg (fun z : idealOf v => z.1.s) h2
    have hsc := (e sElem).2.1
    change (algX * (e sElem).1).s = 0 at hs1
    change (algY * (e sElem).1).s = 0 at hs2
    simp only [algX, algY, Alg.mul_s, hsc] at hs1 hs2
    constructor <;> linarith
  have hq : (e sElem).1.s ≠ 0 := by
    intro h0
    apply hes_ne
    apply Subtype.ext; apply Alg.ext
    · exact (e sElem).2.1
    · exact hes_xy.1
    · exact hes_xy.2
    · exact h0
  have hax_eq : algX • gElem = (⟨u.1 - u.2, 0, 0, 0⟩ : Alg) • sElem := by
    apply Subtype.ext; apply Alg.ext <;>
      simp only [Submodule.coe_smul_of_tower, smul_eq_mul, algX, gElem, sElem, algS,
        Alg.mul_c, Alg.mul_x, Alg.mul_y, Alg.mul_s] <;> ring
  have hay_eq : algY • gElem = (⟨u.1 + 2 * u.2, 0, 0, 0⟩ : Alg) • sElem := by
    apply Subtype.ext; apply Alg.ext <;>
      simp only [Submodule.coe_smul_of_tower, smul_eq_mul, algY, gElem, sElem, algS,
        Alg.mul_c, Alg.mul_x, Alg.mul_y, Alg.mul_s] <;> ring
  have eq1 := congrArg (fun z : idealOf v => z.1.s) (by rw [← map_smul, hax_eq, map_smul] : algX • e gElem = (⟨u.1 - u.2, 0, 0, 0⟩ : Alg) • e sElem)
  have eq2 := congrArg (fun z : idealOf v => z.1.s) (by rw [← map_smul, hay_eq, map_smul] : algY • e gElem = (⟨u.1 + 2 * u.2, 0, 0, 0⟩ : Alg) • e sElem)
  change (algX * (e gElem).1).s = ((⟨u.1 - u.2, 0, 0, 0⟩ : Alg) * (e sElem).1).s at eq1
  change (algY * (e gElem).1).s = ((⟨u.1 + 2 * u.2, 0, 0, 0⟩ : Alg) * (e sElem).1).s at eq2
  simp only [algX, algY, Alg.mul_s, hgc, hgx, hgy, (e sElem).2.1, hes_xy.1, hes_xy.2] at eq1 eq2
  have hcross : 3 * (u.1 * v.2 - u.2 * v.1) * (e sElem).1.s = 0 := by
    linear_combination (v.1 + 2 * v.2) * eq1.symm - (v.1 - v.2) * eq2.symm
  have hzero : u.1 * v.2 - u.2 * v.1 = 0 := by
    rcases mul_eq_zero.1 hcross with h3 | hqs
    · linarith
    · exact absurd hqs hq
  linarith

private def seqAB : ℕ → ℤ × ℤ
  | 0 => (1, 0)
  | k + 1 => ((seqAB k).1 - 2 * (seqAB k).2, (seqAB k).1 + (seqAB k).2)

private lemma mapT_iter_formula (k : ℕ) (u : ℚ × ℚ) :
    mapT^[k] u =
      ((seqAB k).1 * u.1 + 2 * (seqAB k).2 * u.2,
       -(seqAB k).2 * u.1 + (seqAB k).1 * u.2) := by
  induction k with
  | zero =>
    apply Prod.ext <;> simp [seqAB]
  | succ n ih =>
    rw [Function.iterate_succ_apply', ih]
    apply Prod.ext <;> dsimp [mapT, seqAB] <;> push_cast <;> ring

private lemma seqAB_mod3 (k : ℕ) (hk : 1 ≤ k) :
    ((seqAB k).1 % 3 = 1 ∧ (seqAB k).2 % 3 = 1) ∨
    ((seqAB k).1 % 3 = 2 ∧ (seqAB k).2 % 3 = 2) := by
  induction k with
  | zero => omega
  | succ n ih =>
    cases n with
    | zero =>
      left; dsimp [seqAB]; omega
    | succ m =>
      rcases ih (by omega) with ⟨h1, h2⟩ | ⟨h1, h2⟩
      · right
        change ((seqAB (m + 1)).1 - 2 * (seqAB (m + 1)).2) % 3 = 2 ∧
          ((seqAB (m + 1)).1 + (seqAB (m + 1)).2) % 3 = 2
        omega
      · left
        change ((seqAB (m + 1)).1 - 2 * (seqAB (m + 1)).2) % 3 = 1 ∧
          ((seqAB (m + 1)).1 + (seqAB (m + 1)).2) % 3 = 1
        omega

private lemma mapT_iter_not_collinear {k : ℕ} (hk : 1 ≤ k) {u : ℚ × ℚ} (hu : u ≠ (0, 0)) :
    u.1 * (mapT^[k] u).2 ≠ u.2 * (mapT^[k] u).1 := by
  rw [mapT_iter_formula]
  dsimp
  have hb_int : (seqAB k).2 ≠ 0 := by
    rcases seqAB_mod3 k hk with ⟨_, h⟩ | ⟨_, h⟩ <;> omega
  have hb : ((seqAB k).2 : ℚ) ≠ 0 := Int.cast_ne_zero.2 hb_int
  have hpos : 0 < u.1 ^ 2 + 2 * u.2 ^ 2 := by
    by_cases h1 : u.1 = 0
    · have h2 : u.2 ≠ 0 := fun h2 => hu (Prod.ext h1 h2)
      rw [h1]; positivity
    · nlinarith [sq_pos_of_ne_zero h1, sq_nonneg u.2]
  intro heq
  have hprod : ((seqAB k).2 : ℚ) * (u.1 ^ 2 + 2 * u.2 ^ 2) = 0 := by linarith
  rcases mul_eq_zero.1 hprod with h | h
  · exact hb h
  · linarith

-- Part 4: Classify all submodules N ≤ Alg and rule out periodic indecomposable ones

private lemma no_periodic_indecomposable_submodule :
    ∀ N : Submodule Alg Alg, ¬ (IsIndecomposable Alg N ∧ IsPeriodic Alg (ModuleCat.of Alg N)) := by
  intro N ⟨hInd, hPer⟩
  have hnt : Nontrivial N := hInd.1
  -- Case 1: N = ⊤ (projective!)
  by_cases htop : N = ⊤
  · have eTop : (N : Type) ≃ₗ[Alg] Alg :=
      (LinearEquiv.ofEq N ⊤ htop).trans Submodule.topEquiv
    have hproj : Module.Projective Alg N := Module.Projective.of_equiv eTop.symm
    exact not_periodic_of_projective_nontrivial hproj hnt hPer
  -- Therefore every a ∈ N has a.c = 0
  have hNc : ∀ a ∈ N, a.c = 0 := by
    intro a ha
    by_contra hc
    apply htop
    rw [eq_top_iff]
    intro b _
    have h1 : (1 : Alg) ∈ N := by
      have := N.smul_mem (invAlg a) ha
      simpa [smul_eq_mul, invAlg_mul hc] using this
    have := N.smul_mem b h1
    simpa [smul_eq_mul, mul_one] using this
  -- N is finite-dimensional over ℚ with qFinrank N ≤ 3
  letI : Module ℚ N := qMod N
  let embN : N →ₗ[ℚ] Alg :=
    { toFun := fun a => a.1
      map_add' := fun _ _ => rfl
      map_smul' := fun q a => by
        change ((⟨q, 0, 0, 0⟩ : Alg) * a.1) = q • a.1
        apply Alg.ext <;>
          simp only [Alg.mul_c, Alg.mul_x, Alg.mul_y, Alg.mul_s, Alg.smul_c, Alg.smul_x, Alg.smul_y, Alg.smul_s] <;> ring }
  have hfinN : @Module.Finite ℚ N _ _ (qMod N) :=
    Module.Finite.of_injective embN Subtype.val_injective
  have hN_pos : 1 ≤ qFinrank N := by
    have hpos : 0 < Module.finrank ℚ N := Module.finrank_pos_iff.2 hnt
    exact hpos
  let proj3 : N →ₗ[ℚ] (Fin 3 → ℚ) :=
    { toFun := fun a => ![a.1.x, a.1.y, a.1.s]
      map_add' := fun a b => by funext i; fin_cases i <;> rfl
      map_smul' := fun q a => by
        funext i; fin_cases i <;>
          simp [qMod_smul, Alg.mul_x, Alg.mul_y, Alg.mul_s, hNc a.1 a.2] }
  have hproj3_inj : Function.Injective proj3 := by
    intro a b hab
    apply Subtype.ext; apply Alg.ext
    · rw [hNc a.1 a.2, hNc b.1 b.2]
    · exact congrFun hab 0
    · exact congrFun hab 1
    · exact congrFun hab 2
  have hN_le3 : qFinrank N ≤ 3 := by
    have := LinearMap.finrank_le_finrank_of_injective hproj3_inj
    rw [Module.finrank_fin_fun] at this
    exact this
  -- Split by qFinrank N ∈ {1, 2, 3}
  have hcases : qFinrank N = 1 ∨ qFinrank N = 2 ∨ qFinrank N = 3 := by omega
  rcases hcases with h1 | h2 | h3
  · -- Case qFinrank N = 1: N = ℚ·algS, so d1 N = 0 < 1 = d0 N
    have hxy0 : ∀ a ∈ N, a.x = 0 ∧ a.y = 0 := by
      intro a ha
      by_contra hne
      -- Then a and algS are Q-linearly independent in N, so qFinrank N ≥ 2
      have hs_mem : algS ∈ N := by
        by_cases h1' : a.x - a.y ≠ 0
        · have hmem : (⟨0, (a.x - a.y)⁻¹, 0, 0⟩ : Alg) • a ∈ N := N.smul_mem _ ha
          have heq : (⟨0, (a.x - a.y)⁻¹, 0, 0⟩ : Alg) • a = algS := by
            apply Alg.ext <;> simp only [smul_eq_mul, algS, Alg.mul_c, Alg.mul_x, Alg.mul_y, Alg.mul_s]
            · rw [hNc a ha]; ring
            · rw [hNc a ha]; ring
            · rw [hNc a ha]; ring
            · rw [hNc a ha]; field_simp [h1']; ring
          rw [← heq]; exact hmem
        · have h1eq : a.x - a.y = 0 := not_ne_iff.1 h1'
          have h2' : a.x + 2 * a.y ≠ 0 := by
            intro h2z; apply hne; constructor <;> linarith
          have hmem : (⟨0, 0, (a.x + 2 * a.y)⁻¹, 0⟩ : Alg) • a ∈ N := N.smul_mem _ ha
          have heq : (⟨0, 0, (a.x + 2 * a.y)⁻¹, 0⟩ : Alg) • a = algS := by
            apply Alg.ext <;> simp only [smul_eq_mul, algS, Alg.mul_c, Alg.mul_x, Alg.mul_y, Alg.mul_s]
            · rw [hNc a ha]; ring
            · rw [hNc a ha]; ring
            · rw [hNc a ha]; ring
            · rw [hNc a ha]
              have : 0 * a.s + 0 * 0 + 0 * a.x - 0 * a.y + (a.x + 2 * a.y)⁻¹ * a.x + 2 * (a.x + 2 * a.y)⁻¹ * a.y =
                  (a.x + 2 * a.y)⁻¹ * (a.x + 2 * a.y) := by ring
              rw [this, inv_mul_cancel₀ h2']
          rw [← heq]; exact hmem
      let f2 : (Fin 2 → ℚ) →ₗ[ℚ] N :=
        { toFun := fun v =>
            ⟨(⟨v 0, 0, 0, 0⟩ : Alg) • a + (⟨v 1, 0, 0, 0⟩ : Alg) • algS,
              N.add_mem (N.smul_mem _ ha) (N.smul_mem _ hs_mem)⟩
          map_add' := fun v w => by
            apply Subtype.ext; apply Alg.ext <;>
              simp only [Submodule.coe_add, Pi.add_apply, smul_eq_mul, algS,
                Alg.add_c, Alg.add_x, Alg.add_y, Alg.add_s, Alg.mul_c, Alg.mul_x, Alg.mul_y, Alg.mul_s] <;> ring
          map_smul' := fun q v => by
            apply Subtype.ext
            change (⟨q * v 0, 0, 0, 0⟩ : Alg) * a + (⟨q * v 1, 0, 0, 0⟩ : Alg) * algS =
              (⟨q, 0, 0, 0⟩ : Alg) * ((⟨v 0, 0, 0, 0⟩ : Alg) * a + (⟨v 1, 0, 0, 0⟩ : Alg) * algS)
            apply Alg.ext <;>
              simp only [algS, Alg.add_c, Alg.add_x, Alg.add_y, Alg.add_s,
                Alg.mul_c, Alg.mul_x, Alg.mul_y, Alg.mul_s] <;> ring }
      have hf2_inj : Function.Injective f2 := by
        rw [injective_iff_map_eq_zero]
        intro v hv
        have hx := congrArg (fun z : N => z.1.x) hv
        have hy := congrArg (fun z : N => z.1.y) hv
        have hs := congrArg (fun z : N => z.1.s) hv
        simp only [f2, LinearMap.coe_mk, AddHom.coe_mk, smul_eq_mul, algS,
          Alg.add_x, Alg.add_y, Alg.add_s, Alg.mul_x, Alg.mul_y, Alg.mul_s,
          ZeroMemClass.coe_zero, Alg.zero_x, Alg.zero_y, Alg.zero_s] at hx hy hs
        have hv0 : v 0 = 0 := by
          by_contra h0
          apply hne
          exact ⟨(mul_eq_zero.1 (by linarith)).resolve_left h0,
                 (mul_eq_zero.1 (by linarith)).resolve_left h0⟩
        have hv1 : v 1 = 0 := by rw [hv0] at hs; linarith
        funext i; fin_cases i
        · exact hv0
        · exact hv1
      have hge2 := LinearMap.finrank_le_finrank_of_injective hf2_inj
      rw [Module.finrank_fin_fun] at hge2
      change 2 ≤ qFinrank N at hge2
      omega
    have hd1_0 : d1 N = 0 := by
      letI : Module ℚ (radSub N) := qMod (radSub N)
      have hsub : Subsingleton (radSub N) := by
        refine ⟨fun r1 r2 => ?_⟩
        have hzero : ∀ r : radSub N, r = 0 := by
          rintro ⟨a, u, v, w, hruvw⟩
          apply Subtype.ext; apply Subtype.ext
          have hval := congrArg Subtype.val hruvw
          change algX * u.1 + algY * v.1 + algS * w.1 = a.1 at hval
          rw [← hval]
          have uc := hNc u.1 u.2; obtain ⟨ux, uy⟩ := hxy0 u.1 u.2
          have vc := hNc v.1 v.2; obtain ⟨vx, vy⟩ := hxy0 v.1 v.2
          have wc := hNc w.1 w.2
          apply Alg.ext <;>
            simp [algX, algY, algS, Alg.add_c, Alg.add_x, Alg.add_y, Alg.add_s,
              Alg.mul_c, Alg.mul_x, Alg.mul_y, Alg.mul_s, uc, ux, uy, vc, vx, vy, wc,
              Alg.zero_c, Alg.zero_x, Alg.zero_y, Alg.zero_s]
        rw [hzero r1, hzero r2]
      exact Module.finrank_zero_of_subsingleton
    have hsum := qFinrank_eq_d0_add_d1 hfinN
    exact not_periodic_of_d1_lt_d0 (X := ModuleCat.of Alg N) hfinN (by change d1 N < d0 N; omega) hPer
  · -- Case qFinrank N = 2: N = idealOf u for some u ≠ 0
    have hex_u : ∃ a ∈ N, a.x ≠ 0 ∨ a.y ≠ 0 := by
      by_contra hall
      push_neg at hall
      let proj1 : N →ₗ[ℚ] ℚ :=
        { toFun := fun a => a.1.s
          map_add' := fun _ _ => rfl
          map_smul' := fun q a => by
            change ((⟨q, 0, 0, 0⟩ : Alg) * a.1).s = q * a.1.s
            simp [Alg.mul_s, hNc a.1 a.2] }
      have hinj1 : Function.Injective proj1 := by
        intro a b hab
        apply Subtype.ext; apply Alg.ext
        · rw [hNc a.1 a.2, hNc b.1 b.2]
        · rw [(hall a.1 a.2).1, (hall b.1 b.2).1]
        · rw [(hall a.1 a.2).2, (hall b.1 b.2).2]
        · exact hab
      have hle1 := LinearMap.finrank_le_finrank_of_injective hinj1
      rw [Module.finrank_self] at hle1
      change qFinrank N ≤ 1 at hle1
      omega
    rcases hex_u with ⟨a0, ha0, hxy⟩
    let u : ℚ × ℚ := (a0.x, a0.y)
    have hu : u ≠ (0, 0) := by
      intro h; rcases hxy with h1 | h2
      · exact h1 (congrArg Prod.fst h)
      · exact h2 (congrArg Prod.snd h)
    have hs_mem : algS ∈ N := by
      by_cases h1' : a0.x - a0.y ≠ 0
      · have hmem : (⟨0, (a0.x - a0.y)⁻¹, 0, 0⟩ : Alg) • a0 ∈ N := N.smul_mem _ ha0
        have heq : (⟨0, (a0.x - a0.y)⁻¹, 0, 0⟩ : Alg) • a0 = algS := by
          apply Alg.ext <;> simp only [smul_eq_mul, algS, Alg.mul_c, Alg.mul_x, Alg.mul_y, Alg.mul_s]
          · rw [hNc a0 ha0]; ring
          · rw [hNc a0 ha0]; ring
          · rw [hNc a0 ha0]; ring
          · rw [hNc a0 ha0]; field_simp [h1']; ring
        rw [← heq]; exact hmem
      · have h1eq : a0.x - a0.y = 0 := not_ne_iff.1 h1'
        have h2' : a0.x + 2 * a0.y ≠ 0 := by
          intro h2z; rcases hxy with h1 | h2
          · exact h1 (by linarith)
          · exact h2 (by linarith)
        have hmem : (⟨0, 0, (a0.x + 2 * a0.y)⁻¹, 0⟩ : Alg) • a0 ∈ N := N.smul_mem _ ha0
        have heq : (⟨0, 0, (a0.x + 2 * a0.y)⁻¹, 0⟩ : Alg) • a0 = algS := by
          apply Alg.ext <;> simp only [smul_eq_mul, algS, Alg.mul_c, Alg.mul_x, Alg.mul_y, Alg.mul_s]
          · rw [hNc a0 ha0]; ring
          · rw [hNc a0 ha0]; ring
          · rw [hNc a0 ha0]; ring
          · rw [hNc a0 ha0]
            have : 0 * a0.s + 0 * 0 + 0 * a0.x - 0 * a0.y + (a0.x + 2 * a0.y)⁻¹ * a0.x + 2 * (a0.x + 2 * a0.y)⁻¹ * a0.y =
                (a0.x + 2 * a0.y)⁻¹ * (a0.x + 2 * a0.y) := by ring
            rw [this, inv_mul_cancel₀ h2']
        rw [← heq]; exact hmem
    have hle_N : idealOf u ≤ N := by
      rintro a ⟨hac, r, hax, hay⟩
      have heq : a = (⟨r, 0, 0, 0⟩ : Alg) • a0 + (⟨a.s - r * a0.s, 0, 0, 0⟩ : Alg) • algS := by
        apply Alg.ext <;>
          simp only [smul_eq_mul, algS, Alg.add_c, Alg.add_x, Alg.add_y, Alg.add_s,
            Alg.mul_c, Alg.mul_x, Alg.mul_y, Alg.mul_s, u] at hax hay ⊢
        · rw [hNc a0 ha0, hac]; ring
        · rw [hax]; ring
        · rw [hay]; ring
        · ring
      rw [heq]
      exact N.add_mem (N.smul_mem _ ha0) (N.smul_mem _ hs_mem)
    have hEq_N : idealOf u = N := by
      letI : Module ℚ (idealOf u) := qMod (idealOf u)
      let inc : idealOf u →ₗ[ℚ] N :=
        { toFun := fun a => ⟨a.1, hle_N a.2⟩
          map_add' := fun _ _ => rfl
          map_smul' := fun _ _ => rfl }
      have hinj : Function.Injective inc := fun a b h =>
        Subtype.ext (congrArg (fun z : N => z.1) h)
      have hsurj : Function.Surjective inc := by
        rw [← LinearMap.range_eq_top]
        apply Submodule.eq_top_of_finrank_eq
        rw [LinearMap.finrank_range_of_inj hinj]
        exact (idealOf_finrank hu).trans h2.symm
      apply le_antisymm hle_N
      intro a ha
      rcases hsurj ⟨a, ha⟩ with ⟨b, hb⟩
      have : b.1 = a := congrArg Subtype.val hb
      rw [← this]; exact b.2
    subst hEq_N
    obtain ⟨k, hk, ⟨eIso⟩⟩ := transGen_idealOf hu hPer
    have hne_k : mapT^[k] u ≠ (0, 0) := by
      clear hk eIso hPer
      induction k with
      | zero => exact hu
      | succ n ihn => rw [Function.iterate_succ_apply']; exact mapT_ne_zero ihn
    exact mapT_iter_not_collinear hk hu (idealOf_iso_collinear hu hne_k eIso)
  · -- Case qFinrank N = 3: radSub N embeds in ℚ·algS, so d1 N ≤ 1 < 2 ≤ d0 N
    have hd1_le1 : d1 N ≤ 1 := by
      letI : Module ℚ (radSub N) := qMod (radSub N)
      let proj1 : radSub N →ₗ[ℚ] ℚ :=
        { toFun := fun r => r.1.1.s
          map_add' := fun _ _ => rfl
          map_smul' := fun q r => by
            change ((⟨q, 0, 0, 0⟩ : Alg) * r.1.1).s = q * r.1.1.s
            simp [Alg.mul_s, hNc r.1.1 r.1.2] }
      have hinj1 : Function.Injective proj1 := by
        rw [injective_iff_map_eq_zero]
        rintro ⟨a, u, v, w, hruvw⟩ hs0
        apply Subtype.ext; apply Subtype.ext
        have hval := congrArg Subtype.val hruvw
        change algX * u.1 + algY * v.1 + algS * w.1 = a.1 at hval
        apply Alg.ext
        · exact hNc a.1 a.2
        · rw [← hval]
          simp [algX, algY, algS, Alg.add_x, Alg.mul_x, hNc u.1 u.2, hNc v.1 v.2, hNc w.1 w.2, Alg.zero_x]
        · rw [← hval]
          simp [algX, algY, algS, Alg.add_y, Alg.mul_y, hNc u.1 u.2, hNc v.1 v.2, hNc w.1 w.2, Alg.zero_y]
        · exact hs0
      have hle := LinearMap.finrank_le_finrank_of_injective hinj1
      rw [Module.finrank_self] at hle
      exact hle
    have hsum := qFinrank_eq_d0_add_d1 hfinN
    exact not_periodic_of_d1_lt_d0 (X := ModuleCat.of Alg N) hfinN (by change d1 N < d0 N; omega) hPer

end OMA.Mo323371

theorem OMA.disproof : ¬ (type_of% @OMA.S_mo_323371.main) := by
  intro hmain
  have hres := hmain ℚ OMA.Mo323371.Alg OMA.Mo323371.alg_isFrobenius
    ⟨ModuleCat.of OMA.Mo323371.Alg OMA.Mo323371.Mod4,
      OMA.Mo323371.mod4_finite, OMA.Mo323371.mod4_indecomposable, OMA.Mo323371.mod4_periodic⟩
  rcases hres with ⟨N, hInd, hPer⟩
  exact OMA.Mo323371.no_periodic_indecomposable_submodule N ⟨hInd, hPer⟩
