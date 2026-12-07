import OMAStatements.S_mo_462822
import Mathlib

/-!
Disproof of MathOverflow 462822 as stated: torsion cokernel of `A - 1` on the abelianisation does
not give torsion cokernel on the centre.

Take the integer Heisenberg group `L = {(a, b, c)}` with
`(a, b, c) (a', b', c') = (a + a', b + b', c + c' + a b')`. It is nilpotent: the projection to
`ℤ²` has central kernel. Take the automorphism `A (a, b, c) = (-b, a, c - a b)`, which rotates
the abelianisation `ℤ²` by `90°`.
- *Hypothesis holds.* `A - 1` acts on `ℤ²` with determinant `2`, so every `x²` agrees with some
  `A y · y⁻¹` up to a central element `(0, 0, k)`. That element is the commutator
  `⁅(1, 0, 0), (0, k, 0)⁆`, so it vanishes in the abelianisation.
- *Conclusion fails.* The centre is `{(0, 0, c)}` and `A` is the identity on it. So `A w · w⁻¹ = 1`
  for central `w`, while `(0, 0, 1)ⁿ = (0, 0, n) ≠ 1` for `n > 0`.
-/

open OMA.S_mo_462822

namespace OMA.P462822

/-- The integer Heisenberg group. -/
structure Heis where
  a : ℤ
  b : ℤ
  c : ℤ

lemma heis_ext {x y : Heis} (ha : x.a = y.a) (hb : x.b = y.b) (hc : x.c = y.c) : x = y := by
  obtain ⟨a, b, c⟩ := x
  obtain ⟨a', b', c'⟩ := y
  simp only at ha hb hc
  subst ha hb hc
  rfl

instance : Mul Heis := ⟨fun x y => ⟨x.a + y.a, x.b + y.b, x.c + y.c + x.a * y.b⟩⟩
instance : One Heis := ⟨⟨0, 0, 0⟩⟩
instance : Inv Heis := ⟨fun x => ⟨-x.a, -x.b, -x.c + x.a * x.b⟩⟩

@[simp] lemma mul_a (x y : Heis) : (x * y).a = x.a + y.a := rfl
@[simp] lemma mul_b (x y : Heis) : (x * y).b = x.b + y.b := rfl
@[simp] lemma mul_c (x y : Heis) : (x * y).c = x.c + y.c + x.a * y.b := rfl
@[simp] lemma one_a : (1 : Heis).a = 0 := rfl
@[simp] lemma one_b : (1 : Heis).b = 0 := rfl
@[simp] lemma one_c : (1 : Heis).c = 0 := rfl
@[simp] lemma inv_a (x : Heis) : x⁻¹.a = -x.a := rfl
@[simp] lemma inv_b (x : Heis) : x⁻¹.b = -x.b := rfl
@[simp] lemma inv_c (x : Heis) : x⁻¹.c = -x.c + x.a * x.b := rfl

instance : Group Heis where
  mul_assoc x y z := by refine heis_ext ?_ ?_ ?_ <;> simp <;> ring
  one_mul x := by refine heis_ext ?_ ?_ ?_ <;> simp
  mul_one x := by refine heis_ext ?_ ?_ ?_ <;> simp
  inv_mul_cancel x := by refine heis_ext ?_ ?_ ?_ <;> simp

/-- The rotation automorphism. -/
def A : Heis ≃* Heis where
  toFun x := ⟨-x.b, x.a, x.c - x.a * x.b⟩
  invFun x := ⟨x.b, -x.a, x.c - x.a * x.b⟩
  left_inv x := by refine heis_ext ?_ ?_ ?_ <;> simp; ring
  right_inv x := by refine heis_ext ?_ ?_ ?_ <;> simp; ring
  map_mul' x y := by refine heis_ext ?_ ?_ ?_ <;> simp <;> ring

@[simp] lemma A_a (x : Heis) : (A x).a = -x.b := rfl
@[simp] lemma A_b (x : Heis) : (A x).b = x.a := rfl
@[simp] lemma A_c (x : Heis) : (A x).c = x.c - x.a * x.b := rfl

/-- The projection to the abelianisation `ℤ²`. -/
def proj : Heis →* Multiplicative (ℤ × ℤ) where
  toFun x := Multiplicative.ofAdd (x.a, x.b)
  map_one' := rfl
  map_mul' _ _ := rfl

lemma central_of {x : Heis} (ha : x.a = 0) (hb : x.b = 0) : x ∈ Subgroup.center Heis := by
  rw [Subgroup.mem_center_iff]
  intro g
  refine heis_ext ?_ ?_ ?_ <;> simp [ha, hb] <;> ring

lemma nilp : Group.IsNilpotent Heis := by
  refine Subgroup.isNilpotent_of_ker_le_center proj ?_
  intro x hx
  rw [MonoidHom.mem_ker] at hx
  have h : (x.a, x.b) = (0, 0) := congrArg Multiplicative.toAdd hx
  simp only [Prod.mk.injEq] at h
  exact central_of h.1 h.2

lemma coords_of_central {w : Heis} (hw : w ∈ Subgroup.center Heis) : w.a = 0 ∧ w.b = 0 := by
  rw [Subgroup.mem_center_iff] at hw
  have h1 := congrArg Heis.c (hw ⟨1, 0, 0⟩)
  have h2 := congrArg Heis.c (hw ⟨0, 1, 0⟩)
  simp at h1 h2
  constructor <;> linarith

/-- The central generator. -/
def z : Heis := ⟨0, 0, 1⟩

lemma z_pow (n : ℕ) : z ^ n = ⟨0, 0, n⟩ := by
  induction n with
  | zero => rfl
  | succ k ih =>
    rw [pow_succ, ih]
    refine heis_ext ?_ ?_ ?_ <;> simp [z]

lemma comm_elt (k : ℤ) :
    (⟨1, 0, 0⟩ : Heis) * ⟨0, k, 0⟩ * (⟨1, 0, 0⟩ : Heis)⁻¹ * (⟨0, k, 0⟩ : Heis)⁻¹ = ⟨0, 0, k⟩ := by
  refine heis_ext ?_ ?_ ?_ <;> simp

lemma hyp (x : Heis) : ∃ n : ℕ, 0 < n ∧ ∃ y : Heis,
    Abelianization.of (x ^ n) = Abelianization.of (A y * y⁻¹) := by
  refine ⟨2, two_pos, ⟨x.b - x.a, -x.a - x.b, 0⟩, ?_⟩
  set y : Heis := ⟨x.b - x.a, -x.a - x.b, 0⟩ with hy
  set k : ℤ := (x ^ 2).c - (A y * y⁻¹).c with hk
  have hx2 : x ^ 2 = A y * y⁻¹ *
      ((⟨1, 0, 0⟩ : Heis) * ⟨0, k, 0⟩ * (⟨1, 0, 0⟩ : Heis)⁻¹ * (⟨0, k, 0⟩ : Heis)⁻¹) := by
    rw [comm_elt, pow_two]
    refine heis_ext ?_ ?_ ?_
    · simp [hy] <;> ring
    · simp [hy] <;> ring
    · simp only [mul_c, hk]
      rw [pow_two]
      simp [hy]
  rw [hx2, map_mul (Abelianization.of) (A y * y⁻¹)]
  conv_rhs => rw [← mul_one (Abelianization.of (A y * y⁻¹))]
  congr 1
  rw [map_mul, map_mul, map_mul, map_inv, map_inv,
    mul_right_comm (Abelianization.of (⟨1, 0, 0⟩ : Heis)), mul_inv_cancel, one_mul, mul_inv_cancel]

end OMA.P462822

open OMA.P462822 in
theorem OMA.disproof : ¬ (type_of% @OMA.S_mo_462822.main) := by
  intro h
  have hz : z ∈ Subgroup.center Heis := central_of rfl rfl
  obtain ⟨n, hn, w, hw, heq⟩ := h Heis nilp A hyp z hz
  obtain ⟨ha, hb⟩ := coords_of_central hw
  have hAw : A w = w := by
    refine heis_ext ?_ ?_ ?_ <;> simp [ha, hb]
  rw [hAw, mul_inv_cancel, z_pow] at heq
  have := congrArg Heis.c heq
  simp at this
  omega
