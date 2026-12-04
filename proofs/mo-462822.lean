import OMAStatements.S_mo_462822
import Mathlib

namespace OMA.MO462822

/-- The integer Heisenberg group, with `(a,b,c) * (a',b',c') = (a+a', b+b', c+c'+a*b')`. -/
structure Heis where
  a : ℤ
  b : ℤ
  c : ℤ

theorem Heis.ext' {x y : Heis} (h1 : x.a = y.a) (h2 : x.b = y.b) (h3 : x.c = y.c) : x = y := by
  cases x; cases y; simp_all

instance : Group Heis where
  mul x y := ⟨x.a + y.a, x.b + y.b, x.c + y.c + x.a * y.b⟩
  one := ⟨0, 0, 0⟩
  inv x := ⟨-x.a, -x.b, -x.c + x.a * x.b⟩
  mul_assoc x y z := Heis.ext' (by show x.a + y.a + z.a = x.a + (y.a + z.a); ring)
    (by show x.b + y.b + z.b = x.b + (y.b + z.b); ring)
    (by show x.c + y.c + x.a * y.b + z.c + (x.a + y.a) * z.b =
          x.c + (y.c + z.c + y.a * z.b) + x.a * (y.b + z.b); ring)
  one_mul x := Heis.ext' (by show 0 + x.a = x.a; ring) (by show 0 + x.b = x.b; ring)
    (by show 0 + x.c + 0 * x.b = x.c; ring)
  mul_one x := Heis.ext' (by show x.a + 0 = x.a; ring) (by show x.b + 0 = x.b; ring)
    (by show x.c + 0 + x.a * 0 = x.c; ring)
  inv_mul_cancel x := Heis.ext' (by show -x.a + x.a = 0; ring) (by show -x.b + x.b = 0; ring)
    (by show -x.c + x.a * x.b + x.c + -x.a * x.b = 0; ring)

lemma mul_a (x y : Heis) : (x * y).a = x.a + y.a := rfl
lemma mul_b (x y : Heis) : (x * y).b = x.b + y.b := rfl
lemma mul_c (x y : Heis) : (x * y).c = x.c + y.c + x.a * y.b := rfl
lemma one_a : (1 : Heis).a = 0 := rfl
lemma one_b : (1 : Heis).b = 0 := rfl
lemma one_c : (1 : Heis).c = 0 := rfl
lemma inv_a (x : Heis) : (x⁻¹).a = -x.a := rfl
lemma inv_b (x : Heis) : (x⁻¹).b = -x.b := rfl
lemma inv_c (x : Heis) : (x⁻¹).c = -x.c + x.a * x.b := rfl

/-- The automorphism `(a,b,c) ↦ (-a,-b,c)`. -/
def Aut : Heis ≃* Heis where
  toFun x := ⟨-x.a, -x.b, x.c⟩
  invFun x := ⟨-x.a, -x.b, x.c⟩
  left_inv x := Heis.ext' (neg_neg _) (neg_neg _) rfl
  right_inv x := Heis.ext' (neg_neg _) (neg_neg _) rfl
  map_mul' x y := Heis.ext' (by show -(x.a + y.a) = -x.a + -y.a; ring)
    (by show -(x.b + y.b) = -x.b + -y.b; ring)
    (by show x.c + y.c + x.a * y.b = x.c + y.c + -x.a * -y.b; ring)

lemma Aut_a (x : Heis) : (Aut x).a = -x.a := rfl
lemma Aut_b (x : Heis) : (Aut x).b = -x.b := rfl
lemma Aut_c (x : Heis) : (Aut x).c = x.c := rfl

lemma central_of {x : Heis} (ha : x.a = 0) (hb : x.b = 0) : x ∈ Subgroup.center Heis := by
  rw [Subgroup.mem_center_iff]
  intro g
  refine Heis.ext' ?_ ?_ ?_
  · rw [mul_a, mul_a]; ring
  · rw [mul_b, mul_b]; ring
  · rw [mul_c, mul_c, ha, hb]; ring

lemma of_central {x : Heis} (hx : x ∈ Subgroup.center Heis) : x.a = 0 ∧ x.b = 0 := by
  rw [Subgroup.mem_center_iff] at hx
  have h1 := congrArg Heis.c (hx ⟨1, 0, 0⟩)
  have h2 := congrArg Heis.c (hx ⟨0, 1, 0⟩)
  rw [mul_c, mul_c] at h1 h2
  simp only at h1 h2
  constructor <;> linarith

lemma nilp : Group.IsNilpotent Heis := by
  let f : Heis →* Multiplicative (ℤ × ℤ) :=
    { toFun := fun x => Multiplicative.ofAdd (x.a, x.b)
      map_one' := rfl
      map_mul' := fun x y => rfl }
  refine Subgroup.isNilpotent_of_ker_le_center f ?_
  intro x hx
  have hx' : Multiplicative.ofAdd (x.a, x.b) = 1 := hx
  have h0 : (x.a, x.b) = (0, 0) := hx'
  exact central_of (congrArg Prod.fst h0) (congrArg Prod.snd h0)

lemma pow_z (n : ℕ) : (⟨0, 0, 1⟩ : Heis) ^ n = ⟨0, 0, n⟩ := by
  induction n with
  | zero => rfl
  | succ n ih =>
    rw [pow_succ, ih]
    refine Heis.ext' ?_ ?_ ?_
    · rw [mul_a]; simp
    · rw [mul_b]; simp
    · rw [mul_c]; push_cast; ring

end OMA.MO462822

open OMA.MO462822 in
theorem OMA.disproof : ¬ (type_of% @OMA.S_mo_462822.main) := by
  intro hmain
  have h := hmain Heis nilp Aut ?_ ⟨0, 0, 1⟩ (central_of rfl rfl)
  · obtain ⟨n, hn, w, hw, hpow⟩ := h
    obtain ⟨wa, wb⟩ := of_central hw
    have hc := congrArg Heis.c hpow
    rw [pow_z, mul_c, Aut_c, inv_c, Aut_a, inv_b, wa, wb] at hc
    simp only at hc
    have : (n : ℤ) = 0 := by linarith
    have : n = 0 := by exact_mod_cast this
    omega
  · intro x
    refine ⟨2, by norm_num, ⟨-x.a, -x.b, 0⟩, ?_⟩
    have key : x ^ 2 = (Aut ⟨-x.a, -x.b, 0⟩ * (⟨-x.a, -x.b, 0⟩ : Heis)⁻¹) *
        ((⟨2 * x.c - x.a * x.b, 0, 0⟩ : Heis) * ⟨0, 1, 0⟩ *
          (⟨2 * x.c - x.a * x.b, 0, 0⟩ : Heis)⁻¹ * (⟨0, 1, 0⟩ : Heis)⁻¹) := by
      rw [pow_two]
      refine Heis.ext' ?_ ?_ ?_
      · simp only [mul_a, inv_a, Aut_a]; ring
      · simp only [mul_b, inv_b, Aut_b]; ring
      · simp only [mul_c, mul_a, mul_b, inv_a, inv_b, inv_c, Aut_a, Aut_c]; ring
    rw [key, map_mul (Abelianization.of)]
    have comm : ∀ g h : Heis, Abelianization.of (g * h * g⁻¹ * h⁻¹) = 1 := by
      intro g h
      rw [map_mul, map_mul, map_mul, map_inv, map_inv, mul_comm (Abelianization.of g),
        mul_assoc, mul_assoc, mul_inv_cancel_left, mul_inv_cancel]
    rw [comm, mul_one]
