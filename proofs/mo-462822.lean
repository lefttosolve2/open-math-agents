import OMAStatements.S_mo_462822
import Mathlib

namespace OMA.X_mo_462822

structure H where
  a : ℤ
  b : ℤ
  c : ℤ

lemma hext {x y : H} (h1 : x.a = y.a) (h2 : x.b = y.b) (h3 : x.c = y.c) : x = y := by
  cases x; cases y; simp_all

instance : Mul H := ⟨fun x y => ⟨x.a + y.a, x.b + y.b, x.c + y.c + (x.a * y.b - y.a * x.b)⟩⟩
instance : One H := ⟨⟨0, 0, 0⟩⟩
instance : Inv H := ⟨fun x => ⟨-x.a, -x.b, -x.c⟩⟩

@[simp] lemma mul_a (x y : H) : (x * y).a = x.a + y.a := rfl
@[simp] lemma mul_b (x y : H) : (x * y).b = x.b + y.b := rfl
@[simp] lemma mul_c (x y : H) : (x * y).c = x.c + y.c + (x.a * y.b - y.a * x.b) := rfl
@[simp] lemma one_a : (1 : H).a = 0 := rfl
@[simp] lemma one_b : (1 : H).b = 0 := rfl
@[simp] lemma one_c : (1 : H).c = 0 := rfl
@[simp] lemma inv_a (x : H) : x⁻¹.a = -x.a := rfl
@[simp] lemma inv_b (x : H) : x⁻¹.b = -x.b := rfl
@[simp] lemma inv_c (x : H) : x⁻¹.c = -x.c := rfl

instance grp : Group H := Group.ofLeftAxioms
  (fun x y z => by apply hext <;> simp <;> ring)
  (fun x => by apply hext <;> simp)
  (fun x => by apply hext <;> simp <;> ring)

def proj : H →* Multiplicative (ℤ × ℤ) where
  toFun x := Multiplicative.ofAdd (x.a, x.b)
  map_one' := rfl
  map_mul' x y := rfl

lemma nil : Group.IsNilpotent H := by
  refine Subgroup.isNilpotent_of_ker_le_center proj ?_
  intro x hx
  have h : (x.a, x.b) = ((0 : ℤ), (0 : ℤ)) := by
    have := (MonoidHom.mem_ker).1 hx
    exact this
  simp only [Prod.mk.injEq] at h
  rw [Subgroup.mem_center_iff]
  intro g
  apply hext <;> simp [h.1, h.2] <;> ring

def A : H ≃* H where
  toFun x := ⟨2 * x.a + x.b, x.a + x.b, x.c⟩
  invFun x := ⟨x.a - x.b, -x.a + 2 * x.b, x.c⟩
  left_inv x := by apply hext <;> simp <;> ring
  right_inv x := by apply hext <;> simp <;> ring
  map_mul' x y := by apply hext <;> simp <;> ring

@[simp] lemma A_a (x : H) : (A x).a = 2 * x.a + x.b := rfl
@[simp] lemma A_b (x : H) : (A x).b = x.a + x.b := rfl
@[simp] lemma A_c (x : H) : (A x).c = x.c := rfl

lemma zpow_c (n : ℕ) : ((⟨0, 0, 1⟩ : H) ^ n) = ⟨0, 0, n⟩ := by
  induction n with
  | zero => rfl
  | succ n ih => rw [pow_succ, ih]; apply hext <;> simp

end OMA.X_mo_462822

open OMA.X_mo_462822 in
theorem OMA.disproof : ¬ (type_of% @OMA.S_mo_462822.main) := by
  intro h
  have hyp : ∀ x : H, ∃ n : ℕ, 0 < n ∧ ∃ y : H,
      Abelianization.of (x ^ n) = Abelianization.of (A y * y⁻¹) := by
    intro x
    refine ⟨2, by norm_num, ⟨2 * x.b, 2 * x.a - 2 * x.b, 0⟩, ?_⟩
    have e : (x ^ 2)⁻¹ * (A ⟨2 * x.b, 2 * x.a - 2 * x.b, 0⟩ * (⟨2 * x.b, 2 * x.a - 2 * x.b, 0⟩ : H)⁻¹)
        = (⟨1, 0, 0⟩ : H) * (⟨0, 2 * x.b ^ 2 + 2 * x.a * x.b - 2 * x.a ^ 2 - x.c, 0⟩ : H) *
          (⟨1, 0, 0⟩ : H)⁻¹ * (⟨0, 2 * x.b ^ 2 + 2 * x.a * x.b - 2 * x.a ^ 2 - x.c, 0⟩ : H)⁻¹ := by
      rw [pow_two]
      apply hext <;> simp <;> ring
    refine inv_mul_eq_one.mp ?_
    rw [← map_inv, ← map_mul, e]
    simp only [map_mul, map_inv]
    rw [mul_comm (Abelianization.of _) (Abelianization.of _)]
    group
  have hz : (⟨0, 0, 1⟩ : H) ∈ Subgroup.center H := by
    rw [Subgroup.mem_center_iff]; intro g; apply hext <;> simp; ring
  obtain ⟨n, hn, w, hw, he⟩ := h H nil A hyp _ hz
  rw [Subgroup.mem_center_iff] at hw
  have h1 := congrArg H.c (hw ⟨1, 0, 0⟩)
  have h2 := congrArg H.c (hw ⟨0, 1, 0⟩)
  simp at h1 h2
  have ha : w.a = 0 := by linarith
  have hb : w.b = 0 := by linarith
  have e2 := congrArg H.c he
  rw [zpow_c] at e2
  simp [ha, hb] at e2
  omega
