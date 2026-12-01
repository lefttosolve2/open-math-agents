import OMAStatements.S_mo_480781
import Mathlib

namespace OMA.P_mo_480781

open OMA.S_mo_480781

/-- First coordinate. -/
def p1 (x : H ℤ) : ℤ := x.1
/-- Second coordinate. -/
def p2 (x : H ℤ) : ℤ := x.2.1
/-- Third coordinate. -/
def p3 (x : H ℤ) : ℤ := x.2.2

lemma ext3 {x y : H ℤ} (h1 : p1 x = p1 y) (h2 : p2 x = p2 y) (h3 : p3 x = p3 y) : x = y :=
  Prod.ext h1 (Prod.ext h2 h3)

@[simp] lemma p1_mul (x y : H ℤ) : p1 (x * y) = p1 x + p1 y := rfl
@[simp] lemma p2_mul (x y : H ℤ) : p2 (x * y) = p2 x + p2 y := rfl
@[simp] lemma p3_mul (x y : H ℤ) :
    p3 (x * y) = p3 x + p3 y + p1 x * p2 y - p2 x * p1 y := rfl
@[simp] lemma p1_one : p1 1 = 0 := rfl
@[simp] lemma p2_one : p2 1 = 0 := rfl
@[simp] lemma p3_one : p3 1 = 0 := rfl
@[simp] lemma p1_inv (x : H ℤ) : p1 x⁻¹ = - p1 x := rfl
@[simp] lemma p2_inv (x : H ℤ) : p2 x⁻¹ = - p2 x := rfl
@[simp] lemma p3_inv (x : H ℤ) : p3 x⁻¹ = - p3 x := rfl
@[simp] lemma p1_vec (a b c : ℤ) : p1 (vec a b c) = a := rfl
@[simp] lemma p2_vec (a b c : ℤ) : p2 (vec a b c) = b := rfl
@[simp] lemma p3_vec (a b c : ℤ) : p3 (vec a b c) = c := rfl
@[simp] lemma p1_zsmul (n : ℤ) (x : H ℤ) : p1 (n • x) = n * p1 x := rfl
@[simp] lemma p2_zsmul (n : ℤ) (x : H ℤ) : p2 (n • x) = n * p2 x := rfl
@[simp] lemma p3_zsmul (n : ℤ) (x : H ℤ) : p3 (n • x) = n * p3 x := rfl
lemma p1_nsmul (n : ℕ) (x : H ℤ) : p1 (n • x) = n * p1 x := nsmul_eq_mul _ _
lemma p3_nsmul (n : ℕ) (x : H ℤ) : p3 (n • x) = n * p3 x := nsmul_eq_mul _ _
@[simp] lemma p1_sub (x y : H ℤ) : p1 (x - y) = p1 x - p1 y := rfl
@[simp] lemma p2_sub (x y : H ℤ) : p2 (x - y) = p2 x - p2 y := rfl
@[simp] lemma p3_sub (x y : H ℤ) : p3 (x - y) = p3 x - p3 y := rfl
@[simp] lemma p1_add (x y : H ℤ) : p1 (x + y) = p1 x + p1 y := rfl
@[simp] lemma p1_zero : p1 0 = 0 := rfl
@[simp] lemma p2_zero : p2 0 = 0 := rfl
@[simp] lemma p3_zero : p3 0 = 0 := rfl
@[simp] lemma p1_bracket (x y : H ℤ) : p1 (bracket x y) = 0 := rfl
@[simp] lemma p2_bracket (x y : H ℤ) : p2 (bracket x y) = 0 := rfl
@[simp] lemma p3_bracket (x y : H ℤ) :
    p3 (bracket x y) = 2 * (p1 x * p2 y - p2 x * p1 y) := rfl

lemma npow_eq (n : ℕ) (x : H ℤ) :
    p1 (x^n) = n * p1 x ∧ p2 (x^n) = n * p2 x ∧ p3 (x^n) = n * p3 x := by
  induction n with
  | zero => simp
  | succ k ih =>
    obtain ⟨h1, h2, h3⟩ := ih
    rw [pow_succ]
    refine ⟨?_, ?_, ?_⟩
    · rw [p1_mul, h1]; push_cast; ring
    · rw [p2_mul, h2]; push_cast; ring
    · rw [p3_mul, h1, h2, h3]; push_cast; ring

lemma zpow_eq (n : ℤ) (x : H ℤ) :
    p1 (x^n) = n * p1 x ∧ p2 (x^n) = n * p2 x ∧ p3 (x^n) = n * p3 x := by
  cases n with
  | ofNat k =>
    rw [Int.ofNat_eq_natCast, zpow_natCast]
    exact npow_eq k x
  | negSucc k =>
    obtain ⟨h1, h2, h3⟩ := npow_eq (k+1) x
    rw [zpow_negSucc, Int.negSucc_eq]
    refine ⟨?_, ?_, ?_⟩
    · rw [p1_inv, h1]; push_cast; ring
    · rw [p2_inv, h2]; push_cast; ring
    · rw [p3_inv, h3]; push_cast; ring

theorem gp : groupProperties := by
  refine ⟨?_, ?_, ?_, ?_⟩
  · intro n x
    obtain ⟨h1, h2, h3⟩ := zpow_eq n x
    exact ext3 (by rw [h1, p1_zsmul]) (by rw [h2, p2_zsmul]) (by rw [h3, p3_zsmul])
  · intro x
    obtain ⟨a1, a2, a3⟩ := zpow_eq (p1 x) (vec (1:ℤ) 0 0)
    obtain ⟨b1, b2, b3⟩ := zpow_eq (p2 x) (vec (0:ℤ) 1 0)
    obtain ⟨c1, c2, c3⟩ := zpow_eq (p3 x - p1 x * p2 x) (vec (0:ℤ) 0 1)
    change (vec (1:ℤ) 0 0)^(p1 x) * (vec (0:ℤ) 1 0)^(p2 x) *
      (vec (0:ℤ) 0 1)^(p3 x - p1 x * p2 x) = x
    refine ext3 ?_ ?_ ?_
    · simp only [p1_mul, a1, b1, c1, p1_vec]; ring
    · simp only [p2_mul, a2, b2, c2, p2_vec]; ring
    · simp only [p3_mul, p1_mul, p2_mul, a1, a2, a3, b1, b2, b3, c1, c2, c3, p1_vec, p2_vec,
        p3_vec]; ring
  · intro x y z
    refine ext3 ?_ ?_ ?_ <;> simp
  · intro x y
    refine ext3 ?_ ?_ ?_ <;> simp <;> ring

theorem part1 (p : ℕ) (hp : 2 < p) : ¬ ∃ v : H ℤ, ((p,0,2) : H ℤ) = p • v := by
  rintro ⟨v, hv⟩
  have h3 : (2 : ℤ) = (p : ℤ) * p3 v := by
    have := congrArg p3 hv
    rw [p3_nsmul] at this
    exact this
  have hd : (p : ℤ) ∣ 2 := ⟨_, h3⟩
  have hd' : p ∣ 2 := by exact_mod_cast hd
  have := Nat.le_of_dvd (by norm_num) hd'
  omega

theorem part2 (p : ℕ) [Fact p.Prime] (A : Type) [LieRing A] [LieAlgebra (ZMod p) A]
    (ψ : H (ZMod p) →ₗ⁅ZMod p⁆ A) (h : ψ (0,0,2) ≠ 0) :
    (2 : Cardinal) ≤ Module.rank (ZMod p) A := by
  have hb : ⁅(vec 1 0 0 : H (ZMod p)), (vec 0 1 0 : H (ZMod p))⁆ = ((0,0,2) : H (ZMod p)) := by
    refine Prod.ext rfl (Prod.ext rfl ?_)
    change (2 : ZMod p) * (1 * 1 - 0 * 0) = 2
    simp
  have hne : ⁅ψ (vec 1 0 0), ψ (vec 0 1 0)⁆ ≠ 0 := by
    rw [← LieHom.map_lie, hb]; exact h
  have hli : LinearIndependent (ZMod p) ![ψ (vec 1 0 0), ψ (vec 0 1 0)] := by
    rw [LinearIndependent.pair_iff]
    intro s t hst
    constructor
    · have : ⁅s • ψ (vec 1 0 0) + t • ψ (vec 0 1 0), ψ (vec 0 1 0)⁆ = 0 := by rw [hst, zero_lie]
      rw [add_lie, smul_lie, smul_lie, lie_self, smul_zero, add_zero] at this
      exact (smul_eq_zero.mp this).resolve_right hne
    · have : ⁅ψ (vec 1 0 0), s • ψ (vec 1 0 0) + t • ψ (vec 0 1 0)⁆ = 0 := by rw [hst, lie_zero]
      rw [lie_add, lie_smul, lie_smul, lie_self, smul_zero, zero_add] at this
      exact (smul_eq_zero.mp this).resolve_right hne
  have := hli.cardinal_le_rank
  simpa using this

lemma key (p : ℕ) [Fact p.Prime] : (((p:ℤ) * (p:ℤ) : ℤ) : ZMod (p^3)) ≠ 0 := by
  have hp : p.Prime := Fact.out
  rw [Ne, ZMod.intCast_zmod_eq_zero_iff_dvd]
  intro hd
  have hd' : p^3 ∣ p * p := by exact_mod_cast hd
  rw [← sq, Nat.pow_dvd_pow_iff_le_right hp.one_lt] at hd'
  omega

end OMA.P_mo_480781

open OMA.P_mo_480781 OMA.S_mo_480781

theorem OMA.solution : type_of% @OMA.S_mo_480781.main := by
  refine ⟨OMA.P_mo_480781.gp, ?_⟩
  intro p _ hp w
  have hpp : p.Prime := Fact.out
  refine ⟨part1 p hp, fun A _ _ ψ h => part2 p A ψ h, ?_⟩
  letI : LieRing (ZMod (p^3)) := LieRing.ofAssociativeRing
  refine ⟨{ toFun := fun x => ((p1 x : ℤ) : ZMod (p^3))
            map_add' := ?_
            map_smul' := ?_
            map_lie' := ?_ }, ?_, ?_, ?_⟩
  · intro x y
    change ((p1 x + p1 y : ℤ) : ZMod (p^3)) = _
    rw [Int.cast_add]
  · intro n x
    change ((n * p1 x : ℤ) : ZMod (p^3)) = n • ((p1 x : ℤ) : ZMod (p^3))
    rw [Int.cast_mul]
    exact (zsmul_eq_mul _ _).symm
  · intro x y
    change ((0 : ℤ) : ZMod (p^3)) =
      ((p1 x : ℤ) : ZMod (p^3)) * ((p1 y : ℤ) : ZMod (p^3)) -
        ((p1 y : ℤ) : ZMod (p^3)) * ((p1 x : ℤ) : ZMod (p^3))
    rw [Int.cast_zero, mul_comm, sub_self]
  · have h : p1 (p • w) = (p:ℤ) * (p:ℤ) := by rw [p1_nsmul]; rfl
    change ((p1 (p • w) : ℤ) : ZMod (p^3)) ≠ 0
    rw [h]
    exact key p
  · simp
  · rw [Nat.card_zmod]
    exact Nat.pow_lt_pow_right hpp.one_lt (by norm_num)
