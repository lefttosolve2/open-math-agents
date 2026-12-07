import OMAStatements.S_mo_206946

namespace OMA.MO206946A

open OMA.S_mo_206946 DihedralGroup

abbrev D := DihedralGroup 4

def gen (i : ℕ) : D := if i = 0 then r 1 else sr 0

def Ψ : F →* D := FreeGroup.lift gen

def inH : D → Bool
  | r i => decide (i = 0 ∨ i = 2)
  | sr i => decide (i = 0 ∨ i = 2)

def e : D → Bool
  | r i => decide (i = 2)
  | sr i => decide (i = 0)

lemma inH_mul : ∀ a b : D, inH a = true → inH b = true → inH (a * b) = true := by
  decide

lemma inH_inv : ∀ a : D, inH a = true → inH a⁻¹ = true := by
  decide

lemma e_mul : ∀ a b : D, inH a = true → inH b = true → e (a * b) = xor (e a) (e b) := by
  decide

def H : Subgroup D where
  carrier := {g | inH g = true}
  mul_mem' ha hb := inH_mul _ _ ha hb
  one_mem' := by decide
  inv_mem' ha := inH_inv _ ha

def L : Subgroup F := H.comap Ψ

lemma L_fi : L.FiniteIndex :=
  Subgroup.finiteIndex_of_le (Subgroup.ker_le_comap Ψ H)

def sgn (b : Bool) : Matrix.GeneralLinearGroup (Fin 1) (ZMod 3) := if b then -1 else 1

def σ : L →* Matrix.GeneralLinearGroup (Fin 1) (ZMod 3) where
  toFun x := sgn (e (Ψ x))
  map_one' := by
    simp only [OneMemClass.coe_one, map_one]
    rfl
  map_mul' x y := by
    simp only [Subgroup.coe_mul, map_mul]
    rw [e_mul _ _ x.2 y.2]
    cases e (Ψ x) <;> cases e (Ψ y) <;> simp [sgn]

lemma sq_mem {L : Subgroup F} (σ : L →* Matrix.GeneralLinearGroup (Fin 1) (ZMod 3))
    (x : L) (hx : σ x = -1) : ((x * x : L) : F) ∈ M σ := by
  refine ⟨(x * x).2, fun f hf => ?_⟩
  show f (x * x) = 0
  rw [hf, act, hx]
  simp [Units.val_neg, Matrix.neg_mulVec]

lemma cube_mem {L : Subgroup F} (σ : L →* Matrix.GeneralLinearGroup (Fin 1) (ZMod 3))
    (y : L) (hy : σ y = 1) : ((y * y * y : L) : F) ∈ M σ := by
  refine ⟨(y * y * y).2, fun f hf => ?_⟩
  show f (y * y * y) = 0
  have hyy : σ (y * y) = 1 := by rw [map_mul, hy, one_mul]
  rw [hf, act, hyy, hf, act, hy]
  have h3 : ∀ a : ZMod 3, a + a + a = 0 := by decide
  funext i
  simp only [Units.val_one, Matrix.one_mulVec, Pi.add_apply, Pi.zero_apply]
  exact h3 _

lemma irred : IsIrred σ := by
  refine ⟨Nat.one_pos, fun W _ => ?_⟩
  by_cases hW : W = ⊥
  · exact Or.inl hW
  · right
    obtain ⟨v, hv, hv0⟩ := (Submodule.ne_bot_iff W).1 hW
    have hv00 : v 0 ≠ 0 := by
      intro h
      apply hv0
      funext i
      fin_cases i
      exact h
    have hsq : ∀ a : ZMod 3, a ≠ 0 → a * a = 1 := by decide
    rw [eq_top_iff]
    intro w _
    have hw : w = (w 0 * v 0) • v := by
      funext i
      fin_cases i
      simp [mul_assoc, hsq _ hv00]
    rw [hw]
    exact W.smul_mem _ hv

lemma top : Subgroup.closure (M σ ∪ {FreeGroup.of 0}) = ⊤ := by
  set S := Subgroup.closure (M σ ∪ {FreeGroup.of 0}) with hS
  have h0 : (FreeGroup.of 0 : F) ∈ S := Subgroup.subset_closure (Or.inr rfl)
  rw [eq_top_iff, ← FreeGroup.closure_range_of, Subgroup.closure_le]
  rintro _ ⟨i, rfl⟩
  by_cases hi : i = 0
  · subst hi
    exact h0
  · have hx : (FreeGroup.of i : F) ∈ L := by
      show Ψ _ ∈ H
      simp only [Ψ, FreeGroup.lift_apply_of, gen, hi, if_false]
      show inH _ = true
      decide
    have hy : (FreeGroup.of 0 * FreeGroup.of i * (FreeGroup.of 0)⁻¹ : F) ∈ L := by
      show Ψ _ ∈ H
      simp only [Ψ, map_mul, map_inv, FreeGroup.lift_apply_of, gen, hi, if_false, if_true]
      show inH _ = true
      decide
    let x : L := ⟨_, hx⟩
    let y : L := ⟨_, hy⟩
    have hσx : σ x = -1 := by
      show sgn (e (Ψ (FreeGroup.of i))) = -1
      simp only [Ψ, FreeGroup.lift_apply_of, gen, hi, if_false]
      rfl
    have hσy : σ y = 1 := by
      show sgn (e (Ψ (FreeGroup.of 0 * FreeGroup.of i * (FreeGroup.of 0)⁻¹))) = 1
      simp only [Ψ, map_mul, map_inv, FreeGroup.lift_apply_of, gen, hi, if_false, if_true]
      rfl
    have hxx : ((x * x : L) : F) ∈ S := Subgroup.subset_closure (Or.inl (sq_mem σ x hσx))
    have hyyy : ((y * y * y : L) : F) ∈ S := Subgroup.subset_closure (Or.inl (cube_mem σ y hσy))
    have key : (FreeGroup.of i : F) =
        (FreeGroup.of 0)⁻¹ * ((y * y * y : L) : F) * FreeGroup.of 0 * (((x * x : L) : F))⁻¹ := by
      simp only [Subgroup.coe_mul, x, y]
      group
    rw [key]
    exact S.mul_mem (S.mul_mem (S.mul_mem (S.inv_mem h0) hyyy) h0) (S.inv_mem hxx)

end OMA.MO206946A

theorem OMA.disproof : ¬ (type_of% @OMA.S_mo_206946.main) := by
  intro h
  exact h 3 1 OMA.MO206946A.L OMA.MO206946A.σ Nat.prime_three OMA.MO206946A.L_fi
    OMA.MO206946A.irred ⟨FreeGroup.of 0, OMA.MO206946A.top⟩
