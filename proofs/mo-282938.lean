import OMAStatements.S_mo_282938
import Mathlib

namespace OMA.P282938

abbrev M := Multiplicative (ℕ → ℤ)

def trivAct (G A : Type) [Monoid G] [Monoid A] : MulDistribMulAction G A where
  smul _ a := a
  one_smul _ := rfl
  mul_smul _ _ _ := rfl
  smul_mul _ _ _ := rfl
  smul_one _ := rfl

noncomputable def φ : ℤˣ →* MulAut M where
  toFun u := if u = 1 then 1 else MulEquiv.inv M
  map_one' := by simp
  map_mul' u v := by
    rcases Int.units_eq_one_or u with rfl | rfl <;> rcases Int.units_eq_one_or v with rfl | rfl <;>
      ext x <;> simp [MulAut.mul_apply]

abbrev B := M ⋊[φ] ℤˣ

lemma tf (x : M) (h : x * x = 1) : x = 1 := by
  have h2 : x.toAdd + x.toAdd = 0 := by
    rw [← toAdd_mul, h]; rfl
  apply Multiplicative.toAdd.injective
  funext n
  have := congrFun h2 n
  simp only [Pi.add_apply, Pi.zero_apply] at this
  show x.toAdd n = 0
  omega

def fn (k : ℕ) : M →* Multiplicative (ZMod 2) where
  toFun a := Multiplicative.ofAdd ((a.toAdd k : ℤ) : ZMod 2)
  map_one' := by simp
  map_mul' a b := by simp

lemma fn_inv (k : ℕ) (a : M) : fn k a⁻¹ = fn k a := by
  simp [fn, ZMod.neg_eq_self_mod_two]

noncomputable def ψ (k : ℕ) : B →* Multiplicative (ZMod 2) :=
  SemidirectProduct.lift (fn k) 1 (by
    intro g
    ext a
    rcases Int.units_eq_one_or g with rfl | rfl
    · simp [φ]
    · simp [φ, fn_inv])

noncomputable def xx (n : ℕ) : B := ⟨Multiplicative.ofAdd (Pi.single n 1), -1⟩

lemma xx_sq (n : ℕ) : xx n * xx n = 1 := by
  apply SemidirectProduct.ext
  · change Multiplicative.ofAdd (Pi.single n 1) * φ (-1) (Multiplicative.ofAdd (Pi.single n 1)) = (1 : M)
    simp [φ]
  · change ((-1 : ℤˣ) * -1) = 1
    simp

end OMA.P282938

open OMA.P282938 in
theorem OMA.solution : type_of% @OMA.S_mo_282938.main := by
  letI iA := trivAct ℤˣ M
  letI iB := trivAct ℤˣ B
  letI iC := trivAct ℤˣ ℤˣ
  refine ⟨ℤˣ, inferInstance, inferInstance, M, B, ℤˣ, inferInstance, inferInstance, inferInstance,
    iA, iB, iC, SemidirectProduct.inl, SemidirectProduct.rightHom, fun _ _ => rfl, fun _ _ => rfl,
    SemidirectProduct.inl_injective, SemidirectProduct.range_inl_eq_ker_rightHom,
    SemidirectProduct.rightHom_surjective, ?_, ?_, ?_⟩
  · haveI : Subsingleton (OMA.S_mo_282938.Z1 ℤˣ M) := by
      constructor
      have key : ∀ f : OMA.S_mo_282938.Z1 ℤˣ M, ∀ g, f.1 g = 1 := by
        intro f g
        have h1 : f.1 1 = 1 := by
          have := f.2 1 1
          change f.1 (1 * 1) = f.1 1 * f.1 1 at this
          simp only [mul_one] at this
          exact (mul_eq_left.mp this.symm)
        rcases Int.units_eq_one_or g with rfl | rfl
        · exact h1
        · apply tf
          have := f.2 (-1) (-1)
          change f.1 (-1 * -1) = f.1 (-1) * f.1 (-1) at this
          rw [← this]
          simpa using h1
      intro f f'
      apply Subtype.ext
      funext g
      rw [key f g, key f' g]
    exact Finite.of_surjective (Quot.mk _) (fun q => Quot.exists_rep q)
  · haveI : Finite (OMA.S_mo_282938.Z1 ℤˣ ℤˣ) :=
      Finite.of_injective (β := ℤˣ → ℤˣ) Subtype.val Subtype.val_injective
    exact Finite.of_surjective (Quot.mk _) (fun q => Quot.exists_rep q)
  · let F : ℕ → OMA.S_mo_282938.Z1 ℤˣ B := fun n =>
      ⟨fun g => if g = 1 then 1 else xx n, by
        intro g h
        change (if g * h = 1 then 1 else xx n) = (if g = 1 then 1 else xx n) * (if h = 1 then 1 else xx n)
        rcases Int.units_eq_one_or g with rfl | rfl <;>
          rcases Int.units_eq_one_or h with rfl | rfl <;> simp [xx_sq]⟩
    let I : ℕ → OMA.S_mo_282938.H1 ℤˣ B → Multiplicative (ZMod 2) := fun k =>
      Quot.lift (fun f => ψ k (f.1 (-1))) (by
        rintro f f' ⟨a, ha⟩
        change ψ k (f.1 (-1)) = ψ k (f'.1 (-1))
        rw [ha (-1)]
        change _ = ψ k (a⁻¹ * f.1 (-1) * a)
        rw [map_mul, map_mul, map_inv]
        rw [mul_comm (ψ k a)⁻¹, inv_mul_cancel_right])
    refine Infinite.of_injective (fun n => Quot.mk _ (F n)) ?_
    intro n m hnm
    by_contra hne
    have := congrArg (I n) hnm
    change ψ n ((F n).1 (-1)) = ψ n ((F m).1 (-1)) at this
    simp [F, ψ, xx, fn, Ne.symm hne] at this
