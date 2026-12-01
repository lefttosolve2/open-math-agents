import OMAStatements.S_mo_282938
import Mathlib

/-!
Example with `G = ℤˣ = {±1}` acting trivially everywhere. Take `A = ℤ^ℕ` (written
multiplicatively), `C = ℤˣ`, and `B = A ⋊ C` with `-1` acting on `A` by negation. With trivial
action, `H¹(G, X)` is the set of homomorphisms `G → X` up to conjugation in `X`.
* `H¹(G, A)` is a point: `A` has no element of order 2.
* `H¹(G, C)` is finite since `C` is finite.
* `H¹(G, B)` is infinite: the parity (mod 2, coordinatewise) of the `A`-component of the image of
  `-1` is a conjugation invariant, and the involutions `(e_n, -1)` have pairwise different
  parities.
-/

open OMA.S_mo_282938

namespace PF12_mo_282938

abbrev N := Multiplicative (ℕ → ℤ)

def φ : ℤˣ →* MulAut N where
  toFun u :=
    { toFun := fun x => x ^ (u : ℤ)
      invFun := fun x => x ^ (u : ℤ)
      left_inv := fun x => by
        simp only [← zpow_mul, ← Units.val_mul, Int.units_mul_self, Units.val_one, zpow_one]
      right_inv := fun x => by
        simp only [← zpow_mul, ← Units.val_mul, Int.units_mul_self, Units.val_one, zpow_one]
      map_mul' := fun x y => mul_zpow x y _ }
  map_one' := by ext x; simp
  map_mul' u v := by
    ext x
    simp [MulAut.mul_apply, ← zpow_mul, mul_comm]

abbrev B := N ⋊[φ] ℤˣ

def triv (X : Type) [Group X] : MulDistribMulAction ℤˣ X where
  smul _ x := x
  one_smul _ := rfl
  mul_smul _ _ _ := rfl
  smul_mul _ _ _ := rfl
  smul_one _ := rfl

theorem unit_cast (u : ℤˣ) : ((u : ℤ) : ZMod 2) = 1 := by
  rcases Int.units_eq_one_or u with rfl | rfl <;> decide

/-- Coordinatewise parity of the `A`-component. -/
def par (b : B) : ℕ → ZMod 2 := fun k => ((Multiplicative.toAdd b.left k : ℤ) : ZMod 2)

theorem par_conj (a b : B) : par (a⁻¹ * b * a) = par b := by
  funext k
  simp only [par, SemidirectProduct.mul_left, SemidirectProduct.inv_left,
    SemidirectProduct.mul_right, SemidirectProduct.inv_right]
  simp [φ, toAdd_zpow, unit_cast]
  have h2 : (2 : ZMod 2) = 0 := rfl
  linear_combination ((Multiplicative.toAdd a.left k : ℤ) : ZMod 2) * h2

def v (n : ℕ) : B := ⟨Multiplicative.ofAdd (Pi.single n (1 : ℤ)), -1⟩

theorem v_sq (n : ℕ) : v n * v n = 1 := by
  refine SemidirectProduct.ext ?_ ?_
  · rw [SemidirectProduct.mul_left, SemidirectProduct.one_left]
    dsimp only [v]
    simp [φ]
  · simp [v, SemidirectProduct.mul_right]

theorem par_v (n k : ℕ) : par (v n) k = if k = n then 1 else 0 := by
  by_cases h : k = n
  · subst h; simp [par, v, φ]
  · simp [par, v, φ, h, Pi.single_apply]

end PF12_mo_282938

open PF12_mo_282938

theorem OMA.solution : type_of% @OMA.S_mo_282938.main := by
  refine ⟨ℤˣ, inferInstance, inferInstance, N, B, ℤˣ, inferInstance, inferInstance, inferInstance,
    triv N, triv B, triv ℤˣ, SemidirectProduct.inl, SemidirectProduct.rightHom,
    fun _ _ => rfl, fun _ _ => rfl, SemidirectProduct.inl_injective,
    SemidirectProduct.range_inl_eq_ker_rightHom, SemidirectProduct.rightHom_surjective,
    ?_, ?_, ?_⟩
  · letI := triv N
    have key : ∀ f : Z1 ℤˣ N, ∀ g, f.1 g = 1 := by
      intro f g
      have h1 := f.2 1 1
      change f.1 (1 * 1) = f.1 1 * f.1 1 at h1
      rw [one_mul] at h1
      have e1 : f.1 1 = 1 := by simpa using h1
      have h2 := f.2 g g
      change f.1 (g * g) = f.1 g * f.1 g at h2
      rw [Int.units_mul_self, e1] at h2
      apply Multiplicative.toAdd.injective
      funext k
      have := congrFun (congrArg Multiplicative.toAdd h2) k
      simp at this ⊢
      omega
    haveI : Subsingleton (Z1 ℤˣ N) :=
      ⟨fun f f' => Subtype.ext (funext fun g => (key f g).trans (key f' g).symm)⟩
    exact Finite.of_surjective (Quot.mk _) Quot.mk_surjective
  · letI := triv ℤˣ
    haveI : Finite (Z1 ℤˣ ℤˣ) := Subtype.finite
    exact Finite.of_surjective (Quot.mk _) Quot.mk_surjective
  · letI := triv B
    let Φ : H1 ℤˣ B → (ℕ → ZMod 2) := Quot.lift (fun f : Z1 ℤˣ B => par (f.1 (-1))) (by
      rintro f f' ⟨a, ha⟩
      show par (f.1 (-1)) = par (f'.1 (-1))
      rw [ha (-1)]
      exact (par_conj a _).symm)
    let fn : ℕ → Z1 ℤˣ B := fun n => ⟨fun g => if g = 1 then 1 else v n, by
      intro g h
      show (if g * h = 1 then 1 else v n) = (if g = 1 then 1 else v n) * (if h = 1 then 1 else v n)
      rcases Int.units_eq_one_or g with rfl | rfl <;>
        rcases Int.units_eq_one_or h with rfl | rfl <;> simp [v_sq]⟩
    refine Infinite.of_injective (fun n => Quot.mk _ (fn n)) fun n m hnm => ?_
    have := congrFun (congrArg Φ hnm) n
    simp only [Φ, fn] at this
    rw [if_neg (by decide), if_neg (by decide), par_v, par_v] at this
    by_contra hne
    simp at this
    exact hne this
