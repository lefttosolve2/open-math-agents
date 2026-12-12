import Mathlib

/-!
# Which pairings allow a left coaction to give a left dual module algebra?

Source: https://mathoverflow.net/questions/293640
Credit: @czm111111

The question quotes the finite duality for right coactions and asks to
replace right by left. We distinguish compatibility with the displayed
pairing from bare existence. The latter always holds via trivial structures.

For finite-dimensional H we test the left module algebra laws under
contraction on the first leg. The product of functionals is convolution.
A decomposition of the dual coproduct of f is precisely a finite list of
pairs gᵢ,hᵢ satisfying f(xy) = ∑ gᵢ(x)hᵢ(y). The action is bilinear by
construction. The coaction is required to be a unital algebra map.

More generally allow the pairing f(Tx) for any algebra endomorphism T.
The criterion is unital anti-multiplicativity of its transpose for
convolution. For T = id this says the dual algebra is commutative. The
function Hopf algebra on S₃ over ℚ gives the obstruction.
-/

noncomputable section
namespace OMA.S_mo_293640

open scoped TensorProduct
open Coalgebra

universe u
variable {k H A : Type u} [Field k] [Ring H] [Algebra k H] [Ring A] [Algebra k A]

def slice (f : H →ₗ[k] k) : H ⊗[k] A →ₗ[k] A :=
  (TensorProduct.lid k A).toLinearMap.comp (f.rTensor A)

def act (ρ : A →ₐ[k] H ⊗[k] A) (f : H →ₗ[k] k) : A →ₗ[k] A :=
  (slice f).comp ρ.toLinearMap

variable [Coalgebra k H]

def conv (f g : H →ₗ[k] k) : H →ₗ[k] k :=
  g.comp ((slice f).comp (comul (R := k)))

def Coacts (ρ : A →ₐ[k] H ⊗[k] A) : Prop :=
  (∀ a, act ρ counit a = a) ∧
  ∀ a, TensorProduct.assoc k H H A ((comul.rTensor A) (ρ a)) =
    ρ.toLinearMap.lTensor H (ρ a)

def LeftLaws (ρ : A →ₐ[k] H ⊗[k] A) (T : H →ₐ[k] H) : Prop :=
  (∀ a, act ρ (counit.comp T.toLinearMap) a = a) ∧
  (∀ (f g : H →ₗ[k] k) a,
    act ρ ((conv f g).comp T.toLinearMap) a =
      act ρ (f.comp T.toLinearMap) (act ρ (g.comp T.toLinearMap) a)) ∧
  (∀ f : H →ₗ[k] k, act ρ (f.comp T.toLinearMap) 1 = f 1 • (1 : A)) ∧
  ∀ (f : H →ₗ[k] k) (n : ℕ) (g h : Fin n → H →ₗ[k] k),
    (∀ x y, f (x * y) = ∑ i, g i x * h i y) →
    ∀ a b, act ρ (f.comp T.toLinearMap) (a * b) =
      ∑ i, act ρ ((g i).comp T.toLinearMap) a * act ρ ((h i).comp T.toLinearMap) b

def Reverses (T : H →ₐ[k] H) : Prop :=
  (counit (R := k)).comp T.toLinearMap = counit ∧
  ∀ f g : H →ₗ[k] k, (conv f g).comp T.toLinearMap =
    conv (g.comp T.toLinearMap) (f.comp T.toLinearMap)

def AlwaysLeft (T : H →ₐ[k] H) : Prop :=
  ∀ (B : Type u) [Ring B] [Algebra k B] (ρ : B →ₐ[k] H ⊗[k] B),
    Coacts ρ → LeftLaws ρ T

abbrev G := Equiv.Perm (Fin 3)
abbrev F := G → ℚ

/-- Pass the Hopf algebra explicitly so that the coalgebra used here is its
own, even for a function space with another default coalgebra. -/
def FunctionExample (B : Type) [Ring B] [HopfAlgebra ℚ B] (π : G → B → ℚ) : Prop :=
  (∃ e : G → B →ₗ[ℚ] ℚ, (∀ i a, e i a = π i a) ∧
    ∀ (a : B) (i j : G), e j (slice (e i) (comul (R := ℚ) a)) = e (i * j) a) ∧
  ∃ (ρ : B →ₐ[ℚ] B ⊗[ℚ] B), Coacts ρ ∧
    ∃ (f g : B →ₗ[ℚ] ℚ) (a : B), act ρ (conv f g) a ≠ act ρ f (act ρ g a)

theorem main :
    (∀ (k H : Type u) [Field k] [Ring H] [HopfAlgebra k H] [FiniteDimensional k H],
      (∀ T : H →ₐ[k] H, AlwaysLeft T ↔ Reverses T) ∧
      (AlwaysLeft (AlgHom.id k H) ↔ ∀ f g : H →ₗ[k] k, conv f g = conv g f) ∧
      (∀ (A : Type u) [Ring A] [Algebra k A],
        (∀ ρ : A →ₐ[k] H ⊗[k] A, Coacts ρ →
          ∀ (f g : H →ₗ[k] k) a, act ρ (conv f g) a = act ρ g (act ρ f a)) ∧
        ∃ ρ : A →ₐ[k] H ⊗[k] A, Coacts ρ ∧ LeftLaws ρ (AlgHom.id k H))) ∧
    ∃ s : HopfAlgebra ℚ F, @FunctionExample F _ s (fun i a => a i) := by
  sorry

end OMA.S_mo_293640
end
