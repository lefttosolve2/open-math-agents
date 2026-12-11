import Mathlib.LinearAlgebra.Matrix.ToLin
import Mathlib.Data.ZMod.Basic
import Mathlib.Data.Finset.Max
import Mathlib.SetTheory.Cardinal.Finite

namespace OMA.S_mo_412710

open Matrix

abbrev Bits (n : ℕ) := Fin n → ZMod 2

def orbitCodes {n : ℕ} {G C : Type*} [Fintype G] [DecidableEq C]
    (A : G → Matrix (Fin n) (Fin n) (ZMod 2)) (code : Bits n → C)
    (x : Bits n) : Finset C :=
  Finset.univ.image fun g => code (A g *ᵥ x)

def representative {n : ℕ} {G C : Type*} [Fintype G] [One G] [LinearOrder C]
    (A : G → Matrix (Fin n) (Fin n) (ZMod 2)) (code : Bits n → C)
    (x : Bits n) : C :=
  (orbitCodes A code x).min' ⟨code (A 1 *ᵥ x), Finset.mem_image_of_mem _ (Finset.mem_univ 1)⟩

/-- healynr, MathOverflow 412710, revision 3 and the author comments specifying
F₂ coordinates. For a listed finite group action, multiply the matrix of
basis images by the input coordinates and take the least encoded image.
This computes a representative of a specified orbit using only the listed
transforms and the input coordinates. For the trivial action an explicit
list of all representatives has 2^n entries.
Source: https://mathoverflow.net/q/412710 -/
theorem main : ∀ {n : ℕ} {G V C : Type*} [Group G] [Fintype G]
    [AddCommGroup V] [Module (ZMod 2) V] [LinearOrder C]
    (b : Module.Basis (Fin n) (ZMod 2) V)
    (ρ : G →* (V ≃ₗ[ZMod 2] V)) (code : Bits n → C)
    (hc : Function.Injective code),
    let A : G → Matrix (Fin n) (Fin n) (ZMod 2) := fun g i j => b.equivFun (ρ g (b j)) i
    (∀ v c, c ∈ orbitCodes A code (b.equivFun v) ↔ ∃ g : G, c = code (b.equivFun (ρ g v))) ∧
    (∀ v, ∃ g : G, representative A code (b.equivFun v) = code (b.equivFun (ρ g v))) ∧
    (∀ v w, representative A code (b.equivFun v) = representative A code (b.equivFun w) ↔
      ∃ g : G, ρ g v = w) ∧
    ((∀ g : G, ρ g = 1) →
      Nat.card (Set.range (fun v : V => representative A code (b.equivFun v))) = 2 ^ n) := by
  sorry

end OMA.S_mo_412710
