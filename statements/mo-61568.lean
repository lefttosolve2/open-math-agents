import Mathlib.RepresentationTheory.Irreducible
import Mathlib.LinearAlgebra.Multilinear.Basic
import Mathlib.RingTheory.RootsOfUnity.Complex
import Mathlib.GroupTheory.Perm.Sign

/-!
# What do multilinear forms tell us about representations?

Source: https://mathoverflow.net/questions/61568
Question by ARupinski, proof by @siddsg7.

First the radical is zero in every slot. Every eigenbasis for each
group element must admit a filling of the shape by basis indices,
injective in each column, whose eigenvalues have product one. In fact
one may prescribe the index in ANY one box, and the corresponding
coefficient of the given form can be required to be nonzero. This gives
a shape-dependent spectral obstruction including multiplicities.

Second, no occurring shape of degree k > 2 alone forces self-duality
or either real or quaternionic type. Enlarge the group by the scalar
k-th roots of unity. This preserves irreducibility and the entire
space of invariant k-linear forms, including its permutation action,
while killing all invariant bilinear forms. More generally, exactly
the degrees divisible by k retain their invariant spaces. Taking k = 0
adjoins all nonzero scalars, killing every positive degree. Thus for
arbitrary groups one cannot assume eventual existence of such forms.

Use the Young symmetrizer on covariant tensors: row symmetrization
followed by column antisymmetrization. Number the boxes by Fin k.
For a tableau of shape λ, row and col assign each box its row and
column numbers. The proof even allows arbitrary such labelings. No
finiteness assumption on the group is used.
-/

namespace OMA.S_mo_61568

abbrev Form (V : Type) [AddCommGroup V] [Module ℂ V] (k : ℕ) :=
  MultilinearMap ℂ (fun _ : Fin k => V) ℂ

variable {G V : Type} [Group G] [AddCommGroup V] [Module ℂ V] {k : ℕ}
def Invariant (ρ : Representation ℂ G V) (φ : Form V k) :=
  ∀ (g : G) (v : Fin k → V), φ (fun i => ρ g (v i)) = φ v

def YoungType (row col : Fin k → ℕ) (φ : Form V k) :=
  ∃ ψ : Form V k, ∀ v,
    φ v = ∑ σ : Equiv.Perm (Fin k),
      if ∀ i, col (σ i) = col i then
        (((Equiv.Perm.sign σ : ℤˣ) : ℤ) : ℂ) * ∑ τ : Equiv.Perm (Fin k),
          if ∀ i, row (τ i) = row i then ψ (fun i => v (σ (τ i))) else 0
      else 0

def NoRadicals (ρ : Representation ℂ G V) : Prop :=
  ∀ (k : ℕ) (φ : Form V k), φ ≠ 0 → Invariant ρ φ →
    ∀ (t : Fin k) (x : V), x ≠ 0 → ∃ v : Fin k → V, v t = x ∧ φ v ≠ 0

def Spectral (ρ : Representation ℂ G V) : Prop :=
  ∀ (k : ℕ) (row col : Fin k → ℕ) (φ : Form V k),
    φ ≠ 0 → Invariant ρ φ → YoungType row col φ →
    ∀ (g : G) (J : Type) (b : Module.Basis J ℂ V) (z : J → ℂ),
      (∀ j, ρ g (b j) = z j • b j) →
      ∀ (t : Fin k) (j : J), ∃ a : Fin k → J, a t = j ∧ φ (fun i => b (a i)) ≠ 0 ∧
        (∀ i l, col i = col l → a i = a l → i = l) ∧ ∏ i, z (a i) = 1

def ScalarExtensions (ρ : Representation ℂ G V) : Prop :=
  ∀ k : ℕ, ∃ τ : Representation ℂ (G × rootsOfUnity k ℂ) V,
    τ.IsIrreducible ∧ (∀ g u v, τ (g,u) v = u.val.val • ρ g v) ∧
    (∀ (n : ℕ) (φ : Form V n), Invariant τ φ ↔ φ = 0 ∨ k ∣ n ∧ Invariant ρ φ) ∧
    (∀ φ : Form V k, Invariant τ φ ↔ Invariant ρ φ) ∧
    (2 < k → ∀ φ : Form V 2, Invariant τ φ → φ = 0) ∧
    (k = 0 → ∀ n, 0 < n → ∀ φ : Form V n, Invariant τ φ → φ = 0)

def Claim : Prop :=
  ∀ (G V : Type) [Group G] [AddCommGroup V] [Module ℂ V] (ρ : Representation ℂ G V),
    ρ.IsIrreducible → NoRadicals ρ ∧ Spectral ρ ∧ ScalarExtensions ρ

theorem main : Claim := by
  sorry
end OMA.S_mo_61568
