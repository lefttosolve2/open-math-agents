import Mathlib

/-!
Source: https://mathoverflow.net/questions/60655

The edited question asks whether, for a concrete factor N on a complex
Hilbert space, multiplication by its commutant gives a bijection from
ultraweakly closed subspaces of N to ultraweakly closed commutant
bimodules in all bounded operators on the space.

A concrete von Neumann algebra is represented by its double commutant
and is a factor when every central element is scalar. The ultraweak
topology is induced by the standard series of matrix coefficient
functionals from pairs of square-summable vector sequences.
The proposed map takes the ultraweakly closed complex linear span of
the products. A bimodule is a complex subspace closed under left and
right multiplication by each element of the commutant.

This is the single concrete question of the asker's last edit, for every
factor N in B(H); the asker adds that the type I case interests them most,
and this statement does not single that case out.
Already answered on MathOverflow, in the comments: Jesse Peterson notes that
for the hyperfinite II_1 factor R on its standard space, every irreducible
subfactor V of R and R itself both give all of B(H), so the map is not
injective; the asker accepted this and kept only the type I case open,
where a comment of Jon Bannon expects bijectivity. The disproof here uses a
different II_1 factor and shows non-surjectivity; the type I case is untouched.
Credit: @mjkang-estrella
-/

namespace OMA.S_mo_60655

abbrev Op (H : Type) [NormedAddCommGroup H] [InnerProductSpace ℂ H] := H →L[ℂ] H

section

variable (H : Type) [NormedAddCommGroup H] [InnerProductSpace ℂ H]

structure Coefficients where
  x : ℕ → H
  y : ℕ → H
  sx : Summable (fun n => ‖x n‖ ^ 2)
  sy : Summable (fun n => ‖y n‖ ^ 2)

noncomputable def functional (c : Coefficients H) (T : Op H) : ℂ :=
  ∑' n : ℕ, inner ℂ (T (c.x n)) (c.y n)

noncomputable def ultraweak : TopologicalSpace (Op H) :=
  ⨅ c : Coefficients H, TopologicalSpace.induced (functional H c) inferInstance

def UltraweakClosed (s : Set (Op H)) : Prop :=
  @IsClosed (Op H) (ultraweak H) s

variable [CompleteSpace H]

def IsFactor (N : VonNeumannAlgebra H) : Prop :=
  ∀ T ∈ N, T ∈ N.commutant → ∃ a : ℂ, T = a • (1 : Op H)

structure Source (N : VonNeumannAlgebra H) where
  sub : Submodule ℂ (Op H)
  inside : (sub : Set (Op H)) ⊆ N
  closed : UltraweakClosed H sub

structure Target (N : VonNeumannAlgebra H) where
  sub : Submodule ℂ (Op H)
  closed : UltraweakClosed H sub
  bimod : ∀ S ∈ N.commutant, ∀ T ∈ sub, S * T ∈ sub ∧ T * S ∈ sub

noncomputable def productClosure {N : VonNeumannAlgebra H} (V : Source H N) :
    Set (Op H) :=
  @closure (Op H) (ultraweak H)
    (Submodule.span ℂ (Set.image2 (· * ·) (V.sub : Set (Op H)) N.commutant) : Set (Op H))

end

theorem main :
    ∀ (H : Type) [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
      (N : VonNeumannAlgebra H), IsFactor H N →
      ∃ f : Source H N → Target H N, Function.Bijective f ∧
        ∀ V : Source H N, ((f V).sub : Set (Op H)) = productClosure H V := by
  sorry

end OMA.S_mo_60655
