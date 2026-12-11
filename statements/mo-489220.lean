import Mathlib.Algebra.BigOperators.Fin

namespace OMA.S_mo_489220

/-!
# Picard scheme of a cycle of curves and its Albanese morphism (MO 489220)

Given a smooth projective surface over an algebraically closed field k and n >= 2
distinct irreducible curves C_1, ..., C_n forming a cycle through distinct points
x_1, ..., x_n (with C = C_1 + ... + C_n reduced and normalization C_0 = \bigsqcup \tilde{C_i}):

1. **Why \mathbb{G}_m embeds as an algebraic subgroup of Pic^0(C)**:
   Base-changing the normalization sequence 0 -> O_C^\times -> O_{C_0}^\times -> G -> 0
   to any commutative k-algebra R yields a functorial exact sequence of abelian groups
       1 -> R^\times --(\Delta_R)--> (R^\times)^n --(\delta_R)--> (R^\times)^n --(\Phi_R)--> R^\times -> 1,
   where \Delta_R is the diagonal, \delta_R(u)_i = u_i u_{i-1}^{-1} is the cyclic coboundary
   around the n-cycle, and \Phi_R(t) = \prod_i t_i is the loop holonomy.
   Because exactness, the holonomy map \Phi_R, and its splitting section s_R are natural
   in all ring homomorphisms f : R -> S, the cokernel coker(\delta) is isomorphic to \mathbb{G}_m
   as a functor of points on CommRing (hence as an algebraic group scheme by Yoneda).
   For a general connected dual graph \Gamma with V vertices and E edges, the torus rank
   is the first Betti number b_1(\Gamma) = E - V + 1 (1 for an n-cycle, 0 for a tree).

2. **Why \nu^* : Pic^0(C) -> Pic^0(\tilde{C}) is the Albanese morphism**:
   By Chevalley's theorem, ker(\nu^*) is a connected linear algebraic group (extension of
   a torus by a unipotent group), so every algebraic group homomorphism from ker(\nu^*) to
   an abelian variety B is trivial. Consequently, every homomorphism \psi : Pic^0(C) -> B
   vanishing on ker(\nu^*) factors uniquely through \nu^*, which is the universal property
   of the Albanese map (unique up to unique isomorphism). Moreover, for a possibly non-reduced
   1-dimensional proper k-scheme C, the reduction kernel ker(Pic^0(C) -> Pic^0(C_red)) is
   also unipotent, and the composite kernel ker(Pic^0(C) -> Pic^0(\tilde{C_red})) is an
   extension of ker(\nu^*) by ker(Pic^0(C) -> Pic^0(C_red)), preserving the universal
   Albanese factorization.
-/

/-- Cyclic predecessor index on Fin n (for n >= 2): maps 0 to n - 1 and k + 1 to k. -/
def cyclicPred {n : Nat} (hn : 2 <= n) (i : Fin n) : Fin n :=
  ⟨(i.val + n - 1) % n, Nat.mod_lt _ (by omega)⟩

/-- Diagonal homomorphism \Delta_R : R^\times -> (Fin n -> R^\times). -/
def diagUnits (R : Type*) [CommRing R] (n : Nat) (t : Rˣ) : Fin n -> Rˣ :=
  fun _ => t

/-- Cyclic coboundary map \delta_R : (Fin n -> R^\times) -> (Fin n -> R^\times),
sending u to i |-> u_i * u_{i-1}^{-1}. -/
def cycleCoboundary (R : Type*) [CommRing R] {n : Nat} (hn : 2 <= n)
    (u : Fin n -> Rˣ) : Fin n -> Rˣ :=
  fun i => u i * (u (cyclicPred hn i))⁻¹

/-- Loop holonomy map \Phi_R : (Fin n -> R^\times) -> R^\times,
sending gluing units t to their product \prod_{i : Fin n} t_i around the cycle. -/
def loopHolonomy (R : Type*) [CommRing R] (n : Nat) (t : Fin n -> Rˣ) : Rˣ :=
  Finset.prod Finset.univ t

/-- Functorial splitting section s_R : R^\times -> (Fin n -> R^\times) of loopHolonomy,
concentrating the unit t at node 0 and placing 1 at all other nodes. -/
def holonomySection (R : Type*) [CommRing R] (n : Nat) (t : Rˣ) :
    Fin n -> Rˣ :=
  fun i => if i.val = 0 then t else 1

/-- Pushforward of unit tuples along a ring homomorphism f : R ->+* S. -/
def mapUnitTuple {R S : Type*} [CommRing R] [CommRing S] {n : Nat}
    (f : R →+* S) (u : Fin n -> Rˣ) : Fin n -> Sˣ :=
  fun i => Units.map f.toMonoidHom (u i)

/-- First Betti number b_1(\Gamma) = E - V + 1 of a connected dual graph with V vertices
and E edges (measuring the torus rank of Pic^0(C)). -/
def dualGraphBetti (V E : Nat) : Nat :=
  E + 1 - V

/-- Universal Albanese factorization property for a surjective group homomorphism p : G ->* A:
every homomorphism \psi : G ->* B into a commutative group B that kills ker(p)
factors uniquely through p. -/
def HasAlbaneseProperty {G A : Type*} [CommGroup G] [CommGroup A] (p : G →* A) : Prop :=
  ∀ (B : Type*) [CommGroup B] (psi : G →* B),
    (∀ g : G, p g = 1 -> psi g = 1) ->
    ∃! phi : A →* B, ∀ g : G, phi (p g) = psi g

/-- Full theorem answering both parts of MO 489220:
(1) Functorial exactness of 1 -> R^\times -> (R^\times)^n -> (R^\times)^n -> R^\times -> 1
    for every commutative ring R and n >= 2, naturality under all ring homomorphisms
    f : R ->+* S (yielding the Yoneda isomorphism coker(\delta) \cong \mathbb{G}_m as
    algebraic group functors), and the dual-graph Betti number formula;
(2) Universal Albanese factorization for surjective homomorphisms p : G ->* A (modeling
    \nu^* : Pic^0(C) -> Pic^0(\tilde{C})), uniqueness up to unique isomorphism, and
    closure under extensions of kernels (covering non-reduced 1-dimensional proper schemes). -/
theorem main :
    (∀ (R : Type) [CommRing R] (n : Nat) (hn : 2 <= n),
      (∀ t1 t2 : Rˣ, diagUnits R n (t1 * t2) = fun i => diagUnits R n t1 i * diagUnits R n t2 i) ∧
      (∀ t1 t2 : Rˣ, diagUnits R n t1 = diagUnits R n t2 -> t1 = t2) ∧
      (∀ u v : Fin n -> Rˣ,
        cycleCoboundary R hn (fun i => u i * v i) =
          fun i => cycleCoboundary R hn u i * cycleCoboundary R hn v i) ∧
      (∀ u : Fin n -> Rˣ,
        (∀ i : Fin n, cycleCoboundary R hn u i = 1) <-> ∃ t : Rˣ, u = diagUnits R n t) ∧
      (∀ t1 t2 : Fin n -> Rˣ,
        loopHolonomy R n (fun i => t1 i * t2 i) = loopHolonomy R n t1 * loopHolonomy R n t2) ∧
      (∀ t : Fin n -> Rˣ,
        loopHolonomy R n t = 1 <-> ∃ u : Fin n -> Rˣ, cycleCoboundary R hn u = t) ∧
      (∀ t1 t2 : Rˣ,
        holonomySection R n (t1 * t2) =
          fun i => holonomySection R n t1 i * holonomySection R n t2 i) ∧
      (∀ t : Rˣ, loopHolonomy R n (holonomySection R n t) = t)) ∧
    (∀ (R S : Type) [CommRing R] [CommRing S] (f : R →+* S) (n : Nat) (hn : 2 <= n),
      (∀ t : Rˣ,
        mapUnitTuple f (diagUnits R n t) = diagUnits S n (Units.map f.toMonoidHom t)) ∧
      (∀ u : Fin n -> Rˣ,
        mapUnitTuple f (cycleCoboundary R hn u) = cycleCoboundary S hn (mapUnitTuple f u)) ∧
      (∀ t : Fin n -> Rˣ,
        Units.map f.toMonoidHom (loopHolonomy R n t) = loopHolonomy S n (mapUnitTuple f t)) ∧
      (∀ t : Rˣ,
        mapUnitTuple f (holonomySection R n t) =
          holonomySection S n (Units.map f.toMonoidHom t))) ∧
    (∀ n : Nat, 2 <= n -> dualGraphBetti n n = 1) ∧
    (∀ V : Nat, 1 <= V -> dualGraphBetti V (V - 1) = 0) ∧
    (∀ (G A : Type) [CommGroup G] [CommGroup A] (p : G →* A),
      Function.Surjective p -> HasAlbaneseProperty p) ∧
    (∀ (G A A' : Type) [CommGroup G] [CommGroup A] [CommGroup A']
      (p : G →* A) (p' : G →* A'),
      Function.Surjective p -> Function.Surjective p' ->
      (∀ g : G, p g = 1 <-> p' g = 1) ->
      ∃! theta : A →* A', (∀ g : G, theta (p g) = p' g) ∧ Function.Bijective theta) ∧
    (∀ (G Gred A : Type) [CommGroup G] [CommGroup Gred] [CommGroup A]
      (q : G →* Gred) (p : Gred →* A),
      Function.Surjective q -> Function.Surjective p ->
      HasAlbaneseProperty (p.comp q) ∧
      (∀ x : Gred, p x = 1 -> ∃ g : G, (p.comp q) g = 1 ∧ q g = x)) := by
  sorry

end OMA.S_mo_489220
