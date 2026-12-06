import Mathlib
/-! # Group action on Tor groups of modules and smash product
https://mathoverflow.net/questions/281428

Use modules over the opposite ring for right modules. A right smash-product
module gives a semilinear left action (right multiplication by the inverse).
We compute Tor by the iterated free-on-the-underlying-set resolution of N.
Tensoring with S/I is reduction modulo I. By dimension shifting, positive
Tor in degree n+1 is (K ∩ IF)/IK for K → F the kernel inclusion in the
free presentation of the nth syzygy. Degree zero is N/IN (opposite scalars).
-/
namespace OMA.S_mo_281428
variable {R G : Type} [Ring R] [Group G]
noncomputable def ev (M : ModuleCat.{0} R) : (M →₀ R) →ₗ[R] M := Finsupp.linearCombination R id
noncomputable abbrev syz (M : ModuleCat.{0} R) := ModuleCat.of R (ev M).ker
noncomputable def stage (M : ModuleCat.{0} R) : ℕ → ModuleCat.{0} R
  | 0 => M
  | n+1 => syz (stage M n)
noncomputable def red {X : Type} [AddCommGroup X] [Module R X] (J : Ideal R) : AddSubgroup X := AddSubgroup.closure {z | ∃ r ∈ J, ∃ x : X, z = r • x}
noncomputable def reps (J : Ideal R) (M : ModuleCat.{0} R) : AddSubgroup (syz M) := AddSubgroup.comap (ev M).ker.subtype.toAddMonoidHom (red J)
noncomputable def rels (J : Ideal R) (M : ModuleCat.{0} R) : AddSubgroup (reps J M) := AddSubgroup.comap (reps J M).subtype (red J)
structure Action (G X : Type) [Group G] [AddCommGroup X] where
  f : G → X →+ X
  one : ∀ x, f 1 x = x
  mul : ∀ g h x, f (g*h) x = f g (f h x)
structure Act (a : G →* R ≃+* R) (M : ModuleCat.{0} R) extends Action G M where
  semi : ∀ g (r : R) x, f g (r • x) = a g r • f g x
noncomputable def liftMap {a : G →* R ≃+* R} {M : ModuleCat.{0} R} (b : Act a M) (g : G) : (M →₀ R) →+ (M →₀ R) := (Finsupp.mapDomain.addMonoidHom (M := R) (b.f g)).comp (Finsupp.mapRange.addMonoidHom (a g).toAddMonoidHom)
theorem main : ∀ (S G : Type) [Ring S] [Group G] (a : G →* Sᵐᵒᵖ ≃+* Sᵐᵒᵖ) (J : Ideal Sᵐᵒᵖ) [J.IsTwoSided] (_ : ∀ g r, r ∈ J → a g r ∈ J) (N : ModuleCat.{0} Sᵐᵒᵖ) (b : Act a N), ∃ (c : (n : ℕ) → Act a (stage N n)) (d : Action G (N ⧸ red J)) (h : (n : ℕ) → Action G (reps J (stage N n) ⧸ rels J (stage N n))), c 0 = b ∧ (∀ n g (x : (stage N (n+1))), ((c (n+1)).f g x).val = liftMap (c n) g x.val) ∧ (∀ g (x : N), d.f g (QuotientAddGroup.mk x) = QuotientAddGroup.mk (b.f g x)) ∧ (∀ n g (x : reps J (stage N n)), ∃ y : reps J (stage N n), y.val = (c (n+1)).f g x.val ∧ (h n).f g (QuotientAddGroup.mk x) = QuotientAddGroup.mk y) := by sorry
end OMA.S_mo_281428
