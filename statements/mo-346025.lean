import Mathlib
/-! # Tate cohomology for group algebras
https://mathoverflow.net/questions/346025

A counterexample in Tate degree i=0 suffices. Use the standard group-cochain
models for stable Hom(M,M) and Ext¹(M,M), with coefficients in End_k(M)
acted on by conjugation. Both terms are images in ambient quotients.
-/
namespace OMA.S_mo_346025
variable {k G M : Type} [Field k] [Group G] [Fintype G] [AddCommGroup M] [Module k M]
abbrev E (k M : Type) [Field k] [AddCommGroup M] [Module k M] := Module.End k M

def act (r : Representation k G M) (g : G) (f : E k M) := (r g).comp (f.comp (r g⁻¹))

def invs (r : Representation k G M) : Submodule k (E k M) := Submodule.span k {f | ∀ g, act r g f = f}
noncomputable def tateZero (r : Representation k G M) := (invs r).map (Submodule.span k {f | ∃ b, f = ∑ g : G, act r g b}).mkQ

def cycles (r : Representation k G M) : Submodule k (G → E k M) := Submodule.span k {f | ∀ a b, f (a*b) = f a + act r a (f b)}
def boundaries (r : Representation k G M) : Submodule k (G → E k M) := Submodule.span k {f | ∃ b, ∀ g, f g = act r g b - b}
noncomputable def extOne (r : Representation k G M) := (cycles r).map (boundaries r).mkQ

theorem main : ∃ (k G M : Type) (_ : Field k) (_ : Group G) (_ : Fintype G) (_ : AddCommGroup M) (_ : Module k M) (_ : FiniteDimensional k M) (r : Representation k G M),
    Module.finrank k (tateZero r) < Module.finrank k (extOne r) := by sorry
end OMA.S_mo_346025
