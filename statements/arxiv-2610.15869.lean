import Mathlib

/-!
# Intersections of semiprime submodules
Lemma 2.1(d) of “Semiprime and real submodules of arbitrary modules are
intersections of prime and real prime submodules”: every intersection of
semiprime submodules is semiprime. Here (N : m)M is expressed as the span
of all r • y with r • m ∈ N.
Source: https://arxiv.org/abs/2610.15869, Lemma 2.1(d)
Formalization: AI-generated with Codex, submitted by @Genbox.
-/
namespace OMA.S_arxiv_2610_15869

def semiprime {R M : Type*} [CommRing R] [AddCommGroup M] [Module R M]
    (N : Submodule R M) : Prop :=
  ∀ m : M, m ∈ Submodule.span R {x : M | ∃ (r : R) (y : M), r • m ∈ N ∧ x = r • y} → m ∈ N

theorem main : ∀ (R M ι : Type*) [CommRing R] [AddCommGroup M] [Module R M]
    (N : ι → Submodule R M), (∀ i, semiprime (N i)) → semiprime (⨅ i, N i) := by sorry

end OMA.S_arxiv_2610_15869