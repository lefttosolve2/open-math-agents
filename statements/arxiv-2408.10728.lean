import Mathlib

/-!
# Inclusion of transitive permutation representations

Jinwon Choi, Young-Hoon Kiem, and Donggun Lee,
*Recursive algorithm and log-concavity of representations on the cohomology of
$\overline{\mathcal M}_{0,n}$*, Lemma 2.4.
https://arxiv.org/abs/2408.10728

For nested subgroups H ≤ K of a finite group, the rational permutation module
on G/K embeds equivariantly into the one on G/H. Functions on the finite coset
set identify with its rational permutation module by the delta-function basis.
-/

namespace OMA.S_arxiv_2408_10728

def cosetAction {G : Type*} [Group G] (H : Subgroup G) (g : G)
    (f : (G ⧸ H) → ℚ) : (G ⧸ H) → ℚ :=
  fun x => f (g⁻¹ • x)

theorem main : ∀ {G : Type*} [Group G] [Finite G] (H K : Subgroup G), H ≤ K →
    ∃ T : ((G ⧸ K) → ℚ) →ₗ[ℚ] ((G ⧸ H) → ℚ),
      Function.Injective T ∧ ∀ g f, T (cosetAction K g f) = cosetAction H g (T f) := by
  sorry

end OMA.S_arxiv_2408_10728
