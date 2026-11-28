import OMAStatements.S_mo_208927
import Mathlib.Order.Filter.Ultrafilter.Basic
import Mathlib.GroupTheory.SpecificGroups.Alternating.Centralizer

/-!
YCor gave this counterexample in comments on MO208927 (10 June 2015), and
Keith Kearnes's answer214508 (11 August 2015) explicitly confirms that it
negatively answers the original question. This formalizes that known argument;
it does not claim a new research theorem or a first-ever Lean formalization.

A nonprincipal ultrafilter on ℕ selects a unique value of every sequence in a
finite group. Selection respects multiplication, giving a surjective group
homomorphism G^ℕ → G and hence a finite-index kernel. For each finite set s,
the sequence equal to1 on s and to a fixed g≠1 outside s maps to g. Therefore
no finite-coordinate projection kernel is contained in this kernel. Taking
G=A5 supplies a nontrivial finite perfect group. The proof uses Mathlib's
ultrafilter existence/finite partition lemmas and its existing theorem that
alternating groups of degree at least5 are perfect.
-/

open Filter

namespace UltrafilterCounterexample

variable {G : Type} [Finite G]

private theorem exists_eventually_constant (x : ℕ → G) :
    ∃ a : G, ∀ᶠ i in hyperfilter ℕ, x i = a := by
  exact Ultrafilter.eventually_exists_iff.mp
    (Eventually.of_forall fun i => ⟨x i, rfl⟩)

private noncomputable def limit (x : ℕ → G) : G :=
  Classical.choose (exists_eventually_constant x)

private theorem limit_spec (x : ℕ → G) :
    ∀ᶠ i in hyperfilter ℕ, x i = limit x :=
  Classical.choose_spec (exists_eventually_constant x)

private theorem limit_eq (x : ℕ → G) (a : G)
    (h : ∀ᶠ i in hyperfilter ℕ, x i = a) : limit x = a := by
  obtain ⟨i, hi, hi'⟩ := ((limit_spec x).and h).exists
  exact hi.symm.trans hi'

variable [Group G]

private noncomputable def evaluation : (ℕ → G) →* G where
  toFun := limit
  map_one' := limit_eq _ _ (Eventually.of_forall fun _ => rfl)
  map_mul' x y := by
    apply limit_eq
    exact ((limit_spec x).and (limit_spec y)).mono fun i hi => by
      simp only [Pi.mul_apply, hi.1, hi.2]

private theorem evaluation_surjective :
    Function.Surjective (evaluation (G := G)) := by
  intro g
  exact ⟨fun _ => g, limit_eq _ _ (Eventually.of_forall fun _ => rfl)⟩

private theorem exists_bad_subgroup [Nontrivial G] :
    ∃ H : Subgroup (ℕ → G), H.FiniteIndex ∧
      ∀ s : Finset ℕ, ∃ x : ℕ → G, (∀ i ∈ s, x i = 1) ∧ x ∉ H := by
  classical
  refine ⟨(evaluation (G := G)).ker, inferInstance, ?_⟩
  intro s
  obtain ⟨g, hg⟩ := exists_ne (1 : G)
  let x : ℕ → G := fun i => if i ∈ s then 1 else g
  refine ⟨x, ?_, ?_⟩
  · intro i hi
    simp [x, hi]
  · have hx : ∀ᶠ i in hyperfilter ℕ, x i = g := by
      apply Eventually.mono s.finite_toSet.compl_mem_hyperfilter
      intro i hi
      exact if_neg hi
    have he : evaluation x = g := limit_eq x g hx
    simpa only [MonoidHom.mem_ker, he] using hg


private theorem not_target : ¬ (∀ (G : Type) [Group G] [Finite G],
    commutator G = ⊤ → ∀ H : Subgroup (ℕ → G), H.FiniteIndex →
      ∃ s : Finset ℕ, ∀ x : ℕ → G, (∀ i ∈ s, x i = 1) → x ∈ H) := by
  intro h
  obtain ⟨H, hH, hbad⟩ := exists_bad_subgroup (G := alternatingGroup (Fin 5))
  obtain ⟨s, hs⟩ := h (alternatingGroup (Fin 5))
    (commutator_alternatingGroup_eq_top (by simp)) H hH
  obtain ⟨x, hx, hx'⟩ := hbad s
  exact hx' (hs x hx)


end UltrafilterCounterexample

theorem OMA.disproof : ¬ (type_of% @OMA.S_mo_208927.main) :=
  UltrafilterCounterexample.not_target
