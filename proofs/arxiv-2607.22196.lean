import OMAStatements.S_arxiv_2607_22196
import Mathlib

open scoped Function

namespace OMA.S_arxiv_2607_22196

section Proof

private lemma exists_sdiff_nonempty {X : Type} [DecidableEq X]
    (F : ℕ ↪ Finset X) (U : Finset X) :
    ∃ m : ℕ, (F m \ U).Nonempty := by
  by_contra h
  push_neg at h
  have hsub : ∀ m : ℕ, F m ∈ U.powerset := fun m =>
    Finset.mem_powerset.mpr (Finset.sdiff_eq_empty_iff_subset.mp (h m))
  let g : ℕ → U.powerset := fun m => ⟨F m, hsub m⟩
  have hg : Function.Injective g := fun a b hab =>
    F.injective (congrArg Subtype.val hab)
  haveI : Finite ℕ := Finite.of_injective g hg
  exact not_finite ℕ

private theorem solution_aux :
    ∀ (X : Type) (F : ℕ ↪ Finset X),
      ∃ P : ℕ → Finset X, (∀ n, (P n).Nonempty) ∧ Pairwise (Disjoint on P) := by
  intro X F
  classical
  let step : Finset X → Finset X := fun U =>
    F (Classical.choose (exists_sdiff_nonempty F U)) \ U
  have hstep_ne : ∀ U, (step U).Nonempty := fun U =>
    Classical.choose_spec (exists_sdiff_nonempty F U)
  have hstep_disj : ∀ U, Disjoint (step U) U := fun U =>
    Finset.sdiff_disjoint
  let U : ℕ → Finset X := Nat.rec ∅ (fun _ acc => acc ∪ step acc)
  have hU_mono : Monotone U := monotone_nat_of_le_succ fun n => Finset.subset_union_left
  let P : ℕ → Finset X := fun n => step (U n)
  have hP_sub : ∀ {k n}, k < n → P k ⊆ U n := fun {k n} hkn =>
    (Finset.subset_union_right : step (U k) ⊆ U (k + 1)).trans (hU_mono hkn)
  refine ⟨P, fun n => hstep_ne (U n), fun i j hij => ?_⟩
  rcases lt_or_gt_of_ne hij with hlt | hgt
  · exact ((hstep_disj (U j)).mono_right (hP_sub hlt)).symm
  · exact (hstep_disj (U i)).mono_right (hP_sub hgt)

end Proof

end OMA.S_arxiv_2607_22196

theorem OMA.solution : type_of% @OMA.S_arxiv_2607_22196.main :=
  OMA.S_arxiv_2607_22196.solution_aux
