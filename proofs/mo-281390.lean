import OMAStatements.S_mo_281390
import Mathlib

/-!
Proof of mo-281390. Cayley equivalence is an equivalence relation (identity, inverse and
composite bijections). `keepRepresentatives L` is a sublist of `L` whose entries are pairwise
inequivalent, and every entry of `L` is equivalent to a kept entry. The candidates are sublists
of a duplicate-free list, so their finsets have `k` elements, and every `k`-subset `S` arises
from the filter of the list of all permutations by membership in `S`.
-/

open OMA.S_mo_281390

namespace OMA.P_mo_281390

theorem ce_refl {n : ℕ} (S : Finset (Permutation n)) : CayleyEquivalent S S :=
  ⟨Equiv.refl _, fun _ _ => Iff.rfl⟩

theorem ce_symm {n : ℕ} {S T : Finset (Permutation n)} (h : CayleyEquivalent S T) :
    CayleyEquivalent T S := by
  obtain ⟨e, he⟩ := h
  refine ⟨e.symm, fun x y => ?_⟩
  have := he (e.symm x) (e.symm y)
  simp only [Equiv.apply_symm_apply] at this
  exact this.symm

theorem ce_trans {n : ℕ} {S T U : Finset (Permutation n)} (h1 : CayleyEquivalent S T)
    (h2 : CayleyEquivalent T U) : CayleyEquivalent S U := by
  obtain ⟨e, he⟩ := h1
  obtain ⟨f, hf⟩ := h2
  exact ⟨e.trans f, fun x y => (he x y).trans (hf (e x) (e y))⟩

theorem keep_sublist {n : ℕ} : ∀ L : List (Finset (Permutation n)),
    (keepRepresentatives L).Sublist L
  | [] => by simp [keepRepresentatives]
  | S :: rest => by
    have ih := keep_sublist rest
    simp only [keepRepresentatives]
    split_ifs
    · exact ih.cons S
    · exact ih.cons_cons S

theorem keep_pairwise {n : ℕ} : ∀ L : List (Finset (Permutation n)),
    (keepRepresentatives L).Pairwise (fun a b => ¬ CayleyEquivalent a b)
  | [] => by simp [keepRepresentatives]
  | S :: rest => by
    have ih := keep_pairwise rest
    simp only [keepRepresentatives]
    split_ifs with h
    · exact ih
    · refine List.Pairwise.cons ?_ ih
      intro T hT hST
      apply h
      rw [List.any_eq_true]
      exact ⟨T, hT, decide_eq_true hST⟩

theorem keep_cover {n : ℕ} : ∀ L : List (Finset (Permutation n)),
    ∀ S ∈ L, ∃ T ∈ keepRepresentatives L, CayleyEquivalent S T
  | [] => by simp
  | S :: rest => by
    intro U hU
    have ih := keep_cover rest
    simp only [keepRepresentatives]
    rcases List.mem_cons.1 hU with rfl | hU
    · split_ifs with h
      · rw [List.any_eq_true] at h
        obtain ⟨T, hT, hd⟩ := h
        exact ⟨T, hT, of_decide_eq_true hd⟩
      · exact ⟨U, List.mem_cons_self, ce_refl U⟩
    · obtain ⟨T, hT, h⟩ := ih U hU
      split_ifs
      · exact ⟨T, hT, h⟩
      · exact ⟨T, List.mem_cons_of_mem _ hT, h⟩

theorem nodup_all (n : ℕ) : (permsOfList (List.finRange n)).Nodup :=
  nodup_permsOfList (List.nodup_finRange n)

theorem mem_all {n : ℕ} (f : Permutation n) : f ∈ permsOfList (List.finRange n) :=
  mem_permsOfList_of_mem (fun x _ => List.mem_finRange x)

end OMA.P_mo_281390

open OMA.P_mo_281390 in
theorem OMA.solution : type_of% @OMA.S_mo_281390.main := by
  intro n k
  have hpw := keep_pairwise (candidates n k)
  have hsub := keep_sublist (candidates n k)
  have huniq : ∀ T₁ ∈ representatives n k, ∀ T₂ ∈ representatives n k,
      CayleyEquivalent T₁ T₂ → T₁ = T₂ := by
    intro T₁ h₁ T₂ h₂ h
    by_contra hne
    have : Std.Symm (fun a b : Finset (Permutation n) => ¬ CayleyEquivalent a b) :=
      ⟨fun a b hab hba => hab (ce_symm hba)⟩
    exact hpw.forall h₁ h₂ hne h
  refine ⟨?_, ?_, ?_⟩
  · refine hpw.imp ?_
    intro a b hab heq
    exact hab (heq ▸ ce_refl a)
  · intro T hT
    have hc := hsub.subset hT
    simp only [candidates, List.mem_map, List.mem_sublistsLen] at hc
    obtain ⟨l, ⟨hl, hlen⟩, rfl⟩ := hc
    rw [List.toFinset_card_of_nodup (hl.nodup (nodup_all n)), hlen]
  · intro S hS
    let l := (permsOfList (List.finRange n)).filter (fun f => decide (f ∈ S))
    have hlS : l.toFinset = S := by
      ext f
      simp [l, mem_all]
    have hlen : l.length = k := by
      rw [← hS, ← hlS, List.toFinset_card_of_nodup ((nodup_all n).filter _)]
    have hmem : S ∈ candidates n k := by
      simp only [candidates, List.mem_map, List.mem_sublistsLen]
      exact ⟨l, ⟨List.filter_sublist, hlen⟩, hlS⟩
    obtain ⟨T, hT, hST⟩ := keep_cover _ S hmem
    refine ⟨T, ⟨hT, hST⟩, ?_⟩
    rintro T' ⟨hT', hST'⟩
    exact huniq T' hT' T hT (ce_trans (ce_symm hST') hST)
