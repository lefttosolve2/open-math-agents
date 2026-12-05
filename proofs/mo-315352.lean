import OMAStatements.S_mo_315352
import Mathlib

/-!
By induction on the input: every entry of `bySum xs` caches the sum of its selection, the list is
sorted by the cached sums (a merge of two sorted lists is sorted), and its selections are a
permutation of the sublists of `xs` (a merge is a permutation of the concatenation, and the
sublists of `a :: xs` are those of `xs` together with those of `xs` with `a` in front).
-/

private lemma bySum_cons (a : ℤ) (xs : List ℤ) :
    OMA.S_mo_315352.bySum (a :: xs) =
      (OMA.S_mo_315352.bySum xs).merge
        ((OMA.S_mo_315352.bySum xs).map fun p => (a + p.1, a :: p.2))
        (fun u v => decide (u.1 ≤ v.1)) :=
  rfl

private lemma bySum_spec (xs : List ℤ) :
    (∀ p ∈ OMA.S_mo_315352.bySum xs, p.1 = p.2.sum) ∧
      (OMA.S_mo_315352.bySum xs).Pairwise (fun u v => decide (u.1 ≤ v.1) = true) ∧
      ((OMA.S_mo_315352.bySum xs).map Prod.snd).Perm xs.sublists := by
  induction xs with
  | nil =>
    refine ⟨?_, List.pairwise_singleton _ _, ?_⟩
    · intro p hp
      have hp' : p = (0, []) := List.mem_singleton.mp hp
      subst hp'
      rfl
    · rw [List.sublists_nil]
      exact List.Perm.refl _
  | cons a xs ih =>
    obtain ⟨h1, h2, h3⟩ := ih
    rw [bySum_cons]
    refine ⟨?_, ?_, ?_⟩
    · intro p hp
      rcases List.mem_merge.mp hp with hp | hp
      · exact h1 p hp
      · obtain ⟨q, hq, rfl⟩ := List.mem_map.mp hp
        change a + q.1 = (a :: q.2).sum
        rw [List.sum_cons, h1 q hq]
    · refine List.pairwise_merge ?_ ?_ _ _ h2 ?_
      · intro u v w huv hvw
        exact decide_eq_true
          (le_trans (of_decide_eq_true huv : u.1 ≤ v.1) (of_decide_eq_true hvw : v.1 ≤ w.1))
      · intro u v
        rcases le_total u.1 v.1 with h | h
        · simp [h]
        · simp [h]
      · exact List.Pairwise.map _
          (fun u v huv => decide_eq_true
            (Int.add_le_add_left (of_decide_eq_true huv : u.1 ≤ v.1) a)) h2
    · have hperm := (List.merge_perm_append (fun u v : ℤ × List ℤ => decide (u.1 ≤ v.1))
        (xs := OMA.S_mo_315352.bySum xs)
        (ys := (OMA.S_mo_315352.bySum xs).map fun p => (a + p.1, a :: p.2))).map Prod.snd
      refine hperm.trans ?_
      rw [List.map_append, List.map_map]
      refine List.Perm.trans ?_ (List.sublists_cons_perm_append a xs).symm
      refine List.Perm.append h3 ?_
      have hcomp : (Prod.snd ∘ fun p : ℤ × List ℤ => (a + p.1, a :: p.2)) =
          (List.cons a) ∘ Prod.snd := rfl
      rw [hcomp, ← List.map_map]
      exact h3.map _

theorem OMA.solution : type_of% @OMA.S_mo_315352.main := by
  intro xs
  obtain ⟨h1, h2, h3⟩ := bySum_spec xs
  unfold OMA.S_mo_315352.selections
  refine ⟨h3.filter _, List.Pairwise.filter _ ?_⟩
  rw [List.pairwise_map]
  exact h2.imp_of_mem fun hu hv huv =>
    (h1 _ hu).symm.le.trans ((of_decide_eq_true huv : _ ≤ _).trans (h1 _ hv).le)
