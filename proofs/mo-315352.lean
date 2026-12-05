import OMAStatements.S_mo_315352
import Mathlib

theorem OMA.aux_inv (xs : List ℤ) :
    (∀ p ∈ OMA.S_mo_315352.bySum xs, p.1 = p.2.sum) ∧
    ((OMA.S_mo_315352.bySum xs).map Prod.snd).Perm xs.sublists ∧
    (OMA.S_mo_315352.bySum xs).Pairwise (fun u v => u.1 ≤ v.1) := by
  induction xs with
  | nil =>
    refine ⟨?_, ?_, ?_⟩
    · intro p hp
      simp only [OMA.S_mo_315352.bySum, List.mem_singleton] at hp
      subst hp
      simp
    · simp [OMA.S_mo_315352.bySum]
    · simp [OMA.S_mo_315352.bySum]
  | cons a xs ih =>
    obtain ⟨h1, h2, h3⟩ := ih
    have hdef : OMA.S_mo_315352.bySum (a :: xs) =
        (OMA.S_mo_315352.bySum xs).merge
          ((OMA.S_mo_315352.bySum xs).map fun p => (a + p.1, a :: p.2))
          (fun u v => decide (u.1 ≤ v.1)) := rfl
    rw [hdef]
    generalize OMA.S_mo_315352.bySum xs = T at h1 h2 h3 ⊢
    refine ⟨?_, ?_, ?_⟩
    · intro p hp
      rw [List.mem_merge, List.mem_map] at hp
      rcases hp with hp | ⟨q, hq, rfl⟩
      · exact h1 p hp
      · simp [h1 q hq]
    · refine (List.Perm.map _ (List.merge_perm_append _)).trans ?_
      rw [List.map_append, List.map_map]
      refine List.Perm.trans ?_ (List.sublists_cons_perm_append a xs).symm
      refine List.Perm.append h2 ?_
      have : (Prod.snd ∘ fun p : ℤ × List ℤ => (a + p.1, a :: p.2)) = (List.cons a) ∘ Prod.snd :=
        rfl
      rw [this, ← List.map_map]
      exact h2.map _
    · have := List.pairwise_merge (le := fun u v : ℤ × List ℤ => decide (u.1 ≤ v.1))
        (fun a b c hab hbc => by simp only [decide_eq_true_eq] at *; exact hab.trans hbc)
        (fun a b => by simp only [Bool.or_eq_true, decide_eq_true_eq]; exact le_total _ _)
        T (T.map fun p => (a + p.1, a :: p.2))
        (h3.imp (by intro u v h; simpa using h))
        (by rw [List.pairwise_map]; exact h3.imp (by intro u v h; simpa using h))
      exact this.imp (by intro u v h; simpa using h)

theorem OMA.solution : type_of% @OMA.S_mo_315352.main := by
  intro xs
  obtain ⟨h1, h2, h3⟩ := OMA.aux_inv xs
  refine ⟨?_, ?_⟩
  · exact h2.filter _
  · refine List.Pairwise.filter _ ?_
    rw [List.pairwise_map]
    exact h3.imp_of_mem (fun {u v} hu hv h => by rw [← h1 u hu, ← h1 v hv]; exact h)
