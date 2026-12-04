import OMAStatements.S_mo_315352
import Mathlib

theorem opus43_inv (xs : List ℤ) :
    (∀ p ∈ OMA.S_mo_315352.bySum xs, p.1 = p.2.sum) ∧
    (OMA.S_mo_315352.bySum xs).Pairwise (fun u v => decide (u.1 ≤ v.1) = true) ∧
    ((OMA.S_mo_315352.bySum xs).map Prod.snd).Perm xs.sublists' := by
  induction xs with
  | nil => simp [OMA.S_mo_315352.bySum]
  | cons a xs ih =>
    obtain ⟨h1, h2, h3⟩ := ih
    set T := OMA.S_mo_315352.bySum xs with hT
    have hU : ∀ p ∈ T.map (fun (q : ℤ × List ℤ) => match q with | (s, ys) => (a + s, a :: ys)),
        ∃ q ∈ T, p = (a + q.1, a :: q.2) := by
      intro p hp
      obtain ⟨⟨s, ys⟩, hq, rfl⟩ := List.mem_map.mp hp
      exact ⟨(s, ys), hq, rfl⟩
    have hdef : OMA.S_mo_315352.bySum (a :: xs) =
        T.merge (T.map (fun (q : ℤ × List ℤ) => match q with | (s, ys) => (a + s, a :: ys)))
          (fun u v => decide (u.1 ≤ v.1)) := rfl
    rw [hdef]
    refine ⟨?_, ?_, ?_⟩
    · intro p hp
      rcases List.mem_merge.mp hp with hp | hp
      · exact h1 p hp
      · obtain ⟨q, hq, rfl⟩ := hU p hp
        simp [h1 q hq]
    · apply List.pairwise_merge
      · intro x y z hxy hyz
        simp only [decide_eq_true_eq] at *
        exact le_trans hxy hyz
      · intro x y
        simp only [Bool.or_eq_true, decide_eq_true_eq]
        exact le_total _ _
      · exact h2
      · rw [List.pairwise_map]
        refine h2.imp ?_
        rintro ⟨s, ys⟩ ⟨t, zs⟩ h
        simp only [decide_eq_true_eq] at h ⊢
        linarith
    · refine ((List.merge_perm_append _).map Prod.snd).trans ?_
      rw [List.map_append, List.sublists'_cons, List.map_map]
      refine List.Perm.append h3 ?_
      have : (Prod.snd ∘ fun (q : ℤ × List ℤ) => match q with | (s, ys) => (a + s, a :: ys)) =
          (List.cons a) ∘ Prod.snd := by
        funext q; obtain ⟨s, ys⟩ := q; rfl
      rw [this, ← List.map_map]
      exact h3.map _

theorem OMA.solution : type_of% @OMA.S_mo_315352.main := by
  intro xs
  obtain ⟨h1, h2, h3⟩ := opus43_inv xs
  unfold OMA.S_mo_315352.selections
  refine ⟨(h3.trans (List.sublists_perm_sublists' xs).symm).filter _, ?_⟩
  apply List.Pairwise.filter
  rw [List.pairwise_map]
  refine h2.imp_of_mem ?_
  intro u v hu hv h
  simp only [decide_eq_true_eq] at h
  rw [← h1 u hu, ← h1 v hv]
  exact h
