import OMAStatements.S_mo_315352

open OMA.S_mo_315352 List

private theorem contents (xs : List ℤ) :
    (bySum xs).Perm (xs.sublists.map (fun l => (l.sum, l))) := by
  induction xs with
  | nil => simp [bySum]
  | cons a xs ih =>
    let f (u : ℤ × List ℤ) := (a + u.1, a :: u.2)
    rw [bySum]
    refine (List.merge_perm_append _).trans ?_
    refine (ih.append (ih.map f)).trans ?_
    simpa [f, List.map_append, List.map_map, Function.comp_def] using
      ((List.sublists_cons_perm_append a xs).map (fun l => (l.sum, l))).symm

private theorem sorted (xs : List ℤ) :
    (bySum xs).Pairwise (fun a b => a.1 ≤ b.1) := by
  induction xs with
  | nil => simp [bySum]
  | cons a xs ih =>
    have ht : (bySum xs |>.map (fun (s, ys) => (a + s, a :: ys))).Pairwise
        (fun a b => a.1 ≤ b.1) := by
      rw [List.pairwise_map]
      exact ih.imp (fun h => add_le_add_right h a)
    rw [bySum]
    simpa only [decide_eq_true_eq] using List.pairwise_merge (le := fun (x y : ℤ × List ℤ) => x.1 ≤ y.1)
      (fun _ _ _ h₁ h₂ => decide_eq_true (le_trans (of_decide_eq_true h₁) (of_decide_eq_true h₂)))
      (fun x y => by simpa using le_total x.1 y.1) _ _ (by simpa using ih) (by simpa using ht)

theorem OMA.solution : type_of% @OMA.S_mo_315352.main := by
  intro xs
  have hp := (contents xs).map Prod.snd
  have hp' : ((bySum xs).map Prod.snd).Perm xs.sublists := by
    simpa [List.map_map, Function.comp_def] using hp
  refine ⟨hp'.filter _, ?_⟩
  unfold selections
  apply List.Pairwise.filter
  rw [List.pairwise_map]
  have hmem (p : ℤ × List ℤ) (hp : p ∈ bySum xs) : p.1 = p.2.sum := by
    obtain ⟨l, _, rfl⟩ := List.mem_map.mp ((contents xs).mem_iff.mp hp)
    rfl
  exact (sorted xs).imp_of_mem (fun h₁ h₂ h => by simpa [hmem _ h₁, hmem _ h₂] using h)
