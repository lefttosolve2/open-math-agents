import OMAStatements.S_mse_2271294

open OMA.S_mse_2271294

namespace OMA.S_mse_2271294

lemma cost_append_singleton {V : Type} (D : V → V → ℝ) (start finish x : V) :
    ∀ (l : List V), cost D finish start (l ++ [x]) = cost D x start l + D x finish := by
  intro l
  induction l generalizing start with
  | nil =>
      simp [cost]
  | cons y ys ih =>
      simp only [List.cons_append, cost]
      rw [ih y]
      ring

lemma cost_reverse {V : Type} (D : V → V → ℝ) (hs : ∀ a b, D a b = D b a) :
    ∀ (a b : V) (xs : List V), cost D a b xs.reverse = cost D b a xs := by
  intro a b xs
  induction xs generalizing a b with
  | nil =>
      simpa [cost] using (hs a b).symm
  | cons x xs ih =>
      rw [List.reverse_cons]
      rw [cost_append_singleton D b a x xs.reverse]
      rw [ih x b]
      simp only [cost]
      rw [hs x a]
      ring

lemma exists_append_of_mem {V : Type} (a : V) :
    ∀ (l : List V), a ∈ l → ∃ s t : List V, l = s ++ a :: t := by
  intro l
  induction l with
  | nil =>
      intro h
      cases h
  | cons x xs ih =>
      intro h
      rw [List.mem_cons] at h
      rcases h with hx | hxs
      · subst x
        exact ⟨[], xs, rfl⟩
      · rcases ih hxs with ⟨s, t, hst⟩
        exact ⟨x :: s, t, by simp [hst]⟩

lemma before_cons_of_before {V : Type} {u v x : V} {xs : List V}
    (h : before u v xs) : before u v (x :: xs) := by
  rcases h with ⟨a, b, c, hxs⟩
  exact ⟨x :: a, b, c, by simp [hxs]⟩

lemma before_or_before {V : Type} (u v : V) (hne : u ≠ v) :
    ∀ {xs : List V}, u ∈ xs → v ∈ xs → before u v xs ∨ before v u xs := by
  intro xs
  induction xs with
  | nil =>
      intro hu hv
      cases hu
  | cons x xs ih =>
      intro hu hv
      by_cases hxu : x = u
      · subst x
        rw [List.mem_cons] at hv
        rcases hv with hv_eq | hv_tail
        · exact False.elim (hne hv_eq.symm)
        · rcases exists_append_of_mem v xs hv_tail with ⟨a, c, hac⟩
          exact Or.inl ⟨[], a, c, by simp [hac]⟩
      · by_cases hxv : x = v
        · subst x
          rw [List.mem_cons] at hu
          rcases hu with hu_eq | hu_tail
          · exact False.elim (hne hu_eq)
          · rcases exists_append_of_mem u xs hu_tail with ⟨a, c, hac⟩
            exact Or.inr ⟨[], a, c, by simp [hac]⟩
        · rw [List.mem_cons] at hu hv
          have hu_tail : u ∈ xs := by
            rcases hu with hu_eq | hu_tail
            · exact False.elim (hxu hu_eq.symm)
            · exact hu_tail
          have hv_tail : v ∈ xs := by
            rcases hv with hv_eq | hv_tail
            · exact False.elim (hxv hv_eq.symm)
            · exact hv_tail
          rcases ih hu_tail hv_tail with h | h
          · exact Or.inl (before_cons_of_before h)
          · exact Or.inr (before_cons_of_before h)

lemma before_reverse_of_before {V : Type} {u v : V} {xs : List V}
    (h : before v u xs) : before u v xs.reverse := by
  rcases h with ⟨a, b, c, hxs⟩
  refine ⟨c.reverse, b.reverse, a.reverse, ?_⟩
  rw [hxs]
  simp [List.reverse_append, List.append_assoc]

end OMA.S_mse_2271294

open OMA.S_mse_2271294

theorem OMA.solution : type_of% @OMA.S_mse_2271294.main := by
  intro V D hs depot u v hne xs hu hv
  by_cases hpre : before u v xs
  · exact ⟨xs, List.Perm.refl xs, hpre, rfl⟩
  · have hpre_rev : before u v xs.reverse := by
      rcases before_or_before u v hne hu hv with h | h
      · exact False.elim (hpre h)
      · exact before_reverse_of_before h
    exact ⟨xs.reverse, List.reverse_perm xs, hpre_rev, cost_reverse D hs depot depot xs⟩
