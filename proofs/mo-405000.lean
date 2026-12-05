import OMAStatements.S_mo_405000

namespace OMA.S_mo_405000

lemma closedInf_of_wf (X : Type) [PartialOrder X] [WellFoundedLT X] : ClosedInf X := by
  intro f hf
  obtain ⟨a, ⟨N, rfl⟩, hmin⟩ := (wellFounded_lt (α := X)).has_min (Set.range f) ⟨f 0, 0, rfl⟩
  refine ⟨f N, ?_⟩
  apply IsLeast.isGLB
  refine ⟨⟨N, rfl⟩, ?_⟩
  rintro _ ⟨k, rfl⟩
  rcases le_total k N with h | h
  · exact hf h
  · have h1 : f k ≤ f N := hf h
    rcases h1.lt_or_eq with h2 | h2
    · exact absurd h2 (hmin _ ⟨k, rfl⟩)
    · exact h2.symm.le

lemma closedInf_atoms {X : Type} (s : Set X) : ClosedInf (Atoms s) := by
  intro f hf
  have key : ∀ n, f n = f 0 := by
    intro n
    induction n with
    | zero => rfl
    | succ n ih =>
      rw [← ih]
      have h : f (n+1) ≤ f n := hf (Nat.le_succ n)
      obtain ⟨x, -, hx⟩ := (f (n+1)).2
      obtain ⟨y, -, hy⟩ := (f n).2
      apply Subtype.ext
      have h' : (f (n+1)).1 ⊆ (f n).1 := h
      rw [hx, hy] at h' ⊢
      simp at h'
      rw [h']
  refine ⟨f 0, IsLeast.isGLB ⟨⟨0, rfl⟩, ?_⟩⟩
  rintro _ ⟨k, rfl⟩
  rw [key k]

end OMA.S_mo_405000

open OMA.S_mo_405000 in
theorem OMA.solution : type_of% @OMA.S_mo_405000.main := by
  refine ⟨closedInf_of_wf _, closedInf_atoms _, ?_, ?_, ?_, ?_, ?_⟩
  · intro I p
    exact ⟨fun i => (p i).2.some, fun i => (p i).2.some_mem⟩
  · intro n
    rw [CompleteLatticeHom.coe_setPreimage]
    apply Function.Surjective.preimage_injective
    intro a
    refine ⟨⟨fun i => if h : i < n then a ⟨i, h⟩ else false, n, fun k hk => ?_⟩, ?_⟩
    · simp [show ¬ k < n by omega]
    · funext i
      simp [pref]
  · intro m n h s
    rfl
  · intro n a
    refine ⟨closedInf_atoms _, ?_⟩
    rintro t ⟨x, hx⟩ ht
    exact ⟨⟨{x}, x, ht hx, rfl⟩, by simpa using hx⟩
  · rintro ⟨F, hF, hcyl⟩
    have hS : ({fun _ => true} : Set (ℕ → Bool)) =
        ⨅ n : ℕ, (fun (x : ℕ → Bool) (i : Fin n) => x i) ⁻¹' {fun _ => true} := by
      ext x
      simp only [Set.mem_singleton_iff, Set.iInf_eq_iInter, Set.mem_iInter, Set.mem_preimage]
      constructor
      · rintro rfl n; rfl
      · intro hx
        funext k
        have := congrFun (hx (k+1)) ⟨k, by omega⟩
        simpa using this
    have h1 : F {fun _ => true} = F ∅ := by
      rw [hS, map_iInf, ← Set.bot_eq_empty, map_bot]
      simp only [hcyl, Set.iInf_eq_iInter]
      ext x
      simp only [Set.mem_iInter, CompleteLatticeHom.setPreimage_apply, Set.mem_preimage,
        Set.mem_singleton_iff]
      simp only [Set.bot_eq_empty, Set.mem_empty_iff_false, iff_false, not_forall]
      obtain ⟨N, hN⟩ := x.2
      refine ⟨N+1, fun h => ?_⟩
      have := congrFun h ⟨N, by omega⟩
      simp [pref, hN N le_rfl] at this
    have := hF h1
    exact Set.singleton_ne_empty _ this
