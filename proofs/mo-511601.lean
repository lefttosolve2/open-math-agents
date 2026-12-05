import OMAStatements.S_mo_511601
import Mathlib

/-!
# Proof for MO 511601 (Parity of ordinal rank is not a valid `AltC` coloring)

We formalize the counterexample `V = Bool ⊕ ℕ` representing the DAG
`r₀ → b₁ → r₂ → b₃ → r₄ → v₅ → v₆ → ⋯` together with the shortcut branch `r₀ → b₁' → r₂' → r₄`
(`inl false = b₁'`, `inl true = r₂'`, `inr n = vₙ`). Every edge strictly increases `ρ`, giving
`WellFounded E`, while `r₂'` has rank `2` (even) and unique successor `r₄` of rank `4` (even),
refuting validity of the parity coloring.
-/

/-- Proof of `OMA.S_mo_511601.main`. -/
theorem OMA.solution : type_of% @OMA.S_mo_511601.main := by
  let V : Type := Bool ⊕ ℕ
  let E : V → V → Prop := fun u v =>
    (∃ n : ℕ, u = Sum.inr n ∧ v = Sum.inr (n + 1)) ∨
    (u = Sum.inr 0 ∧ v = Sum.inl false) ∨
    (u = Sum.inl false ∧ v = Sum.inl true) ∨
    (u = Sum.inl true ∧ v = Sum.inr 4)
  let ρ : V → ℕ := fun v =>
    match v with
    | Sum.inl false => 1
    | Sum.inl true => 2
    | Sum.inr n => n
  refine ⟨V, E, ρ, ⟨Sum.inr 0⟩, ?_, ?_, ?_, ?_⟩
  · intro v
    rcases v with b | n
    · cases b
      · exact ⟨Sum.inl true, Or.inr (Or.inr (Or.inl ⟨rfl, rfl⟩))⟩
      · exact ⟨Sum.inr 4, Or.inr (Or.inr (Or.inr ⟨rfl, rfl⟩))⟩
    · exact ⟨Sum.inr (n + 1), Or.inl ⟨n, rfl, rfl⟩⟩
  · refine Subrelation.wf ?_ (InvImage.wf ρ (Nat.lt_wfRel.wf : WellFounded (· < ·)))
    intro u v huv
    rcases huv with ⟨n, rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
    · exact show n < n + 1 from Nat.lt_succ_self n
    · exact show (0 : ℕ) < 1 by decide
    · exact show (1 : ℕ) < 2 by decide
    · exact show (2 : ℕ) < 4 by decide
  · intro v
    rcases v with b | n
    · cases b
      · have hset : {n | ∃ u, E u (Sum.inl false) ∧ n = ρ u + 1} = {1} := by
          ext k
          simp only [Set.mem_ofPred_eq, Set.mem_singleton_iff]
          constructor
          · rintro ⟨u, hu, rfl⟩
            rcases hu with ⟨m, rfl, hm⟩ | ⟨rfl, _⟩ | ⟨_, h⟩ | ⟨_, h⟩
            · cases hm
            · rfl
            · cases h
            · cases h
          · rintro rfl
            exact ⟨Sum.inr 0, Or.inr (Or.inl ⟨rfl, rfl⟩), rfl⟩
        rw [hset]
        exact isLUB_singleton
      · have hset : {n | ∃ u, E u (Sum.inl true) ∧ n = ρ u + 1} = {2} := by
          ext k
          simp only [Set.mem_ofPred_eq, Set.mem_singleton_iff]
          constructor
          · rintro ⟨u, hu, rfl⟩
            rcases hu with ⟨m, rfl, hm⟩ | ⟨_, h⟩ | ⟨rfl, _⟩ | ⟨_, h⟩
            · cases hm
            · cases h
            · rfl
            · cases h
          · rintro rfl
            exact ⟨Sum.inl false, Or.inr (Or.inr (Or.inl ⟨rfl, rfl⟩)), rfl⟩
        rw [hset]
        exact isLUB_singleton
    · rcases n with _ | k
      · have hset : {n | ∃ u, E u (Sum.inr 0) ∧ n = ρ u + 1} = ∅ := by
          ext m
          simp only [Set.mem_ofPred_eq, Set.mem_empty_iff_false, iff_false]
          rintro ⟨u, hu, _⟩
          rcases hu with ⟨k, _, hk⟩ | ⟨_, h⟩ | ⟨_, h⟩ | ⟨_, h⟩
          · injection hk with hk0
            omega
          · cases h
          · cases h
          · cases h
        rw [hset]
        exact isLUB_empty_iff.mpr fun b => Nat.zero_le b
      · by_cases hk : k = 3
        · subst hk
          have hset : {n | ∃ u, E u (Sum.inr 4) ∧ n = ρ u + 1} = {3, 4} := by
            ext m
            simp only [Set.mem_ofPred_eq, Set.mem_insert_iff, Set.mem_singleton_iff]
            constructor
            · rintro ⟨u, hu, rfl⟩
              rcases hu with ⟨j, rfl, hj⟩ | ⟨_, h⟩ | ⟨_, h⟩ | ⟨rfl, _⟩
              · injection hj with hj4
                right
                simp [ρ]
                omega
              · cases h
              · cases h
              · left
                simp [ρ]
            · rintro (rfl | rfl)
              · exact ⟨Sum.inl true, Or.inr (Or.inr (Or.inr ⟨rfl, rfl⟩)), rfl⟩
              · exact ⟨Sum.inr 3, Or.inl ⟨3, rfl, rfl⟩, rfl⟩
          rw [hset]
          refine ⟨fun m hm => ?_, fun m hm => ?_⟩
          · rcases hm with rfl | rfl <;> · dsimp [ρ]; omega
          · simpa [ρ] using hm (Set.mem_insert_of_mem 3 rfl)
        · have hset : {n | ∃ u, E u (Sum.inr (k + 1)) ∧ n = ρ u + 1} = {k + 1} := by
            ext m
            simp only [Set.mem_ofPred_eq, Set.mem_singleton_iff]
            constructor
            · rintro ⟨u, hu, rfl⟩
              rcases hu with ⟨j, rfl, hj⟩ | ⟨_, h⟩ | ⟨_, h⟩ | ⟨rfl, h⟩
              · injection hj with hj1
                simp [ρ]
                omega
              · cases h
              · cases h
              · injection h with h4
                exact False.elim (hk (by omega))
            · rintro rfl
              exact ⟨Sum.inr k, Or.inl ⟨k, rfl, rfl⟩, rfl⟩
          rw [hset]
          exact isLUB_singleton
  · rintro ⟨_, hstep⟩
    have heven : Even (ρ (Sum.inl true)) := by decide
    obtain ⟨w, hw, hodd, _⟩ := hstep (Sum.inl true) heven
    rcases hw with ⟨m, h1, _⟩ | ⟨h1, _⟩ | ⟨h1, _⟩ | ⟨_, rfl⟩
    · cases h1
    · cases h1
    · cases h1
    · exact hodd (by decide)
