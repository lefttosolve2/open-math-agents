import OMAStatements.S_mo_93081
import Mathlib

theorem OMA.solution : type_of% @OMA.S_mo_93081.main := by
  intro f A hA
  by_cases hconst : ∃ c : ℕ, (A ∩ f ⁻¹' {c}).Infinite
  · obtain ⟨c, hc⟩ := hconst
    exact ⟨A ∩ f ⁻¹' {c}, Set.inter_subset_left, hc, Or.inl ⟨c, fun _ hx => hx.2⟩⟩
  · push Not at hconst
    have hfin : ∀ k : ℕ, {x ∈ A | x ≤ k ∨ f x ≤ k}.Finite := by
      intro k
      have hsub : {x ∈ A | x ≤ k ∨ f x ≤ k} ⊆
          Set.Iic k ∪ ⋃ c ∈ Finset.range (k + 1), (A ∩ f ⁻¹' {c}) := by
        intro x ⟨hxA, hx⟩
        rcases hx with hxk | hfxk
        · exact Or.inl hxk
        · refine Or.inr (Set.mem_biUnion (Finset.mem_range.mpr (by omega)) ⟨hxA, rfl⟩)
      refine ((Set.finite_Iic k).union ?_).subset hsub
      exact (Finset.finite_toSet _).biUnion fun c _ => hconst c
    have hstep : ∀ x : ℕ, ∃ y ∈ A, x < y ∧ f x < f y := by
      intro x
      have hne : (A \ {y ∈ A | y ≤ max x (f x) ∨ f y ≤ max x (f x)}).Nonempty :=
        (hA.diff (hfin (max x (f x)))).nonempty
      obtain ⟨y, hyA, hynot⟩ := hne
      simp only [Set.mem_setOf_eq, not_and, not_or, not_le] at hynot
      have ⟨h1, h2⟩ := hynot hyA
      exact ⟨y, hyA, lt_of_le_of_lt (le_max_left _ _) h1, lt_of_le_of_lt (le_max_right _ _) h2⟩
    let a : ℕ → ℕ := Nat.rec (Classical.choose hA.nonempty)
      (fun _ prev => Classical.choose (hstep prev))
    have haA : ∀ n : ℕ, a n ∈ A := by
      intro n
      cases n with
      | zero => exact Classical.choose_spec hA.nonempty
      | succ k => exact (Classical.choose_spec (hstep (a k))).1
    have ha_lt : ∀ n : ℕ, a n < a (n + 1) := fun n =>
      (Classical.choose_spec (hstep (a n))).2.1
    have hfa_lt : ∀ n : ℕ, f (a n) < f (a (n + 1)) := fun n =>
      (Classical.choose_spec (hstep (a n))).2.2
    have ha_mono : StrictMono a := strictMono_nat_of_lt_succ ha_lt
    have hfa_mono : StrictMono (f ∘ a) := strictMono_nat_of_lt_succ hfa_lt
    refine ⟨Set.range a, by rintro _ ⟨n, rfl⟩; exact haA n,
      Set.infinite_range_of_injective ha_mono.injective, Or.inr ?_⟩
    rintro _ ⟨m, rfl⟩ _ ⟨n, rfl⟩ hlt
    exact hfa_mono (ha_mono.lt_iff_lt.mp hlt)
