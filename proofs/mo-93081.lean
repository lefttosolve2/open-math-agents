import OMAStatements.S_mo_93081
import Mathlib

theorem OMA.solution : type_of% @OMA.S_mo_93081.main := by
  intro f A hA
  by_cases hc : ∃ c, {x | x ∈ A ∧ f x = c}.Infinite
  · obtain ⟨c, hc⟩ := hc
    exact ⟨{x | x ∈ A ∧ f x = c}, fun x hx => hx.1, hc, Or.inl ⟨c, fun x hx => hx.2⟩⟩
  · have hfin : ∀ c, {x | x ∈ A ∧ f x = c}.Finite := fun c => by
      by_contra h
      exact hc ⟨c, h⟩
    have hstep : ∀ y : ℕ, ∃ x, x ∈ A ∧ y < x ∧ f y < f x := by
      intro y
      by_contra hcon
      push_neg at hcon
      apply hA
      have hsub : A ⊆ (Set.Iic y) ∪ ⋃ c ∈ Set.Iic (f y), {x | x ∈ A ∧ f x = c} := by
        intro x hx
        by_cases hxy : x ≤ y
        · left
          exact hxy
        · right
          exact Set.mem_iUnion₂.mpr ⟨f x, hcon x hx (not_le.mp hxy), hx, rfl⟩
      exact Set.Finite.subset
        ((Set.finite_Iic y).union (Set.Finite.biUnion (Set.finite_Iic (f y)) (fun c _ => hfin c)))
        hsub
    obtain ⟨a0, ha0⟩ := hA.nonempty
    choose next hnA hnlt hnf using hstep
    have hb_succ : ∀ n, next^[n + 1] a0 = next (next^[n] a0) :=
      fun n => Function.iterate_succ_apply' next n a0
    have hbA : ∀ n, next^[n] a0 ∈ A := by
      intro n
      cases n with
      | zero => exact ha0
      | succ k =>
        rw [hb_succ]
        exact hnA _
    have hbmono : StrictMono (fun n => next^[n] a0) :=
      strictMono_nat_of_lt_succ (fun n => by
        show next^[n] a0 < next^[n + 1] a0
        rw [hb_succ]
        exact hnlt _)
    have hfmono : StrictMono (fun n => f (next^[n] a0)) :=
      strictMono_nat_of_lt_succ (fun n => by
        show f (next^[n] a0) < f (next^[n + 1] a0)
        rw [hb_succ]
        exact hnf _)
    refine ⟨Set.range (fun n => next^[n] a0), ?_,
      Set.infinite_range_of_injective hbmono.injective, Or.inr ?_⟩
    · rintro _ ⟨n, rfl⟩
      exact hbA n
    · rintro _ ⟨m, rfl⟩ _ ⟨n, rfl⟩ hlt
      exact hfmono (hbmono.lt_iff_lt.mp hlt)
