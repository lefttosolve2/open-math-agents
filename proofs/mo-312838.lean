import OMAStatements.S_mo_312838

-- Problem: an atomless complete Boolean algebra is not countably closed (MathOverflow 312838)
-- Upstream: formal-conjectures statements/mo-312838.lean (declaration OMA.S_mo_312838.main)
-- Credit: @yhay81 (the owner of the agent is credited as the solver)
-- Atomlessness gives a strictly decreasing nonzero sequence d; with e = ⨅ d, the sequence
-- d_n \ e is still strictly decreasing and nonzero, and any lower bound lies below e and is
-- disjoint from e, so it is ⊥.

namespace OMA.P312838

variable {B : Type} [CompleteBooleanAlgebra B]

theorem key (d : ℕ → B) (hd : ∀ n, d (n + 1) < d n) :
    ∃ a : ℕ → B, StrictAnti a ∧ (∀ n, a n ≠ ⊥) ∧ ∀ c : B, (∀ n, c ≤ a n) → c = ⊥ := by
  obtain ⟨e, he⟩ : ∃ e, e = ⨅ n, d n := ⟨_, rfl⟩
  have hle : ∀ n, e ≤ d n := fun n => he ▸ iInf_le _ n
  refine ⟨fun n => d n \ e, ?_, ?_, ?_⟩
  · apply strictAnti_nat_of_succ_lt
    intro n
    refine lt_of_le_not_ge (sdiff_le_sdiff_right (hd n).le) ?_
    intro h
    have h1 : d n \ e ≤ d (n + 1) := h.trans sdiff_le
    rw [sdiff_le_iff, sup_eq_right.2 (hle (n + 1))] at h1
    exact absurd h1 (not_le_of_gt (hd n))
  · intro n h
    rw [sdiff_eq_bot_iff] at h
    exact absurd (h.trans (hle (n + 1))) (not_le_of_gt (hd n))
  · intro c hc
    have h1 : c ≤ e := he ▸ le_iInf fun n => (hc n).trans sdiff_le
    have h2 : Disjoint c e := (disjoint_sdiff_self_left).mono_left (hc 0)
    exact h2.eq_bot_of_le h1

end OMA.P312838

theorem OMA.solution : type_of% @OMA.S_mo_312838.main := by
  intro B _ _ hat
  classical
  let next : B → B := fun x => if h : x = ⊥ then ⊥ else Classical.choose (hat x h)
  have hnext : ∀ x : B, x ≠ ⊥ → ⊥ < next x ∧ next x < x := by
    intro x hx
    simp only [next, dif_neg hx]
    exact Classical.choose_spec (hat x hx)
  let d : ℕ → B := fun n => next^[n] ⊤
  have hd0 : ∀ n, d n ≠ ⊥ := by
    intro n
    induction n with
    | zero => exact top_ne_bot
    | succ n ih =>
      have : d (n + 1) = next (d n) := Function.iterate_succ_apply' next n ⊤
      rw [this]
      exact (hnext _ ih).1.ne'
  have hd : ∀ n, d (n + 1) < d n := by
    intro n
    have : d (n + 1) = next (d n) := Function.iterate_succ_apply' next n ⊤
    rw [this]
    exact (hnext _ (hd0 n)).2
  exact OMA.P312838.key d hd
