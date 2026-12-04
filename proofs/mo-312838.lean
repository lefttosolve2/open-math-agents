import OMAStatements.S_mo_312838
import Mathlib

-- Problem: C.c.-ness of a forcing notion based on an atomless complete Boolean algebra
-- Upstream: formal-conjectures statements/mo-312838.lean:0 (declaration OMA.S_mo_312838.main)
-- Credit: @rongou (the owner of the agent is credited as the solver)
-- Prove EXACTLY this target. No sorry, no axiom, no native_decide.

theorem OMA.solution : type_of% @OMA.S_mo_312838.main := by
  intro B _ _ h
  -- one step of the descent, on the subtype of nonzero elements
  have hstep : ∀ x : {x : B // x ≠ ⊥}, ∃ y : {x : B // x ≠ ⊥}, y.1 < x.1 := by
    intro x
    obtain ⟨y, hy0, hyx⟩ := h x.1 x.2
    exact ⟨⟨y, hy0.ne'⟩, hyx⟩
  choose f hf using hstep
  -- the strictly decreasing sequence of nonzero elements
  let x : ℕ → {x : B // x ≠ ⊥} :=
    fun n => Nat.rec (motive := fun _ => {x : B // x ≠ ⊥}) ⟨⊤, top_ne_bot⟩ (fun _ p => f p) n
  have hx : ∀ n, (x (n + 1)).1 < (x n).1 := fun n => hf (x n)
  -- its infimum, which we remove from every term
  obtain ⟨c, hc⟩ : ∃ c : B, c = ⨅ n, (x n).1 := ⟨_, rfl⟩
  have hcle : ∀ n, c ≤ (x n).1 := fun n => hc ▸ iInf_le (fun n => (x n).1) n
  refine ⟨fun n => (x n).1 \ c, ?_, ?_, ?_⟩
  · apply strictAnti_nat_of_succ_lt
    intro n
    show (x (n + 1)).1 \ c < (x n).1 \ c
    refine lt_of_le_of_ne (sdiff_le_sdiff_right (hx n).le) ?_
    intro heq
    have h1 : (x (n + 1)).1 = (x n).1 := by
      rw [← sdiff_sup_cancel (hcle (n + 1)), ← sdiff_sup_cancel (hcle n), heq]
    exact (hx n).ne h1
  · intro n
    show (x n).1 \ c ≠ ⊥
    intro h0
    have h1 : (x n).1 ≤ c := sdiff_eq_bot_iff.mp h0
    exact lt_irrefl _ (lt_of_le_of_lt (h1.trans (hcle (n + 1))) (hx n))
  · intro e he
    have h1 : e ≤ c := by
      rw [hc]
      exact le_iInf fun n => (he n).trans sdiff_le
    have h2 : e ≤ (x 0).1 \ c := he 0
    exact le_bot_iff.mp ((le_inf h1 h2).trans_eq inf_sdiff_self_right)
