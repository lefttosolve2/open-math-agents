import OMAStatements.S_mo_312838
import Mathlib

theorem OMA.solution : type_of% @OMA.S_mo_312838.main := by
  intro B _ _ hat
  -- a strictly decreasing sequence of nonzero elements
  have hstep : ∀ x : {x : B // x ≠ ⊥}, ∃ y : {x : B // x ≠ ⊥}, y.1 < x.1 := by
    intro x
    obtain ⟨y, hy0, hyx⟩ := hat x.1 x.2
    exact ⟨⟨y, hy0.ne'⟩, hyx⟩
  choose f hf using hstep
  obtain ⟨b, hb⟩ : ∃ b : ℕ → {x : B // x ≠ ⊥}, ∀ n, b (n + 1) = f (b n) :=
    ⟨fun n => f^[n] ⟨⊤, top_ne_bot⟩, fun n => Function.iterate_succ_apply' f n _⟩
  have hlt : ∀ n, (b (n + 1)).1 < (b n).1 := fun n => by rw [hb n]; exact hf (b n)
  obtain ⟨c, hc⟩ : ∃ c : B, c = ⨅ n, (b n).1 := ⟨_, rfl⟩
  have hcle : ∀ n, c ≤ (b n).1 := fun n => hc ▸ iInf_le _ n
  refine ⟨fun n => (b n).1 \ c, ?_, ?_, ?_⟩
  · apply strictAnti_nat_of_succ_lt
    intro n
    exact sdiff_lt_sdiff_right (hlt n) (hcle (n + 1))
  · intro n h0
    have h1 : (b n).1 ≤ c := sdiff_eq_bot_iff.1 h0
    exact absurd (lt_of_le_of_lt (h1.trans (hcle (n + 1))) (hlt n)) (lt_irrefl _)
  · intro c' hc'
    have h1 : c' ≤ c := by
      rw [hc]
      exact le_iInf fun n => (hc' n).trans sdiff_le
    have h2 : Disjoint c' c := (disjoint_sdiff_self_left (y := (b 0).1) (x := c)).mono_left (hc' 0)
    exact (h2.eq_bot_of_le h1 : c' = ⊥)
