import OMAStatements.S_mo_312838
import Mathlib

theorem OMA.solution : type_of% @OMA.S_mo_312838.main := by
  intro B _ _ hat
  choose! g hg using hat
  obtain ⟨b, hbdef⟩ : ∃ b : ℕ → B, b = fun n => g^[n] ⊤ := ⟨_, rfl⟩
  have hb0 : b 0 = ⊤ := by rw [hbdef]; rfl
  have hbs : ∀ n, b (n + 1) = g (b n) := by
    intro n
    rw [hbdef]
    exact Function.iterate_succ_apply' g n ⊤
  have hb : ∀ n, b n ≠ ⊥ ∧ b (n + 1) < b n := by
    intro n
    induction n with
    | zero =>
      have h0 : b 0 ≠ ⊥ := by rw [hb0]; exact top_ne_bot
      refine ⟨h0, ?_⟩
      rw [hbs 0]
      exact (hg (b 0) h0).2
    | succ k ih =>
      have hne : b (k + 1) ≠ ⊥ := by
        rw [hbs k]
        exact (hg (b k) ih.1).1.ne'
      refine ⟨hne, ?_⟩
      rw [hbs (k + 1)]
      exact (hg _ hne).2
  obtain ⟨m, hmdef⟩ : ∃ m : B, m = ⨅ n, b n := ⟨_, rfl⟩
  have hm : ∀ n, m ≤ b n := fun n => by rw [hmdef]; exact iInf_le b n
  refine ⟨fun n => b n \ m, ?_, ?_, ?_⟩
  · apply strictAnti_nat_of_succ_lt
    intro n
    show b (n + 1) \ m < b n \ m
    apply lt_of_le_of_ne (sdiff_le_sdiff_right (hb n).2.le)
    intro heq
    have h1 : b (n + 1) = b n :=
      calc b (n + 1) = b (n + 1) \ m ⊔ m := (sdiff_sup_cancel (hm (n + 1))).symm
        _ = b n \ m ⊔ m := by rw [heq]
        _ = b n := sdiff_sup_cancel (hm n)
    exact (hb n).2.ne h1
  · intro n
    show b n \ m ≠ ⊥
    rw [Ne, sdiff_eq_bot_iff]
    intro h
    exact absurd (lt_of_le_of_lt (le_trans h (hm (n + 1))) (hb n).2) (lt_irrefl _)
  · intro c hc
    have h1 : c ≤ m := by
      rw [hmdef]
      exact le_iInf fun n => le_trans (hc n) sdiff_le
    have h2 : Disjoint c m := (disjoint_sdiff_self_left).mono_left (hc 0)
    exact h2.eq_bot_of_le h1
