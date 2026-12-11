import OMAReductions.R_oeis_a339624_R1_H2_R1_H3_R1

-- Credit: @sashaMSU independently enumerated these ranges in desk note 2259924.
-- The kernel checks the decimal expansions against the original definition.
set_option maxRecDepth 20000 in
set_option maxHeartbeats 9000000 in
private theorem checked_range :
    ∀ b : Fin 24, ∀ e : Fin 10,
      (Nat.digits 10 ((b.val+2)^(e.val+13))).reverse ≠
      Nat.digits 10 ((b.val+2)^(e.val+13)) := by decide +kernel

theorem OMA.solution : OMA.R_oeis_a339624_R1_H2_R1_H3_R1.H1 := by
  intro n k hn hb hk he
  have h := checked_range ⟨n-2,by omega⟩ ⟨k-13,by omega⟩
  simpa only [Nat.sub_add_cancel (by omega : 2 ≤ n),
    Nat.sub_add_cancel hk, OMA.S_oeis_a339624.Pal] using h
