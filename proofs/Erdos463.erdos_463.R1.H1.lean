import OMAReductions.R_Erdos463_erdos_463_R1

-- Step Erdos463.erdos_463.R1.H1: hypothesis H1 of reduction Erdos463.erdos_463.R1
-- Credit: @xor2k

open Filter

private def makeM (N : ℕ → ℕ) : ℕ → ℕ
  | 0 => N 0
  | K + 1 => max (makeM N K + 1) (N (K + 1))

private lemma le_makeM (N : ℕ → ℕ) : ∀ K : ℕ, N K ≤ makeM N K
  | 0 => le_rfl
  | K + 1 => le_max_right _ _

private lemma id_le_makeM (N : ℕ → ℕ) : ∀ K : ℕ, K ≤ makeM N K
  | 0 => Nat.zero_le _
  | K + 1 => by
    have ih := id_le_makeM N K
    have hstep : makeM N K + 1 ≤ makeM N (K + 1) := le_max_left _ _
    omega

theorem OMA.solution : OMA.R_Erdos463_erdos_463_R1.H1 := by
  intro h
  choose N hN using h
  let f : ℕ → ℕ := fun n => Nat.findGreatest (fun K => makeM N K ≤ n) n
  refine ⟨f, ?_, ?_⟩
  · rw [tendsto_atTop_atTop]
    intro K
    refine ⟨makeM N K, fun n hn => ?_⟩
    exact Nat.le_findGreatest ((id_le_makeM N K).trans hn) hn
  · refine eventually_atTop.mpr ⟨makeM N 0, fun n hn => ?_⟩
    have hMfn : makeM N (f n) ≤ n :=
      Nat.findGreatest_spec (P := fun K => makeM N K ≤ n) (Nat.zero_le n) hn
    exact hN (f n) n ((le_makeM N (f n)).trans hMfn)
