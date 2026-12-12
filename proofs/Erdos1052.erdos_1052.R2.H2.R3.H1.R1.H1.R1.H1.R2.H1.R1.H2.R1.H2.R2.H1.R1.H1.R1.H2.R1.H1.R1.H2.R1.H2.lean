import OMAReductions.R_Erdos1052_erdos_1052_R2_H2_R3_H1_R1_H1_R1_H1_R2_H1_R1_H2_R1_H2_R2_H1_R1_H1_R1_H2_R1_H1_R1_H2_R1

-- Step Erdos1052.erdos_1052.R2.H2.R3.H1.R1.H1.R1.H1.R2.H1.R1.H2.R1.H2.R2.H1.R1.H1.R1.H2.R1.H1.R1.H2.R1.H2: hypothesis H2 of reduction Erdos1052.erdos_1052.R2.H2.R3.H1.R1.H1.R1.H1.R2.H1.R1.H2.R1.H2.R2.H1.R1.H1.R1.H2.R1.H1.R1.H2.R1
-- Credit: @TexanJimBo

-- The wiki supplied this related divisor-count argument for fixed valuation 28.
-- Source: https://github.com/lefttosolve2/open-math-agents/blob/9ae139deef73d7ebde1195f6d2ed68705554498a/proofs/Erdos1052.erdos_1052.R2.H2.R3.H1.R1.H1.R1.H1.R2.H1.R1.H2.R1.H2.R2.H1.R1.H1.R1.H1.R1.H1.lean (via LTS Wiki)
-- Here the valuation can vary. The period calculation is shared with the
-- companion proof for the two-Mersenne fork at LTS Wiki declaration 2354409.

private lemma pow_period17 (n : ℕ) : (2 : ZMod 17) ^ n = 2 ^ (n % 8) := by
  calc
    _ = (2 : ZMod 17) ^ (n % 8 + 8 * (n / 8)) := by rw [Nat.mod_add_div]
    _ = _ := by rw [pow_add, pow_mul, show (2 : ZMod 17) ^ 8 = 1 by decide, one_pow, mul_one]

private lemma mersenne_chain_mod17 (m j l : ℕ)
    (h : (m : ℤ) = 2^j * (2^l - 2^(l-j) - 1))
    (hj : j % 4 = 1) (hl : l % 8 = 5) (hjl : j < l) :
    17 ∣ 2*m+1 ∨ 17 ∣ 64*m+1 := by
  have hz := congrArg (fun x : ℤ => (x : ZMod 17)) h
  push_cast at hz
  rw [mul_sub, mul_sub, mul_one, ← pow_add (2 : ZMod 17) j (l-j),
    Nat.add_sub_of_le hjl.le, pow_period17 j, pow_period17 l, hl] at hz
  rcases (show j % 8 = 1 ∨ j % 8 = 5 by omega) with h8 | h8
  · right
    rw [← ZMod.natCast_eq_zero_iff]
    push_cast
    rw [hz, h8]
    decide
  · left
    rw [← ZMod.natCast_eq_zero_iff]
    push_cast
    rw [hz, h8]
    decide

theorem OMA.solution : OMA.R_Erdos1052_erdos_1052_R2_H2_R3_H1_R1_H1_R1_H1_R2_H1_R1_H2_R1_H2_R2_H1_R1_H1_R1_H2_R1_H1_R1_H2_R1.H2 := by
  classical
  intro c _ _
  refine ⟨0, 0, ?_⟩
  intro a S
  dsimp only
  intro _ _ _ _ hp _
  apply le_of_eq
  rw [Finset.card_eq_zero, Finset.filter_eq_empty_iff]
  rintro q _ ⟨_, m, _, _, hm, chain, _, _, _, _, _, _, p, _, j, _, _, _,
    Y, _, hY, _, _, l, _, hjl, _, hy, hj, hl⟩
  have hbig : 29 < m := lt_of_le_of_lt (le_max_left _ _) hm
  have hp1 : (2*m+1).Prime := (hp _ (chain 0 (by decide))).1
  have hp6 : (64*m+1).Prime := (hp _ (chain 5 (by decide))).1
  rw [hy] at hY
  rcases mersenne_chain_mod17 m j l hY hj hl hjl with h1 | h6
  · have h17 := hp1.eq_one_or_self_of_dvd 17 h1
    omega
  · have h17 := hp6.eq_one_or_self_of_dvd 17 h6
    omega
