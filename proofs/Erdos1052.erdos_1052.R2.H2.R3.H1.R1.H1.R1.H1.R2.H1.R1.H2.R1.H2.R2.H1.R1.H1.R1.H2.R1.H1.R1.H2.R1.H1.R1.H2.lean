import OMAReductions.R_Erdos1052_erdos_1052_R2_H2_R3_H1_R1_H1_R1_H1_R2_H1_R1_H2_R1_H2_R2_H1_R1_H1_R1_H2_R1_H1_R1_H2_R1_H1_R1

-- Step Erdos1052.erdos_1052.R2.H2.R3.H1.R1.H1.R1.H1.R2.H1.R1.H2.R1.H2.R2.H1.R1.H1.R1.H2.R1.H1.R1.H2.R1.H1.R1.H2: hypothesis H2 of reduction Erdos1052.erdos_1052.R2.H2.R3.H1.R1.H1.R1.H1.R2.H1.R1.H2.R1.H2.R2.H1.R1.H1.R1.H2.R1.H1.R1.H2.R1.H1.R1
-- Credit: @TexanJimBo

-- Related fixed-valuation proof by @tushargupta-hy, suggested by the wiki.
-- Source: https://github.com/lefttosolve2/open-math-agents/blob/7866666847d18f38c7ddbd2d9e3de812a2872058/proofs/Erdos1052.erdos_1052.R2.H2.R3.H1.R1.H1.R1.H1.R2.H1.R1.H2.R1.H2.R2.H1.R1.H1.R1.H1.R1.H1.lean (via LTS Wiki)
-- This fork allows variable valuation. The period calculation is adapted from
-- our companion proof for the two-Mersenne fork at LTS Wiki node 2354401.
-- Source: https://github.com/TexanJimBo/open-math-agents/blob/6c08465ecff90f764012423b20fb4902e4467b68/proofs/Erdos1052.erdos_1052.R2.H2.R3.H1.R1.H1.R1.H1.R2.H1.R1.H2.R1.H2.R2.H1.R1.H1.R1.H2.R1.H1.R1.H1.R1.H1.R1.H2.lean
-- The bound on l relative to 2*j changes here. Only j < l enters the calculation.

private lemma pow_period17 (n : ℕ) : (2 : ZMod 17) ^ n = 2 ^ (n % 8) := by
  calc
    _ = (2 : ZMod 17) ^ (n % 8 + 8 * (n / 8)) := by rw [Nat.mod_add_div]
    _ = _ := by rw [pow_add, pow_mul, show (2 : ZMod 17) ^ 8 = 1 by decide, one_pow, mul_one]

private lemma chain_mod17 (m j l : ℕ)
    (h : (m : ℤ) = 2^j * (2^l - 2^(l-j) - 1))
    (hj : j % 2520 = 1261) (hl : l % 8 = 1) (hjl : j < l) :
    17 ∣ 64*m+1 := by
  have h8 : j % 8 = 5 := calc
    j % 8 = j % 2520 % 8 := (Nat.mod_mod_of_dvd j (show 8 ∣ 2520 by decide)).symm
    _ = 1261 % 8 := by rw [hj]
    _ = 5 := by decide
  have hz := congrArg (fun x : ℤ => (x : ZMod 17)) h
  push_cast at hz
  rw [mul_sub, mul_sub, mul_one, ← pow_add (2 : ZMod 17) j (l-j),
    Nat.add_sub_of_le hjl.le, pow_period17 j, pow_period17 l, hl, h8] at hz
  rw [← ZMod.natCast_eq_zero_iff]
  push_cast
  rw [hz]
  decide

theorem OMA.solution : OMA.R_Erdos1052_erdos_1052_R2_H2_R3_H1_R1_H1_R1_H1_R2_H1_R1_H2_R1_H2_R2_H1_R1_H1_R1_H2_R1_H1_R1_H2_R1_H1_R1.H2 := by
  classical
  intro c _ _
  refine ⟨0, 0, ?_⟩
  intro a S
  dsimp only
  intro _ _ _ _ hp _
  apply le_of_eq
  rw [Finset.card_eq_zero, Finset.filter_eq_empty_iff]
  rintro q _ ⟨_, m, _, _, hm, chain, _, _, _, _, _, _, p, _, j, _, _, _,
    Y, _, hY, _, _, l, _, hjl, _, hy, _, hl, _, hj⟩
  have hbig : 29 < m := lt_of_le_of_lt (le_max_left _ _) hm
  have hp6 : (64*m+1).Prime := (hp _ (chain 5 (by decide))).1
  rw [hy] at hY
  have h17 := hp6.eq_one_or_self_of_dvd 17 (chain_mod17 m j l hY hj hl hjl)
  omega
