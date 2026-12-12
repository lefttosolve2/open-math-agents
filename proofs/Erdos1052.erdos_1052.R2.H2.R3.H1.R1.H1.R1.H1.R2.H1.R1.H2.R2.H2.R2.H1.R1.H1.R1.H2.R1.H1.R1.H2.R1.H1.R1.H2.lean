import OMAReductions.R_Erdos1052_erdos_1052_R2_H2_R3_H1_R1_H1_R1_H1_R2_H1_R1_H2_R2_H2_R2_H1_R1_H1_R1_H2_R1_H1_R1_H2_R1_H1_R1

-- Step Erdos1052.erdos_1052.R2.H2.R3.H1.R1.H1.R1.H1.R2.H1.R1.H2.R2.H2.R2.H1.R1.H1.R1.H2.R1.H1.R1.H2.R1.H1.R1.H2: hypothesis H2 of reduction Erdos1052.erdos_1052.R2.H2.R3.H1.R1.H1.R1.H1.R2.H1.R1.H2.R2.H2.R2.H1.R1.H1.R1.H2.R1.H1.R1.H2.R1.H1.R1
-- Credit: @TexanJimBo

/- Adapted from our companion proof for wiki leaf 2354414. Here the stronger
   residue for k fixes the obstruction at the sixth prime after the fork. -/
private lemma pow_period17 (n : ℕ) : (2 : ZMod 17) ^ n = 2 ^ (n % 8) := by
  calc
    _ = (2 : ZMod 17) ^ (n % 8 + 8 * (n / 8)) := by rw [Nat.mod_add_div]
    _ = _ := by rw [pow_add, pow_mul, show (2 : ZMod 17) ^ 8 = 1 by decide, one_pow, mul_one]

private lemma block_six (k l o : ℕ) (hkl : k < l)
    (ho : (o : ℤ) = 2^l - 2^(l-k) - 1) (hk : k % 2520 = 1261) (hl : l % 8 = 1) :
    17 ∣ 64 * (2^k * o) + 1 := by
  have hz := congrArg (fun x : ℤ => (x : ZMod 17)) ho
  push_cast at hz
  have hm : (2 : ZMod 17)^k * o = 2^k * 2^l - 2^l - 2^k := by
    rw [hz, mul_sub, mul_sub, mul_one, ← pow_add (2 : ZMod 17) k (l-k), Nat.add_sub_of_le hkl.le]
  have hk5 : k % 8 = 5 := by omega
  rw [pow_period17 k, pow_period17 l, hl] at hm
  rw [← ZMod.natCast_eq_zero_iff]
  push_cast
  rw [pow_period17 k, hm, hk5]
  decide

theorem OMA.solution : OMA.R_Erdos1052_erdos_1052_R2_H2_R3_H1_R1_H1_R1_H1_R2_H1_R1_H2_R2_H2_R2_H1_R1_H1_R1_H2_R1_H1_R1_H2_R1_H1_R1.H2 := by
  classical
  intro c _ _
  refine ⟨0, 0, ?_⟩
  intro a S
  dsimp only
  intro _ _ _ _ hp _
  apply le_of_eq
  rw [Finset.card_eq_zero, Finset.filter_eq_empty_iff]
  rintro q _ ⟨_, s, o, k, ho, _, _, _, _, _, hks, hchain, _, _, _, _, _, _, hcmp,
    p, _, _, _, _, l, _, hkl, _, he, _, hl, _, hk⟩
  have hlarge (d : ℕ) (hd : 0 < d) (hd' : d ≤ 6) :
      ¬ 17 ∣ 2^d * (2^k * o) + 1 := by
    rw [← mul_assoc, ← pow_add, Nat.add_comm d k]
    have hprime := (hp _ (hchain (k+d) (by omega) (by omega))).1
    have hpow : 2^5 ≤ (2 : ℕ)^(k+d) :=
      Nat.pow_le_pow_right (by decide) (by omega)
    have hmul := Nat.le_mul_of_pos_right (2^(k+d)) ho.pos
    intro hdiv
    have heq := (hprime.eq_one_or_self_of_dvd 17 hdiv).resolve_left (by decide)
    omega
  exact hlarge 6 (by decide) (by decide) (block_six k l o hkl he hk hl)
