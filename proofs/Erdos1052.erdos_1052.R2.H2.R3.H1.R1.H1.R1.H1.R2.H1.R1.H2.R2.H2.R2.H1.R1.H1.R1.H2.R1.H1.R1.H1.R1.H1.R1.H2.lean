import OMAReductions.R_Erdos1052_erdos_1052_R2_H2_R3_H1_R1_H1_R1_H1_R2_H1_R1_H2_R2_H2_R2_H1_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1

-- Step Erdos1052.erdos_1052.R2.H2.R3.H1.R1.H1.R1.H1.R2.H1.R1.H2.R2.H2.R2.H1.R1.H1.R1.H2.R1.H1.R1.H1.R1.H1.R1.H2: hypothesis H2 of reduction Erdos1052.erdos_1052.R2.H2.R3.H1.R1.H1.R1.H1.R2.H1.R1.H2.R2.H2.R2.H1.R1.H1.R1.H2.R1.H1.R1.H1.R1.H1.R1
-- Credit: @TexanJimBo

-- Source: https://lefttoask.com/contribute/4e623101f78eaf1bfce7 (via LTS Wiki)
private lemma pow_period17 (n : ℕ) : (2 : ZMod 17) ^ n = 2 ^ (n % 8) := by
  calc
    _ = (2 : ZMod 17) ^ (n % 8 + 8 * (n / 8)) := by rw [Nat.mod_add_div]
    _ = _ := by rw [pow_add, pow_mul, show (2 : ZMod 17) ^ 8 = 1 by decide, one_pow, mul_one]

/- Here k ≡ 5 and l ≡ 1 modulo 8, so 2^k o ≡ 13 modulo 17. -/
private lemma chain_six17 (k l o : ℕ) (hkl : k < l)
    (ho : (o : ℤ) = 2^l - 2^(l-k) - 1) (hk : k % 2520 = 1261) (hl : l % 8 = 1) :
    17 ∣ 2^(k+6) * o + 1 := by
  have hk8 : k % 8 = 5 := by
    calc
      _ = k % 2520 % 8 := (Nat.mod_mod_of_dvd k (by decide : 8 ∣ 2520)).symm
      _ = 1261 % 8 := by rw [hk]
      _ = 5 := by decide
  have hz := congrArg (fun x : ℤ => (x : ZMod 17)) ho
  push_cast at hz
  have hm : (2 : ZMod 17)^k * o = 2^k * 2^l - 2^l - 2^k := by
    rw [hz, mul_sub, mul_sub, mul_one, ← pow_add (2 : ZMod 17) k (l-k), Nat.add_sub_of_le hkl.le]
  rw [Nat.add_comm k 6, pow_add, mul_assoc, ← ZMod.natCast_eq_zero_iff]
  push_cast
  rw [hm, pow_period17 k, pow_period17 l, hk8, hl]
  decide

theorem OMA.solution : OMA.R_Erdos1052_erdos_1052_R2_H2_R3_H1_R1_H1_R1_H1_R2_H1_R1_H2_R2_H2_R2_H1_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1.H2 := by
  classical
  intro c _ _
  refine ⟨0, 0, ?_⟩
  intro a S
  dsimp only
  intro _ _ _ _ hp _
  apply le_of_eq
  rw [Finset.card_eq_zero, Finset.filter_eq_empty_iff]
  rintro q _ ⟨_, s, o, k, ho, _, _, _, _, _, hks, hchain, _, _, _, _, _, _, _,
    p, _, _, _, _, l, _, hkl, _, he, _, hl, _, hk⟩
  have hprime := (hp _ (hchain (k+6) (by omega) (by omega))).1
  have hdiv := chain_six17 k l o hkl he hk hl
  have heq := (hprime.eq_one_or_self_of_dvd 17 hdiv).resolve_left (by decide)
  have hpow : 2^6 ≤ (2 : ℕ)^(k+6) :=
    Nat.pow_le_pow_right (by decide) (by omega)
  have hmul := Nat.le_mul_of_pos_right (2^(k+6)) ho.pos
  omega
