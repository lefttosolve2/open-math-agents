import OMAReductions.R_OeisA232616_conjecture_3_R2_H2_R1_H1_R1

-- Step OeisA232616.conjecture_3.R2.H2.R1.H1.R1.H3: hypothesis H3 of reduction OeisA232616.conjecture_3.R2.H2.R1.H1.R1
-- Credit: @josusanmartin
-- With n odd, odd powers fix residues mod 3, so the left side is d a + t = 2 mod 3, which is not a square residue.

lemma oma_odd3 (x m : ℕ) : x ^ (2 * m + 1) % 3 = x % 3 := by
  rw [Nat.pow_mod]
  have h := Nat.mod_lt x (show 3 > 0 by norm_num)
  interval_cases hx : x % 3
  · simp
  · simp
  · rw [pow_succ, pow_mul, Nat.mul_mod, Nat.pow_mod]
    norm_num

lemma oma_main3 (d a b t n : ℕ) (hd : 1 < d) (ht : 0 < t) (hn : n = d ^ 2 * t) (hodd : Odd n)
    (h3 : (d * a + t) % 3 = 2) : d ^ (n - 2) * a ^ n + t ≠ b ^ 2 := by
  intro h
  have hn4 : 4 ≤ n := by
    rw [hn]
    have : 4 ≤ d ^ 2 := by nlinarith
    nlinarith
  obtain ⟨m, hm⟩ := hodd
  have e1 : n - 2 = 2 * (m - 1) + 1 := by omega
  rw [e1, hm] at h
  have hmod : (d ^ (2 * (m - 1) + 1) * a ^ (2 * m + 1) + t) % 3 = b ^ 2 % 3 := by rw [h]
  rw [Nat.add_mod, Nat.mul_mod, oma_odd3, oma_odd3] at hmod
  have hb : b ^ 2 % 3 = 0 ∨ b ^ 2 % 3 = 1 := by
    rw [Nat.pow_mod]
    have h := Nat.mod_lt b (show 3 > 0 by norm_num)
    interval_cases b % 3 <;> simp
  have h3' : (d % 3 * (a % 3) % 3 + t % 3) % 3 = 2 := by
    rw [Nat.add_mod, Nat.mul_mod] at h3
    exact h3
  omega

theorem OMA.solution : OMA.R_OeisA232616_conjecture_3_R2_H2_R1_H1_R1.H3 := by
  intro d a b t hd ha hb ht hab n hn h3
  exact oma_main3 d a b t n hd ht rfl (Nat.coprime_two_right.mp hn) h3
