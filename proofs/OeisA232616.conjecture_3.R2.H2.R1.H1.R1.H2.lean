import OMAReductions.R_OeisA232616_conjecture_3_R2_H2_R1_H1_R1

-- Step OeisA232616.conjecture_3.R2.H2.R1.H1.R1.H2: hypothesis H2 of reduction OeisA232616.conjecture_3.R2.H2.R1.H1.R1
-- Credit: @josusanmartin
-- With n odd all of d, t, a are odd and n - 2, n are odd, so the left side is d a + t = 2 mod 4, which is never a square mod 4.

lemma oma_sq4 (x : ℕ) (hx : x % 2 = 1) : x ^ 2 % 4 = 1 := by
  rw [Nat.pow_mod]
  have h : x % 4 = 1 ∨ x % 4 = 3 := by omega
  rcases h with h | h <;> rw [h]

lemma oma_pow4 (x k : ℕ) (hx : x % 2 = 1) : x ^ (2 * k + 1) % 4 = x % 4 := by
  rw [pow_succ, pow_mul, Nat.mul_mod, Nat.pow_mod, oma_sq4 x hx, one_pow]
  simp

lemma oma_bsq (b : ℕ) : b ^ 2 % 4 = 0 ∨ b ^ 2 % 4 = 1 := by
  rw [Nat.pow_mod]
  have h : b % 4 = 0 ∨ b % 4 = 1 ∨ b % 4 = 2 ∨ b % 4 = 3 := by omega
  rcases h with h | h | h | h <;> rw [h] <;> norm_num

theorem OMA.solution : OMA.R_OeisA232616_conjecture_3_R2_H2_R1_H1_R1.H2 := by
  intro d a b t hd ha hb ht hab
  dsimp only
  intro hn hao h4
  have ho := Nat.coprime_two_right.mp hn
  rw [Nat.odd_mul] at ho
  have hdo : d % 2 = 1 := by
    have h := Nat.odd_iff.mp ho.1
    rw [Nat.pow_mod] at h
    have h2 : d % 2 = 0 ∨ d % 2 = 1 := by omega
    rcases h2 with h' | h'
    · rw [h'] at h
      norm_num at h
    · exact h'
  have hto : t % 2 = 1 := Nat.odd_iff.mp ho.2
  have hno : (d ^ 2 * t) % 2 = 1 := Nat.odd_iff.mp (Nat.coprime_two_right.mp hn)
  have h4le : 2 ^ 2 * 1 ≤ d ^ 2 * t := Nat.mul_le_mul (Nat.pow_le_pow_left hd 2) ht
  obtain ⟨m, hm⟩ : ∃ m, d ^ 2 * t = 2 * m + 3 := ⟨(d ^ 2 * t - 3) / 2, by omega⟩
  rw [hm, show 2 * m + 3 - 2 = 2 * m + 1 by omega, show 2 * m + 3 = 2 * (m + 1) + 1 by ring]
  intro heq
  have e1 := oma_pow4 d m hdo
  have e2 := oma_pow4 a (m + 1) hao
  have hL : (d ^ (2 * m + 1) * a ^ (2 * (m + 1) + 1) + t) % 4 = (d * a + t) % 4 :=
    Nat.ModEq.add_right t (Nat.ModEq.mul e1 e2)
  have hda : (d * a) % 2 = 1 := by rw [Nat.mul_mod, hdo, hao]
  have hb2 := oma_bsq b
  rw [heq] at hL
  omega
