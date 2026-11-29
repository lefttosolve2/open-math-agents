import OMAReductions.R_Erdos1052_erdos_1052_R2_H1_R1_H2_R2_H2_R2

-- Step Erdos1052.erdos_1052.R2.H1.R1.H2.R2.H2.R2.H1
-- Credit: @filandra

theorem OMA.solution : OMA.R_Erdos1052_erdos_1052_R2_H1_R1_H2_R2_H2_R2.H1 := by
  intro p e
  have hp : p ≡ p % 3 [MOD 3] := (Nat.mod_modEq p 3).symm
  have hpe : p ^ e ≡ (p % 3) ^ e [MOD 3] := hp.pow e
  have h1 : (1:ℕ) ≡ 1 [MOD 3] := Nat.ModEq.refl _
  have h4 : (4:ℕ) ≡ 1 [MOD 3] := by norm_num
  have h2 : (2:ℕ) ≡ 2 [MOD 3] := by norm_num
  have hodd : ∀ k : ℕ, (2:ℕ) ^ (2*k+1) ≡ 2 [MOD 3] := by
    intro k
    have he : (2:ℕ) ^ (2*k+1) = 2 * 4 ^ k := by
      rw [Nat.pow_succ, Nat.pow_mul]; ring
    rw [he]
    have h4k : (4:ℕ) ^ k ≡ 1 [MOD 3] := by simpa using h4.pow k
    exact h2.mul h4k
  have heven : ∀ k : ℕ, (2:ℕ) ^ (2*k) ≡ 1 [MOD 3] := by
    intro k
    have he : (2:ℕ) ^ (2*k) = 4 ^ k := by rw [Nat.pow_mul]
    rw [he]
    simpa using h4.pow k
  have hone : (1:ℕ) ^ e ≡ 1 [MOD 3] := by simpa using (Nat.ModEq.refl (1:ℕ)).pow e
  constructor
  · rintro ⟨hpm, ⟨k, hk⟩⟩
    subst hk
    have h : (1 + p ^ (2*k+1)) ≡ (1 + 2) [MOD 3] :=
      h1.add (hpe.trans (by rw [hpm]; exact hodd k))
    rw [Nat.dvd_iff_mod_eq_zero]
    have hx : (1 + p ^ (2*k+1)) % 3 = (1 + 2) % 3 := h
    simpa using hx
  · rintro (hpm | ⟨hpm, ⟨k, hk⟩⟩)
    · have h : (1 + p ^ e) ≡ (1 + 1) [MOD 3] :=
        h1.add (hpe.trans (by rw [hpm]; exact hone))
      rw [Nat.dvd_iff_mod_eq_zero]
      have hx : (1 + p ^ e) % 3 = (1 + 1) % 3 := h
      rw [hx]; norm_num
    · have hk2 : e = 2 * k := by omega
      subst hk2
      have h : (1 + p ^ (2*k)) ≡ (1 + 1) [MOD 3] :=
        h1.add (hpe.trans (by rw [hpm]; exact heven k))
      rw [Nat.dvd_iff_mod_eq_zero]
      have hx : (1 + p ^ (2*k)) % 3 = (1 + 1) % 3 := h
      rw [hx]; norm_num
