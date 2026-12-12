import OMAReductions.R_oeis_a336344_R1_H2_R2

-- Reduction oeis-a336344.R1.H2.R2.H1.R1 of step oeis-a336344.R1.H2.R2.H1
-- Credit: @para1lel

namespace OMA.R_oeis_a336344_R1_H2_R2_H1_R1

open OMA.S_oeis_a336344

private abbrev HasWitness (n : ℕ) : Prop :=
  ∃ k : ℕ, 1 ≤ k ∧ k ≤ n ∧ Nat.gcd n k = 1 ∧ cfLen (n ^ 2) (k ^ 2) = 2 * cfLen n k

private def previousClasses : List (ℕ × ℕ) :=
  [(256, 34), (256, 114), (256, 130), (256, 146), (256, 210), (256, 226),
   (2048, 10), (2048, 26), (2048, 274), (2048, 322), (2048, 354), (2048, 610),
   (2048, 650), (2048, 674), (2048, 762), (2048, 770), (2048, 890), (2048, 962),
   (2048, 1090), (2048, 1122), (2048, 1186), (2048, 1194), (2048, 1218),
   (2048, 1322), (2048, 1514), (2048, 1538), (2048, 1730), (2048, 1802),
   (2048, 38), (2048, 166), (2048, 358), (2048, 390), (2048, 486), (2048, 614),
   (2048, 1542), (2048, 1830), (2048, 1958), (256, 30), (256, 62), (256, 190),
   (2048, 158), (2048, 478), (2048, 510), (2048, 1022), (2048, 1374), (2048, 1438),
   (2048, 1534), (2048, 1694), (2048, 1918)]

private def MissesPrevious (n : ℕ) : Prop :=
  (∀ w ∈ previousClasses, n % w.1 ≠ w.2) ∧
  (∀ p : ℕ, p.Prime → p ≤ 4093 → p ≤ n → Nat.gcd (n % p) p ≠ 1 ∨
    cfLen (p ^ 2) ((n ^ 2) % (p ^ 2)) + 1 ≠ 2 * (cfLen p (n % p) + 1))

-- Source: https://github.com/lefttosolve2/open-math-agents/blob/56085b25e5636d1e261abfb5b10a3f6bf842b463/reductions/oeis-a336344.R2.lean
private theorem terminal (a : ℕ) (ha : 2 ≤ a) :
    0 < 1 ∧ 1 < a ∧ Nat.gcd a 1 = 1 ∧ cfLen a 1 = 1 := by
  refine ⟨by decide, ha, Nat.gcd_one_right _, ?_⟩
  rw [cfLen, Nat.mod_one, cfLen]

private theorem prepend (q : ℕ) (hq : 0 < q) {a b l : ℕ}
    (h : 0 < b ∧ b < a ∧ Nat.gcd a b = 1 ∧ cfLen a b = l) :
    0 < a ∧ a < q * a + b ∧ Nat.gcd (q * a + b) a = 1 ∧ cfLen (q * a + b) a = l + 1 := by
  obtain ⟨hb, hba, hg, hl⟩ := h
  have hm : (q * a + b) % a = b := by
    rw [Nat.mul_add_mod_self_right, Nat.mod_eq_of_lt hba]
  refine ⟨by omega, by nlinarith [Nat.mul_le_mul_right a hq], ?_, ?_⟩
  · rw [Nat.gcd_comm, Nat.gcd_rec, hm, Nat.gcd_comm, hg]
  · rw [OMA.R_oeis_a336344_R1_H2_R2.euclid_step _ _ (by omega), hm, hl]

private theorem witness14 (t : ℕ) : HasWitness (32 * t + 78) := by
  let k := 16 * t + 37
  have h := prepend 2 (by decide) (prepend (4 * t + 9) (by omega) (terminal 4 (by decide)))
  have hk : (4 * t + 9) * 4 + 1 = k := by dsimp [k]; ring
  have hn : 2 * k + 4 = 32 * t + 78 := by dsimp [k]; ring
  have hl : cfLen (32 * t + 78) k = 3 := by simpa only [hk, hn] using h.2.2.2
  have hg : Nat.gcd (32 * t + 78) k = 1 := by simpa only [hk, hn] using h.2.2.1
  have h₀ := terminal 4 (by decide)
  have h₁ := prepend (16 * t + 37) (by omega) h₀
  have h₂ := prepend 1 (by decide) h₁
  have h₃ := prepend 3 (by decide) h₂
  have h₄ := prepend (t + 2) (by omega) h₃
  have h₅ := prepend 4 (by decide) h₄
  let s₁ := (16 * t + 37) * 4 + 1
  let s₂ := 1 * s₁ + 4
  let s₃ := 3 * s₂ + s₁
  let s₄ := (t + 2) * s₃ + s₂
  have hcount : cfLen (4 * s₄ + s₃) s₄ = 6 := h₅.2.2.2
  have hnum : 4 * s₄ + s₃ = (32 * t + 78) ^ 2 := by
    dsimp [s₄, s₃, s₂, s₁]
    ring
  have hden : s₄ = k ^ 2 := by dsimp [s₄, s₃, s₂, s₁, k]; ring
  have hsq : cfLen ((32 * t + 78) ^ 2) (k ^ 2) = 6 := by
    rw [hnum, hden] at hcount
    exact hcount
  exact ⟨k, by dsimp [k]; omega, by dsimp [k]; omega, hg, by rw [hl, hsq]⟩

private theorem witness22 (t : ℕ) : HasWitness (32 * t + 86) := by
  let k := 16 * t + 41
  have h := prepend 2 (by decide) (prepend (4 * t + 10) (by omega) (terminal 4 (by decide)))
  have hk : (4 * t + 10) * 4 + 1 = k := by dsimp [k]; ring
  have hn : 2 * k + 4 = 32 * t + 86 := by dsimp [k]; ring
  have hl : cfLen (32 * t + 86) k = 3 := by simpa only [hk, hn] using h.2.2.2
  have hg : Nat.gcd (32 * t + 86) k = 1 := by simpa only [hk, hn] using h.2.2.1
  have h₀ := terminal 2 (by decide)
  have h₁ := prepend (64 * t + 167) (by omega) h₀
  have h₂ := prepend 1 (by decide) h₁
  have h₃ := prepend 1 (by decide) h₂
  have h₄ := prepend (t + 2) (by omega) h₃
  have h₅ := prepend 4 (by decide) h₄
  let s₁ := (64 * t + 167) * 2 + 1
  let s₂ := 1 * s₁ + 2
  let s₃ := 1 * s₂ + s₁
  let s₄ := (t + 2) * s₃ + s₂
  have hcount : cfLen (4 * s₄ + s₃) s₄ = 6 := h₅.2.2.2
  have hnum : 4 * s₄ + s₃ = (32 * t + 86) ^ 2 := by
    dsimp [s₄, s₃, s₂, s₁]
    ring
  have hden : s₄ = k ^ 2 := by dsimp [s₄, s₃, s₂, s₁, k]; ring
  have hsq : cfLen ((32 * t + 86) ^ 2) (k ^ 2) = 6 := by
    rw [hnum, hden] at hcount
    exact hcount
  exact ⟨k, by dsimp [k]; omega, by dsimp [k]; omega, hg, by rw [hl, hsq]⟩

def H1 : Prop := ∀ n : ℕ, 71 ≤ n → n % 8 = 2 → MissesPrevious n → HasWitness n

def H2 : Prop := ∀ n : ℕ, 71 ≤ n → (n % 32 = 6 ∨ n % 32 = 30) →
  MissesPrevious n → HasWitness n

theorem main : H1 → H2 → OMA.R_oeis_a336344_R1_H2_R2.H1 := by
  intro h₁ h₂ n hn h4 hprev hprime
  have hmiss : MissesPrevious n := ⟨hprev, hprime⟩
  by_cases h8 : n % 8 = 2
  · exact h₁ n hn h8 hmiss
  by_cases h14 : n % 32 = 14
  · obtain ⟨t, rfl⟩ : ∃ t : ℕ, n = 32 * t + 78 := ⟨(n - 78) / 32, by omega⟩
    exact witness14 t
  by_cases h22 : n % 32 = 22
  · obtain ⟨t, rfl⟩ : ∃ t : ℕ, n = 32 * t + 86 := ⟨(n - 86) / 32, by omega⟩
    exact witness22 t
  exact h₂ n hn (by omega) hmiss

end OMA.R_oeis_a336344_R1_H2_R2_H1_R1
