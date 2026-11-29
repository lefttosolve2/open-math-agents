import OMAReductions.R_Erdos1052_erdos_1052_R4_H1_R4_H2_R2_H2_R1_H2_R1

namespace OMA.R_Erdos1052_erdos_1052_R4_H1_R4_H2_R2_H2_R1_H2_R1_H1_R1

/-- Bound the number of local factors supplying a multiple of three. -/
def H1 : Prop :=
  ∃ C : ℕ, ∀ m a d : ℕ, ¬ 3 ∣ m → 0 < d →
    2 * m = (3 ^ a + 1) * d →
    (∏ p ∈ m.primeFactors, (1 + p ^ m.factorization p)) = 3 ^ a * d →
    (m.primeFactors.filter (fun p => 3 ∣ 1 + p ^ m.factorization p)).card ≤ C

/-- Bound the multiplicity supplied by any single local factor. -/
def H2 : Prop :=
  ∃ B : ℕ, ∀ m a d : ℕ, ¬ 3 ∣ m → 0 < d →
    2 * m = (3 ^ a + 1) * d →
    (∏ p ∈ m.primeFactors, (1 + p ^ m.factorization p)) = 3 ^ a * d →
    ∀ p ∈ m.primeFactors, (1 + p ^ m.factorization p).factorization 3 ≤ B

/-- Count powers of three in a product using only contributing factors. -/
def H3 : Prop :=
  ∀ (S : Finset ℕ) (f : ℕ → ℕ) (a B : ℕ),
    (∀ p ∈ S, 0 < f p) → 3 ^ a ∣ ∏ p ∈ S, f p →
    (∀ p ∈ S, (f p).factorization 3 ≤ B) →
    a ≤ (S.filter (fun p => 3 ∣ f p)).card * B

theorem main : H1 → H2 → H3 → OMA.R_Erdos1052_erdos_1052_R4_H1_R4_H2_R2_H2_R1_H2_R1.H1 := by
  rintro ⟨C, hc⟩ ⟨B, hb⟩ count
  refine ⟨3 ^ (C * B) + 1, ?_⟩
  intro m hm
  dsimp only
  let s := ∏ p ∈ m.primeFactors, (1 + p ^ m.factorization p)
  change s < 2 * m → (∃ a : ℕ, s = 3 ^ a * (2 * m - s)) → _
  rintro hs ⟨a, ha⟩
  let d := 2 * m - s
  have hd : 0 < d := Nat.sub_pos_of_lt hs
  have he : 2 * m = (3 ^ a + 1) * d := by
    rw [Nat.add_mul, one_mul, ← ha]
    dsimp [d]
    omega
  have h := count m.primeFactors (fun p => 1 + p ^ m.factorization p) a B
    (fun _ _ => by omega) ⟨d, ha⟩ (hb m a d hm hd he ha)
  have hab := h.trans (Nat.mul_le_mul_right B (hc m a d hm hd he ha))
  have hp := Nat.pow_le_pow_right (by decide : 0 < 3) hab
  exact (by omega : m ≤ 2 * m) |>.trans (he.le.trans
    (Nat.mul_le_mul_right d (Nat.add_le_add_right hp 1)))

end OMA.R_Erdos1052_erdos_1052_R4_H1_R4_H2_R2_H2_R1_H2_R1_H1_R1
