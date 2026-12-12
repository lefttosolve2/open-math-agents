import OMAReductions.R_Erdos1160_erdos_1160_variants_sum_R2_H2_R2_H3_R1

/-!
# Reduction Erdos1160.erdos_1160.variants.sum.R2.H2.R2.H3.R1.H2.R1:
cubic Cayley threshold and `2^a * p^b` (`a ≥ 2`, `p > 2^a`) elimination for `4 ∣ n`

Splits `OMA.R_Erdos1160_erdos_1160_variants_sum_R2_H2_R2_H3_R1.H2` (even non-prime-power
orders `n < 2 ^ m` divisible by `4`) into:
- `H1`: small orders satisfying `14 * n * (Nat.log 2 n + 1) ^ 2 ≤ (m - 2) ^ 3`, eliminated
  unconditionally by the `(Nat.log 2 n)`-generator Cayley permutation bound against Higman;
- `H2`: all two-prime-power orders `n = 2 ^ a * p ^ b` (`2 ≤ a`, `1 ≤ b`, `p` prime,
  `2 ^ a < p`), eliminated by Sylow normality (`P ◁ G`), central-series `p`-group bounds,
  and semidirect automorphism counting against Higman (covering every `4 * p ^ b` for `p ≥ 5`,
  every `8 * p ^ b` for `p ≥ 11`, every `2 ^ a * p` with `p > 2 ^ a`, and all `2 ^ a * p ^ b`
  with `p > 2 ^ a`);
- `H3`: remaining non-prime-power orders divisible by `4`.
-/

-- Credit: @josephabickel, @Narden91

open Filter Finset Erdos1160

namespace OMA.R_Erdos1160_erdos_1160_variants_sum_R2_H2_R2_H3_R1_H2_R1

/-- Small orders below the cubic Cayley threshold against `g (2 ^ (m - 2))`. -/
def H1 : Prop :=
  ∀ᶠ m : ℕ in atTop, ∀ n ∈ Finset.Ico 1 (2 ^ m),
    14 * n * (Nat.log 2 n + 1) ^ 2 ≤ (m - 2) ^ 3 →
      g n ≤ 2 ^ (m - 1) * g (2 ^ (m - 2))

/-- All two-prime-power orders `2 ^ a * p ^ b < 2 ^ m` with `2 ≤ a`, `1 ≤ b`, and prime `p > 2 ^ a`. -/
def H2 : Prop :=
  ∀ᶠ m : ℕ in atTop, ∀ p a b : ℕ, p.Prime → 2 ≤ a → 1 ≤ b → 2 ^ a < p →
    2 ^ a * p ^ b < 2 ^ m →
      g (2 ^ a * p ^ b) ≤ 2 ^ (m - 1) * g (2 ^ (m - 2))

/-- Remaining non-prime-power orders divisible by `4` above the cubic threshold. -/
def H3 : Prop :=
  ∀ᶠ m : ℕ in atTop, ∀ n ∈ Finset.Ico 1 (2 ^ m), (¬ ∃ k : ℕ, n = 2 ^ k) →
    ¬ IsPrimePow n → n % 2 = 0 → n % 4 = 0 →
    (m - 2) ^ 3 < 14 * n * (Nat.log 2 n + 1) ^ 2 →
    (∀ p a b : ℕ, p.Prime → 2 ≤ a → 1 ≤ b → 2 ^ a < p → n ≠ 2 ^ a * p ^ b) →
      g n ≤ 2 ^ (m - 1) * g (2 ^ (m - 2))

theorem main : H1 → H2 → H3 →
    OMA.R_Erdos1160_erdos_1160_variants_sum_R2_H2_R2_H3_R1.H2 := by
  intro h1 h2 h3
  filter_upwards [h1, h2, h3] with m hm1 hm2 hm3
  intro n hn hnp hpp heven hmod4
  by_cases hsmall : 14 * n * (Nat.log 2 n + 1) ^ 2 ≤ (m - 2) ^ 3
  · exact hm1 n hn hsmall
  by_cases htwo : ∃ p a b : ℕ, p.Prime ∧ 2 ≤ a ∧ 1 ≤ b ∧ 2 ^ a < p ∧ n = 2 ^ a * p ^ b
  · rcases htwo with ⟨p, a, b, hp, ha, hb, hlt, rfl⟩
    exact hm2 p a b hp ha hb hlt (Finset.mem_Ico.mp hn).2
  exact hm3 n hn hnp hpp heven hmod4 (by omega)
    (fun p a b hp ha hb hlt hneq => htwo ⟨p, a, b, hp, ha, hb, hlt, hneq⟩)

end OMA.R_Erdos1160_erdos_1160_variants_sum_R2_H2_R2_H3_R1_H2_R1
