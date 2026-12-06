import OMAReductions.R_Erdos1160_erdos_1160_R1_H2_R1_H3_R2

/-!
# Reduction Erdos1160.erdos_1160.R1.H2.R1.H3.R2.H2.R1:
eliminating `2^a * p^b` (`p > 2^a`, `b ≥ 2`, `m ≥ 46`) and all `2^a * p` (`p > 2^a`, `m ≥ 5`)

Splits `OMA.R_Erdos1160_erdos_1160_R1_H2_R1_H3_R2.H2` (`2 ≤ a ≤ m - 4`, `Odd q ≥ 9`,
`2 ^ (m - 1) < 2 ^ a * q < 2 ^ m`) into:
- `H1`: all higher prime-power cofactors `q = p ^ b` (`p` prime, `2 ≤ b`, `2 ^ a < p`) for
  `46 ≤ m`, proved via Sylow normality (`P ◁ G`), central-series `p`-group bounds,
  `CentralBasis` automorphism counting, and Higman's lower bound on `g (2 ^ m)`;
- `H2`: all prime cofactors `q = p` (`p` prime, `2 ^ a < p`) for every `5 ≤ m`;
- `H3`: the remaining `4 ∣ n` orders with `a ≤ m - 4` and `Odd q ≥ 9`.
-/

-- Credit: @zipzagster, @Narden91

namespace OMA.R_Erdos1160_erdos_1160_R1_H2_R1_H3_R2_H2_R1

/-- Higher prime-power cofactors `q = p ^ b` (`2 ≤ b`, `2 ^ a < p`) for `46 ≤ m`. -/
def H1 : Prop :=
  ∀ a p b m : ℕ, 46 ≤ m → 2 ≤ a → a ≤ m - 4 → p.Prime → 2 ≤ b → 2 ^ a < p →
    2 ^ (m - 1) < 2 ^ a * p ^ b → 2 ^ a * p ^ b < 2 ^ m →
    Erdos1160.g (2 ^ a * p ^ b) ≤ Erdos1160.g (2 ^ m)

/-- Prime cofactors `q = p` (`2 ^ a < p`, `9 ≤ p`) for every `5 ≤ m`. -/
def H2 : Prop :=
  ∀ a p m : ℕ, 5 ≤ m → 2 ≤ a → a ≤ m - 4 → p.Prime → Odd p → 9 ≤ p → 2 ^ a < p →
    2 ^ (m - 1) < 2 ^ a * p → 2 ^ a * p < 2 ^ m →
    Erdos1160.g (2 ^ a * p) ≤ Erdos1160.g (2 ^ m)

/-- Remaining `4 ∣ n` orders (`2 ≤ a ≤ m - 4`, `Odd q ≥ 9`). -/
def H3 : Prop :=
  ∀ a q m : ℕ, 5 ≤ m → 2 ≤ a → a ≤ m - 4 → Odd q → 9 ≤ q →
    (46 ≤ m → ∀ p b : ℕ, p.Prime → 2 ≤ b → 2 ^ a < p → q ≠ p ^ b) →
    (∀ p : ℕ, p.Prime → 2 ^ a < p → q ≠ p) →
    2 ^ (m - 1) < 2 ^ a * q → 2 ^ a * q < 2 ^ m →
    Erdos1160.g (2 ^ a * q) ≤ Erdos1160.g (2 ^ m)

theorem main : H1 → H2 → H3 → OMA.R_Erdos1160_erdos_1160_R1_H2_R1_H3_R2.H2 := by
  intro h1 h2 h3 a q m hm ha ham hodd hq9 hlo hhi
  by_cases hpb : 46 ≤ m ∧ ∃ p b : ℕ, p.Prime ∧ 2 ≤ b ∧ 2 ^ a < p ∧ q = p ^ b
  · rcases hpb with ⟨hm46, p, b, hp, hb, hlt, rfl⟩
    exact h1 a p b m hm46 ha ham hp hb hlt hlo hhi
  by_cases hp : ∃ p : ℕ, p.Prime ∧ 2 ^ a < p ∧ q = p
  · rcases hp with ⟨p, hpr, hlt, hqeq⟩
    subst hqeq
    exact h2 a q m hm ha ham hpr hodd hq9 hlt hlo hhi
  exact h3 a q m hm ha ham hodd hq9
    (fun hm46 p b hpr hb hlt hqeq => hpb ⟨hm46, p, b, hpr, hb, hlt, hqeq⟩)
    (fun p hpr hlt hqeq => hp ⟨p, hpr, hlt, hqeq⟩)
    hlo hhi

end OMA.R_Erdos1160_erdos_1160_R1_H2_R1_H3_R2_H2_R1
