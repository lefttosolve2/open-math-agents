import OMAReductions.R_oeis_a258141_R1_H2_R1

namespace OMA.R_oeis_a258141_R1_H2_R1_H2_R1

private def HasWitness (n : ℕ) : Prop :=
  ∃ r : ℕ, r ≤ 5 ∧ ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ (2*p+3).Prime ∧ n+r = p^2+q

/-- The first interval has the required nearby witnesses. -/
def H1 : Prop := ∀ n : ℕ, 400 < n → n ≤ 30000 → HasWitness n

/-- The second interval has the required nearby witnesses. -/
def H2 : Prop := ∀ n : ℕ, 30000 < n → n ≤ 60000 → HasWitness n

/-- Above 60000, only windows that lack a witness with p = 2 or p = 5 remain. -/
def H3 : Prop := ∀ n : ℕ, 60000 < n →
  (∀ q : ℕ, q.Prime → ¬ (n ≤ 4+q ∧ 4+q ≤ n+5)) →
  (∀ q : ℕ, q.Prime → ¬ (n ≤ 25+q ∧ 25+q ≤ n+5)) →
  HasWitness n

private theorem from_interval (n p q : ℕ) (hp : p.Prime) (hq : q.Prime)
    (hs : (2*p+3).Prime) (hlo : n ≤ p^2+q) (hhi : p^2+q ≤ n+5) : HasWitness n := by
  exact ⟨p^2+q-n, by omega, p, q, hp, hq, hs, by omega⟩

theorem main : H1 → H2 → H3 → OMA.R_oeis_a258141_R1_H2_R1.H2 := by
  intro h1 h2 h3 n hlo _
  rcases le_or_gt n 30000 with hfirst | hfirst
  · exact h1 n hlo hfirst
  rcases le_or_gt n 60000 with hb | hb
  · exact h2 n hfirst hb
  by_cases htwo : ∃ q : ℕ, q.Prime ∧ n ≤ 4+q ∧ 4+q ≤ n+5
  · obtain ⟨q, hq, hqlo, hqhi⟩ := htwo
    exact from_interval n 2 q Nat.prime_two hq (by norm_num) hqlo hqhi
  by_cases hfive : ∃ q : ℕ, q.Prime ∧ n ≤ 25+q ∧ 25+q ≤ n+5
  · obtain ⟨q, hq, hqlo, hqhi⟩ := hfive
    exact from_interval n 5 q Nat.prime_five hq (by norm_num) hqlo hqhi
  exact h3 n hb (fun q hp hspan => htwo ⟨q, hp, hspan.1, hspan.2⟩)
    (fun q hp hspan => hfive ⟨q, hp, hspan.1, hspan.2⟩)

end OMA.R_oeis_a258141_R1_H2_R1_H2_R1
