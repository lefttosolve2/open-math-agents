import OMAReductions.R_oeis_a066435_R1

-- Reduction oeis-a066435.R1.H1.R2 of step oeis-a066435.R1.H1
-- Credit: @para1lel

/-! In the no-three branch, a pure power of two can only occur at shift nine,
with even input `4^b` and odd input `4^b+9`. Exact-once prime factors 5 and 13
rule out 216 of the 390 exponent classes. The other shifts and other even
inputs are isolated in H3. Source: https://oeis.org/A066435. -/

namespace OMA.R_oeis_a066435_R1_H1_R2

open ArithmeticFunction

/-- The classes where an exact factor 5 or 13 obstructs the divisor sum. -/
def H1 : Prop := ∀ b : ℕ,
  ((b % 2 = 0 ∧ b % 10 ≠ 2) ∨ (b % 6 = 1 ∧ b % 78 ≠ 7)) →
  sigma 1 (4^b + 9) ≠ sigma 1 (4^b) + sigma 1 9

/-- The remaining exponent classes for the pure power of two. -/
def H2 : Prop := ∀ b : ℕ, 3000 < 4^b →
  (b % 2 ≠ 0 ∨ b % 10 = 2) → (b % 6 ≠ 1 ∨ b % 78 = 7) →
  sigma 1 (4^b + 9) ≠ sigma 1 (4^b) + sigma 1 9

/-- The even term has a prime factor other than two. -/
def H3 : Prop := ∀ n e o : ℕ, n ∈ ({3,9,15,21} : Finset ℕ) →
  3000 < e → 3000 < o → 2 ∣ e → o % 2 = 1 → ¬ 3 ∣ e →
  (n = 15 ∨ e % 3 ≠ 2) → (3/2 : ℚ) < (sigma 1 o : ℚ) / o →
  3 ≤ o.primeFactors.card → (∀ a : ℕ, e ≠ 2^a) →
  ¬ ((e = o+n ∧ sigma 1 e = sigma 1 o + sigma 1 n) ∨
    (o = e+n ∧ sigma 1 o = sigma 1 e + sigma 1 n))

theorem main : H1 → H2 → H3 → OMA.R_oeis_a066435_R1.H1 := by
  intro h1 h2 h3 n e o hn he ho he2 ho2 he3 hres hr hc hp hoff
  by_cases hpow : ∃ a : ℕ, e = 2^a
  · obtain ⟨a,hea⟩ := hpow
    obtain ⟨rfl,hoo,ha⟩ := hp a hea
    let b := a/2
    have ha' : a = 2*b := by dsimp [b]; omega
    have heq : e = 4^b := by rw [hea,ha',pow_mul]; rfl
    have hoe : o = e+9 := by rwa [hea]
    change (e=o+9 ∧ _) ∨ (o=e+9 ∧ _) at hoff
    have hs : sigma 1 (4^b+9) = sigma 1 (4^b)+sigma 1 9 := by
      rcases hoff with ⟨h,_⟩ | ⟨_,h⟩
      · omega
      · simpa only [hoe,heq] using h
    by_cases hb : (b%2=0 ∧ b%10≠2) ∨ (b%6=1 ∧ b%78≠7)
    · exact h1 b hb hs
    · exact h2 b (heq ▸ he) (by omega) (by omega) hs
  · exact h3 n e o hn he ho he2 ho2 he3 hres hr hc (fun a h => hpow ⟨a,h⟩) hoff

end OMA.R_oeis_a066435_R1_H1_R2
