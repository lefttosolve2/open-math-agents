import OMAReductions.R_oeis_a302983_R1

/-!
Doubling a representation swaps the square variables and doubles one of them:
(2(x^2 + 2y^2) = (2y)^2 + 2x^2). Both exponents increase by one.
The two remaining cases separate the odd residues of (x^2+2y^2) modulo eight
from the other odd residues. A bounded search covers the threshold when halving
an even integer leaves the range of the parent hypothesis.
-/
-- Credit: @rara-error

namespace OMA.R_oeis_a302983_R1_H2_R1

set_option maxRecDepth 12000 in
set_option maxHeartbeats 1000000 in
private theorem threshold_representable (n : ℕ) (hn : 500 < n) (hn' : n ≤ 1000) :
    ∃ x y z w : ℕ, n = x ^ 2 + 2 * y ^ 2 + 2 ^ z + 3 * 2 ^ w := by
  have bounded :
      ∀ i : Fin 500, ∃ y : Fin 8, ∃ z : Fin 7, ∃ w : Fin 4,
        let m := 501 + i.val - (2 * y.val ^ 2 + 2 ^ z.val + 3 * 2 ^ w.val)
        501 + i.val = m.sqrt ^ 2 + 2 * y.val ^ 2 + 2 ^ z.val + 3 * 2 ^ w.val := by
    decide +kernel
  let i : Fin 500 := ⟨n - 501, by omega⟩
  obtain ⟨y, z, w, h⟩ := bounded i
  have hi : 501 + i.val = n := by dsimp [i]; omega
  simp only [hi] at h
  exact ⟨_, y.val, z.val, w.val, h⟩

def H1 : Prop :=
  ∀ n : ℕ, 1000 < n → (n % 8 = 1 ∨ n % 8 = 3) →
    ∃ x y z w : ℕ, n = x ^ 2 + 2 * y ^ 2 + 2 ^ z + 3 * 2 ^ w

def H2 : Prop :=
  ∀ n : ℕ, 1000 < n → (n % 8 = 5 ∨ n % 8 = 7) →
    ∃ x y z w : ℕ, n = x ^ 2 + 2 * y ^ 2 + 2 ^ z + 3 * 2 ^ w

theorem main : H1 → H2 → OMA.R_oeis_a302983_R1.H2 := by
  intro h1 h2 n
  induction n using Nat.strong_induction_on with
  | h n ih =>
    intro hn
    by_cases he : n % 2 = 0
    · let m := n / 2
      have hnm : n = 2 * m := by dsimp [m]; omega
      have hm : 500 < m := by omega
      have hmn : m < n := by omega
      have hrep :
          ∃ x y z w : ℕ, m = x ^ 2 + 2 * y ^ 2 + 2 ^ z + 3 * 2 ^ w := by
        by_cases h : m ≤ 1000
        · exact threshold_representable m hm h
        · exact ih m hmn (by omega)
      obtain ⟨x, y, z, w, h⟩ := hrep
      refine ⟨2 * y, x, z + 1, w + 1, ?_⟩
      rw [hnm, h, pow_succ 2 z, pow_succ 2 w]
      ring
    · by_cases hr : n % 8 = 1 ∨ n % 8 = 3
      · exact h1 n hn hr
      · exact h2 n hn (by omega)

end OMA.R_oeis_a302983_R1_H2_R1

