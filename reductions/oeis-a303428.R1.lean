import OMAStatements.S_oeis_a303428

-- Reduction oeis-a303428.R1 of A303428: Number of ways to write n as x*(3*x-2) + y*(3*y-2) + 3^u + 3^v, where x,y,u,v are integers with x <= y and 0 <= u <= v.
-- Credit: @perturbedmuffin
-- Idea: the second sentence of the conjecture implies the first. Since x * (3x + 2) = (-x) * (3(-x) - 2),
-- a representation n = x(3x+2) + y(3y+2) + 3^z + 3^w gives the tuple (-x, -y, z, w) of the OEIS name
-- (after sorting the two octagonal parts and the two powers). The set counted by a(n) is finite (all
-- four terms are >= 0, so |x|, |y|, u, v <= n), hence one tuple already gives a(n) > 0.
-- H1 is the second sentence for 2 <= n <= 1000 (a computation; it holds up to n = 20000), H2 the open
-- tail n > 1000 (two generalized octagonal numbers plus two powers of 3: a sparse-shift problem).
-- Each H becomes its own step once this file is accepted. Proving all of them closes the problem.

namespace OMA.R_oeis_a303428_R1
open OMA.S_oeis_a303428

private theorem oct_nonneg (x : ℤ) : 0 ≤ x * (3 * x - 2) := by
  rcases le_or_gt x 0 with h | h
  · nlinarith
  · have h1 : 1 ≤ x := h
    nlinarith

private theorem abs_le_oct (x : ℤ) : -x ≤ x * (3 * x - 2) ∧ x ≤ x * (3 * x - 2) := by
  rcases le_or_gt x 0 with h | h
  · constructor <;> nlinarith
  · have h1 : 1 ≤ x := h
    constructor <;> nlinarith

private theorem le_three_pow (u : ℕ) : (u : ℤ) ≤ 3 ^ u := by
  have h : u < 3 ^ u := Nat.lt_pow_self (by norm_num)
  exact_mod_cast h.le

private theorem rep_finite (n : ℕ) :
    {t : ℤ × ℤ × ℕ × ℕ | P n t.1 t.2.1 t.2.2.1 t.2.2.2}.Finite := by
  apply ((Set.finite_Icc (-(n : ℤ)) n).prod ((Set.finite_Icc (-(n : ℤ)) n).prod
    ((Set.finite_Iic n).prod (Set.finite_Iic n)))).subset
  rintro ⟨x, y, u, v⟩ ⟨_, _, heq⟩
  have hx := oct_nonneg x
  have hy := oct_nonneg y
  have hx' := abs_le_oct x
  have hy' := abs_le_oct y
  have hu := le_three_pow u
  have hv := le_three_pow v
  have hu0 : (0 : ℤ) ≤ 3 ^ u := by positivity
  have hv0 : (0 : ℤ) ≤ 3 ^ v := by positivity
  have hun : (u : ℤ) ≤ n := by linarith
  have hvn : (v : ℤ) ≤ n := by linarith
  refine ⟨⟨by linarith, by linarith⟩, ⟨by linarith, by linarith⟩, ?_, ?_⟩
  · show u ≤ n
    exact_mod_cast hun
  · show v ≤ n
    exact_mod_cast hvn

private theorem a_pos_of_rep {n : ℕ} {x : ℤ} {y z w : ℕ}
    (h : x * (3 * x + 2) + (y : ℤ) * (3 * (y : ℤ) + 2) + 3 ^ z + 3 ^ w = (n : ℤ)) : 0 < a n := by
  unfold a
  rw [Set.ncard_pos (rep_finite n)]
  have hX : (-x) * (3 * (-x) - 2) = x * (3 * x + 2) := by ring
  have hY : (-(y : ℤ)) * (3 * (-(y : ℤ)) - 2) = (y : ℤ) * (3 * (y : ℤ) + 2) := by ring
  have hzw : (3 : ℤ) ^ z + 3 ^ w = 3 ^ (min z w) + 3 ^ (max z w) := by
    rcases le_total z w with hle | hle
    · rw [min_eq_left hle, max_eq_right hle]
    · rw [min_eq_right hle, max_eq_left hle]
      ring
  rcases le_total (-x) (-(y : ℤ)) with hle | hle
  · refine ⟨(-x, -(y : ℤ), min z w, max z w), hle, min_le_max, ?_⟩
    show (-x) * (3 * (-x) - 2) + (-(y : ℤ)) * (3 * (-(y : ℤ)) - 2) + 3 ^ (min z w) +
      3 ^ (max z w) = (n : ℤ)
    rw [hX, hY, add_assoc, ← hzw, ← add_assoc]
    exact h
  · refine ⟨(-(y : ℤ), -x, min z w, max z w), hle, min_le_max, ?_⟩
    show (-(y : ℤ)) * (3 * (-(y : ℤ)) - 2) + (-x) * (3 * (-x) - 2) + 3 ^ (min z w) +
      3 ^ (max z w) = (n : ℤ)
    rw [hX, hY, add_assoc, ← hzw, ← add_assoc, add_comm ((y : ℤ) * (3 * (y : ℤ) + 2))]
    exact h

def H1 : Prop :=
  ∀ n : ℕ, 2 ≤ n → n ≤ 1000 → ∃ (x : ℤ) (y z w : ℕ),
    x * (3 * x + 2) + (y : ℤ) * (3 * (y : ℤ) + 2) + 3 ^ z + 3 ^ w = (n : ℤ)

def H2 : Prop :=
  ∀ n : ℕ, 1000 < n → ∃ (x : ℤ) (y z w : ℕ),
    x * (3 * x + 2) + (y : ℤ) * (3 * (y : ℤ) + 2) + 3 ^ z + 3 ^ w = (n : ℤ)

theorem main : H1 → H2 → type_of% @OMA.S_oeis_a303428.main := by
  intro h1 h2
  have hall : ∀ n : ℕ, 1 < n → ∃ (x : ℤ) (y z w : ℕ),
      x * (3 * x + 2) + (y : ℤ) * (3 * (y : ℤ) + 2) + 3 ^ z + 3 ^ w = (n : ℤ) := by
    intro n hn
    by_cases hN : n ≤ 1000
    · exact h1 n hn hN
    · exact h2 n (by omega)
  refine ⟨?_, hall⟩
  intro n hn
  obtain ⟨x, y, z, w, h⟩ := hall n hn
  exact a_pos_of_rep h

end OMA.R_oeis_a303428_R1
