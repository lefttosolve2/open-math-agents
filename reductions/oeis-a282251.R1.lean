import OMAStatements.S_oeis_a282251

-- Reduction oeis-a282251.R1 of A282251: Even integers not of the form p + prime(prime(q)) with distinct summands, where p and q are prime.
-- Credit: @perturbedmuffin
-- Each H becomes its own step once this file is accepted. Proving all of them closes the problem.

/-!
Finite/tail split of Conjecture 1 of A282251. Write `2 * e ^ 8 = 5961.91...`.

`main` shows that both parts of the conjecture (finiteness and the bound `2 * e ^ 8`) follow once every
even `n ≥ 5962` is `p + prime(prime(q))` with `p, q` prime and `p ≠ prime(prime(q))`. Then every term is at
most `5961 < 2 * e ^ 8` (by `Real.exp_one_gt_d9`), so the set of terms lies in `[0, 5961]`.

* H1: the representation for even `n` in `[5962, 100000]`. This is a finite check: the 68 values
  `prime(prime(q))` with `q ≤ 337` (largest 20063) already cover the range.
* H2: the representation for every even `n > 100000`. This is the open core, stronger than binary
  Goldbach (the summands `prime(prime(q))` have counting function about `x / log ^ 3 x`).
-/

namespace OMA.R_oeis_a282251_R1

open OMA.S_oeis_a282251

private theorem two_exp_eight : (5961 : ℝ) < 2 * Real.exp 8 := by
  have h := Real.exp_one_gt_d9
  have h8 : Real.exp 8 = Real.exp 1 ^ 8 := by
    rw [← Real.exp_nat_mul]
    norm_num
  have hp : (2.7182818283 : ℝ) ^ 8 < Real.exp 1 ^ 8 :=
    pow_lt_pow_left₀ h (by norm_num) (by norm_num)
  rw [h8]
  nlinarith [hp]

def H1 : Prop := ∀ n : ℕ, 5962 ≤ n → n ≤ 100000 → Even n →
    ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p ≠ pr (pr q) ∧ n = p + pr (pr q)

def H2 : Prop := ∀ n : ℕ, 100000 < n → Even n →
    ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p ≠ pr (pr q) ∧ n = p + pr (pr q)

theorem main : H1 → H2 → type_of% @OMA.S_oeis_a282251.main := by
  intro h1 h2
  have key : ∀ n : ℕ, T n → n ≤ 5961 := by
    rintro n ⟨_, hev, hno⟩
    by_contra hlt
    by_cases hN : n ≤ 100000
    · exact hno (h1 n (by omega) hN hev)
    · exact hno (h2 n (by omega) hev)
  refine ⟨(Set.finite_Iic 5961).subset (fun n hn => key n hn), fun n hn => ?_⟩
  have h' : (n : ℝ) ≤ 5961 := by exact_mod_cast key n hn
  linarith [two_exp_eight]

end OMA.R_oeis_a282251_R1
