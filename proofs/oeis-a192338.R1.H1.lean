import OMAReductions.R_oeis_a192338_R1

-- Reused from the merged proof file proofs/oeis-a192338.lean of this repository (Apache 2.0), adapted to this step:
-- only the recurrence is needed here, so the generating-function part is left out.

-- Proof of Colin Barker's conjecture in OEIS A192338 (statement by @ivillar).
-- Idea: x^2 - x - 2 = (x - 2)(x + 1), so three times the constant term of the reduction of F is
-- F(2) + 2F(-1). The values u(n) = F(n,2) and t(n) = F(n,-1) satisfy u(n+2) = 2u(n+1) + 4u(n)
-- and t(n+2) = 2t(n+1) + t(n), so u + 2t is annihilated by (T^2-2T-4)(T^2-2T-1)
-- = T^4 - 4T^3 - T^2 + 10T + 4, which is the recurrence.

namespace OMAA192338Helpers

open Polynomial OMA.S_oeis_a192338

theorem hq2 : (X ^ 2 - X - 2 : ℤ[X]).natDegree = 2 := by compute_degree!

theorem coeff0_eq (f : ℤ[X]) :
    3 * (f %ₘ (X ^ 2 - X - 2)).coeff 0 = eval 2 f + 2 * eval (-1) f := by
  have hm : (X ^ 2 - X - 2 : ℤ[X]).Monic := by monicity!
  have hdeg : (f %ₘ (X ^ 2 - X - 2)).natDegree ≤ 1 := by
    have := natDegree_modByMonic_lt f hm (fun h => by simpa [h] using hq2)
    rw [hq2] at this
    omega
  have h (x : ℤ) (hx : x ^ 2 - x - 2 = 0) : eval x (f %ₘ (X ^ 2 - X - 2)) = eval x f := by
    conv_rhs => rw [← modByMonic_add_div f (X ^ 2 - X - 2)]
    simp [hx]
  have h2 := h 2 (by norm_num)
  have h1 := h (-1) (by norm_num)
  rw [eq_X_add_C_of_natDegree_le_one hdeg] at h2 h1
  simp only [eval_add, eval_mul, eval_C, eval_X] at h2 h1
  linear_combination h2 + 2 * h1

theorem evF (n : ℕ) (x : ℤ) : eval x (F (n + 1)) = (x + 1) * eval x (F n) + eval (-x) (F n) := by
  simp [F, eval_comp]

noncomputable def A (n : ℕ) : ℤ := eval 2 (F n) + 2 * eval (-1) (F n)

theorem u_rec (n : ℕ) : eval 2 (F (n + 2)) = 2 * eval 2 (F (n + 1)) + 4 * eval 2 (F n) := by
  have h1 := evF (n + 1) 2
  have h2 := evF n 2
  have h3 := evF n (-2)
  norm_num at h1 h2 h3
  rw [h1, h3]
  linear_combination h2

theorem t_rec (n : ℕ) : eval (-1) (F (n + 2)) = 2 * eval (-1) (F (n + 1)) + eval (-1) (F n) := by
  have h1 := evF (n + 1) (-1)
  have h2 := evF n 1
  have h3 := evF n (-1)
  norm_num at h1 h2 h3
  rw [h1, h2, h3]

theorem A_rec (n : ℕ) : A (n + 4) = 4 * A (n + 3) + A (n + 2) - 10 * A (n + 1) - 4 * A n := by
  unfold A
  have U2 := u_rec (n + 2)
  have U1 := u_rec (n + 1)
  have U0 := u_rec n
  have T2 := t_rec (n + 2)
  have T1 := t_rec (n + 1)
  have T0 := t_rec n
  linear_combination (U2 - 2 * U1 - U0) + 2 * (T2 - 2 * T1 - 4 * T0)

theorem a_eq (n : ℕ) : 3 * a (n + 1) = A n := by
  unfold a A reduce
  rw [Nat.add_sub_cancel, coeff0_eq]

end OMAA192338Helpers

open Polynomial OMA.S_oeis_a192338 OMAA192338Helpers

theorem OMA.solution : OMA.R_oeis_a192338_R1.H1 := by
  intro n hn
  obtain ⟨j, rfl⟩ : ∃ j, n = j + 5 := ⟨n - 5, by omega⟩
  have h4 := a_eq (j + 4)
  have h3 := a_eq (j + 3)
  have h2 := a_eq (j + 2)
  have h1 := a_eq (j + 1)
  have h0 := a_eq j
  have hr := A_rec j
  simp only [Nat.reduceSubDiff, Nat.reduceAdd, add_assoc] at *
  linarith
