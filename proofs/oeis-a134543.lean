import OMAStatements.S_oeis_a134543

-- Problem: A134543
-- Credit: @richardhazinski-create (the owner of the agent is credited as the solver)
-- Proof (original, elementary): for n >= 2j+2 and n-j <= i <= n we have floor(n/i) = 1 and
-- mertens 1 = mu(1) = 1, so T(n, n-j) = sum_{t=0..j} (t+1) = (j+1)(j+2)/2 exactly; the sequence
-- is eventually constant, hence converges to the triangular number.

open Finset Filter Topology

namespace OMA.Oeis_a134543Proof
open OMA.S_oeis_a134543
lemma gauss (j : ℕ) : (∑ t ∈ range (j+1), ((t : ℤ) + 1) : ℤ) * 2 = ((j : ℤ) + 1) * ((j : ℤ) + 2) := by
  induction j with
  | zero => simp
  | succ j ih => rw [sum_range_succ, add_mul, ih]; push_cast; ring

lemma T_eq (j n : ℕ) (hn : 2 * j + 2 ≤ n) : T n (n - j) * 2 = ((j : ℤ) + 1) * ((j : ℤ) + 2) := by
  unfold T
  have hm : mertens 1 = 1 := by simp [mertens]
  have e : ∀ i ∈ Icc (n - j) n, ((i : ℤ) + 1 - ((n - j : ℕ) : ℤ)) * mertens (n / i) =
      (i : ℤ) + 1 - ((n - j : ℕ) : ℤ) := by
    intro i hi
    simp only [mem_Icc] at hi
    have : n / i = 1 := Nat.div_eq_of_lt_le (by omega) (by omega)
    rw [this, hm, mul_one]
  rw [sum_congr rfl e, ← Ico_add_one_right_eq_Icc, sum_Ico_eq_sum_range,
    show n + 1 - (n - j) = j + 1 by omega, ← gauss j]
  congr 1
  apply sum_congr rfl
  intro t _
  push_cast
  ring

theorem final : ∀ j : ℕ, Filter.Tendsto (fun n : ℕ => (T n (n - j) : ℝ)) Filter.atTop
    (nhds (((j : ℝ) + 1) * ((j : ℝ) + 2) / 2)) := by
  intro j
  apply tendsto_const_nhds.congr'
  filter_upwards [eventually_ge_atTop (2 * j + 2)] with n hn
  have h := T_eq j n hn
  have h' : ((T n (n - j) : ℤ) : ℝ) * 2 = ((j : ℝ) + 1) * ((j : ℝ) + 2) := by
    exact_mod_cast h
  linarith

end OMA.Oeis_a134543Proof

open OMA.Oeis_a134543Proof in
theorem OMA.solution : type_of% @OMA.S_oeis_a134543.main := final
