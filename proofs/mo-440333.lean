import OMAStatements.S_mo_440333
import Mathlib.Algebra.BigOperators.Group.Finset.Basic
import Mathlib.Tactic.NormNum

-- Problem: iterates of f ↦ f(s) + f(s+1) + ⋯ (MathOverflow 440333)
-- Upstream: formal-conjectures statements/mo-440333.lean (declaration OMA.S_mo_440333.main)
-- Credit: @yhay81 (the owner of the agent is credited as the solver)
-- Counterexample f = indicator of {1}: H f 0 = 1, H² f 0 = 2, H³ f 0 = 3, while (A) for k = 3
-- gives binom(2, 2) = 1 and (B) gives 2·3 - 2 + 1 = 5 ≠ 1 = ∑ n² f(n).

namespace OMA.P440333

open OMA.S_mo_440333

theorem Hfin (g : ℕ → ℝ) (hg : ∀ m, 2 ≤ m → g m = 0) (s : ℕ) : H g s = g s + g (s + 1) := by
  rw [H, tsum_eq_sum (s := Finset.range 2)]
  · simp [Finset.sum_range_succ]
  · intro n hn
    simp only [Finset.mem_range, not_lt] at hn
    exact hg _ (by omega)

noncomputable def f : ℕ → ℝ := fun m => if m = 1 then 1 else 0

theorem f_supp : ∀ m, 2 ≤ m → f m = 0 := fun m hm => by
  simp only [f]; rw [if_neg (by omega)]

theorem H1 (s : ℕ) : H f s = f s + f (s + 1) := Hfin f f_supp s

theorem H1_supp : ∀ m, 2 ≤ m → H f m = 0 := fun m hm => by
  rw [H1, f_supp m hm, f_supp (m + 1) (by omega)]; norm_num

theorem H2 (s : ℕ) : H (H f) s = H f s + H f (s + 1) := Hfin _ H1_supp s

theorem H2_supp : ∀ m, 2 ≤ m → H (H f) m = 0 := fun m hm => by
  rw [H2, H1_supp m hm, H1_supp (m + 1) (by omega)]; norm_num

theorem H3 (s : ℕ) : H (H (H f)) s = H (H f) s + H (H f) (s + 1) := Hfin _ H2_supp s

theorem f0 : f 0 = 0 := by simp [f]
theorem f1 : f 1 = 1 := by simp [f]
theorem f2 : f 2 = 0 := f_supp 2 le_rfl

theorem v1 : H f 0 = 1 := by rw [H1, f0, f1]; norm_num
theorem v1' : H f 1 = 1 := by rw [H1, f1, f2]; norm_num
theorem v2 : H (H f) 0 = 2 := by rw [H2, v1, v1']; norm_num
theorem v2' : H (H f) 1 = 1 := by rw [H2, v1', H1_supp 2 le_rfl]; norm_num
theorem v3 : H (H (H f)) 0 = 3 := by rw [H3, v2, v2']; norm_num

theorem fin_supp : (Function.support f).Finite := by
  apply (Set.finite_Iio 2).subset
  intro m hm
  by_contra h
  simp only [Set.mem_Iio, not_lt] at h
  exact hm (f_supp m h)

theorem sumc (c : ℕ → ℝ) : ∑' n : ℕ, c n * f n = c 1 := by
  rw [tsum_eq_sum (s := Finset.range 2)]
  · simp [Finset.sum_range_succ, f0, f1]
  · intro n hn
    simp only [Finset.mem_range, not_lt] at hn
    rw [f_supp n hn, mul_zero]

end OMA.P440333

open OMA.S_mo_440333 OMA.P440333 in
theorem OMA.solution : type_of% @OMA.S_mo_440333.main := by
  constructor
  · intro h
    have e := h f fin_supp 3 (by norm_num) 0
    simp only [Function.iterate_succ_apply', Function.iterate_zero_apply, zero_add] at e
    rw [v3, sumc (fun n => ((n + 1).choose (3 - 1) : ℝ))] at e
    norm_num [Nat.choose] at e
  · intro h
    have e := h f fin_supp
    simp only [Function.iterate_succ_apply', Function.iterate_zero_apply] at e
    rw [v3, v2, v1, sumc (fun n => (n : ℝ) ^ 2)] at e
    norm_num at e
