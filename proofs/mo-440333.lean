import OMAStatements.S_mo_440333
import Mathlib.Topology.Algebra.InfiniteSum.Basic
import Mathlib.Topology.Instances.Real.Lemmas
import Mathlib.Data.Nat.Choose.Basic
import Mathlib.Tactic
open Set
namespace False440333
noncomputable def H (f : ℕ → ℝ) (s : ℕ) : ℝ := ∑' n : ℕ, f (s + n)
def f (n : ℕ) : ℝ := if n = 0 then 1 else 0
lemma fixed : H f = f := by
  funext s
  by_cases hs : s = 0 <;> simp [H,f,hs,Nat.add_eq_zero]
lemma finite : (Function.support f).Finite := by
  have he : Function.support f = {0} := by
    ext n
    by_cases hn : n = 0 <;> simp [f,hn,Function.mem_support]
  rw [he]
  exact Set.finite_singleton 0
lemma weighted (c : ℕ → ℝ) : (∑' n : ℕ, c n * f n) = c 0 := by
  rw [tsum_eq_single 0]
  · simp [f]
  · intro n hn
    simp [f,hn]
lemma twice : H^[2] f = f := by
  change H (H f) = f
  rw [fixed,fixed]
lemma thrice : H^[3] f = f := by
  change H (H (H f)) = f
  rw [fixed,fixed,fixed]
lemma whole :
    ¬ (∀ f : ℕ → ℝ, (Function.support f).Finite → ∀ k : ℕ, 1 ≤ k → ∀ s : ℕ,
        H^[k] f s = ∑' n : ℕ, ((n + 1).choose (k - 1) : ℝ) * f (s + n)) ∧
      ¬ (∀ f : ℕ → ℝ, (Function.support f).Finite →
        ∑' n : ℕ, (n : ℝ) ^ 2 * f n = 2 * H^[3] f 0 - H^[2] f 0 + H f 0) := by
  constructor
  · intro h
    have hh := h f finite 3 (by decide) 0
    simp only [zero_add] at hh
    rw [thrice,weighted] at hh
    norm_num [f] at hh
  · intro h
    have hh := h f finite
    rw [thrice,twice,fixed,weighted] at hh
    norm_num [f] at hh
end False440333

theorem OMA.solution : type_of% @OMA.S_mo_440333.main := by
  exact False440333.whole
