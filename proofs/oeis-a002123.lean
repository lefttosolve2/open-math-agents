import OMAStatements.S_oeis_a002123
import Mathlib

namespace OMA.A002123P

open OMA.S_oeis_a002123

def A (n : ℕ) : ℤ :=
  if h : n ≤ 2 then 0 else
    ((if Nat.Prime n then n else 0 : ℕ) : ℤ) -
      ∑ q ∈ ((Finset.range n).filter (fun q => Nat.Prime q ∧ 3 ≤ q)).attach, A (n - q.1)
decreasing_by
  have := (Finset.mem_filter.mp q.2).2.2
  omega

theorem A_spec (n : ℕ) (hn : 2 < n) :
    A n + ∑ q ∈ (Finset.range n).filter (fun q => Nat.Prime q ∧ 3 ≤ q), A (n - q) =
      ((if Nat.Prime n then n else 0 : ℕ) : ℤ) := by
  rw [A, dif_neg (by omega),
    Finset.sum_attach ((Finset.range n).filter (fun q => Nat.Prime q ∧ 3 ≤ q)) (fun q => A (n - q))]
  ring

theorem A_small (n : ℕ) (hn : n ≤ 2) : A n = 0 := by
  rw [A, dif_pos hn]

theorem uniq (a : ℕ → ℤ) (ha : IsA002123 a) : ∀ n, a n = A n := by
  obtain ⟨h0, h1, h2, hrec⟩ := ha
  intro n
  induction n using Nat.strong_induction_on with
  | _ n ih =>
    by_cases hn : n ≤ 2
    · rw [A_small n hn]
      interval_cases n
      · exact h0
      · exact h1
      · exact h2
    · push Not at hn
      have e1 := hrec n hn
      have e2 := A_spec n hn
      have hsum : ∑ q ∈ (Finset.range n).filter (fun q => Nat.Prime q ∧ 3 ≤ q), a (n - q) =
          ∑ q ∈ (Finset.range n).filter (fun q => Nat.Prime q ∧ 3 ≤ q), A (n - q) := by
        apply Finset.sum_congr rfl
        intro q hq
        have := (Finset.mem_filter.mp hq).2.2
        exact ih (n - q) (by omega)
      linarith

theorem solved : ∃! a : ℕ → ℤ, IsA002123 a :=
  ⟨A, ⟨A_small 0 (by norm_num), A_small 1 (by norm_num), A_small 2 (by norm_num),
    fun n hn => A_spec n hn⟩, fun a ha => funext (uniq a ha)⟩

end OMA.A002123P

theorem OMA.solution : type_of% @OMA.S_oeis_a002123.main := OMA.A002123P.solved
