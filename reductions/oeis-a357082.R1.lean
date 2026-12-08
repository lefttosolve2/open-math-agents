import OMAStatements.S_oeis_a357082
import Mathlib

-- Reduction oeis-a357082.R1 of A357082: a(0) = 0; for n > 0, a(n) is the smallest positive number not occurring earlier such that the binary string of a(n-1) + a(n) does
-- Credit: @perturbedmuffin
-- Each H becomes its own step once this file is accepted. Proving all of them closes the problem.

/-!
`main` proves everything except surjectivity:
* the greedy step is always defined. For a nonempty prefix `l` whose concatenated binary strings
  have length `L`, the number `2 ^ (L + 1) + l.sum + 1` is admissible (`adm_nonempty`): it exceeds
  every used term, and the binary string of `l.getLastD 0` plus it has more than `L` bits, so it
  cannot be an infix of the concatenation (`bin_length`);
* hence every term `a (n + 1)` is positive and not in `pre (n + 1)` (`step`). Since
  `pre (n + 1) = pre n ++ [a n]`, every earlier term lies in the prefix while the new one does not,
  so `n ↦ a (n + 1)` is injective (`a_inj`).
Surjectivity is split at 30. `H1`: every `m ≤ 30` occurs; numerically all of them occur among
`a 1, …, a 49` (largest term there 53, concatenation 238 bits). `H2`: every `m > 30` occurs, which
is the open part.
-/

namespace OMA.R_oeis_a357082_R1

open OMA.S_oeis_a357082

/-- The finite range of the permutation claim: every `m` in `[1, 30]` occurs. -/
def H1 : Prop := ∀ m : ℕ, 1 ≤ m → m ≤ 30 → ∃ n : ℕ, a (n + 1) = m

/-- The open tail of the permutation claim: every `m > 30` occurs. -/
def H2 : Prop := ∀ m : ℕ, 30 < m → ∃ n : ℕ, a (n + 1) = m

/-- A number at least `2 ^ L` has a binary string longer than `L`. -/
theorem bin_length {x L : ℕ} (hx : 2 ^ L ≤ x) : L < (bin x).length := by
  have hx0 : x ≠ 0 := by
    have := Nat.one_le_two_pow (n := L)
    omega
  unfold bin
  rw [if_neg hx0, List.length_reverse]
  by_contra h0
  have h := Nat.le_of_not_lt h0
  have h1 := Nat.lt_base_pow_length_digits (b := 2) (m := x) (by norm_num)
  have h2 : 2 ^ (Nat.digits 2 x).length ≤ 2 ^ L := Nat.pow_le_pow_right (by norm_num) h
  omega

/-- For every prefix the candidate set of `next` is nonempty. -/
theorem adm_nonempty (l : List ℕ) :
    {m : ℕ | 0 < m ∧ m ∉ l ∧ ¬ (bin (l.getLastD 0 + m)).IsInfix (l.flatMap bin)}.Nonempty := by
  set L := (l.flatMap bin).length with hL
  obtain ⟨P, hP⟩ : ∃ P, P = 2 ^ (L + 1) := ⟨_, rfl⟩
  refine ⟨P + l.sum + 1, by omega, ?_, ?_⟩
  · intro hmem
    have := List.le_sum_of_mem hmem
    omega
  · intro hinf
    have h1 := hinf.length_le
    have h2 : L < (bin (l.getLastD 0 + (P + l.sum + 1))).length := by
      apply bin_length
      have : 2 ^ L ≤ 2 ^ (L + 1) := Nat.pow_le_pow_right (by norm_num) (by omega)
      omega
    omega

theorem pre_succ (n : ℕ) : pre (n + 1) = pre n ++ [a n] := rfl

theorem pre_ne_nil (n : ℕ) : pre (n + 1) ≠ [] := by
  rw [pre_succ]
  simp

/-- Every term after `a 0` is positive and new. -/
theorem step (n : ℕ) : 0 < a (n + 1) ∧ a (n + 1) ∉ pre (n + 1) := by
  have hs := Nat.sInf_mem (adm_nonempty (pre (n + 1)))
  unfold a next
  rw [if_neg (pre_ne_nil n)]
  exact ⟨hs.1, hs.2.1⟩

theorem a_mem_pre {i j : ℕ} (h : i < j) : a i ∈ pre j := by
  induction j with
  | zero => omega
  | succ j ih =>
    rw [pre_succ]
    rcases Nat.lt_or_ge i j with h' | h'
    · exact List.mem_append_left _ (ih h')
    · have : i = j := by omega
      subst this
      exact List.mem_append_right _ (List.mem_singleton_self _)

theorem a_inj : Function.Injective (fun n => a (n + 1)) := by
  intro i j h
  have h' : a (i + 1) = a (j + 1) := h
  by_contra hne
  rcases Nat.lt_or_gt_of_ne hne with hij | hji
  · have hm := a_mem_pre (show i + 1 < j + 1 by omega)
    rw [h'] at hm
    exact (step j).2 hm
  · have hm := a_mem_pre (show j + 1 < i + 1 by omega)
    rw [← h'] at hm
    exact (step i).2 hm

theorem main : H1 → H2 → type_of% @OMA.S_oeis_a357082.main := by
  intro h1 h2
  refine ⟨fun n => (step n).1, a_inj, ?_⟩
  intro m hm
  rcases Nat.lt_or_ge 30 m with h | h
  · exact h2 m h
  · exact h1 m hm h

end OMA.R_oeis_a357082_R1
