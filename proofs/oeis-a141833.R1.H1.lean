import OMAReductions.R_oeis_a141833_R1

-- Step oeis-a141833.R1.H1: hypothesis H1 of reduction oeis-a141833.R1
-- Credit: @richardhazinski-create
-- Proof: for 2 <= n <= 200 kernel decide checks that every coprime k has a partial quotient >= 2 (lower bound via le_csInf) and finds a coprime k with all partial quotients <= 5 (upper bound via Nat.sInf_le).

namespace OMA.A141833H1

open OMA.S_oeis_a141833

/-- Every coprime `k` gives a partial quotient `≥ 2`, and some coprime `k` gives all `≤ 5`. -/
def good (n : ℕ) : Bool :=
  (List.range n).all (fun k => !(decide (1 ≤ k) && decide (Nat.Coprime k n)) ||
      decide (2 ≤ (quots n k).foldr max 0)) &&
    (List.range n).any (fun k => decide (1 ≤ k) && decide (Nat.Coprime k n) &&
      decide ((quots n k).foldr max 0 ≤ 5))

theorem all_good : ∀ n, n < 201 → 2 ≤ n → good n = true := by
  decide +kernel

end OMA.A141833H1

open OMA.A141833H1 in
theorem OMA.solution : OMA.R_oeis_a141833_R1.H1 := by
  intro n h2 hn
  have hg := all_good n (by omega) h2
  simp only [good, Bool.and_eq_true, List.all_eq_true, List.any_eq_true, List.mem_range,
    Bool.or_eq_true, Bool.not_eq_true', Bool.and_eq_false_iff, decide_eq_true_eq,
    decide_eq_false_iff_not] at hg
  obtain ⟨hall, k, hkn, ⟨hk1, hcop⟩, hk5⟩ := hg
  have hmem : (OMA.S_oeis_a141833.quots n k).foldr max 0 ∈
      {v | ∃ k : ℕ, 1 ≤ k ∧ k < n ∧ Nat.Coprime k n ∧
        (OMA.S_oeis_a141833.quots n k).foldr max 0 = v} :=
    ⟨k, hk1, hkn, hcop, rfl⟩
  simp only [OMA.S_oeis_a141833.zar]
  refine ⟨?_, (Nat.sInf_le hmem).trans hk5⟩
  apply le_csInf ⟨_, hmem⟩
  rintro v ⟨j, hj1, hjn, hjc, rfl⟩
  rcases hall j hjn with (h | h) | h
  · exact absurd hj1 h
  · exact absurd hjc h
  · exact h
