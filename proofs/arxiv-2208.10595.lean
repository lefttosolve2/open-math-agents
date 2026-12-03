import OMAStatements.S_arxiv_2208_10595

open OMA.S_arxiv_2208_10595

theorem OMA.solution : type_of% @OMA.S_arxiv_2208_10595.main := by
  intro a b c ha hab hbc hEq hc
  by_contra h
  push_neg at h
  rcases eq_or_lt_of_le (Nat.succ_le_of_lt ha) with rfl | ha2
  · have h1 : c = b ∨ c = b + 1 := by omega
    rcases h1 with rfl | rfl <;> nlinarith
  · have ha2' : 2 ≤ a := ha2
    have h1 : a ^ 2 ≤ a * b := by nlinarith
    have h2 : b ^ 2 ≤ b * c := by nlinarith
    have h3 : c ^ 2 ≤ c * (a * b + 1) := by nlinarith
    have h4 : 2 * b * c ≤ a * b * c := by nlinarith
    have h5 : 4 * c ≤ a * b * c := by nlinarith
    have h6 : 3 * a * b ≤ a * b * c := by nlinarith
    nlinarith

