import OMAStatements.S_arxiv_2208_10595

theorem OMA.solution : type_of% @OMA.S_arxiv_2208_10595.main := by
  intro a b c ha hab hbc h hc
  have key : 3 * a * b ≤ 2 * c := by
    by_contra hlt
    push Not at hlt
    have h1 : c ^ 2 < a ^ 2 + b ^ 2 := by nlinarith
    have h2 : a = 1 := by
      have : 3 * a * b * b < 4 * b * b := by nlinarith
      have hb : 0 < b := by omega
      have : 3 * a < 4 := by
        by_contra hh; push Not at hh; nlinarith [Nat.mul_le_mul_right (b*b) hh]
      omega
    subst h2
    have h3 : c ≤ b := by nlinarith
    have h4 : c = b := le_antisymm h3 hbc
    subst h4
    nlinarith
  by_cases hab3 : 3 ≤ a * b
  · have : 3 * a * b = 3 * (a * b) := by ring
    omega
  · have hb2 : b ≤ 2 := by nlinarith
    interval_cases b <;> interval_cases a <;> simp_all; nlinarith
