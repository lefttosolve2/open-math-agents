import OMAReductions.R_oeis_a060651_R1_H1_R1

open OMA.S_oeis_a060651

theorem OMA.solution : OMA.R_oeis_a060651_R1_H1_R1.H1 := by
  intro n hc
  let restricted : Set ℕ := {p | p.Prime ∧ p % 8 = 7 ∧ h p = 2*n+1}
  have hr : restricted.Nonempty := by
    by_contra hn
    have he := Set.not_nonempty_iff_eq_empty.mp hn
    apply hc
    change sInf restricted = 0
    simp [he]
  have hmin : c n ∈ restricted := Nat.sInf_mem hr
  have hres : c n % 8 = 7 := hmin.2.1
  have hodd : Odd (c n) := ⟨c n / 2, by omega⟩
  let full : Set ℕ := {p | p.Prime ∧ Odd p ∧ h p = 2*n+1}
  have hfull : c n ∈ full := ⟨hmin.1, hodd, hmin.2.2⟩
  have hamin : a n ∈ full := Nat.sInf_mem ⟨c n, hfull⟩
  exact ⟨hamin.1.ne_zero, Nat.sInf_le hfull⟩
