import OMAReductions.R_oeis_a100593_R3

open OMA.S_oeis_a100593

/-- `Semiprime` in bounded form, which carries a computable `Decidable` instance. -/
private lemma semiprime_iff (n : ℕ) :
    Semiprime n ↔ ∃ p ∈ Finset.range (n + 1), ∃ q ∈ Finset.range (n + 1),
      p.Prime ∧ q.Prime ∧ n = p * q := by
  constructor
  · rintro ⟨p, q, hp, hq, rfl⟩
    have hp2 : 2 ≤ p := hp.two_le
    have hq2 : 2 ≤ q := hq.two_le
    have hq1 : 1 ≤ q := le_trans (by norm_num) hq2
    have hp1 : 1 ≤ p := le_trans (by norm_num) hp2
    refine ⟨p, Finset.mem_range.mpr (by nlinarith), q, Finset.mem_range.mpr (by nlinarith), hp, hq, rfl⟩
  · rintro ⟨p, _, q, _, hp, hq, rfl⟩
    exact ⟨p, q, hp, hq, rfl⟩

/-- No `s < 17` gives both `s` and `33 - s` semiprime. -/
private lemma ways33_zero : ways 33 = 0 := by
  classical
  unfold ways
  have hempty : (Finset.range (33 / 2 + 1)).filter
      (fun s => Semiprime s ∧ Semiprime (33 - s)) = ∅ := by
    rw [Finset.filter_eq_empty_iff]
    intro s hs
    rw [Finset.mem_range] at hs
    simp only [semiprime_iff]
    interval_cases s <;> decide
  rw [hempty, Finset.card_empty]

/-- `33` is written as a sum of two semiprimes in no way. -/
theorem OMA.solution : OMA.R_oeis_a100593_R3.H4 := by
  unfold OMA.R_oeis_a100593_R3.H4
  exact ways33_zero