import OMAReductions.R_oeis_a000926_R1

open OMA.S_oeis_a000926

-- A representation gives n + a² = (a+b)(a+c), with a+c > a+b.
private theorem certificate : ∀ n ∈ knownIdoneal, 0 < n ∧ n ≤ 1848 ∧
    ∀ a : Fin 25, ∀ b : Fin 43, 0 < a.val → a.val < b.val →
      n + a.val ^ 2 ≤ (a.val + b.val) ^ 2 ∨
      (n + a.val ^ 2) % (a.val + b.val) ≠ 0 := by
  decide +kernel

theorem OMA.solution : OMA.R_oeis_a000926_R1.H1 := by
  intro n hn
  obtain ⟨hn0, hnMax, check⟩ := certificate n hn
  refine ⟨hn0, ?_⟩
  rintro ⟨a, b, c, ha, hab, hbc, heq⟩
  have ha' : a < 25 := by nlinarith
  have hb' : b < 43 := by nlinarith
  have hid : n + a ^ 2 = (a + c) * (a + b) := by nlinarith
  rcases check ⟨a, ha'⟩ ⟨b, hb'⟩ ha hab with h | h
  · change n + a ^ 2 ≤ (a + b) ^ 2 at h
    nlinarith [Nat.mul_lt_mul_of_pos_right (show a + b < a + c by omega) (show 0 < a + b by omega)]
  · exact h (by change (n + a ^ 2) % (a + b) = 0; rw [hid, Nat.mul_mod_left])
