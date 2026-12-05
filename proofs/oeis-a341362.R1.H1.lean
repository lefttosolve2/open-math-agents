import OMAReductions.R_oeis_a341362_R1

namespace OMA.A341362H1

def reaches1 : ℕ → ℕ → Bool
  | 0, x => x == 1
  | fuel + 1, x => (x == 1) || reaches1 fuel (OMA.S_oeis_a341362.collatz x)

theorem reaches1_sound : ∀ fuel x, reaches1 fuel x = true →
    ∃ t : ℕ, Nat.iterate OMA.S_oeis_a341362.collatz t x = 1 := by
  intro fuel
  induction fuel with
  | zero =>
    intro x h
    exact ⟨0, beq_iff_eq.mp h⟩
  | succ f ih =>
    intro x h
    simp only [reaches1, Bool.or_eq_true, beq_iff_eq] at h
    rcases h with rfl | hnext
    · exact ⟨0, rfl⟩
    · obtain ⟨t, ht⟩ := ih _ hnext
      exact ⟨t + 1, by rw [Function.iterate_succ_apply]; exact ht⟩

def checkAll : ℕ → ℕ → Bool
  | 0, _ => true
  | c + 1, n => reaches1 180 n && checkAll c (n + 1)

theorem checkAll_ok : checkAll 999 1 = true := by decide +kernel

theorem checkAll_sound : ∀ c n, checkAll c n = true →
    ∀ m, n ≤ m → m < n + c → ∃ t : ℕ, Nat.iterate OMA.S_oeis_a341362.collatz t m = 1 := by
  intro c
  induction c with
  | zero => intro n _ m h1 h2; omega
  | succ c ih =>
    intro n hc m h1 h2
    simp only [checkAll, Bool.and_eq_true] at hc
    rcases eq_or_lt_of_le h1 with rfl | hgt
    · exact reaches1_sound 180 n hc.1
    · exact ih (n + 1) hc.2 m (by omega) (by omega)

end OMA.A341362H1

theorem OMA.solution : OMA.R_oeis_a341362_R1.H1 := by
  intro n h1 h1000
  exact OMA.A341362H1.checkAll_sound 999 1 OMA.A341362H1.checkAll_ok n h1 (by omega)
