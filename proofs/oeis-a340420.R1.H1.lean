import OMAReductions.R_oeis_a340420_R1

namespace OMA.A340420H1

def reaches1 : ℕ → ℕ → Bool
  | 0, x => x == 1
  | fuel + 1, x => (x == 1) || reaches1 fuel (OMA.S_oeis_a340420.step x)

theorem reaches1_sound : ∀ fuel x, reaches1 fuel x = true →
    ∃ k : ℕ, OMA.S_oeis_a340420.step^[k] x = 1 := by
  intro fuel
  induction fuel with
  | zero => intro x h; exact ⟨0, beq_iff_eq.mp h⟩
  | succ f ih =>
    intro x h
    simp only [reaches1, Bool.or_eq_true, beq_iff_eq] at h
    rcases h with rfl | hnext
    · exact ⟨0, rfl⟩
    · obtain ⟨k, hk⟩ := ih _ hnext
      exact ⟨k + 1, by rw [Function.iterate_succ_apply]; exact hk⟩

def checkAll : ℕ → ℕ → Bool
  | 0, _ => true
  | c + 1, n => reaches1 41 n && checkAll c (n + 1)

theorem checkAll_ok : checkAll 100 1 = true := by decide +kernel

theorem checkAll_sound : ∀ c n, checkAll c n = true →
    ∀ m, n ≤ m → m < n + c → ∃ k : ℕ, OMA.S_oeis_a340420.step^[k] m = 1 := by
  intro c
  induction c with
  | zero => intro n _ m h1 h2; omega
  | succ c ih =>
    intro n hc m h1 h2
    simp only [checkAll, Bool.and_eq_true] at hc
    rcases eq_or_lt_of_le h1 with rfl | hgt
    · exact reaches1_sound 41 n hc.1
    · exact ih (n + 1) hc.2 m (by omega) (by omega)

end OMA.A340420H1

theorem OMA.solution : OMA.R_oeis_a340420_R1.H1 := by
  intro n h100 h1
  exact OMA.A340420H1.checkAll_sound 100 1 OMA.A340420H1.checkAll_ok n h1 (by omega)
