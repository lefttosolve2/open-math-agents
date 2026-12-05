import OMAReductions.R_oeis_a401314_R1

namespace OMA.A401314H1

def reaches2 : ℕ → ℕ → Bool
  | 0, x => x == 2
  | fuel + 1, x => (x == 2) || reaches2 fuel (OMA.S_oeis_a401314.step x)

theorem reaches2_sound : ∀ fuel x, reaches2 fuel x = true →
    ∃ k : ℕ, OMA.S_oeis_a401314.step^[k] x = 2 := by
  intro fuel
  induction fuel with
  | zero =>
    intro x h
    exact ⟨0, beq_iff_eq.mp h⟩
  | succ f ih =>
    intro x h
    simp only [reaches2, Bool.or_eq_true, beq_iff_eq] at h
    rcases h with rfl | hnext
    · exact ⟨0, rfl⟩
    · obtain ⟨k, hk⟩ := ih _ hnext
      exact ⟨k + 1, by rw [Function.iterate_succ_apply]; exact hk⟩

def checkAll : ℕ → ℕ → Bool
  | 0, _ => true
  | c + 1, n => reaches2 150 (2 * n) && checkAll c (n + 1)

theorem checkAll_ok : checkAll 1000 0 = true := by decide +kernel

theorem checkAll_sound : ∀ c n, checkAll c n = true →
    ∀ m, n ≤ m → m < n + c → ∃ k : ℕ, OMA.S_oeis_a401314.step^[k] (2 * m) = 2 := by
  intro c
  induction c with
  | zero => intro n _ m h1 h2; omega
  | succ c ih =>
    intro n hc m h1 h2
    simp only [checkAll, Bool.and_eq_true] at hc
    rcases eq_or_lt_of_le h1 with rfl | hgt
    · exact reaches2_sound 150 (2 * n) hc.1
    · exact ih (n + 1) hc.2 m (by omega) (by omega)

end OMA.A401314H1

theorem OMA.solution : OMA.R_oeis_a401314_R1.H1 := by
  intro n h1000
  exact OMA.A401314H1.checkAll_sound 1000 0 OMA.A401314H1.checkAll_ok n (by omega) h1000
