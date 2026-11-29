import OMAStatements.S_oeis_a110194

namespace OMA.P_oeis_a110194

open OMA.S_oeis_a110194

private def sAux : Nat → Nat → Nat
  | 0, acc => acc
  | n + 1, acc => sAux n (acc + gap acc)

private lemma s_add_eq_sAux : ∀ n k : Nat, s (k + n) = sAux n (s k)
  | 0, _ => rfl
  | n + 1, k => by
    have h1 : k + (n + 1) = (k + 1) + n := by omega
    rw [h1, s_add_eq_sAux n (k + 1)]
    rfl

private lemma s_eq_sAux (n : Nat) : s n = sAux n 0 := by
  have h := s_add_eq_sAux n 0
  simp only [Nat.zero_add] at h
  exact h

private lemma a_eq_fast (n : Nat) : a n = gap (sAux (n - 1) 0) := by
  simp only [a, s_eq_sAux]

private lemma sAux_56 : sAux 56 0 = 117 := by decide

private lemma sAux_succ_zero (n : Nat) : sAux (n + 1) 0 = sAux n 0 + gap (sAux n 0) := by
  rw [← s_eq_sAux, ← s_eq_sAux]; rfl

private lemma sAux_57 : sAux 57 0 = 118 := by rw [sAux_succ_zero, sAux_56]; decide
private lemma sAux_58 : sAux 58 0 = 119 := by rw [sAux_succ_zero, sAux_57]; decide
private lemma sAux_59 : sAux 59 0 = 120 := by rw [sAux_succ_zero, sAux_58]; decide
private lemma sAux_60 : sAux 60 0 = 121 := by rw [sAux_succ_zero, sAux_59]; decide
private lemma sAux_61 : sAux 61 0 = 122 := by rw [sAux_succ_zero, sAux_60]; decide

private lemma a_57 : a 57 = 1 := by rw [a_eq_fast]; change gap (sAux 56 0) = 1; rw [sAux_56]; decide
private lemma a_58 : a 58 = 1 := by rw [a_eq_fast]; change gap (sAux 57 0) = 1; rw [sAux_57]; decide
private lemma a_59 : a 59 = 1 := by rw [a_eq_fast]; change gap (sAux 58 0) = 1; rw [sAux_58]; decide
private lemma a_60 : a 60 = 1 := by rw [a_eq_fast]; change gap (sAux 59 0) = 1; rw [sAux_59]; decide
private lemma a_61 : a 61 = 1 := by rw [a_eq_fast]; change gap (sAux 60 0) = 1; rw [sAux_60]; decide
private lemma a_62 : a 62 = 1 := by rw [a_eq_fast]; change gap (sAux 61 0) = 1; rw [sAux_61]; decide

private lemma exists_straddle (b : Nat → Nat)
    (hstep : ∀ n : Nat, b n < b (n + 1)) (k : Nat) :
    ∀ n : Nat, b n ≤ k → ∃ m : Nat, b m ≤ k ∧ k < b (m + 1) := by
  intro n hle
  suffices ∀ d : Nat, ∀ n : Nat, b n ≤ k → k - b n ≤ d → ∃ m : Nat, b m ≤ k ∧ k < b (m + 1) by
    exact this (k - b n) n hle (Nat.le_refl _)
  intro d
  induction d with
  | zero =>
    intro n hle hsub
    refine ⟨n, hle, ?_⟩
    have := hstep n
    omega
  | succ d ih =>
    intro n hle hsub
    by_cases hlt : k < b (n + 1)
    · exact ⟨n, hle, hlt⟩
    · have hle' : b (n + 1) ≤ k := by omega
      have hinc := hstep n
      exact ih (n + 1) hle' (by omega)

private lemma not_gapLanguage : ¬ GapLanguage := by
  rintro ⟨b, hb0, hblk⟩
  have hstep : ∀ n : Nat, b n < b (n + 1) := by
    intro n
    rcases hblk n with ⟨h1, _⟩ | ⟨h1, _⟩ <;> omega
  obtain ⟨m, hle, hlt⟩ := exists_straddle b hstep 58 0 (by omega)
  rcases hblk m with ⟨hnext, _, _, ha2⟩ | ⟨hnext, _, _, _, _, ha4, _⟩
  · have hcases : b m + 2 = 58 ∨ b m + 2 = 59 ∨ b m + 2 = 60 := by omega
    rcases hcases with h | h | h
    · rw [h, a_58] at ha2; omega
    · rw [h, a_59] at ha2; omega
    · rw [h, a_60] at ha2; omega
  · have hcases : b m + 4 = 57 ∨ b m + 4 = 58 ∨ b m + 4 = 59 ∨
        b m + 4 = 60 ∨ b m + 4 = 61 ∨ b m + 4 = 62 := by omega
    rcases hcases with h | h | h | h | h | h
    · rw [h, a_57] at ha4; omega
    · rw [h, a_58] at ha4; omega
    · rw [h, a_59] at ha4; omega
    · rw [h, a_60] at ha4; omega
    · rw [h, a_61] at ha4; omega
    · rw [h, a_62] at ha4; omega

end OMA.P_oeis_a110194

theorem OMA.disproof : ¬ (type_of% @OMA.S_oeis_a110194.main) :=
  OMA.P_oeis_a110194.not_gapLanguage
