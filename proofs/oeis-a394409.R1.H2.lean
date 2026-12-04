import OMAReductions.R_oeis_a394409_R1
import Mathlib

open OMA.S_oeis_a394409

private theorem large_in_late_rows {a : ℕ → ℕ → ℕ}
    (greedy : ∀ r c : ℕ, 0 < r → c ≤ r →
      IsLeast {v : ℕ | Eligible a r c v} (a r c)) (b : ℕ) :
    ∃ n : ℕ, ∀ r c : ℕ, n ≤ r → c ≤ r → b < a r c := by
  induction b with
  | zero =>
    exact ⟨1, fun r c hr hc => (greedy r c (by omega) hc).1.1⟩
  | succ b ih =>
    obtain ⟨n, hn⟩ := ih
    by_cases occurs : ∃ s d : ℕ, d ≤ s ∧ a s d = b + 1
    · obtain ⟨s, d, hd, hsd⟩ := occurs
      refine ⟨max n (s + 1), fun r c hr hc => ?_⟩
      have hs : s < r := by
        have := (le_max_right n (s + 1)).trans hr
        omega
      have hne := (greedy r c (by omega) hc).1.2.1 s d hd (Or.inl hs)
      have hgt := hn r c ((le_max_left n (s + 1)).trans hr) hc
      omega
    · refine ⟨n, fun r c hr hc => ?_⟩
      have hgt := hn r c hr hc
      have hne : a r c ≠ b + 1 := fun he => occurs ⟨r, c, hc, he⟩
      omega

theorem OMA.solution : OMA.R_oeis_a394409_R1.H2 := by
  intro a _ greedy ends v hv
  by_contra missing
  obtain ⟨p, hp, hpv⟩ := Nat.exists_prime_and_dvd (show v ≠ 1 by omega)
  obtain ⟨n, hn⟩ := large_in_late_rows greedy v
  obtain ⟨r, hr, hpr⟩ := ends p hp n
  let c := if (r + 1) % 2 = 1 then 0 else r + 1
  have hc : c ≤ r + 1 := by dsimp [c]; split_ifs <;> omega
  have compatible (s d : ℕ) (hd : d ≤ s) (he : Earlier (r + 1) c s d)
      (hnbr : UpperOrSideNeighbor (r + 1) c s d) : p ∣ a s d := by
    have first : s < r + 1 := by
      rcases he with hlt | ⟨hs, hside⟩
      · exact hlt
      · unfold c at hside
        split_ifs at hside <;> omega
    have hs : s = r := by
      rcases hnbr with ⟨h, _⟩ | ⟨h, _⟩ <;> omega
    subst s
    have hcol : d = if r % 2 = 1 then r else 0 := by
      rcases hnbr with ⟨_, hnbr⟩ | ⟨hs, _⟩
      · by_cases odd : r % 2 = 1
        · have next_even : (r + 1) % 2 ≠ 1 := by omega
          simp only [c, if_neg next_even] at hnbr
          rw [if_pos odd]
          rcases hnbr with h | h <;> omega
        · have next_odd : (r + 1) % 2 = 1 := by omega
          simp only [c, if_pos next_odd] at hnbr
          rw [if_neg odd]
          rcases hnbr with h | h <;> omega
      · omega
    rwa [hcol]
  have eligible : Eligible a (r + 1) c v := by
    refine ⟨by omega, fun s d hd _ he => missing ⟨s, d, hd, he⟩, ?_⟩
    intro s d hd he hb
    exact hp.one_lt.trans_le (Nat.le_of_dvd (Nat.gcd_pos_of_pos_left _ (by omega))
      (Nat.dvd_gcd hpv (compatible s d hd he hb)))
  have upper := (greedy (r + 1) c (by omega) hc).2 eligible
  have lower := hn (r + 1) c (by omega) hc
  omega
