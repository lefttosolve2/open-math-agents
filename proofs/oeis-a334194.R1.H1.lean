import OMAReductions.R_oeis_a334194_R1
import Mathlib

/-! Finite half: for each `3 ≤ n ≤ 250` (`n ≠ 7, 23`) the largest prime `P < n` and the least prime
`Q > n` are listed, with no prime strictly between `P` and `n` or between `n` and `Q`, and
`(n - P) (Q - n) < n`; this is checked by `decide +kernel` with a trial-division test proved equal
to `Nat.Prime`. Any `p, q` as in the hypothesis must equal `P, Q`. -/

namespace A334194R1H1

def go (n : ℕ) : ℕ → ℕ → Bool
  | _, 0 => true
  | d, f+1 => if n < d*d then true else if n % d = 0 then false else go n (d+1) f

lemma go_spec (n : ℕ) : ∀ f d, 1 ≤ d → n < (d+f)*(d+f) →
    (go n d f = true ↔ ∀ m, d ≤ m → m*m ≤ n → ¬ m ∣ n) := by
  intro f
  induction f with
  | zero =>
    intro d hd h
    simp only [Nat.add_zero] at h
    simp only [go, true_iff]
    intro m hm hmm
    have : d*d ≤ m*m := Nat.mul_le_mul hm hm
    omega
  | succ f ih =>
    intro d hd h
    simp only [go]
    by_cases h1 : n < d*d
    · simp only [h1, if_true, true_iff]
      intro m hm hmm
      have : d*d ≤ m*m := Nat.mul_le_mul hm hm
      omega
    · simp only [h1, if_false]
      by_cases h2 : n % d = 0
      · simp only [h2, if_true]
        simp only [Bool.false_eq_true, false_iff, not_forall, not_not]
        exact ⟨d, le_rfl, by omega, Nat.dvd_of_mod_eq_zero h2⟩
      · simp only [h2, if_false]
        rw [ih (d+1) (by omega) (by rw [show d+1+f = d+(f+1) by omega]; exact h)]
        constructor
        · intro H m hm hmm
          rcases Nat.eq_or_lt_of_le hm with e | e
          · subst e; intro hd'; exact h2 (Nat.mod_eq_zero_of_dvd hd')
          · exact H m e hmm
        · intro H m hm hmm
          exact H m (by omega) hmm

def ptest (n : ℕ) : Bool := 2 ≤ n && go n 2 n

lemma ptest_iff (n : ℕ) : ptest n = true ↔ n.Prime := by
  rw [Nat.prime_def_le_sqrt, ptest, Bool.and_eq_true, decide_eq_true_iff,
    go_spec n n 2 (by norm_num) (by nlinarith)]
  constructor
  · rintro ⟨h1, h2⟩
    exact ⟨h1, fun m hm hs => h2 m hm (Nat.le_sqrt.mp hs)⟩
  · rintro ⟨h1, h2⟩
    exact ⟨h1, fun m hm hs => h2 m hm (Nat.le_sqrt.mpr hs)⟩


def T : List (ℕ × ℕ) := [(0, 0), (0, 0), (0, 0), (2, 5), (3, 5), (3, 7), (5, 7), (0, 0), (7, 11), (7, 11), (7, 11), (7, 13), (11, 13), (11, 17), (13, 17), (13, 17), (13, 17), (13, 19), (17, 19), (17, 23), (19, 23), (19, 23), (19, 23), (0, 0), (23, 29), (23, 29), (23, 29), (23, 29), (23, 29), (23, 31), (29, 31), (29, 37), (31, 37), (31, 37), (31, 37), (31, 37), (31, 37), (31, 41), (37, 41), (37, 41), (37, 41), (37, 43), (41, 43), (41, 47), (43, 47), (43, 47), (43, 47), (43, 53), (47, 53), (47, 53), (47, 53), (47, 53), (47, 53), (47, 59), (53, 59), (53, 59), (53, 59), (53, 59), (53, 59), (53, 61), (59, 61), (59, 67), (61, 67), (61, 67), (61, 67), (61, 67), (61, 67), (61, 71), (67, 71), (67, 71), (67, 71), (67, 73), (71, 73), (71, 79), (73, 79), (73, 79), (73, 79), (73, 79), (73, 79), (73, 83), (79, 83), (79, 83), (79, 83), (79, 89), (83, 89), (83, 89), (83, 89), (83, 89), (83, 89), (83, 97), (89, 97), (89, 97), (89, 97), (89, 97), (89, 97), (89, 97), (89, 97), (89, 101), (97, 101), (97, 101), (97, 101), (97, 103), (101, 103), (101, 107), (103, 107), (103, 107), (103, 107), (103, 109), (107, 109), (107, 113), (109, 113), (109, 113), (109, 113), (109, 127), (113, 127), (113, 127), (113, 127), (113, 127), (113, 127), (113, 127), (113, 127), (113, 127), (113, 127), (113, 127), (113, 127), (113, 127), (113, 127), (113, 131), (127, 131), (127, 131), (127, 131), (127, 137), (131, 137), (131, 137), (131, 137), (131, 137), (131, 137), (131, 139), (137, 139), (137, 149), (139, 149), (139, 149), (139, 149), (139, 149), (139, 149), (139, 149), (139, 149), (139, 149), (139, 149), (139, 151), (149, 151), (149, 157), (151, 157), (151, 157), (151, 157), (151, 157), (151, 157), (151, 163), (157, 163), (157, 163), (157, 163), (157, 163), (157, 163), (157, 167), (163, 167), (163, 167), (163, 167), (163, 173), (167, 173), (167, 173), (167, 173), (167, 173), (167, 173), (167, 179), (173, 179), (173, 179), (173, 179), (173, 179), (173, 179), (173, 181), (179, 181), (179, 191), (181, 191), (181, 191), (181, 191), (181, 191), (181, 191), (181, 191), (181, 191), (181, 191), (181, 191), (181, 193), (191, 193), (191, 197), (193, 197), (193, 197), (193, 197), (193, 199), (197, 199), (197, 211), (199, 211), (199, 211), (199, 211), (199, 211), (199, 211), (199, 211), (199, 211), (199, 211), (199, 211), (199, 211), (199, 211), (199, 223), (211, 223), (211, 223), (211, 223), (211, 223), (211, 223), (211, 223), (211, 223), (211, 223), (211, 223), (211, 223), (211, 223), (211, 227), (223, 227), (223, 227), (223, 227), (223, 229), (227, 229), (227, 233), (229, 233), (229, 233), (229, 233), (229, 239), (233, 239), (233, 239), (233, 239), (233, 239), (233, 239), (233, 241), (239, 241), (239, 251), (241, 251), (241, 251), (241, 251), (241, 251), (241, 251), (241, 251), (241, 251), (241, 251), (241, 251)]

def noP (a b : ℕ) : Bool := (List.range (b - a - 1)).all (fun i => !ptest (a + 1 + i))

theorem noP_sound (a b m : ℕ) (h : noP a b = true) (h1 : a < m) (h2 : m < b) : ¬ m.Prime := by
  intro hm
  have := List.all_eq_true.mp h (m - a - 1) (List.mem_range.mpr (by omega))
  rw [show a + 1 + (m - a - 1) = m by omega, (ptest_iff m).mpr hm] at this
  simp at this

def ok (n : ℕ) : Bool :=
  decide (n < 3) || decide (n = 7) || decide (n = 23) ||
    (ptest (T.getD n (0, 0)).1 && ptest (T.getD n (0, 0)).2 && decide ((T.getD n (0, 0)).1 < n) &&
      decide (n < (T.getD n (0, 0)).2) && noP (T.getD n (0, 0)).1 n && noP n (T.getD n (0, 0)).2 &&
      decide ((n - (T.getD n (0, 0)).1) * ((T.getD n (0, 0)).2 - n) < n))

set_option maxHeartbeats 0 in
theorem hall : (List.range 251).all ok = true := by decide +kernel

end A334194R1H1

open A334194R1H1 in
theorem OMA.solution : OMA.R_oeis_a334194_R1.H1 := by
  intro n h250 h3 h7 h23 p q hp hq hpn hnq hgp hgq
  have h := List.all_eq_true.mp hall n (List.mem_range.mpr (by omega))
  simp only [ok, Bool.or_eq_true, Bool.and_eq_true, decide_eq_true_eq] at h
  rcases h with ((h | h) | h) | ⟨⟨⟨⟨⟨⟨hP, hQ⟩, hPn⟩, hnQ⟩, hgP⟩, hgQ⟩, hfin⟩
  · omega
  · exact absurd h h7
  · exact absurd h h23
  · generalize (T.getD n (0, 0)).1 = P at *
    generalize (T.getD n (0, 0)).2 = Q at *
    have hpP : p = P := by
      rcases lt_trichotomy p P with h | h | h
      · exact absurd ((ptest_iff P).mp hP) (hgp P h hPn)
      · exact h
      · exact absurd hp (noP_sound P n p hgP h hpn)
    have hqQ : q = Q := by
      rcases lt_trichotomy q Q with h | h | h
      · exact absurd hq (noP_sound n Q q hgQ hnq h)
      · exact h
      · exact absurd ((ptest_iff Q).mp hQ) (hgq Q hnQ h)
    rw [hpP, hqQ]
    exact hfin
