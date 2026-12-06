import OMAReductions.R_oeis_a268597_R1
import Mathlib

/-!
# Proof of oeis-a268597.R1.H1

Verifies for all `0 ≤ n ≤ 200` an explicit prime-power factorization `fs` with `x = ∏ p^e > 0`
and `(x - 1) % φ(x) = n` (`by rfl`, zero `native_decide`).
-/

namespace OEIS_A268597_H1

private def noDiv6 (n d fuel : ℕ) : Bool :=
  match fuel with
  | 0 => false
  | fuel + 1 =>
    if n < d * d then true
    else
      decide (n % d ≠ 0) &&
      (decide (n % (d + 2) ≠ 0) &&
      (decide (n % (d + 6) ≠ 0) &&
      (decide (n % (d + 8) ≠ 0) &&
      (decide (n % (d + 12) ≠ 0) &&
      (decide (n % (d + 14) ≠ 0) &&
      noDiv6 n (d + 18) fuel)))))

private theorem noDiv6_sound (n d fuel : ℕ) (hd : 5 ≤ d) (hd6 : d % 6 = 5)
    (h : noDiv6 n d fuel = true) :
    ∀ k, d ≤ k → (k % 6 = 1 ∨ k % 6 = 5) → k * k ≤ n → ¬ k ∣ n := by
  induction fuel generalizing d with
  | zero => simp [noDiv6] at h
  | succ f ih =>
    unfold noDiv6 at h
    split_ifs at h with hlt
    · intro k hdk _ hk2
      have : d * d ≤ k * k := Nat.mul_le_mul hdk hdk
      omega
    · simp only [Bool.and_eq_true, decide_eq_true_eq] at h
      rcases h with ⟨h0, h2, h6, h8, h12, h14, hrec⟩
      intro k hdk hk6 hk2 hdkn
      by_cases h18 : d + 18 ≤ k
      · exact ih (d + 18) (by omega) (by omega) hrec k h18 hk6 hk2 hdkn
      · have hmod := Nat.mod_eq_zero_of_dvd hdkn
        have hcases : k = d ∨ k = d + 2 ∨ k = d + 6 ∨ k = d + 8 ∨ k = d + 12 ∨ k = d + 14 := by omega
        rcases hcases with rfl | rfl | rfl | rfl | rfl | rfl <;> contradiction

private def isPrimeBool (n : ℕ) : Bool :=
  (n == 2) || (n == 3) || (decide (5 ≤ n) && decide (n % 2 = 1) && decide (n % 3 ≠ 0) && noDiv6 n 5 5)

private theorem isPrimeBool_sound {n : ℕ} (h : isPrimeBool n = true) : n.Prime := by
  simp only [isPrimeBool, Bool.or_eq_true, beq_iff_eq, Bool.and_eq_true, decide_eq_true_eq] at h
  rcases h with (rfl | rfl) | ⟨⟨⟨hn5, hn2⟩, hn3⟩, hnd⟩
  · exact Nat.prime_two
  · exact Nat.prime_three
  · rw [Nat.prime_def_lt']
    refine ⟨by omega, fun k hk2 hkn hd => ?_⟩
    have hnot2 : ¬ 2 ∣ k := fun hk => by have := hk.trans hd; omega
    have hnot3 : ¬ 3 ∣ k := fun hk => by have := hk.trans hd; omega
    have hk6 : k % 6 = 1 ∨ k % 6 = 5 := by omega
    have hnd_s := noDiv6_sound n 5 5 (by omega) (by omega) hnd
    by_cases hsq : k * k ≤ n
    · exact hnd_s k (by omega) hk6 hsq hd
    · obtain ⟨m, hm⟩ := hd
      have hm2 : 2 ≤ m := by nlinarith
      have hm6 : m % 6 = 1 ∨ m % 6 = 5 := by
        have h2m : ¬ 2 ∣ m := fun h2 => by
          have : 2 ∣ n := hm ▸ dvd_mul_of_dvd_right h2 k; omega
        have h3m : ¬ 3 ∣ m := fun h3 => by
          have : 3 ∣ n := hm ▸ dvd_mul_of_dvd_right h3 k; omega
        omega
      exact hnd_s m (by omega) hm6 (by nlinarith) ⟨k, by rw [hm, mul_comm]⟩

private def evalFac : List (ℕ × ℕ) → ℕ
  | [] => 1
  | (p, e) :: rest => p ^ e * evalFac rest

private def evalPhi : List (ℕ × ℕ) → ℕ
  | [] => 1
  | (p, e) :: rest => p ^ (e - 1) * (p - 1) * evalPhi rest

private def wfFac : List (ℕ × ℕ) → Bool
  | [] => true
  | (p, e) :: rest =>
    isPrimeBool p && decide (0 < e) && rest.all (fun q => decide (p < q.1)) && wfFac rest

private theorem coprime_of_lt_wf {p : ℕ} (hp : p.Prime) :
    ∀ {rest : List (ℕ × ℕ)}, wfFac rest = true →
      rest.all (fun q => decide (p < q.1)) = true → Nat.Coprime p (evalFac rest)
  | [], _, _ => by simp [evalFac]
  | (q, f) :: rest, hwf, halt => by
    simp only [wfFac, Bool.and_eq_true, decide_eq_true_eq] at hwf
    simp only [List.all_cons, Bool.and_eq_true, decide_eq_true_eq] at halt
    have hq : q.Prime := isPrimeBool_sound hwf.1.1.1
    have hcpq : Nat.Coprime p q := (Nat.coprime_primes hp hq).mpr (by omega)
    have hrest : Nat.Coprime p (evalFac rest) := coprime_of_lt_wf hp hwf.2 halt.2
    rw [evalFac]
    exact hcpq.pow_right f |>.mul_right hrest

private theorem wfFac_props : ∀ {fs : List (ℕ × ℕ)}, wfFac fs = true →
    0 < evalFac fs ∧ Nat.totient (evalFac fs) = evalPhi fs
  | [], _ => ⟨by simp [evalFac], by simp [evalFac, evalPhi]⟩
  | (p, e) :: rest, hwf => by
    simp only [wfFac, Bool.and_eq_true, decide_eq_true_eq] at hwf
    rcases hwf with ⟨⟨⟨hpBool, he⟩, hall⟩, hrest⟩
    have hp : p.Prime := isPrimeBool_sound hpBool
    obtain ⟨hposR, hphiR⟩ := wfFac_props hrest
    have hcop : Nat.Coprime (p ^ e) (evalFac rest) :=
      (coprime_of_lt_wf hp hrest hall).pow_left e
    refine ⟨Nat.mul_pos (pow_pos hp.pos e) hposR, ?_⟩
    rw [evalFac, evalPhi, Nat.totient_mul hcop, Nat.totient_prime_pow hp he, hphiR]

private def checkWit (n : ℕ) (fs : List (ℕ × ℕ)) : Bool :=
  wfFac fs && decide ((evalFac fs - 1) % evalPhi fs = n)

private def checkBlk (start : ℕ) : List (List (ℕ × ℕ)) → Bool
  | [] => true
  | fs :: rest => checkWit start fs && checkBlk (start + 1) rest

private theorem checkBlk_sound (start : ℕ) (fss : List (List (ℕ × ℕ))) (h : checkBlk start fss = true) :
    ∀ i (hi : i < fss.length), checkWit (start + i) fss[i] = true := by
  induction fss generalizing start with
  | nil => intro i hi; simp at hi
  | cons fs rest ih =>
    intro i hi
    simp only [checkBlk, Bool.and_eq_true] at h
    cases i with
    | zero => simpa using h.1
    | succ j =>
      have := ih (start + 1) h.2 j (by simp at hi; omega)
      rwa [Nat.add_assoc, Nat.add_comm 1 j] at this

private theorem checkWit_sound {n : ℕ} {fs : List (ℕ × ℕ)} (h : checkWit n fs = true) :
    ∃ x : ℕ, 0 < x ∧ (x - 1) % Nat.totient x = n := by
  simp only [checkWit, Bool.and_eq_true, decide_eq_true_eq] at h
  obtain ⟨hpos, hphi⟩ := wfFac_props h.1
  exact ⟨evalFac fs, hpos, by rw [hphi]; exact h.2⟩

private def fC_0 : List (List (ℕ × ℕ)) := [[], [(2, 2)], [(3, 2)], [(2, 3)], [(5, 2)], [(2, 1), (3, 2)], [(3, 1), (5, 1)], [(2, 4)], [(3, 1), (7, 1)], [(2, 1), (5, 2)], [(5, 1), (7, 1)], [(2, 2), (3, 2)], [(3, 1), (11, 1)], [(2, 1), (7, 2)], [(3, 1), (13, 1)], [(2, 5)]]
private theorem checkC_0 : checkBlk 0 fC_0 = true := by rfl
private def fC_1 : List (List (ℕ × ℕ)) := [[(5, 1), (13, 1)], [(2, 1), (3, 3)], [(3, 1), (17, 1)], [(2, 2), (5, 2)], [(3, 2), (5, 1)], [(2, 1), (5, 1), (7, 1)], [(5, 1), (19, 1)], [(2, 3), (3, 2)], [(3, 1), (23, 1)], [(2, 1), (13, 2)], [(3, 2), (7, 1)], [(2, 2), (7, 2)], [(7, 1), (23, 1)], [(2, 1), (5, 1), (11, 1)], [(3, 1), (29, 1)], [(2, 6)]]
private theorem checkC_1 : checkBlk 16 fC_1 = true := by rfl
private def fC_2 : List (List (ℕ × ℕ)) := [[(3, 1), (31, 1)], [(2, 1), (5, 1), (13, 1)], [(3, 1), (5, 2)], [(2, 2), (3, 3)], [(7, 1), (31, 1)], [(2, 1), (7, 1), (13, 1)], [(3, 2), (11, 1)], [(2, 3), (5, 2)], [(5, 1), (37, 1)], [(2, 1), (5, 1), (17, 1)], [(3, 1), (41, 1)], [(2, 2), (5, 1), (7, 1)], [(3, 2), (13, 1)], [(2, 1), (5, 1), (19, 1)], [(5, 1), (43, 1)], [(2, 4), (3, 2)]]
private theorem checkC_2 : checkBlk 32 fC_2 = true := by rfl
private def fC_3 : List (List (ℕ × ℕ)) := [[(3, 1), (47, 1)], [(2, 1), (5, 3)], [(5, 1), (47, 1)], [(2, 2), (13, 2)], [(7, 1), (47, 1)], [(2, 1), (3, 4)], [(3, 1), (53, 1)], [(2, 3), (7, 2)], [(3, 2), (17, 1)], [(2, 1), (7, 1), (23, 1)], [(7, 1), (53, 1)], [(2, 2), (5, 1), (11, 1)], [(3, 1), (59, 1)], [(2, 1), (13, 1), (19, 1)], [(3, 3), (5, 1)], [(2, 7)]]
private theorem checkC_3 : checkBlk 48 fC_3 = true := by rfl
private def fC_4 : List (List (ℕ × ℕ)) := [[(5, 1), (61, 1)], [(2, 1), (5, 1), (29, 1)], [(7, 1), (61, 1)], [(2, 2), (5, 1), (13, 1)], [(3, 1), (67, 1)], [(2, 1), (5, 1), (31, 1)], [(5, 1), (67, 1)], [(2, 3), (3, 3)], [(3, 1), (71, 1)], [(2, 1), (7, 1), (31, 1)], [(3, 2), (23, 1)], [(2, 2), (7, 1), (13, 1)], [(5, 1), (7, 2)], [(2, 1), (11, 1), (29, 1)], [(7, 1), (73, 1)], [(2, 4), (5, 2)]]
private theorem checkC_4 : checkBlk 64 fC_4 = true := by rfl
private def fC_5 : List (List (ℕ × ℕ)) := [[(3, 3), (7, 1)], [(2, 1), (5, 1), (37, 1)], [(5, 1), (79, 1)], [(2, 2), (5, 1), (17, 1)], [(3, 1), (83, 1)], [(2, 1), (7, 1), (37, 1)], [(5, 1), (83, 1)], [(2, 3), (5, 1), (7, 1)], [(7, 1), (83, 1)], [(2, 1), (5, 1), (41, 1)], [(3, 1), (89, 1)], [(2, 2), (5, 1), (19, 1)], [(3, 2), (29, 1)], [(2, 1), (5, 1), (43, 1)], [(7, 1), (89, 1)], [(2, 5), (3, 2)]]
private theorem checkC_5 : checkBlk 80 fC_5 = true := by rfl
private def fC_6 : List (List (ℕ × ℕ)) := [[(19, 1), (79, 1)], [(2, 1), (7, 1), (43, 1)], [(3, 2), (31, 1)], [(2, 2), (5, 3)], [(5, 1), (97, 1)], [(2, 1), (3, 1), (7, 1), (11, 1)], [(3, 1), (101, 1)], [(2, 3), (13, 2)], [(3, 2), (5, 2)], [(2, 1), (7, 1), (47, 1)], [(5, 1), (103, 1)], [(2, 2), (3, 4)], [(3, 1), (107, 1)], [(2, 1), (5, 2), (7, 1)], [(3, 1), (7, 1), (11, 1)], [(2, 4), (7, 2)]]
private theorem checkC_6 : checkBlk 96 fC_6 = true := by rfl
private def fC_7 : List (List (ℕ × ℕ)) := [[(5, 1), (109, 1)], [(2, 1), (5, 1), (53, 1)], [(3, 1), (113, 1)], [(2, 2), (7, 1), (23, 1)], [(3, 3), (11, 1)], [(2, 1), (7, 1), (53, 1)], [(7, 2), (11, 1)], [(2, 3), (5, 1), (11, 1)], [(11, 3)], [(2, 1), (19, 1), (43, 1)], [(11, 1), (113, 1)], [(2, 2), (13, 1), (19, 1)], [(5, 4)], [(2, 1), (3, 1), (5, 1), (17, 1)], [(3, 1), (5, 1), (17, 1)], [(2, 8)]]
private theorem checkC_7 : checkBlk 112 fC_7 = true := by rfl
private def fC_8 : List (List (ℕ × ℕ)) := [[(3, 1), (7, 1), (13, 1)], [(2, 1), (5, 1), (61, 1)], [(5, 1), (127, 1)], [(2, 2), (5, 1), (29, 1)], [(3, 1), (131, 1)], [(2, 1), (7, 1), (61, 1)], [(3, 3), (13, 1)], [(2, 3), (5, 1), (13, 1)], [(7, 1), (131, 1)], [(2, 1), (3, 1), (5, 1), (19, 1)], [(3, 1), (137, 1)], [(2, 2), (5, 1), (31, 1)], [(3, 1), (5, 1), (19, 1)], [(2, 1), (5, 1), (67, 1)], [(3, 1), (11, 2)], [(2, 4), (3, 3)]]
private theorem checkC_8 : checkBlk 128 fC_8 = true := by rfl
private def fC_9 : List (List (ℕ × ℕ)) := [[(5, 1), (7, 1), (11, 1)], [(2, 1), (7, 1), (67, 1)], [(3, 2), (47, 1)], [(2, 2), (7, 1), (31, 1)], [(11, 1), (139, 1)], [(2, 1), (5, 2), (11, 1)], [(3, 1), (149, 1)], [(2, 3), (7, 1), (13, 1)], [(3, 1), (151, 1)], [(2, 1), (5, 1), (7, 2)], [(5, 1), (151, 1)], [(2, 2), (11, 1), (29, 1)], [(7, 1), (151, 1)], [(2, 1), (7, 1), (73, 1)], [(3, 1), (157, 1)], [(2, 5), (5, 2)]]
private theorem checkC_9 : checkBlk 144 fC_9 = true := by rfl
private def fC_10 : List (List (ℕ × ℕ)) := [[(5, 1), (157, 1)], [(2, 1), (3, 5)], [(7, 1), (157, 1)], [(2, 2), (5, 1), (37, 1)], [(3, 1), (7, 1), (17, 1)], [(2, 1), (5, 1), (79, 1)], [(5, 1), (7, 1), (13, 1)], [(2, 3), (5, 1), (17, 1)], [(3, 1), (5, 1), (23, 1)], [(2, 1), (5, 2), (13, 1)], [(3, 3), (17, 1)], [(2, 2), (7, 1), (37, 1)], [(7, 1), (167, 1)], [(2, 1), (5, 1), (83, 1)], [(3, 1), (5, 3)], [(2, 4), (5, 1), (7, 1)]]
private theorem checkC_10 : checkBlk 160 fC_10 = true := by rfl
private def fC_11 : List (List (ℕ × ℕ)) := [[(5, 1), (173, 1)], [(2, 1), (7, 1), (83, 1)], [(7, 1), (173, 1)], [(2, 2), (5, 1), (41, 1)], [(3, 1), (179, 1)], [(2, 1), (13, 1), (79, 1)], [(3, 1), (7, 1), (19, 1)], [(2, 3), (5, 1), (19, 1)], [(5, 1), (181, 1)], [(2, 1), (5, 1), (89, 1)], [(7, 1), (11, 2)], [(2, 2), (5, 1), (43, 1)], [(3, 4), (5, 1)], [(2, 1), (7, 1), (89, 1)], [(11, 1), (181, 1)], [(2, 6), (3, 2)]]
private theorem checkC_11 : checkBlk 176 fC_11 = true := by rfl
private def fC_12 : List (List (ℕ × ℕ)) := [[(3, 1), (191, 1)], [(2, 1), (19, 1), (79, 1)], [(3, 1), (13, 2)], [(2, 2), (7, 1), (43, 1)], [(5, 1), (193, 1)], [(2, 1), (3, 1), (5, 1), (29, 1)], [(3, 1), (197, 1)], [(2, 3), (5, 3)], [(3, 1), (199, 1)]]
private theorem checkC_12 : checkBlk 192 fC_12 = true := by rfl

end OEIS_A268597_H1

theorem OMA.solution : OMA.R_oeis_a268597_R1.H1 := by
  intro n hn
  by_cases h_0_12 : n ≤ 111
  · by_cases h_0_6 : n ≤ 63
    · by_cases h_0_3 : n ≤ 31
      · by_cases h_0_1 : n ≤ 15
        · have hlen : n - 0 < OEIS_A268597_H1.fC_0.length := by
            change n - 0 < 16; omega
          have hchk := OEIS_A268597_H1.checkBlk_sound 0 _ OEIS_A268597_H1.checkC_0 (n - 0) hlen
          rw [show 0 + (n - 0) = n by omega] at hchk
          exact OEIS_A268597_H1.checkWit_sound hchk
        · have hlen : n - 16 < OEIS_A268597_H1.fC_1.length := by
            change n - 16 < 16; omega
          have hchk := OEIS_A268597_H1.checkBlk_sound 16 _ OEIS_A268597_H1.checkC_1 (n - 16) hlen
          rw [show 16 + (n - 16) = n by omega] at hchk
          exact OEIS_A268597_H1.checkWit_sound hchk
      · by_cases h_2_3 : n ≤ 47
        · have hlen : n - 32 < OEIS_A268597_H1.fC_2.length := by
            change n - 32 < 16; omega
          have hchk := OEIS_A268597_H1.checkBlk_sound 32 _ OEIS_A268597_H1.checkC_2 (n - 32) hlen
          rw [show 32 + (n - 32) = n by omega] at hchk
          exact OEIS_A268597_H1.checkWit_sound hchk
        · have hlen : n - 48 < OEIS_A268597_H1.fC_3.length := by
            change n - 48 < 16; omega
          have hchk := OEIS_A268597_H1.checkBlk_sound 48 _ OEIS_A268597_H1.checkC_3 (n - 48) hlen
          rw [show 48 + (n - 48) = n by omega] at hchk
          exact OEIS_A268597_H1.checkWit_sound hchk
    · by_cases h_4_6 : n ≤ 95
      · by_cases h_4_5 : n ≤ 79
        · have hlen : n - 64 < OEIS_A268597_H1.fC_4.length := by
            change n - 64 < 16; omega
          have hchk := OEIS_A268597_H1.checkBlk_sound 64 _ OEIS_A268597_H1.checkC_4 (n - 64) hlen
          rw [show 64 + (n - 64) = n by omega] at hchk
          exact OEIS_A268597_H1.checkWit_sound hchk
        · have hlen : n - 80 < OEIS_A268597_H1.fC_5.length := by
            change n - 80 < 16; omega
          have hchk := OEIS_A268597_H1.checkBlk_sound 80 _ OEIS_A268597_H1.checkC_5 (n - 80) hlen
          rw [show 80 + (n - 80) = n by omega] at hchk
          exact OEIS_A268597_H1.checkWit_sound hchk
      · have hlen : n - 96 < OEIS_A268597_H1.fC_6.length := by
          change n - 96 < 16; omega
        have hchk := OEIS_A268597_H1.checkBlk_sound 96 _ OEIS_A268597_H1.checkC_6 (n - 96) hlen
        rw [show 96 + (n - 96) = n by omega] at hchk
        exact OEIS_A268597_H1.checkWit_sound hchk
  · by_cases h_7_12 : n ≤ 159
    · by_cases h_7_9 : n ≤ 143
      · by_cases h_7_8 : n ≤ 127
        · have hlen : n - 112 < OEIS_A268597_H1.fC_7.length := by
            change n - 112 < 16; omega
          have hchk := OEIS_A268597_H1.checkBlk_sound 112 _ OEIS_A268597_H1.checkC_7 (n - 112) hlen
          rw [show 112 + (n - 112) = n by omega] at hchk
          exact OEIS_A268597_H1.checkWit_sound hchk
        · have hlen : n - 128 < OEIS_A268597_H1.fC_8.length := by
            change n - 128 < 16; omega
          have hchk := OEIS_A268597_H1.checkBlk_sound 128 _ OEIS_A268597_H1.checkC_8 (n - 128) hlen
          rw [show 128 + (n - 128) = n by omega] at hchk
          exact OEIS_A268597_H1.checkWit_sound hchk
      · have hlen : n - 144 < OEIS_A268597_H1.fC_9.length := by
          change n - 144 < 16; omega
        have hchk := OEIS_A268597_H1.checkBlk_sound 144 _ OEIS_A268597_H1.checkC_9 (n - 144) hlen
        rw [show 144 + (n - 144) = n by omega] at hchk
        exact OEIS_A268597_H1.checkWit_sound hchk
    · by_cases h_10_12 : n ≤ 191
      · by_cases h_10_11 : n ≤ 175
        · have hlen : n - 160 < OEIS_A268597_H1.fC_10.length := by
            change n - 160 < 16; omega
          have hchk := OEIS_A268597_H1.checkBlk_sound 160 _ OEIS_A268597_H1.checkC_10 (n - 160) hlen
          rw [show 160 + (n - 160) = n by omega] at hchk
          exact OEIS_A268597_H1.checkWit_sound hchk
        · have hlen : n - 176 < OEIS_A268597_H1.fC_11.length := by
            change n - 176 < 16; omega
          have hchk := OEIS_A268597_H1.checkBlk_sound 176 _ OEIS_A268597_H1.checkC_11 (n - 176) hlen
          rw [show 176 + (n - 176) = n by omega] at hchk
          exact OEIS_A268597_H1.checkWit_sound hchk
      · have hlen : n - 192 < OEIS_A268597_H1.fC_12.length := by
          change n - 192 < 9; omega
        have hchk := OEIS_A268597_H1.checkBlk_sound 192 _ OEIS_A268597_H1.checkC_12 (n - 192) hlen
        rw [show 192 + (n - 192) = n by omega] at hchk
        exact OEIS_A268597_H1.checkWit_sound hchk
