import OMAReductions.R_oeis_a236138_R1

/-!
# Proof of oeis-a236138.R1.H1

For every n from 74 to 500 we give an explicit k. The resulting p is one of the primes
11, 31, 67, 179, 197, and for each of these the two extra numbers are prime. The needed values of
the prime sequence are pinned down by counting primes in short blocks.
-/

namespace OMA.P_oeis_a236138_R1_H1

open OMA.S_oeis_a236138

private theorem step {a b ca cb : ℕ} (ha : Nat.count Nat.Prime a = ca)
    (hb : Nat.count (fun k => Nat.Prime (a + k)) b = cb) :
    Nat.count Nat.Prime (a + b) = ca + cb := by
  rw [Nat.count_add, ha, hb]

private theorem prime_iff_small {n : ℕ} (hn : n < 1225) :
    n.Prime ↔ (2 ≤ n ∧ ∀ m < 35, 2 ≤ m → m * m ≤ n → ¬ m ∣ n) := by
  rw [Nat.prime_def_le_sqrt]
  constructor
  · rintro ⟨h2, h⟩
    exact ⟨h2, fun m _ hm hmm => h m hm (Nat.le_sqrt.mpr hmm)⟩
  · rintro ⟨h2, h⟩
    refine ⟨h2, fun m hm hms => h m ?_ hm (Nat.le_sqrt.mp hms)⟩
    have : Nat.sqrt n < 35 := Nat.sqrt_lt.mpr (by omega)
    omega

private theorem chunk {a b c : ℕ} (hab : a + b ≤ 1225)
    (h : Nat.count (fun k => 2 ≤ a + k ∧ ∀ m < 35, 2 ≤ m → m * m ≤ a + k → ¬ m ∣ a + k) b = c) :
    Nat.count (fun k => Nat.Prime (a + k)) b = c := by
  rw [← h, Nat.count_eq_card_filter_range, Nat.count_eq_card_filter_range]
  congr 1
  apply Finset.filter_congr
  intro x hx
  rw [Finset.mem_range] at hx
  exact prime_iff_small (by omega)

private theorem nth_of {n c : ℕ} (hp : n.Prime) (hc : Nat.count Nat.Prime n = c) :
    Nat.nth Nat.Prime c = n := by
  rw [← hc]
  exact Nat.nth_count hp

private theorem c11 : Nat.count Nat.Prime 11 = 4 :=
  step (a := 0) (b := 11) (ca := 0) (cb := 4) (Nat.count_zero _) (chunk (by norm_num) (by decide +kernel))

private theorem c29 : Nat.count Nat.Prime 29 = 9 :=
  step (a := 11) (b := 18) (ca := 4) (cb := 5) c11 (chunk (by norm_num) (by decide +kernel))

private theorem c47 : Nat.count Nat.Prime 47 = 14 :=
  step (a := 29) (b := 18) (ca := 9) (cb := 5) c29 (chunk (by norm_num) (by decide +kernel))

private theorem c113 : Nat.count Nat.Prime 113 = 29 :=
  step (a := 47) (b := 66) (ca := 14) (cb := 15) c47 (chunk (by norm_num) (by decide +kernel))

private theorem c137 : Nat.count Nat.Prime 137 = 32 :=
  step (a := 113) (b := 24) (ca := 29) (cb := 3) c113 (chunk (by norm_num) (by decide +kernel))

private theorem c287 : Nat.count Nat.Prime 287 = 61 :=
  step (a := 137) (b := 150) (ca := 32) (cb := 29) c137 (chunk (by norm_num) (by decide +kernel))

private theorem c317 : Nat.count Nat.Prime 317 = 65 :=
  step (a := 287) (b := 30) (ca := 61) (cb := 4) c287 (chunk (by norm_num) (by decide +kernel))

private theorem c461 : Nat.count Nat.Prime 461 = 88 :=
  step (a := 317) (b := 144) (ca := 65) (cb := 23) c317 (chunk (by norm_num) (by decide +kernel))

private theorem c521 : Nat.count Nat.Prime 521 = 97 :=
  step (a := 461) (b := 60) (ca := 88) (cb := 9) c461 (chunk (by norm_num) (by decide +kernel))

private theorem c611 : Nat.count Nat.Prime 611 = 111 :=
  step (a := 521) (b := 90) (ca := 97) (cb := 14) c521 (chunk (by norm_num) (by decide +kernel))

private theorem c761 : Nat.count Nat.Prime 761 = 134 :=
  step (a := 611) (b := 150) (ca := 111) (cb := 23) c611 (chunk (by norm_num) (by decide +kernel))

private theorem c911 : Nat.count Nat.Prime 911 = 155 :=
  step (a := 761) (b := 150) (ca := 134) (cb := 21) c761 (chunk (by norm_num) (by decide +kernel))

private theorem c1061 : Nat.count Nat.Prime 1061 = 177 :=
  step (a := 911) (b := 150) (ca := 155) (cb := 22) c911 (chunk (by norm_num) (by decide +kernel))

private theorem c1193 : Nat.count Nat.Prime 1193 = 195 :=
  step (a := 1061) (b := 132) (ca := 177) (cb := 18) c1061 (chunk (by norm_num) (by decide +kernel))

private theorem pr5 : pr 5 = 11 := nth_of (n := 11) (c := 4) (by norm_num) c11

private theorem pr10 : pr 10 = 29 := nth_of (n := 29) (c := 9) (by norm_num) c29

private theorem pr15 : pr 15 = 47 := nth_of (n := 47) (c := 14) (by norm_num) c47

private theorem pr30 : pr 30 = 113 := nth_of (n := 113) (c := 29) (by norm_num) c113

private theorem pr33 : pr 33 = 137 := nth_of (n := 137) (c := 32) (by norm_num) c137

private theorem pr66 : pr 66 = 317 := nth_of (n := 317) (c := 65) (by norm_num) c317

private theorem pr89 : pr 89 = 461 := nth_of (n := 461) (c := 88) (by norm_num) c461

private theorem pr98 : pr 98 = 521 := nth_of (n := 521) (c := 97) (by norm_num) c521

private theorem pr178 : pr 178 = 1061 := nth_of (n := 1061) (c := 177) (by norm_num) c1061

private theorem pr196 : pr 196 = 1193 := nth_of (n := 1193) (c := 195) (by norm_num) c1193

private theorem g11 : (11 : ℕ).Prime ∧ (pr (11 - 1) - (11 - 1)).Prime ∧
    (pr (11 - 1) - 2 * pr ((11 - 1) / 2)).Prime := by
  refine ⟨by norm_num, ?_, ?_⟩
  · rw [show (11 : ℕ) - 1 = 10 from rfl, pr10]
    norm_num
  · rw [show (11 : ℕ) - 1 = 10 from rfl, show (10 : ℕ) / 2 = 5 from rfl, pr10, pr5]
    norm_num

private theorem g31 : (31 : ℕ).Prime ∧ (pr (31 - 1) - (31 - 1)).Prime ∧
    (pr (31 - 1) - 2 * pr ((31 - 1) / 2)).Prime := by
  refine ⟨by norm_num, ?_, ?_⟩
  · rw [show (31 : ℕ) - 1 = 30 from rfl, pr30]
    norm_num
  · rw [show (31 : ℕ) - 1 = 30 from rfl, show (30 : ℕ) / 2 = 15 from rfl, pr30, pr15]
    norm_num

private theorem g67 : (67 : ℕ).Prime ∧ (pr (67 - 1) - (67 - 1)).Prime ∧
    (pr (67 - 1) - 2 * pr ((67 - 1) / 2)).Prime := by
  refine ⟨by norm_num, ?_, ?_⟩
  · rw [show (67 : ℕ) - 1 = 66 from rfl, pr66]
    norm_num
  · rw [show (67 : ℕ) - 1 = 66 from rfl, show (66 : ℕ) / 2 = 33 from rfl, pr66, pr33]
    norm_num

private theorem g179 : (179 : ℕ).Prime ∧ (pr (179 - 1) - (179 - 1)).Prime ∧
    (pr (179 - 1) - 2 * pr ((179 - 1) / 2)).Prime := by
  refine ⟨by norm_num, ?_, ?_⟩
  · rw [show (179 : ℕ) - 1 = 178 from rfl, pr178]
    norm_num
  · rw [show (179 : ℕ) - 1 = 178 from rfl, show (178 : ℕ) / 2 = 89 from rfl, pr178, pr89]
    norm_num

private theorem g197 : (197 : ℕ).Prime ∧ (pr (197 - 1) - (197 - 1)).Prime ∧
    (pr (197 - 1) - 2 * pr ((197 - 1) / 2)).Prime := by
  refine ⟨by norm_num, ?_, ?_⟩
  · rw [show (197 : ℕ) - 1 = 196 from rfl, pr196]
    norm_num
  · rw [show (197 : ℕ) - 1 = 196 from rfl, show (196 : ℕ) / 2 = 98 from rfl, pr196, pr98]
    norm_num

private theorem wit {n k p : ℕ} (hk : 0 < k) (hkn : k < n)
    (he : 3 * (p + 1) = 3 * Nat.totient k + Nat.totient (n - k))
    (hg : p.Prime ∧ (pr (p - 1) - (p - 1)).Prime ∧ (pr (p - 1) - 2 * pr ((p - 1) / 2)).Prime) :
    ∃ k p : ℕ, 0 < k ∧ k < n ∧ 3 * (p + 1) = 3 * Nat.totient k + Nat.totient (n - k) ∧
      p.Prime ∧ (pr (p - 1) - (p - 1)).Prime ∧ (pr (p - 1) - 2 * pr ((p - 1) / 2)).Prime :=
  ⟨k, p, hk, hkn, he, hg⟩

end OMA.P_oeis_a236138_R1_H1

open OMA.P_oeis_a236138_R1_H1 in
set_option maxHeartbeats 4000000 in
set_option maxRecDepth 100000 in
theorem OMA.solution : OMA.R_oeis_a236138_R1.H1 := by
  intro n h1 h2
  interval_cases n
  · exact wit (k := 13) (by norm_num) (by norm_num) (by decide +kernel) g31
  · exact wit (k := 5) (by norm_num) (by norm_num) (by decide +kernel) g11
  · exact wit (k := 27) (by norm_num) (by norm_num) (by decide +kernel) g31
  · exact wit (k := 5) (by norm_num) (by norm_num) (by decide +kernel) g11
  · exact wit (k := 8) (by norm_num) (by norm_num) (by decide +kernel) g11
  · exact wit (k := 58) (by norm_num) (by norm_num) (by decide +kernel) g31
  · exact wit (k := 8) (by norm_num) (by norm_num) (by decide +kernel) g11
  · exact wit (k := 38) (by norm_num) (by norm_num) (by decide +kernel) g31
  · exact wit (k := 10) (by norm_num) (by norm_num) (by decide +kernel) g11
  · exact wit (k := 5) (by norm_num) (by norm_num) (by decide +kernel) g11
  · exact wit (k := 12) (by norm_num) (by norm_num) (by decide +kernel) g11
  · exact wit (k := 23) (by norm_num) (by norm_num) (by decide +kernel) g31
  · exact wit (k := 8) (by norm_num) (by norm_num) (by decide +kernel) g11
  · exact wit (k := 26) (by norm_num) (by norm_num) (by decide +kernel) g31
  · exact wit (k := 10) (by norm_num) (by norm_num) (by decide +kernel) g11
  · exact wit (k := 5) (by norm_num) (by norm_num) (by decide +kernel) g11
  · exact wit (k := 12) (by norm_num) (by norm_num) (by decide +kernel) g11
  · exact wit (k := 35) (by norm_num) (by norm_num) (by decide +kernel) g31
  · exact wit (k := 8) (by norm_num) (by norm_num) (by decide +kernel) g11
  · exact wit (k := 14) (by norm_num) (by norm_num) (by decide +kernel) g31
  · exact wit (k := 10) (by norm_num) (by norm_num) (by decide +kernel) g11
  · exact wit (k := 5) (by norm_num) (by norm_num) (by decide +kernel) g11
  · exact wit (k := 12) (by norm_num) (by norm_num) (by decide +kernel) g11
  · exact wit (k := 18) (by norm_num) (by norm_num) (by decide +kernel) g31
  · exact wit (k := 8) (by norm_num) (by norm_num) (by decide +kernel) g11
  · exact wit (k := 25) (by norm_num) (by norm_num) (by decide +kernel) g31
  · exact wit (k := 10) (by norm_num) (by norm_num) (by decide +kernel) g11
  · exact wit (k := 25) (by norm_num) (by norm_num) (by decide +kernel) g31
  · exact wit (k := 12) (by norm_num) (by norm_num) (by decide +kernel) g11
  · exact wit (k := 26) (by norm_num) (by norm_num) (by decide +kernel) g31
  · exact wit (k := 52) (by norm_num) (by norm_num) (by decide +kernel) g31
  · exact wit (k := 19) (by norm_num) (by norm_num) (by decide +kernel) g31
  · exact wit (k := 13) (by norm_num) (by norm_num) (by decide +kernel) g31
  · exact wit (k := 16) (by norm_num) (by norm_num) (by decide +kernel) g31
  · exact wit (k := 46) (by norm_num) (by norm_num) (by decide +kernel) g31
  · exact wit (k := 33) (by norm_num) (by norm_num) (by decide +kernel) g31
  · exact wit (k := 15) (by norm_num) (by norm_num) (by decide +kernel) g31
  · exact wit (k := 16) (by norm_num) (by norm_num) (by decide +kernel) g31
  · exact wit (k := 13) (by norm_num) (by norm_num) (by decide +kernel) g31
  · exact wit (k := 27) (by norm_num) (by norm_num) (by decide +kernel) g31
  · exact wit (k := 21) (by norm_num) (by norm_num) (by decide +kernel) g31
  · exact wit (k := 20) (by norm_num) (by norm_num) (by decide +kernel) g31
  · exact wit (k := 77) (by norm_num) (by norm_num) (by decide +kernel) g67
  · exact wit (k := 19) (by norm_num) (by norm_num) (by decide +kernel) g31
  · exact wit (k := 44) (by norm_num) (by norm_num) (by decide +kernel) g31
  · exact wit (k := 24) (by norm_num) (by norm_num) (by decide +kernel) g31
  · exact wit (k := 21) (by norm_num) (by norm_num) (by decide +kernel) g31
  · exact wit (k := 17) (by norm_num) (by norm_num) (by decide +kernel) g31
  · exact wit (k := 17) (by norm_num) (by norm_num) (by decide +kernel) g31
  · exact wit (k := 39) (by norm_num) (by norm_num) (by decide +kernel) g31
  · exact wit (k := 38) (by norm_num) (by norm_num) (by decide +kernel) g31
  · exact wit (k := 26) (by norm_num) (by norm_num) (by decide +kernel) g31
  · exact wit (k := 15) (by norm_num) (by norm_num) (by decide +kernel) g31
  · exact wit (k := 16) (by norm_num) (by norm_num) (by decide +kernel) g31
  · exact wit (k := 56) (by norm_num) (by norm_num) (by decide +kernel) g31
  · exact wit (k := 17) (by norm_num) (by norm_num) (by decide +kernel) g31
  · exact wit (k := 52) (by norm_num) (by norm_num) (by decide +kernel) g31
  · exact wit (k := 20) (by norm_num) (by norm_num) (by decide +kernel) g31
  · exact wit (k := 15) (by norm_num) (by norm_num) (by decide +kernel) g31
  · exact wit (k := 16) (by norm_num) (by norm_num) (by decide +kernel) g31
  · exact wit (k := 5) (by norm_num) (by norm_num) (by decide +kernel) g31
  · exact wit (k := 13) (by norm_num) (by norm_num) (by decide +kernel) g31
  · exact wit (k := 32) (by norm_num) (by norm_num) (by decide +kernel) g31
  · exact wit (k := 8) (by norm_num) (by norm_num) (by decide +kernel) g31
  · exact wit (k := 34) (by norm_num) (by norm_num) (by decide +kernel) g31
  · exact wit (k := 10) (by norm_num) (by norm_num) (by decide +kernel) g31
  · exact wit (k := 54) (by norm_num) (by norm_num) (by decide +kernel) g31
  · exact wit (k := 12) (by norm_num) (by norm_num) (by decide +kernel) g31
  · exact wit (k := 52) (by norm_num) (by norm_num) (by decide +kernel) g31
  · exact wit (k := 21) (by norm_num) (by norm_num) (by decide +kernel) g31
  · exact wit (k := 32) (by norm_num) (by norm_num) (by decide +kernel) g31
  · exact wit (k := 11) (by norm_num) (by norm_num) (by decide +kernel) g31
  · exact wit (k := 34) (by norm_num) (by norm_num) (by decide +kernel) g31
  · exact wit (k := 17) (by norm_num) (by norm_num) (by decide +kernel) g31
  · exact wit (k := 26) (by norm_num) (by norm_num) (by decide +kernel) g31
  · exact wit (k := 77) (by norm_num) (by norm_num) (by decide +kernel) g67
  · exact wit (k := 15) (by norm_num) (by norm_num) (by decide +kernel) g31
  · exact wit (k := 16) (by norm_num) (by norm_num) (by decide +kernel) g31
  · exact wit (k := 5) (by norm_num) (by norm_num) (by decide +kernel) g31
  · exact wit (k := 48) (by norm_num) (by norm_num) (by decide +kernel) g31
  · exact wit (k := 70) (by norm_num) (by norm_num) (by decide +kernel) g31
  · exact wit (k := 8) (by norm_num) (by norm_num) (by decide +kernel) g31
  · exact wit (k := 22) (by norm_num) (by norm_num) (by decide +kernel) g31
  · exact wit (k := 10) (by norm_num) (by norm_num) (by decide +kernel) g31
  · exact wit (k := 36) (by norm_num) (by norm_num) (by decide +kernel) g31
  · exact wit (k := 12) (by norm_num) (by norm_num) (by decide +kernel) g31
  · exact wit (k := 36) (by norm_num) (by norm_num) (by decide +kernel) g31
  · exact wit (k := 15) (by norm_num) (by norm_num) (by decide +kernel) g31
  · exact wit (k := 16) (by norm_num) (by norm_num) (by decide +kernel) g31
  · exact wit (k := 15) (by norm_num) (by norm_num) (by decide +kernel) g31
  · exact wit (k := 16) (by norm_num) (by norm_num) (by decide +kernel) g31
  · exact wit (k := 7) (by norm_num) (by norm_num) (by decide +kernel) g31
  · exact wit (k := 20) (by norm_num) (by norm_num) (by decide +kernel) g31
  · exact wit (k := 9) (by norm_num) (by norm_num) (by decide +kernel) g31
  · exact wit (k := 16) (by norm_num) (by norm_num) (by decide +kernel) g31
  · exact wit (k := 99) (by norm_num) (by norm_num) (by decide +kernel) g67
  · exact wit (k := 24) (by norm_num) (by norm_num) (by decide +kernel) g31
  · exact wit (k := 74) (by norm_num) (by norm_num) (by decide +kernel) g67
  · exact wit (k := 14) (by norm_num) (by norm_num) (by decide +kernel) g31
  · exact wit (k := 17) (by norm_num) (by norm_num) (by decide +kernel) g31
  · exact wit (k := 34) (by norm_num) (by norm_num) (by decide +kernel) g31
  · exact wit (k := 21) (by norm_num) (by norm_num) (by decide +kernel) g31
  · exact wit (k := 18) (by norm_num) (by norm_num) (by decide +kernel) g31
  · exact wit (k := 5) (by norm_num) (by norm_num) (by decide +kernel) g31
  · exact wit (k := 30) (by norm_num) (by norm_num) (by decide +kernel) g31
  · exact wit (k := 81) (by norm_num) (by norm_num) (by decide +kernel) g67
  · exact wit (k := 8) (by norm_num) (by norm_num) (by decide +kernel) g31
  · exact wit (k := 47) (by norm_num) (by norm_num) (by decide +kernel) g67
  · exact wit (k := 10) (by norm_num) (by norm_num) (by decide +kernel) g31
  · exact wit (k := 53) (by norm_num) (by norm_num) (by decide +kernel) g67
  · exact wit (k := 12) (by norm_num) (by norm_num) (by decide +kernel) g31
  · exact wit (k := 17) (by norm_num) (by norm_num) (by decide +kernel) g31
  · exact wit (k := 17) (by norm_num) (by norm_num) (by decide +kernel) g67
  · exact wit (k := 65) (by norm_num) (by norm_num) (by decide +kernel) g67
  · exact wit (k := 32) (by norm_num) (by norm_num) (by decide +kernel) g31
  · exact wit (k := 32) (by norm_num) (by norm_num) (by decide +kernel) g67
  · exact wit (k := 34) (by norm_num) (by norm_num) (by decide +kernel) g31
  · exact wit (k := 34) (by norm_num) (by norm_num) (by decide +kernel) g67
  · exact wit (k := 48) (by norm_num) (by norm_num) (by decide +kernel) g31
  · exact wit (k := 53) (by norm_num) (by norm_num) (by decide +kernel) g67
  · exact wit (k := 122) (by norm_num) (by norm_num) (by decide +kernel) g67
  · exact wit (k := 76) (by norm_num) (by norm_num) (by decide +kernel) g67
  · exact wit (k := 40) (by norm_num) (by norm_num) (by decide +kernel) g31
  · exact wit (k := 15) (by norm_num) (by norm_num) (by decide +kernel) g31
  · exact wit (k := 16) (by norm_num) (by norm_num) (by decide +kernel) g31
  · exact wit (k := 13) (by norm_num) (by norm_num) (by decide +kernel) g31
  · exact wit (k := 32) (by norm_num) (by norm_num) (by decide +kernel) g31
  · exact wit (k := 5) (by norm_num) (by norm_num) (by decide +kernel) g31
  · exact wit (k := 20) (by norm_num) (by norm_num) (by decide +kernel) g31
  · exact wit (k := 4) (by norm_num) (by norm_num) (by decide +kernel) g67
  · exact wit (k := 8) (by norm_num) (by norm_num) (by decide +kernel) g31
  · exact wit (k := 15) (by norm_num) (by norm_num) (by decide +kernel) g31
  · exact wit (k := 10) (by norm_num) (by norm_num) (by decide +kernel) g31
  · exact wit (k := 21) (by norm_num) (by norm_num) (by decide +kernel) g31
  · exact wit (k := 12) (by norm_num) (by norm_num) (by decide +kernel) g31
  · exact wit (k := 40) (by norm_num) (by norm_num) (by decide +kernel) g67
  · exact wit (k := 20) (by norm_num) (by norm_num) (by decide +kernel) g31
  · exact wit (k := 13) (by norm_num) (by norm_num) (by decide +kernel) g31
  · exact wit (k := 26) (by norm_num) (by norm_num) (by decide +kernel) g31
  · exact wit (k := 41) (by norm_num) (by norm_num) (by decide +kernel) g67
  · exact wit (k := 24) (by norm_num) (by norm_num) (by decide +kernel) g31
  · exact wit (k := 69) (by norm_num) (by norm_num) (by decide +kernel) g67
  · exact wit (k := 48) (by norm_num) (by norm_num) (by decide +kernel) g31
  · exact wit (k := 48) (by norm_num) (by norm_num) (by decide +kernel) g67
  · exact wit (k := 33) (by norm_num) (by norm_num) (by decide +kernel) g67
  · exact wit (k := 21) (by norm_num) (by norm_num) (by decide +kernel) g31
  · exact wit (k := 30) (by norm_num) (by norm_num) (by decide +kernel) g31
  · exact wit (k := 53) (by norm_num) (by norm_num) (by decide +kernel) g67
  · exact wit (k := 36) (by norm_num) (by norm_num) (by decide +kernel) g31
  · exact wit (k := 126) (by norm_num) (by norm_num) (by decide +kernel) g67
  · exact wit (k := 26) (by norm_num) (by norm_num) (by decide +kernel) g31
  · exact wit (k := 16) (by norm_num) (by norm_num) (by decide +kernel) g67
  · exact wit (k := 28) (by norm_num) (by norm_num) (by decide +kernel) g31
  · exact wit (k := 17) (by norm_num) (by norm_num) (by decide +kernel) g31
  · exact wit (k := 42) (by norm_num) (by norm_num) (by decide +kernel) g31
  · exact wit (k := 8) (by norm_num) (by norm_num) (by decide +kernel) g67
  · exact wit (k := 116) (by norm_num) (by norm_num) (by decide +kernel) g67
  · exact wit (k := 15) (by norm_num) (by norm_num) (by decide +kernel) g31
  · exact wit (k := 16) (by norm_num) (by norm_num) (by decide +kernel) g31
  · exact wit (k := 12) (by norm_num) (by norm_num) (by decide +kernel) g67
  · exact wit (k := 36) (by norm_num) (by norm_num) (by decide +kernel) g31
  · exact wit (k := 50) (by norm_num) (by norm_num) (by decide +kernel) g67
  · exact wit (k := 20) (by norm_num) (by norm_num) (by decide +kernel) g31
  · exact wit (k := 15) (by norm_num) (by norm_num) (by decide +kernel) g31
  · exact wit (k := 16) (by norm_num) (by norm_num) (by decide +kernel) g31
  · exact wit (k := 30) (by norm_num) (by norm_num) (by decide +kernel) g67
  · exact wit (k := 24) (by norm_num) (by norm_num) (by decide +kernel) g31
  · exact wit (k := 24) (by norm_num) (by norm_num) (by decide +kernel) g67
  · exact wit (k := 20) (by norm_num) (by norm_num) (by decide +kernel) g31
  · exact wit (k := 15) (by norm_num) (by norm_num) (by decide +kernel) g31
  · exact wit (k := 16) (by norm_num) (by norm_num) (by decide +kernel) g31
  · exact wit (k := 37) (by norm_num) (by norm_num) (by decide +kernel) g67
  · exact wit (k := 24) (by norm_num) (by norm_num) (by decide +kernel) g31
  · exact wit (k := 30) (by norm_num) (by norm_num) (by decide +kernel) g67
  · exact wit (k := 20) (by norm_num) (by norm_num) (by decide +kernel) g31
  · exact wit (k := 15) (by norm_num) (by norm_num) (by decide +kernel) g31
  · exact wit (k := 16) (by norm_num) (by norm_num) (by decide +kernel) g31
  · exact wit (k := 36) (by norm_num) (by norm_num) (by decide +kernel) g67
  · exact wit (k := 24) (by norm_num) (by norm_num) (by decide +kernel) g31
  · exact wit (k := 52) (by norm_num) (by norm_num) (by decide +kernel) g67
  · exact wit (k := 20) (by norm_num) (by norm_num) (by decide +kernel) g31
  · exact wit (k := 138) (by norm_num) (by norm_num) (by decide +kernel) g67
  · exact wit (k := 98) (by norm_num) (by norm_num) (by decide +kernel) g67
  · exact wit (k := 42) (by norm_num) (by norm_num) (by decide +kernel) g67
  · exact wit (k := 24) (by norm_num) (by norm_num) (by decide +kernel) g31
  · exact wit (k := 52) (by norm_num) (by norm_num) (by decide +kernel) g67
  · exact wit (k := 29) (by norm_num) (by norm_num) (by decide +kernel) g67
  · exact wit (k := 37) (by norm_num) (by norm_num) (by decide +kernel) g67
  · exact wit (k := 106) (by norm_num) (by norm_num) (by decide +kernel) g67
  · exact wit (k := 5) (by norm_num) (by norm_num) (by decide +kernel) g31
  · exact wit (k := 30) (by norm_num) (by norm_num) (by decide +kernel) g31
  · exact wit (k := 57) (by norm_num) (by norm_num) (by decide +kernel) g67
  · exact wit (k := 8) (by norm_num) (by norm_num) (by decide +kernel) g31
  · exact wit (k := 15) (by norm_num) (by norm_num) (by decide +kernel) g31
  · exact wit (k := 10) (by norm_num) (by norm_num) (by decide +kernel) g31
  · exact wit (k := 32) (by norm_num) (by norm_num) (by decide +kernel) g67
  · exact wit (k := 12) (by norm_num) (by norm_num) (by decide +kernel) g31
  · exact wit (k := 26) (by norm_num) (by norm_num) (by decide +kernel) g67
  · exact wit (k := 20) (by norm_num) (by norm_num) (by decide +kernel) g31
  · exact wit (k := 28) (by norm_num) (by norm_num) (by decide +kernel) g67
  · exact wit (k := 13) (by norm_num) (by norm_num) (by decide +kernel) g67
  · exact wit (k := 37) (by norm_num) (by norm_num) (by decide +kernel) g67
  · exact wit (k := 24) (by norm_num) (by norm_num) (by decide +kernel) g31
  · exact wit (k := 29) (by norm_num) (by norm_num) (by decide +kernel) g67
  · exact wit (k := 82) (by norm_num) (by norm_num) (by decide +kernel) g67
  · exact wit (k := 72) (by norm_num) (by norm_num) (by decide +kernel) g67
  · exact wit (k := 156) (by norm_num) (by norm_num) (by decide +kernel) g67
  · exact wit (k := 36) (by norm_num) (by norm_num) (by decide +kernel) g67
  · exact wit (k := 30) (by norm_num) (by norm_num) (by decide +kernel) g31
  · exact wit (k := 58) (by norm_num) (by norm_num) (by decide +kernel) g67
  · exact wit (k := 76) (by norm_num) (by norm_num) (by decide +kernel) g67
  · exact wit (k := 15) (by norm_num) (by norm_num) (by decide +kernel) g31
  · exact wit (k := 16) (by norm_num) (by norm_num) (by decide +kernel) g31
  · exact wit (k := 26) (by norm_num) (by norm_num) (by decide +kernel) g67
  · exact wit (k := 174) (by norm_num) (by norm_num) (by decide +kernel) g67
  · exact wit (k := 28) (by norm_num) (by norm_num) (by decide +kernel) g67
  · exact wit (k := 20) (by norm_num) (by norm_num) (by decide +kernel) g31
  · exact wit (k := 69) (by norm_num) (by norm_num) (by decide +kernel) g67
  · exact wit (k := 168) (by norm_num) (by norm_num) (by decide +kernel) g67
  · exact wit (k := 267) (by norm_num) (by norm_num) (by decide +kernel) g179
  · exact wit (k := 24) (by norm_num) (by norm_num) (by decide +kernel) g31
  · exact wit (k := 16) (by norm_num) (by norm_num) (by decide +kernel) g67
  · exact wit (k := 5) (by norm_num) (by norm_num) (by decide +kernel) g67
  · exact wit (k := 36) (by norm_num) (by norm_num) (by decide +kernel) g67
  · exact wit (k := 25) (by norm_num) (by norm_num) (by decide +kernel) g67
  · exact wit (k := 5) (by norm_num) (by norm_num) (by decide +kernel) g31
  · exact wit (k := 30) (by norm_num) (by norm_num) (by decide +kernel) g31
  · exact wit (k := 10) (by norm_num) (by norm_num) (by decide +kernel) g67
  · exact wit (k := 8) (by norm_num) (by norm_num) (by decide +kernel) g31
  · exact wit (k := 12) (by norm_num) (by norm_num) (by decide +kernel) g67
  · exact wit (k := 10) (by norm_num) (by norm_num) (by decide +kernel) g31
  · exact wit (k := 157) (by norm_num) (by norm_num) (by decide +kernel) g179
  · exact wit (k := 12) (by norm_num) (by norm_num) (by decide +kernel) g31
  · exact wit (k := 39) (by norm_num) (by norm_num) (by decide +kernel) g67
  · exact wit (k := 92) (by norm_num) (by norm_num) (by decide +kernel) g67
  · exact wit (k := 30) (by norm_num) (by norm_num) (by decide +kernel) g67
  · exact wit (k := 25) (by norm_num) (by norm_num) (by decide +kernel) g67
  · exact wit (k := 187) (by norm_num) (by norm_num) (by decide +kernel) g179
  · exact wit (k := 15) (by norm_num) (by norm_num) (by decide +kernel) g67
  · exact wit (k := 16) (by norm_num) (by norm_num) (by decide +kernel) g67
  · exact wit (k := 76) (by norm_num) (by norm_num) (by decide +kernel) g67
  · exact wit (k := 29) (by norm_num) (by norm_num) (by decide +kernel) g67
  · exact wit (k := 106) (by norm_num) (by norm_num) (by decide +kernel) g67
  · exact wit (k := 20) (by norm_num) (by norm_num) (by decide +kernel) g67
  · exact wit (k := 33) (by norm_num) (by norm_num) (by decide +kernel) g67
  · exact wit (k := 245) (by norm_num) (by norm_num) (by decide +kernel) g179
  · exact wit (k := 52) (by norm_num) (by norm_num) (by decide +kernel) g67
  · exact wit (k := 19) (by norm_num) (by norm_num) (by decide +kernel) g67
  · exact wit (k := 114) (by norm_num) (by norm_num) (by decide +kernel) g67
  · exact wit (k := 50) (by norm_num) (by norm_num) (by decide +kernel) g67
  · exact wit (k := 46) (by norm_num) (by norm_num) (by decide +kernel) g67
  · exact wit (k := 33) (by norm_num) (by norm_num) (by decide +kernel) g67
  · exact wit (k := 92) (by norm_num) (by norm_num) (by decide +kernel) g67
  · exact wit (k := 30) (by norm_num) (by norm_num) (by decide +kernel) g67
  · exact wit (k := 130) (by norm_num) (by norm_num) (by decide +kernel) g67
  · exact wit (k := 25) (by norm_num) (by norm_num) (by decide +kernel) g67
  · exact wit (k := 64) (by norm_num) (by norm_num) (by decide +kernel) g67
  · exact wit (k := 17) (by norm_num) (by norm_num) (by decide +kernel) g67
  · exact wit (k := 108) (by norm_num) (by norm_num) (by decide +kernel) g67
  · exact wit (k := 17) (by norm_num) (by norm_num) (by decide +kernel) g67
  · exact wit (k := 68) (by norm_num) (by norm_num) (by decide +kernel) g67
  · exact wit (k := 41) (by norm_num) (by norm_num) (by decide +kernel) g67
  · exact wit (k := 44) (by norm_num) (by norm_num) (by decide +kernel) g67
  · exact wit (k := 29) (by norm_num) (by norm_num) (by decide +kernel) g67
  · exact wit (k := 70) (by norm_num) (by norm_num) (by decide +kernel) g67
  · exact wit (k := 29) (by norm_num) (by norm_num) (by decide +kernel) g67
  · exact wit (k := 25) (by norm_num) (by norm_num) (by decide +kernel) g67
  · exact wit (k := 187) (by norm_num) (by norm_num) (by decide +kernel) g179
  · exact wit (k := 50) (by norm_num) (by norm_num) (by decide +kernel) g67
  · exact wit (k := 37) (by norm_num) (by norm_num) (by decide +kernel) g67
  · exact wit (k := 58) (by norm_num) (by norm_num) (by decide +kernel) g67
  · exact wit (k := 57) (by norm_num) (by norm_num) (by decide +kernel) g67
  · exact wit (k := 32) (by norm_num) (by norm_num) (by decide +kernel) g67
  · exact wit (k := 157) (by norm_num) (by norm_num) (by decide +kernel) g179
  · exact wit (k := 32) (by norm_num) (by norm_num) (by decide +kernel) g67
  · exact wit (k := 37) (by norm_num) (by norm_num) (by decide +kernel) g67
  · exact wit (k := 34) (by norm_num) (by norm_num) (by decide +kernel) g67
  · exact wit (k := 63) (by norm_num) (by norm_num) (by decide +kernel) g67
  · exact wit (k := 84) (by norm_num) (by norm_num) (by decide +kernel) g67
  · exact wit (k := 245) (by norm_num) (by norm_num) (by decide +kernel) g179
  · exact wit (k := 40) (by norm_num) (by norm_num) (by decide +kernel) g67
  · exact wit (k := 17) (by norm_num) (by norm_num) (by decide +kernel) g67
  · exact wit (k := 40) (by norm_num) (by norm_num) (by decide +kernel) g67
  · exact wit (k := 13) (by norm_num) (by norm_num) (by decide +kernel) g67
  · exact wit (k := 66) (by norm_num) (by norm_num) (by decide +kernel) g67
  · exact wit (k := 44) (by norm_num) (by norm_num) (by decide +kernel) g67
  · exact wit (k := 138) (by norm_num) (by norm_num) (by decide +kernel) g67
  · exact wit (k := 39) (by norm_num) (by norm_num) (by decide +kernel) g67
  · exact wit (k := 5) (by norm_num) (by norm_num) (by decide +kernel) g67
  · exact wit (k := 57) (by norm_num) (by norm_num) (by decide +kernel) g67
  · exact wit (k := 48) (by norm_num) (by norm_num) (by decide +kernel) g67
  · exact wit (k := 8) (by norm_num) (by norm_num) (by decide +kernel) g67
  · exact wit (k := 58) (by norm_num) (by norm_num) (by decide +kernel) g67
  · exact wit (k := 10) (by norm_num) (by norm_num) (by decide +kernel) g67
  · exact wit (k := 58) (by norm_num) (by norm_num) (by decide +kernel) g67
  · exact wit (k := 12) (by norm_num) (by norm_num) (by decide +kernel) g67
  · exact wit (k := 26) (by norm_num) (by norm_num) (by decide +kernel) g67
  · exact wit (k := 245) (by norm_num) (by norm_num) (by decide +kernel) g179
  · exact wit (k := 28) (by norm_num) (by norm_num) (by decide +kernel) g67
  · exact wit (k := 37) (by norm_num) (by norm_num) (by decide +kernel) g67
  · exact wit (k := 52) (by norm_num) (by norm_num) (by decide +kernel) g67
  · exact wit (k := 51) (by norm_num) (by norm_num) (by decide +kernel) g67
  · exact wit (k := 60) (by norm_num) (by norm_num) (by decide +kernel) g67
  · exact wit (k := 15) (by norm_num) (by norm_num) (by decide +kernel) g67
  · exact wit (k := 16) (by norm_num) (by norm_num) (by decide +kernel) g67
  · exact wit (k := 29) (by norm_num) (by norm_num) (by decide +kernel) g67
  · exact wit (k := 36) (by norm_num) (by norm_num) (by decide +kernel) g67
  · exact wit (k := 66) (by norm_num) (by norm_num) (by decide +kernel) g67
  · exact wit (k := 20) (by norm_num) (by norm_num) (by decide +kernel) g67
  · exact wit (k := 237) (by norm_num) (by norm_num) (by decide +kernel) g179
  · exact wit (k := 175) (by norm_num) (by norm_num) (by decide +kernel) g179
  · exact wit (k := 157) (by norm_num) (by norm_num) (by decide +kernel) g179
  · exact wit (k := 24) (by norm_num) (by norm_num) (by decide +kernel) g67
  · exact wit (k := 149) (by norm_num) (by norm_num) (by decide +kernel) g179
  · exact wit (k := 64) (by norm_num) (by norm_num) (by decide +kernel) g67
  · exact wit (k := 25) (by norm_num) (by norm_num) (by decide +kernel) g67
  · exact wit (k := 132) (by norm_num) (by norm_num) (by decide +kernel) g67
  · exact wit (k := 5) (by norm_num) (by norm_num) (by decide +kernel) g67
  · exact wit (k := 30) (by norm_num) (by norm_num) (by decide +kernel) g67
  · exact wit (k := 5) (by norm_num) (by norm_num) (by decide +kernel) g67
  · exact wit (k := 8) (by norm_num) (by norm_num) (by decide +kernel) g67
  · exact wit (k := 25) (by norm_num) (by norm_num) (by decide +kernel) g67
  · exact wit (k := 8) (by norm_num) (by norm_num) (by decide +kernel) g67
  · exact wit (k := 33) (by norm_num) (by norm_num) (by decide +kernel) g67
  · exact wit (k := 10) (by norm_num) (by norm_num) (by decide +kernel) g67
  · exact wit (k := 63) (by norm_num) (by norm_num) (by decide +kernel) g67
  · exact wit (k := 12) (by norm_num) (by norm_num) (by decide +kernel) g67
  · exact wit (k := 3) (by norm_num) (by norm_num) (by decide +kernel) g67
  · exact wit (k := 4) (by norm_num) (by norm_num) (by decide +kernel) g67
  · exact wit (k := 33) (by norm_num) (by norm_num) (by decide +kernel) g67
  · exact wit (k := 6) (by norm_num) (by norm_num) (by decide +kernel) g67
  · exact wit (k := 13) (by norm_num) (by norm_num) (by decide +kernel) g67
  · exact wit (k := 64) (by norm_num) (by norm_num) (by decide +kernel) g67
  · exact wit (k := 316) (by norm_num) (by norm_num) (by decide +kernel) g179
  · exact wit (k := 44) (by norm_num) (by norm_num) (by decide +kernel) g67
  · exact wit (k := 149) (by norm_num) (by norm_num) (by decide +kernel) g179
  · exact wit (k := 68) (by norm_num) (by norm_num) (by decide +kernel) g67
  · exact wit (k := 316) (by norm_num) (by norm_num) (by decide +kernel) g179
  · exact wit (k := 76) (by norm_num) (by norm_num) (by decide +kernel) g67
  · exact wit (k := 21) (by norm_num) (by norm_num) (by decide +kernel) g67
  · exact wit (k := 44) (by norm_num) (by norm_num) (by decide +kernel) g67
  · exact wit (k := 388) (by norm_num) (by norm_num) (by decide +kernel) g197
  · exact wit (k := 346) (by norm_num) (by norm_num) (by decide +kernel) g179
  · exact wit (k := 57) (by norm_num) (by norm_num) (by decide +kernel) g67
  · exact wit (k := 26) (by norm_num) (by norm_num) (by decide +kernel) g67
  · exact wit (k := 13) (by norm_num) (by norm_num) (by decide +kernel) g67
  · exact wit (k := 28) (by norm_num) (by norm_num) (by decide +kernel) g67
  · exact wit (k := 5) (by norm_num) (by norm_num) (by decide +kernel) g67
  · exact wit (k := 80) (by norm_num) (by norm_num) (by decide +kernel) g67
  · exact wit (k := 63) (by norm_num) (by norm_num) (by decide +kernel) g67
  · exact wit (k := 8) (by norm_num) (by norm_num) (by decide +kernel) g67
  · exact wit (k := 29) (by norm_num) (by norm_num) (by decide +kernel) g67
  · exact wit (k := 10) (by norm_num) (by norm_num) (by decide +kernel) g67
  · exact wit (k := 21) (by norm_num) (by norm_num) (by decide +kernel) g67
  · exact wit (k := 12) (by norm_num) (by norm_num) (by decide +kernel) g67
  · exact wit (k := 51) (by norm_num) (by norm_num) (by decide +kernel) g67
  · exact wit (k := 50) (by norm_num) (by norm_num) (by decide +kernel) g67
  · exact wit (k := 314) (by norm_num) (by norm_num) (by decide +kernel) g179
  · exact wit (k := 26) (by norm_num) (by norm_num) (by decide +kernel) g67
  · exact wit (k := 15) (by norm_num) (by norm_num) (by decide +kernel) g67
  · exact wit (k := 16) (by norm_num) (by norm_num) (by decide +kernel) g67
  · exact wit (k := 274) (by norm_num) (by norm_num) (by decide +kernel) g179
  · exact wit (k := 66) (by norm_num) (by norm_num) (by decide +kernel) g67
  · exact wit (k := 35) (by norm_num) (by norm_num) (by decide +kernel) g67
  · exact wit (k := 20) (by norm_num) (by norm_num) (by decide +kernel) g67
  · exact wit (k := 169) (by norm_num) (by norm_num) (by decide +kernel) g179
  · exact wit (k := 141) (by norm_num) (by norm_num) (by decide +kernel) g179
  · exact wit (k := 39) (by norm_num) (by norm_num) (by decide +kernel) g67
  · exact wit (k := 24) (by norm_num) (by norm_num) (by decide +kernel) g67
  · exact wit (k := 13) (by norm_num) (by norm_num) (by decide +kernel) g67
  · exact wit (k := 102) (by norm_num) (by norm_num) (by decide +kernel) g67
  · exact wit (k := 352) (by norm_num) (by norm_num) (by decide +kernel) g179
  · exact wit (k := 66) (by norm_num) (by norm_num) (by decide +kernel) g67
  · exact wit (k := 5) (by norm_num) (by norm_num) (by decide +kernel) g67
  · exact wit (k := 30) (by norm_num) (by norm_num) (by decide +kernel) g67
  · exact wit (k := 15) (by norm_num) (by norm_num) (by decide +kernel) g67
  · exact wit (k := 8) (by norm_num) (by norm_num) (by decide +kernel) g67
  · exact wit (k := 21) (by norm_num) (by norm_num) (by decide +kernel) g67
  · exact wit (k := 10) (by norm_num) (by norm_num) (by decide +kernel) g67
  · exact wit (k := 5) (by norm_num) (by norm_num) (by decide +kernel) g67
  · exact wit (k := 12) (by norm_num) (by norm_num) (by decide +kernel) g67
  · exact wit (k := 149) (by norm_num) (by norm_num) (by decide +kernel) g179
  · exact wit (k := 8) (by norm_num) (by norm_num) (by decide +kernel) g67
  · exact wit (k := 25) (by norm_num) (by norm_num) (by decide +kernel) g67
  · exact wit (k := 10) (by norm_num) (by norm_num) (by decide +kernel) g67
  · exact wit (k := 45) (by norm_num) (by norm_num) (by decide +kernel) g67
  · exact wit (k := 12) (by norm_num) (by norm_num) (by decide +kernel) g67
  · exact wit (k := 149) (by norm_num) (by norm_num) (by decide +kernel) g179
  · exact wit (k := 120) (by norm_num) (by norm_num) (by decide +kernel) g67
  · exact wit (k := 25) (by norm_num) (by norm_num) (by decide +kernel) g67
  · exact wit (k := 30) (by norm_num) (by norm_num) (by decide +kernel) g67
  · exact wit (k := 33) (by norm_num) (by norm_num) (by decide +kernel) g67
  · exact wit (k := 36) (by norm_num) (by norm_num) (by decide +kernel) g67
  · exact wit (k := 284) (by norm_num) (by norm_num) (by decide +kernel) g179
  · exact wit (k := 108) (by norm_num) (by norm_num) (by decide +kernel) g67
  · exact wit (k := 25) (by norm_num) (by norm_num) (by decide +kernel) g67
  · exact wit (k := 56) (by norm_num) (by norm_num) (by decide +kernel) g67
  · exact wit (k := 33) (by norm_num) (by norm_num) (by decide +kernel) g67
  · exact wit (k := 42) (by norm_num) (by norm_num) (by decide +kernel) g67
  · exact wit (k := 142) (by norm_num) (by norm_num) (by decide +kernel) g179
  · exact wit (k := 72) (by norm_num) (by norm_num) (by decide +kernel) g67
  · exact wit (k := 274) (by norm_num) (by norm_num) (by decide +kernel) g179
  · exact wit (k := 44) (by norm_num) (by norm_num) (by decide +kernel) g67
  · exact wit (k := 33) (by norm_num) (by norm_num) (by decide +kernel) g67
  · exact wit (k := 69) (by norm_num) (by norm_num) (by decide +kernel) g179
  · exact wit (k := 29) (by norm_num) (by norm_num) (by decide +kernel) g67
  · exact wit (k := 78) (by norm_num) (by norm_num) (by decide +kernel) g67
  · exact wit (k := 5) (by norm_num) (by norm_num) (by decide +kernel) g67
  · exact wit (k := 44) (by norm_num) (by norm_num) (by decide +kernel) g67
  · exact wit (k := 63) (by norm_num) (by norm_num) (by decide +kernel) g67
  · exact wit (k := 8) (by norm_num) (by norm_num) (by decide +kernel) g67
  · exact wit (k := 118) (by norm_num) (by norm_num) (by decide +kernel) g179
  · exact wit (k := 10) (by norm_num) (by norm_num) (by decide +kernel) g67
  · exact wit (k := 188) (by norm_num) (by norm_num) (by decide +kernel) g179
  · exact wit (k := 12) (by norm_num) (by norm_num) (by decide +kernel) g67
  · exact wit (k := 33) (by norm_num) (by norm_num) (by decide +kernel) g67
  · exact wit (k := 57) (by norm_num) (by norm_num) (by decide +kernel) g179
  · exact wit (k := 17) (by norm_num) (by norm_num) (by decide +kernel) g67
  · exact wit (k := 78) (by norm_num) (by norm_num) (by decide +kernel) g67
  · exact wit (k := 25) (by norm_num) (by norm_num) (by decide +kernel) g67
  · exact wit (k := 50) (by norm_num) (by norm_num) (by decide +kernel) g67
  · exact wit (k := 134) (by norm_num) (by norm_num) (by decide +kernel) g179
  · exact wit (k := 76) (by norm_num) (by norm_num) (by decide +kernel) g67
  · exact wit (k := 201) (by norm_num) (by norm_num) (by decide +kernel) g179
  · exact wit (k := 66) (by norm_num) (by norm_num) (by decide +kernel) g67
  · exact wit (k := 207) (by norm_num) (by norm_num) (by decide +kernel) g179
  · exact wit (k := 44) (by norm_num) (by norm_num) (by decide +kernel) g67
