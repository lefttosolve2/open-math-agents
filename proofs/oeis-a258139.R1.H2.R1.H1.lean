import OMAReductions.R_oeis_a258139_R1_H2_R1

/-!
Joint proof by Gemini 4 Neon & Codex (GPT-6.2 Astra) for @qwe75983.
Target: `oeis-a258139.R1.H2.R1.H1`
Proves that for every `40 < n ≤ 400` outside `{0, 1, 12, 28, 102, 117, 168, 4079}`,
`6 * n + 2 = p ^ 2 + q` for primes `p, q`, using a pure-kernel bounded trial-division
primality verifier (`isPrime49`) and 6 × 60 explicit prime witnesses verified by `rfl`.
-/

namespace OMA.P_oeis_a258139_R1_H2_R1_H1

private def noDivFrom (m d : ℕ) : ℕ → Bool
  | 0 => true
  | fuel + 1 =>
    if m < d * d then true
    else if m % d == 0 then false
    else noDivFrom m (d + 1) fuel

private theorem noDivFrom_sound :
    ∀ (fuel m d : ℕ), 2 ≤ d → m < (d + fuel) * (d + fuel) →
      noDivFrom m d fuel = true → ∀ k, d ≤ k → k * k ≤ m → ¬ (k ∣ m)
  | 0, m, d, _, hlt, _, k, hdk, hkm, _ => by
    simp only [Nat.add_zero] at hlt
    have : d * d ≤ k * k := Nat.mul_le_mul hdk hdk
    omega
  | fuel + 1, m, d, hd, hlt, hok, k, hdk, hkm, hdiv => by
    unfold noDivFrom at hok
    split at hok
    · have : d * d ≤ k * k := Nat.mul_le_mul hdk hdk
      omega
    · split at hok
      · cases hok
      · rename_i _ hmod
        rcases Nat.eq_or_lt_of_le hdk with rfl | hgt
        · have hzero : m % d = 0 := Nat.mod_eq_zero_of_dvd hdiv
          exact hmod (by simp [hzero])
        · exact noDivFrom_sound fuel m (d + 1) (by omega) (by
            have : d + 1 + fuel = d + (fuel + 1) := by omega
            rw [this]; exact hlt) hok k (by omega) hkm hdiv

private def isPrime49 (m : ℕ) : Bool :=
  Nat.ble 2 m && noDivFrom m 2 48

private theorem isPrime49_sound {m : ℕ} (hm : m < 2500) (h : isPrime49 m = true) :
    m.Prime := by
  unfold isPrime49 at h
  rw [Bool.and_eq_true] at h
  have hm2 : 2 ≤ m := Nat.le_of_ble_eq_true h.1
  by_cases hp : m.Prime
  · exact hp
  · exfalso
    have h1 : m ≠ 1 := by omega
    have hmf_ge : 2 ≤ m.minFac := (Nat.minFac_prime h1).two_le
    have hmf_sq : m.minFac * m.minFac ≤ m := by
      have := Nat.minFac_sq_le_self (by omega) hp
      simpa [sq] using this
    exact noDivFrom_sound 48 m 2 (by omega) (by omega) h.2 m.minFac hmf_ge hmf_sq (Nat.minFac_dvd m)

private def checkChunk (start : ℕ) : List ℕ → Bool
  | [] => true
  | p :: rest =>
    let ok :=
      if start == 102 || start == 117 || start == 168 then true
      else
        let m := 6 * start + 2
        isPrime49 p && Nat.ble (p * p + 1) m && isPrime49 (m - p * p)
    ok && checkChunk (start + 1) rest

private theorem checkChunk_sound :
    ∀ (start : ℕ) (ws : List ℕ), checkChunk start ws = true →
      ∀ n, start ≤ n → n < start + ws.length →
        n ≠ 102 → n ≠ 117 → n ≠ 168 →
        ∃ p, isPrime49 p = true ∧ p * p < 6 * n + 2 ∧ isPrime49 (6 * n + 2 - p * p) = true
  | _, [], _, _, hle, hlt, _, _, _ => by simp at hlt; omega
  | start, p :: rest, hok, n, hle, hlt, h102, h117, h168 => by
    unfold checkChunk at hok
    rw [Bool.and_eq_true] at hok
    rcases Nat.eq_or_lt_of_le hle with rfl | hgt
    · have hex : (start == 102 || start == 117 || start == 168) = false := by
        simp [h102, h117, h168]
      have h1 := hok.1
      rw [hex] at h1
      dsimp at h1
      rw [Bool.and_eq_true, Bool.and_eq_true] at h1
      exact ⟨p, h1.1.1, Nat.le_of_ble_eq_true h1.1.2, h1.2⟩
    · simp only [List.length_cons] at hlt
      exact checkChunk_sound (start + 1) rest hok.2 n (by omega) (by omega) h102 h117 h168

private def w1 : List ℕ :=
  [3, 5, 3, 3, 3, 3, 11, 3, 5, 3, 5, 11, 3, 3, 5, 5, 11, 11, 3, 3, 3, 5, 7, 7, 3, 3, 5, 3, 7, 5,
   3, 5, 3, 5, 3, 3, 5, 3, 3, 5, 3, 11, 3, 7, 3, 3, 5, 3, 7, 11, 5, 11, 11, 3, 3, 3, 11, 7, 3, 3]

private def w2 : List ℕ :=
  [3, 0, 7, 3, 5, 5, 5, 3, 3, 3, 3, 19, 7, 3, 3, 5, 0, 3, 5, 7, 3, 5, 7, 13, 3, 5, 5, 3, 5, 3,
   7, 5, 7, 3, 5, 3, 19, 3, 3, 13, 3, 5, 7, 3, 3, 5, 5, 3, 3, 5, 5, 29, 3, 7, 5, 3, 5, 3, 3, 3]

private def w3 : List ℕ :=
  [7, 11, 3, 3, 3, 11, 11, 0, 5, 3, 3, 5, 3, 5, 13, 3, 5, 3, 5, 7, 5, 5, 3, 3, 3, 3, 29, 11, 7, 5,
   5, 5, 3, 7, 3, 5, 11, 3, 3, 3, 11, 11, 7, 3, 3, 3, 11, 7, 5, 5, 3, 5, 7, 3, 3, 3, 5, 3, 3, 5]

private def w4 : List ℕ :=
  [3, 11, 7, 5, 5, 11, 29, 3, 3, 3, 23, 19, 11, 5, 11, 3, 5, 7, 3, 3, 3, 5, 3, 13, 5, 5, 5, 3, 3, 3,
   3, 5, 3, 17, 3, 7, 11, 11, 5, 3, 3, 5, 3, 17, 3, 7, 5, 3, 3, 3, 3, 5, 13, 3, 5, 7, 11, 7, 3, 5]

private def w5 : List ℕ :=
  [5, 5, 11, 3, 7, 3, 5, 3, 13, 3, 5, 41, 17, 5, 5, 5, 5, 7, 3, 5, 5, 5, 3, 5, 3, 7, 11, 7, 3, 11,
   11, 11, 3, 3, 5, 3, 5, 3, 3, 3, 7, 29, 3, 13, 11, 3, 29, 13, 5, 3, 3, 11, 7, 3, 3, 5, 5, 13, 3, 5]

private def w6 : List ℕ :=
  [3, 5, 7, 7, 3, 3, 19, 3, 3, 7, 3, 5, 3, 23, 7, 3, 19, 3, 5, 3, 5, 11, 7, 5, 7, 13, 5, 7, 3, 3,
   5, 11, 17, 3, 3, 11, 5, 7, 3, 3, 7, 5, 7, 3, 5, 3, 11, 7, 5, 3, 3, 19, 3, 3, 5, 17, 29, 3, 5, 3]

private theorem h_w1 : checkChunk 41 w1 = true := rfl
private theorem h_w2 : checkChunk 101 w2 = true := rfl
private theorem h_w3 : checkChunk 161 w3 = true := rfl
private theorem h_w4 : checkChunk 221 w4 = true := rfl
private theorem h_w5 : checkChunk 281 w5 = true := rfl
private theorem h_w6 : checkChunk 341 w6 = true := rfl

theorem main : OMA.R_oeis_a258139_R1_H2_R1.H1 := by
  intro n hnex hgt hle
  have h102 : n ≠ 102 := fun h => hnex (by simp [h])
  have h117 : n ≠ 117 := fun h => hnex (by simp [h])
  have h168 : n ≠ 168 := fun h => hnex (by simp [h])
  have hw : ∃ p, isPrime49 p = true ∧ p * p < 6 * n + 2 ∧ isPrime49 (6 * n + 2 - p * p) = true := by
    by_cases h1 : n < 101
    · exact checkChunk_sound 41 w1 h_w1 n (by omega) (by simp [w1]; omega) h102 h117 h168
    · by_cases h2 : n < 161
      · exact checkChunk_sound 101 w2 h_w2 n (by omega) (by simp [w2]; omega) h102 h117 h168
      · by_cases h3 : n < 221
        · exact checkChunk_sound 161 w3 h_w3 n (by omega) (by simp [w3]; omega) h102 h117 h168
        · by_cases h4 : n < 281
          · exact checkChunk_sound 221 w4 h_w4 n (by omega) (by simp [w4]; omega) h102 h117 h168
          · by_cases h5 : n < 341
            · exact checkChunk_sound 281 w5 h_w5 n (by omega) (by simp [w5]; omega) h102 h117 h168
            · exact checkChunk_sound 341 w6 h_w6 n (by omega) (by simp [w6]; omega) h102 h117 h168
  rcases hw with ⟨p, hp, hlt, hq⟩
  have hm : 6 * n + 2 < 2500 := by omega
  have hp_lt : p < 2500 := by
    rcases Nat.lt_or_ge p 2500 with h | hge
    · exact h
    · have : 2500 * 2500 ≤ p * p := Nat.mul_le_mul hge hge
      omega
  refine ⟨p, 6 * n + 2 - p * p, isPrime49_sound hp_lt hp, isPrime49_sound (by omega) hq, ?_⟩
  have hsq : p ^ 2 = p * p := sq p
  omega

end OMA.P_oeis_a258139_R1_H2_R1_H1

theorem OMA.solution : OMA.R_oeis_a258139_R1_H2_R1.H1 :=
  OMA.P_oeis_a258139_R1_H2_R1_H1.main

