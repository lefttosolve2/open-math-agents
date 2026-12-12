import OMAReductions.R_oeis_a196935_R1_H2_R1

/-!
Verify the prime-pair branch through 262144. A list of fourteen small primes
covers every eligible center. The kernel checks every center in the relevant
residue class, rejecting ineligible ones by a certified primality test.
-/

namespace OMA.R_oeis_a196935_R1_H2_R1_H1_R1

-- Least common multiple of the potential trial divisors below 725.
private def blocker : ℕ :=
  1339025580487488400628371874750212003481946172485388265762202772716928373275878997237571909715322656366872336142398229974721617691127058633833416998833423625681334928166428093462246753064255331087309188329874428925109059210313845525455321886929348500728485687333901791479507738245398934429797898106561465305280000

set_option maxRecDepth 12000 in
private theorem blocker_dvd (d : ℕ) (hd : 1 ≤ d) (hb : d ≤ 724) : d ∣ blocker := by
  have h : ∀ j : Fin 724, j.val + 1 ∣ blocker := by decide +kernel
  have he : d - 1 + 1 = d := by omega
  simpa only [he] using h ⟨d - 1, by omega⟩

set_option maxRecDepth 12000 in
private theorem blocker_dvd_factorial : blocker ∣ Nat.factorial 724 := by decide +kernel

private def primeTest (n : ℕ) : Bool :=
  if n ≤ 724 then decide n.Prime else decide (n < 725 ^ 2 ∧ n.gcd blocker = 1)

private theorem primeTest_sound {n : ℕ} (h : primeTest n = true) : n.Prime := by
  unfold primeTest at h
  split at h
  · exact of_decide_eq_true h
  · rename_i hlow
    obtain ⟨hb, hg⟩ : n < 725 ^ 2 ∧ n.gcd blocker = 1 := of_decide_eq_true h
    by_contra hp
    have hfac := Nat.minFac_sq_le_self (by omega : 0 < n) hp
    have hlo := (Nat.minFac_prime (by omega : n ≠ 1)).two_le
    have hhi : n.minFac ≤ 724 := by
      by_contra! hbad
      have hs := Nat.pow_le_pow_left (show 725 ≤ n.minFac by omega) 2
      omega
    have hd := Nat.dvd_gcd (Nat.minFac_dvd n) (blocker_dvd n.minFac (by omega) hhi)
    rw [hg] at hd
    have := Nat.dvd_one.mp hd
    omega

private theorem primeTest_complete {n : ℕ} (hb : n < 725 ^ 2) (hp : n.Prime) :
    primeTest n = true := by
  unfold primeTest
  split
  · exact decide_eq_true hp
  · have hc := (hp.coprime_factorial_of_lt (by omega : 724 < n)).coprime_dvd_right
      blocker_dvd_factorial
    exact decide_eq_true ⟨hb, hc⟩

private def choices : List ℕ := [773, 353, 983, 563, 443, 113, 263, 293, 5, 83, 23, 11, 59, 953]

private theorem choices_sound {a : ℕ} (ha : a ∈ choices) : 3 < a ∧ a.Prime := by
  have ht : choices.all (fun n => decide (3 < n) && primeTest n) = true := by decide +kernel
  have hh := Bool.and_eq_true_iff.mp (List.all_eq_true.mp ht _ ha)
  exact ⟨of_decide_eq_true hh.1, primeTest_sound hh.2⟩

private def checkRow (k : ℕ) : Bool :=
  let p := 6 * k + 5
  if p ≤ 262144 then
    !(primeTest p && primeTest (2 * p - 3)) ||
      choices.any (fun a => decide (a < p) && primeTest (2 * p - a))
  else true

private def scan : ℕ → ℕ → Bool
  | 0, _ => true
  | f + 1, k => checkRow k && scan f (k + 1)

private theorem scan_sound {f start k : ℕ} (h : scan f start = true)
    (hl : start ≤ k) (hu : k < start + f) : checkRow k = true := by
  induction f generalizing start with
  | zero => omega
  | succ f ih =>
    have hc : checkRow start = true ∧ scan f (start + 1) = true := Bool.and_eq_true_iff.mp h
    by_cases he : k = start
    · simpa only [he] using hc.1
    · exact ih hc.2 (by omega) (by omega)

set_option maxRecDepth 16000 in
set_option maxHeartbeats 16000000 in
private theorem checked0 (b : ℕ) (hu : b < 12) :
    scan 256 (16 + 256 * b) = true := by
  interval_cases b <;> decide +kernel

set_option maxRecDepth 16000 in
set_option maxHeartbeats 16000000 in
private theorem checked12 (b : ℕ) (hl : 12 ≤ b) (hu : b < 24) :
    scan 256 (16 + 256 * b) = true := by
  interval_cases b <;> decide +kernel

set_option maxRecDepth 16000 in
set_option maxHeartbeats 16000000 in
private theorem checked24 (b : ℕ) (hl : 24 ≤ b) (hu : b < 36) :
    scan 256 (16 + 256 * b) = true := by
  interval_cases b <;> decide +kernel

set_option maxRecDepth 16000 in
set_option maxHeartbeats 16000000 in
private theorem checked36 (b : ℕ) (hl : 36 ≤ b) (hu : b < 48) :
    scan 256 (16 + 256 * b) = true := by
  interval_cases b <;> decide +kernel

set_option maxRecDepth 16000 in
set_option maxHeartbeats 16000000 in
private theorem checked48 (b : ℕ) (hl : 48 ≤ b) (hu : b < 60) :
    scan 256 (16 + 256 * b) = true := by
  interval_cases b <;> decide +kernel

set_option maxRecDepth 16000 in
set_option maxHeartbeats 16000000 in
private theorem checked60 (b : ℕ) (hl : 60 ≤ b) (hu : b < 72) :
    scan 256 (16 + 256 * b) = true := by
  interval_cases b <;> decide +kernel

set_option maxRecDepth 16000 in
set_option maxHeartbeats 16000000 in
private theorem checked72 (b : ℕ) (hl : 72 ≤ b) (hu : b < 84) :
    scan 256 (16 + 256 * b) = true := by
  interval_cases b <;> decide +kernel

set_option maxRecDepth 16000 in
set_option maxHeartbeats 16000000 in
private theorem checked84 (b : ℕ) (hl : 84 ≤ b) (hu : b < 96) :
    scan 256 (16 + 256 * b) = true := by
  interval_cases b <;> decide +kernel

set_option maxRecDepth 16000 in
set_option maxHeartbeats 16000000 in
private theorem checked96 (b : ℕ) (hl : 96 ≤ b) (hu : b < 108) :
    scan 256 (16 + 256 * b) = true := by
  interval_cases b <;> decide +kernel

set_option maxRecDepth 16000 in
set_option maxHeartbeats 16000000 in
private theorem checked108 (b : ℕ) (hl : 108 ≤ b) (hu : b < 120) :
    scan 256 (16 + 256 * b) = true := by
  interval_cases b <;> decide +kernel

set_option maxRecDepth 16000 in
set_option maxHeartbeats 16000000 in
private theorem checked120 (b : ℕ) (hl : 120 ≤ b) (hu : b < 132) :
    scan 256 (16 + 256 * b) = true := by
  interval_cases b <;> decide +kernel

set_option maxRecDepth 16000 in
set_option maxHeartbeats 16000000 in
private theorem checked132 (b : ℕ) (hl : 132 ≤ b) (hu : b < 144) :
    scan 256 (16 + 256 * b) = true := by
  interval_cases b <;> decide +kernel

set_option maxRecDepth 16000 in
set_option maxHeartbeats 16000000 in
private theorem checked144 (b : ℕ) (hl : 144 ≤ b) (hu : b < 156) :
    scan 256 (16 + 256 * b) = true := by
  interval_cases b <;> decide +kernel

set_option maxRecDepth 16000 in
set_option maxHeartbeats 16000000 in
private theorem checked156 (b : ℕ) (hl : 156 ≤ b) (hu : b < 168) :
    scan 256 (16 + 256 * b) = true := by
  interval_cases b <;> decide +kernel

set_option maxRecDepth 16000 in
set_option maxHeartbeats 16000000 in
private theorem checked168 (b : ℕ) (hl : 168 ≤ b) (hu : b < 171) :
    scan 256 (16 + 256 * b) = true := by
  interval_cases b <;> decide +kernel

private theorem checked {b : ℕ} (hb : b < 171) : scan 256 (16 + 256 * b) = true := by
  by_cases h12 : b < 12
  · exact checked0 b h12
  by_cases h24 : b < 24
  · exact checked12 b (by omega) h24
  by_cases h36 : b < 36
  · exact checked24 b (by omega) h36
  by_cases h48 : b < 48
  · exact checked36 b (by omega) h48
  by_cases h60 : b < 60
  · exact checked48 b (by omega) h60
  by_cases h72 : b < 72
  · exact checked60 b (by omega) h72
  by_cases h84 : b < 84
  · exact checked72 b (by omega) h84
  by_cases h96 : b < 96
  · exact checked84 b (by omega) h96
  by_cases h108 : b < 108
  · exact checked96 b (by omega) h108
  by_cases h120 : b < 120
  · exact checked108 b (by omega) h120
  by_cases h132 : b < 132
  · exact checked120 b (by omega) h132
  by_cases h144 : b < 144
  · exact checked132 b (by omega) h144
  by_cases h156 : b < 156
  · exact checked144 b (by omega) h156
  by_cases h168 : b < 168
  · exact checked156 b (by omega) h168
  exact checked168 b (by omega) hb

private theorem finite {p : ℕ} (hp : p.Prime) (hl : 100 < p) (hu : p ≤ 262144)
    (hq : (2 * p - 3).Prime) (hm : p % 3 = 2) :
    ∃ a : ℕ, 3 < a ∧ a < p ∧ a.Prime ∧ (2 * p - a).Prime := by
  obtain ⟨x, hx⟩ := hp.odd_of_ne_two (by omega)
  let k := p / 6
  have he : p = 6 * k + 5 := by dsimp [k]; omega
  have hk : 16 ≤ k := by dsimp [k]; omega
  let b := (k - 16) / 256
  have hb : b < 171 := by dsimp [b, k]; omega
  have hr := scan_sound (checked hb) (k := k) (by dsimp [b]; omega) (by dsimp [b]; omega)
  have hp' := primeTest_complete (by omega : p < 725 ^ 2) hp
  have hq' := primeTest_complete (by omega : 2 * p - 3 < 725 ^ 2) hq
  have hchoice : choices.any (fun a => decide (a < p) && primeTest (2 * p - a)) = true := by
    simpa [checkRow, ← he, hu, hp', hq'] using hr
  obtain ⟨a, ha, ht⟩ := List.any_eq_true.mp hchoice
  have hc := Bool.and_eq_true_iff.mp ht
  exact ⟨a, (choices_sound ha).1, of_decide_eq_true hc.1, (choices_sound ha).2, primeTest_sound hc.2⟩

/-- Larger eligible centers congruent to five modulo twelve. -/
def H1 : Prop := ∀ p : ℕ, p.Prime → 262144 < p → (2 * p - 3).Prime → p % 12 = 5 →
  ∃ a : ℕ, 3 < a ∧ a < p ∧ a.Prime ∧ (2 * p - a).Prime

/-- Larger eligible centers congruent to eleven modulo twelve. -/
def H2 : Prop := ∀ p : ℕ, p.Prime → 262144 < p → (2 * p - 3).Prime → p % 12 = 11 →
  ∃ a : ℕ, 3 < a ∧ a < p ∧ a.Prime ∧ (2 * p - a).Prime

theorem main : H1 → H2 → OMA.R_oeis_a196935_R1_H2_R1.H1 := by
  intro h1 h2
  simp only [OMA.R_oeis_a196935_R1_H2_R1.H1]
  intro p hp hl hq hm
  suffices h : ∃ a : ℕ, 3 < a ∧ a < p ∧ a.Prime ∧ (2 * p - a).Prime by
    obtain ⟨a, ha, hab, hap, hbp⟩ := h
    exact ⟨a, ha, hab, Or.inl hap, Or.inl hbp⟩
  by_cases hb : p ≤ 262144
  · exact finite hp hl hb hq hm
  · obtain ⟨x, hx⟩ := hp.odd_of_ne_two (by omega)
    by_cases hr : p % 12 = 5
    · exact h1 p hp (by omega) hq hr
    · exact h2 p hp (by omega) hq (by omega)

end OMA.R_oeis_a196935_R1_H2_R1_H1_R1
