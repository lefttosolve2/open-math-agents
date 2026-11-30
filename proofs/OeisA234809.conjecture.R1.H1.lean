import OMAReductions.R_OeisA234809_conjecture_R1

private def passesTrial234809 (p d : ℕ) : Bool :=
  !(decide (2 ≤ d ∧ d < p ∧ d ∣ p))

private def Trial234809 (p : ℕ) : Prop :=
  2 ≤ p ∧ p < 4096 ∧ (List.range 64).all (passesTrial234809 p) = true

private instance (p : ℕ) : Decidable (Trial234809 p) := by
  unfold Trial234809
  infer_instance

private theorem primeOfTrial234809 {p : ℕ} (h : Trial234809 p) : Nat.Prime p := by
  obtain ⟨hl, hu, ht⟩ := h
  by_contra hp
  have hs := Nat.minFac_sq_le_self (show 0 < p by omega) hp
  have hm : p.minFac < 64 := by
    by_contra hn
    have h64 : 64 ≤ p.minFac := by omega
    have hw : 64 * 64 ≤ p.minFac * p.minFac := Nat.mul_le_mul h64 h64
    rw [pow_two] at hs
    omega
  have hd : 2 ≤ p.minFac :=
    (Nat.minFac_prime (show p ≠ 1 by omega)).two_le
  have hcheck := List.all_eq_true.mp ht p.minFac (List.mem_range.mpr hm)
  have hbad : decide (2 ≤ p.minFac ∧ p.minFac < p ∧ p.minFac ∣ p) = true :=
    decide_eq_true ⟨hd, (Nat.not_prime_iff_minFac_lt hl).mp hp, Nat.minFac_dvd _⟩
  simp [passesTrial234809, hbad] at hcheck

private def Good234809 (n m : ℕ) : Prop :=
  let k := n - m
  let p := k + (n - k).totient
  1 ≤ k ∧ k < n ∧ Trial234809 p ∧ Trial234809 (2 * (n - p) + 1)

private instance (n m : ℕ) : Decidable (Good234809 n m) := by
  unfold Good234809
  infer_instance

private def witness0 : Array ℕ := #[2, 2, 4, 2, 4, 2, 4, 9, 10, 2, 4, 2, 4, 9, 10, 2, 4, 2, 4, 9, 10, 2, 4, 9, 12, 21, 10, 2, 4, 2, 4, 9, 10, 25, 10, 2, 4, 9, 34, 2, 4, 2, 4, 9, 10, 2, 4, 9, 12, 21]

set_option maxRecDepth 100000 in
set_option maxHeartbeats 2000000 in
private theorem verified0 : ∀ j : Fin 50, Good234809 (0 + j.val + 3) (witness0[j.val]!) := by
  decide

private def witness1 : Array ℕ := #[10, 2, 4, 9, 26, 25, 10, 2, 4, 2, 4, 9, 10, 25, 10, 2, 4, 9, 34, 2, 4, 2, 4, 9, 10, 25, 10, 2, 4, 9, 42, 2, 4, 9, 12, 21, 10, 2, 4, 9, 26, 25, 10, 75, 12, 2, 4, 9, 34, 2]

set_option maxRecDepth 100000 in
set_option maxHeartbeats 2000000 in
private theorem verified1 : ∀ j : Fin 50, Good234809 (50 + j.val + 3) (witness1[j.val]!) := by
  decide

private def witness2 : Array ℕ := #[4, 2, 4, 9, 10, 2, 4, 2, 4, 9, 10, 2, 4, 9, 12, 21, 10, 35, 12, 21, 26, 35, 34, 95, 26, 2, 4, 9, 34, 2, 4, 9, 12, 21, 10, 2, 4, 2, 4, 9, 10, 25, 10, 21, 12, 21, 34, 2, 4, 2]

set_option maxRecDepth 100000 in
set_option maxHeartbeats 2000000 in
private theorem verified2 : ∀ j : Fin 50, Good234809 (100 + j.val + 3) (witness2[j.val]!) := by
  decide

private def witness3 : Array ℕ := #[4, 9, 10, 25, 10, 2, 4, 9, 42, 25, 10, 2, 4, 9, 34, 2, 4, 9, 12, 21, 10, 2, 4, 9, 26, 25, 10, 2, 4, 2, 4, 9, 10, 25, 10, 21, 12, 21, 34, 2, 4, 2, 4, 9, 10, 2, 4, 2, 4, 9]

set_option maxRecDepth 100000 in
set_option maxHeartbeats 2000000 in
private theorem verified3 : ∀ j : Fin 50, Good234809 (150 + j.val + 3) (witness3[j.val]!) := by
  decide

private def witness4 : Array ℕ := #[10, 25, 10, 21, 12, 21, 34, 35, 26, 2, 4, 9, 34, 25, 10, 45, 12, 21, 42, 35, 42, 2, 4, 9, 42, 2, 4, 2, 4, 9, 10, 2, 4, 9, 12, 21, 10, 2, 4, 2, 4, 9, 10, 25, 10, 21, 12, 21, 34, 2]

set_option maxRecDepth 100000 in
set_option maxHeartbeats 2000000 in
private theorem verified4 : ∀ j : Fin 50, Good234809 (200 + j.val + 3) (witness4[j.val]!) := by
  decide

private def witness5 : Array ℕ := #[4, 9, 26, 25, 10, 2, 4, 9, 38, 25, 10, 2, 4, 9, 60, 25, 10, 2, 4, 2, 4, 9, 10, 25, 10, 2, 4, 9, 34, 2, 4, 2, 4, 9, 10, 25, 10, 21, 12, 21, 42, 2, 4, 9, 26, 25, 10, 95, 12, 21]

set_option maxRecDepth 100000 in
set_option maxHeartbeats 2000000 in
private theorem verified5 : ∀ j : Fin 50, Good234809 (250 + j.val + 3) (witness5[j.val]!) := by
  decide

private def witness6 : Array ℕ := #[38, 35, 54, 75, 26, 2, 4, 9, 34, 2, 4, 2, 4, 9, 10, 2, 4, 9, 12, 21, 10, 35, 12, 21, 26, 35, 34, 95, 26, 2, 4, 9, 34, 25, 10, 2, 4, 9, 42, 25, 10, 93, 12, 21, 42, 2, 4, 2, 4, 9]

set_option maxRecDepth 100000 in
set_option maxHeartbeats 2000000 in
private theorem verified6 : ∀ j : Fin 50, Good234809 (300 + j.val + 3) (witness6[j.val]!) := by
  decide

private def witness7 : Array ℕ := #[10, 2, 4, 9, 12, 21, 10, 2, 4, 9, 26, 25, 10, 75, 12, 2, 4, 9, 34, 25, 10, 2, 4, 9, 34, 25, 10, 2, 4, 9, 42, 2, 4, 9, 12, 21, 10, 2, 4, 9, 26, 25, 10, 95, 12, 2, 4, 9, 34, 2]

set_option maxRecDepth 100000 in
set_option maxHeartbeats 2000000 in
private theorem verified7 : ∀ j : Fin 50, Good234809 (350 + j.val + 3) (witness7[j.val]!) := by
  decide

private def witness8 : Array ℕ := #[4, 9, 12, 21, 10, 35, 12, 2, 4, 9, 42, 25, 10, 39, 12, 21, 34, 2, 4, 2, 4, 9, 10, 25, 10, 21, 12, 21, 42, 2, 4, 2, 4, 9, 10, 25, 10, 2, 4, 9, 78, 2, 4, 9, 12, 21, 10, 2, 4, 9]

set_option maxRecDepth 100000 in
set_option maxHeartbeats 2000000 in
private theorem verified8 : ∀ j : Fin 50, Good234809 (400 + j.val + 3) (witness8[j.val]!) := by
  decide

private def witness9 : Array ℕ := #[26, 25, 10, 75, 12, 2, 4, 9, 34, 2, 4, 2, 4, 9, 10, 2, 4, 9, 12, 21, 10, 35, 12, 21, 26, 35, 34, 2, 4, 9, 38, 25, 10, 95, 12, 2, 4, 9, 42, 2, 4, 9, 12, 21, 10, 35, 12, 2, 4, 9]

set_option maxRecDepth 100000 in
set_option maxHeartbeats 2000000 in
private theorem verified9 : ∀ j : Fin 50, Good234809 (450 + j.val + 3) (witness9[j.val]!) := by
  decide

private def witness10 : Array ℕ := #[54, 2, 4, 9, 12, 21, 10, 2, 4, 9, 26, 25, 10, 161, 12, 21, 38, 35, 34, 2, 4, 2, 4, 9, 10, 25, 10, 21, 12, 21, 42, 35, 26, 39, 26, 39, 34, 185, 34, 2, 4, 9, 54, 25, 10, 2, 4, 9, 42, 25]

set_option maxRecDepth 100000 in
set_option maxHeartbeats 2000000 in
private theorem verified10 : ∀ j : Fin 50, Good234809 (500 + j.val + 3) (witness10[j.val]!) := by
  decide

private def witness11 : Array ℕ := #[10, 93, 12, 21, 54, 2, 4, 9, 26, 25, 10, 2, 4, 9, 38, 25, 10, 2, 4, 2, 4, 9, 10, 25, 10, 2, 4, 9, 34, 25, 10, 39, 12, 21, 34, 2, 4, 9, 26, 25, 10, 2, 4, 9, 38, 25, 10, 2, 4, 2]

set_option maxRecDepth 100000 in
set_option maxHeartbeats 2000000 in
private theorem verified11 : ∀ j : Fin 50, Good234809 (550 + j.val + 3) (witness11[j.val]!) := by
  decide

private def witness12 : Array ℕ := #[4, 9, 10, 25, 10, 2, 4, 9, 34, 25, 10, 2, 4, 9, 34, 2, 4, 2, 4, 9, 10, 25, 10, 21, 12, 21, 42, 35, 26, 2, 4, 9, 34, 25, 10, 45, 12, 21, 72, 2, 4, 2, 4, 9, 10, 2, 4, 9, 12, 21]

set_option maxRecDepth 100000 in
set_option maxHeartbeats 2000000 in
private theorem verified12 : ∀ j : Fin 50, Good234809 (600 + j.val + 3) (witness12[j.val]!) := by
  decide

private def witness13 : Array ℕ := #[10, 2, 4, 9, 26, 25, 10, 2, 4, 2, 4, 9, 10, 25, 10, 21, 12, 21, 34, 35, 26, 2, 4, 9, 34, 2, 4, 9, 12, 21, 10, 2, 4, 9, 26, 25, 10, 161, 12, 2, 4, 9, 34, 25, 10, 39, 12, 21, 34, 2]

set_option maxRecDepth 100000 in
set_option maxHeartbeats 2000000 in
private theorem verified13 : ∀ j : Fin 50, Good234809 (650 + j.val + 3) (witness13[j.val]!) := by
  decide

private def witness14 : Array ℕ := #[4, 9, 26, 25, 10, 75, 12, 2, 4, 9, 42, 25, 10, 39, 12, 21, 34, 2, 4, 9, 26, 25, 10, 75, 12, 2, 4, 9, 42, 25, 10, 2, 4, 9, 34, 25, 10, 2, 4, 9, 126, 2, 4, 9, 12, 21, 10, 35, 12, 2]

set_option maxRecDepth 100000 in
set_option maxHeartbeats 2000000 in
private theorem verified14 : ∀ j : Fin 50, Good234809 (700 + j.val + 3) (witness14[j.val]!) := by
  decide

private def witness15 : Array ℕ := #[4, 9, 54, 25, 10, 2, 4, 9, 34, 2, 4, 9, 12, 21, 10, 35, 12, 2, 4, 9, 42, 2, 4, 9, 12, 21, 10, 35, 12, 21, 26, 35, 198, 75, 26, 2, 4, 9, 34, 25, 10, 45, 12, 21, 54, 2, 4, 9, 26, 25]

set_option maxRecDepth 100000 in
set_option maxHeartbeats 2000000 in
private theorem verified15 : ∀ j : Fin 50, Good234809 (750 + j.val + 3) (witness15[j.val]!) := by
  decide

private def witness16 : Array ℕ := #[10, 75, 12, 21, 38, 35, 54, 2, 4, 2, 4, 9, 10, 25, 10, 21, 12, 21, 72, 2, 4, 2, 4, 9, 10, 2, 4, 2, 4, 9, 10, 25, 10, 21, 12, 21, 34, 2, 4, 9, 26, 25, 10, 75, 12, 21, 38, 35, 42, 95]

set_option maxRecDepth 100000 in
set_option maxHeartbeats 2000000 in
private theorem verified16 : ∀ j : Fin 50, Good234809 (800 + j.val + 3) (witness16[j.val]!) := by
  decide

private def witness17 : Array ℕ := #[26, 2, 4, 9, 34, 2, 4, 2, 4, 9, 10, 2, 4, 9, 12, 21, 10, 35, 12, 21, 26, 35, 34, 95, 26, 2, 4, 9, 34, 2, 4, 2, 4, 9, 10, 2, 4, 9, 12, 21, 10, 35, 12, 21, 26, 35, 34, 95, 26, 39]

set_option maxRecDepth 100000 in
set_option maxHeartbeats 2000000 in
private theorem verified17 : ∀ j : Fin 50, Good234809 (850 + j.val + 3) (witness17[j.val]!) := by
  decide

private def witness18 : Array ℕ := #[38, 45, 34, 95, 38, 2, 4, 9, 42, 2, 4, 9, 12, 21, 10, 35, 12, 2, 4, 9, 54, 25, 10, 39, 12, 21, 34, 2, 4, 9, 26, 25, 10, 161, 12, 2, 4, 9, 42, 2, 4, 9, 12, 21, 10, 2, 4, 9, 26, 25]

set_option maxRecDepth 100000 in
set_option maxHeartbeats 2000000 in
private theorem verified18 : ∀ j : Fin 50, Good234809 (900 + j.val + 3) (witness18[j.val]!) := by
  decide

private def witness19 : Array ℕ := #[10, 2, 4, 9, 38, 25, 10, 95, 12, 21, 60, 35, 34, 161, 26, 2, 4, 9, 34, 2, 4, 9, 12, 21, 10, 2, 4, 9, 26, 25, 10, 2, 4, 9, 38, 25, 10, 95, 12, 2, 4, 9, 34, 25, 10, 2, 4, 9, 34, 25]

set_option maxRecDepth 100000 in
set_option maxHeartbeats 2000000 in
private theorem verified19 : ∀ j : Fin 50, Good234809 (950 + j.val + 3) (witness19[j.val]!) := by
  decide

private def witness20 : Array ℕ := #[10, 45, 12, 21, 42, 35, 34, 2, 4, 9, 42, 2, 4, 9, 12, 21, 10, 2, 4, 2, 4, 9, 10, 25, 10, 21, 12, 21, 34, 2, 4, 2, 4, 9, 10, 25, 10, 2, 4, 9, 42, 25, 10, 39, 12, 21, 34, 2, 4, 2]

set_option maxRecDepth 100000 in
set_option maxHeartbeats 2000000 in
private theorem verified20 : ∀ j : Fin 50, Good234809 (1000 + j.val + 3) (witness20[j.val]!) := by
  decide

private def witness21 : Array ℕ := #[4, 9, 10, 25, 10, 21, 12, 21, 42, 2, 4, 2, 4, 9, 10, 25, 10, 2, 4, 9, 78, 25, 10, 39, 12, 21, 34, 35, 34, 45, 26, 39, 54, 75, 34, 2, 4, 9, 42, 2, 4, 2, 4, 9, 10, 2, 4, 9, 12, 21]

set_option maxRecDepth 100000 in
set_option maxHeartbeats 2000000 in
private theorem verified21 : ∀ j : Fin 50, Good234809 (1050 + j.val + 3) (witness21[j.val]!) := by
  decide

private def witness22 : Array ℕ := #[10, 2, 4, 9, 26, 25, 10, 2, 4, 9, 38, 25, 10, 95, 12, 2, 4, 9, 34, 25, 10, 2, 4, 9, 34, 25, 10, 2, 4, 9, 42, 25, 10, 93, 12, 21, 42, 35, 34, 93, 26, 39, 54, 95, 34, 99, 38, 45, 72, 2]

set_option maxRecDepth 100000 in
set_option maxHeartbeats 2000000 in
private theorem verified22 : ∀ j : Fin 50, Good234809 (1100 + j.val + 3) (witness22[j.val]!) := by
  decide

private def witness23 : Array ℕ := #[4, 2, 4, 9, 10, 25, 10, 21, 12, 21, 78, 2, 4, 9, 26, 25, 10, 185, 12, 2, 4, 9, 114, 25, 10, 39, 12, 21, 34, 2, 4, 9, 26, 25, 10, 2, 4, 9, 38, 25, 10, 2, 4, 9, 60, 25, 10, 161, 12, 2]

set_option maxRecDepth 100000 in
set_option maxHeartbeats 2000000 in
private theorem verified23 : ∀ j : Fin 50, Good234809 (1150 + j.val + 3) (witness23[j.val]!) := by
  decide

private def witness24 : Array ℕ := #[4, 9, 34, 25, 10, 39, 12, 21, 34, 35, 38, 2, 4, 9, 42, 2, 4, 9, 12, 21, 10, 2, 4, 9, 26, 25, 10, 2, 4, 2, 4, 9, 10, 25, 10, 2, 4, 9, 34, 25, 10, 39, 12, 21, 34, 35, 34, 2, 4, 9]

set_option maxRecDepth 100000 in
set_option maxHeartbeats 2000000 in
private theorem verified24 : ∀ j : Fin 50, Good234809 (1200 + j.val + 3) (witness24[j.val]!) := by
  decide

private def witness25 : Array ℕ := #[42, 25, 10, 93, 12, 21, 42, 2, 4, 9, 26, 25, 10, 75, 12, 21, 38, 35, 72, 75, 26, 39, 60, 99, 34, 2, 4, 2, 4, 9, 10, 2, 4, 9, 12, 21, 10, 2, 4, 2, 4, 9, 10, 25, 10, 2, 4, 9, 34, 2]

set_option maxRecDepth 100000 in
set_option maxHeartbeats 2000000 in
private theorem verified25 : ∀ j : Fin 50, Good234809 (1250 + j.val + 3) (witness25[j.val]!) := by
  decide

private def witness26 : Array ℕ := #[4, 2, 4, 9, 10, 2, 4, 9, 12, 21, 10, 35, 12, 21, 26, 35, 34, 2, 4, 2, 4, 9, 10, 25, 10, 2, 4, 9, 42, 25, 10, 39, 12, 21, 34, 35, 34, 45, 26, 39, 54, 95, 34, 99, 38, 45, 42, 95, 42, 93]

set_option maxRecDepth 100000 in
set_option maxHeartbeats 2000000 in
private theorem verified26 : ∀ j : Fin 50, Good234809 (1300 + j.val + 3) (witness26[j.val]!) := by
  decide

private def witness27 : Array ℕ := #[98, 75, 54, 75, 42, 99, 98, 93, 78, 2, 4, 9, 60, 25, 10, 2, 4, 9, 60, 25, 10, 2, 4, 9, 98, 25, 10, 329, 12, 2, 4, 9, 34, 25, 10, 39, 12, 21, 34, 35, 38, 45, 26, 39, 42, 539, 34, 2, 4, 9]

set_option maxRecDepth 100000 in
set_option maxHeartbeats 2000000 in
private theorem verified27 : ∀ j : Fin 50, Good234809 (1350 + j.val + 3) (witness27[j.val]!) := by
  decide

private def witness28 : Array ℕ := #[42, 25, 10, 93, 12, 21, 54, 2, 4, 9, 26, 25, 10, 75, 12, 21, 38, 35, 72, 95, 26, 2, 4, 9, 34, 2, 4, 2, 4, 9, 10, 2, 4, 9, 12, 21, 10, 2, 4, 9, 26, 25, 10, 95, 12, 2, 4, 9, 34, 2]

set_option maxRecDepth 100000 in
set_option maxHeartbeats 2000000 in
private theorem verified28 : ∀ j : Fin 50, Good234809 (1400 + j.val + 3) (witness28[j.val]!) := by
  decide

private def witness29 : Array ℕ := #[4, 2, 4, 9, 10, 25, 10, 2, 4, 9, 42, 25, 10, 39, 12, 21, 34, 35, 34, 2, 4, 9, 54, 25, 10, 99, 12, 21, 42, 2, 4, 2, 4, 9, 10, 2, 4, 2, 4, 9, 10, 2, 4, 9, 12, 21, 10, 2, 4, 9]

set_option maxRecDepth 100000 in
set_option maxHeartbeats 2000000 in
private theorem verified29 : ∀ j : Fin 50, Good234809 (1450 + j.val + 3) (witness29[j.val]!) := by
  decide

private def witness30 : Array ℕ := #[26, 25, 10, 75, 12, 21, 38, 35, 34, 2, 4, 9, 60, 25, 10, 75, 12, 21, 134, 35, 42, 2, 4, 9, 60, 25, 10, 185, 12, 2, 4, 9, 54, 25, 10, 39, 12, 21, 34, 35, 38, 2, 4, 9, 54, 25, 10, 2, 4, 9]

set_option maxRecDepth 100000 in
set_option maxHeartbeats 2000000 in
private theorem verified30 : ∀ j : Fin 50, Good234809 (1500 + j.val + 3) (witness30[j.val]!) := by
  decide

private def witness31 : Array ℕ := #[42, 2, 4, 9, 12, 21, 10, 2, 4, 9, 26, 25, 10, 75, 12, 2, 4, 9, 34, 2, 4, 9, 12, 21, 10, 35, 12, 2, 4, 9, 42, 2, 4, 9, 12, 21, 10, 35, 12, 21, 26, 35, 54, 161, 26, 2, 4, 9, 34, 2]

set_option maxRecDepth 100000 in
set_option maxHeartbeats 2000000 in
private theorem verified31 : ∀ j : Fin 50, Good234809 (1550 + j.val + 3) (witness31[j.val]!) := by
  decide

private def witness32 : Array ℕ := #[4, 9, 12, 21, 10, 2, 4, 2, 4, 9, 10, 2, 4, 9, 12, 21, 10, 2, 4, 2, 4, 9, 10, 25, 10, 2, 4, 9, 34, 25, 10, 39, 12, 21, 34, 2, 4, 9, 26, 25, 10, 75, 12, 21, 38, 35, 42, 95, 26, 39]

set_option maxRecDepth 100000 in
set_option maxHeartbeats 2000000 in
private theorem verified32 : ∀ j : Fin 50, Good234809 (1600 + j.val + 3) (witness32[j.val]!) := by
  decide

private def witness33 : Array ℕ := #[60, 75, 34, 75, 38, 2, 4, 9, 72, 25, 10, 2, 4, 9, 42, 2, 4, 2, 4, 9, 10, 25, 10, 21, 12, 21, 114, 35, 26, 39, 26, 39, 34, 95, 34, 45, 38, 45, 78, 75, 42, 2, 4, 9, 42, 2, 4, 2, 4, 9]

set_option maxRecDepth 100000 in
set_option maxHeartbeats 2000000 in
private theorem verified33 : ∀ j : Fin 50, Good234809 (1650 + j.val + 3) (witness33[j.val]!) := by
  decide

private def witness34 : Array ℕ := #[10, 25, 10, 21, 12, 21, 126, 2, 4, 9, 26, 25, 10, 95, 12, 21, 38, 35, 78, 2, 4, 2, 4, 9, 10, 25, 10, 21, 12, 21, 54, 2, 4, 9, 26, 25, 10, 185, 12, 2, 4, 9, 54, 25, 10, 2, 4, 9, 34, 25]

set_option maxRecDepth 100000 in
set_option maxHeartbeats 2000000 in
private theorem verified34 : ∀ j : Fin 50, Good234809 (1700 + j.val + 3) (witness34[j.val]!) := by
  decide

private def witness35 : Array ℕ := #[10, 2, 4, 9, 54, 25, 10, 2, 4, 9, 42, 25, 10, 93, 12, 21, 54, 35, 34, 99, 26, 39, 78, 75, 34, 2, 4, 9, 72, 25, 10, 2, 4, 9, 78, 2, 4, 2, 4, 9, 10, 25, 10, 21, 12, 21, 114, 35, 26, 2]

set_option maxRecDepth 100000 in
set_option maxHeartbeats 2000000 in
private theorem verified35 : ∀ j : Fin 50, Good234809 (1750 + j.val + 3) (witness35[j.val]!) := by
  decide

private def witness36 : Array ℕ := #[4, 9, 34, 25, 10, 45, 12, 21, 114, 2, 4, 9, 26, 25, 10, 75, 12, 21, 38, 35, 54, 2, 4, 9, 60, 25, 10, 161, 12, 2, 4, 9, 72, 25, 10, 39, 12, 21, 34, 35, 38, 45, 26, 39, 54, 2, 4, 9, 38, 25]

set_option maxRecDepth 100000 in
set_option maxHeartbeats 2000000 in
private theorem verified36 : ∀ j : Fin 50, Good234809 (1800 + j.val + 3) (witness36[j.val]!) := by
  decide

private def witness37 : Array ℕ := #[10, 95, 12, 21, 98, 35, 54, 161, 26, 2, 4, 9, 34, 25, 10, 2, 4, 9, 72, 2, 4, 2, 4, 9, 10, 2, 4, 2, 4, 9, 10, 25, 10, 21, 12, 21, 34, 2, 4, 9, 26, 25, 10, 75, 12, 21, 38, 35, 42, 2]

set_option maxRecDepth 100000 in
set_option maxHeartbeats 2000000 in
private theorem verified37 : ∀ j : Fin 50, Good234809 (1850 + j.val + 3) (witness37[j.val]!) := by
  decide

private def witness38 : Array ℕ := #[4, 9, 60, 25, 10, 2, 4, 9, 60, 25, 10, 2, 4, 9, 60, 25, 10, 185, 12, 21, 60, 35, 34, 305, 26, 39, 98, 95, 34, 2, 4, 2, 4, 9, 10, 25, 10, 21, 12, 21, 42, 35, 26, 39, 26, 39, 34, 2, 4, 2]

set_option maxRecDepth 100000 in
set_option maxHeartbeats 2000000 in
private theorem verified38 : ∀ j : Fin 50, Good234809 (1900 + j.val + 3) (witness38[j.val]!) := by
  decide

private def witness39 : Array ℕ := #[4, 9, 10, 25, 10, 21, 12, 21, 42, 35, 26, 39, 26, 39, 34, 75, 34, 45, 38, 45, 144, 2, 4, 9, 60, 25, 10, 2, 4, 9, 350, 25, 10, 75, 12, 2, 4, 9, 34, 25, 10, 2, 4, 9, 34, 2, 4, 2, 4, 9]

set_option maxRecDepth 100000 in
set_option maxHeartbeats 2000000 in
private theorem verified39 : ∀ j : Fin 50, Good234809 (1950 + j.val + 3) (witness39[j.val]!) := by
  decide

private def witness40 : Array ℕ := #[10, 2, 4, 9, 12, 21, 10, 35, 12, 2, 4, 9, 34, 25, 10, 2, 4, 9, 34, 25, 10, 45, 12, 21, 42, 2, 4, 2, 4, 9, 10, 25, 10, 21, 12, 21, 54, 2, 4, 9, 26, 25, 10, 75, 12, 21, 38, 35, 72, 75]

set_option maxRecDepth 100000 in
set_option maxHeartbeats 2000000 in
private theorem verified40 : ∀ j : Fin 50, Good234809 (2000 + j.val + 3) (witness40[j.val]!) := by
  decide

private def witness41 : Array ℕ := #[26, 2, 4, 9, 34, 25, 10, 45, 12, 21, 54, 2, 4, 9, 26, 25, 10, 2, 4, 9, 38, 25, 10, 95, 12, 21, 134, 35, 34, 2, 4, 2, 4, 9, 10, 2, 4, 2, 4, 9, 10, 25, 10, 21, 12, 21, 34, 2, 4, 9]

set_option maxRecDepth 100000 in
set_option maxHeartbeats 2000000 in
private theorem verified41 : ∀ j : Fin 50, Good234809 (2050 + j.val + 3) (witness41[j.val]!) := by
  decide

private def witness42 : Array ℕ := #[26, 25, 10, 95, 12, 21, 38, 35, 42, 2, 4, 2, 4, 9, 10, 25, 10, 21, 12, 21, 54, 35, 26, 39, 26, 39, 34, 2, 4, 2, 4, 9, 10, 25, 10, 2, 4, 9, 42, 2, 4, 2, 4, 9, 10, 25, 10, 21, 12, 21]

set_option maxRecDepth 100000 in
set_option maxHeartbeats 2000000 in
private theorem verified42 : ∀ j : Fin 50, Good234809 (2100 + j.val + 3) (witness42[j.val]!) := by
  decide

private def witness43 : Array ℕ := #[78, 2, 4, 9, 26, 25, 10, 95, 12, 2, 4, 9, 54, 25, 10, 39, 12, 21, 34, 35, 38, 45, 26, 39, 54, 75, 34, 2, 4, 9, 42, 25, 10, 93, 12, 21, 54, 35, 42, 99, 26, 39, 78, 75, 34, 195, 38, 45, 72, 95]

set_option maxRecDepth 100000 in
set_option maxHeartbeats 2000000 in
private theorem verified43 : ∀ j : Fin 50, Good234809 (2150 + j.val + 3) (witness43[j.val]!) := by
  decide

private def witness44 : Array ℕ := #[126, 2, 4, 9, 78, 2, 4, 9, 12, 21, 10, 2, 4, 9, 26, 25, 10, 185, 12, 2, 4, 9, 34, 25, 10, 39, 12, 21, 34, 35, 38, 45, 26, 39, 42, 2, 4, 2, 4, 9, 10, 2, 4, 9, 12, 21, 10, 35, 12, 2]

set_option maxRecDepth 100000 in
set_option maxHeartbeats 2000000 in
private theorem verified44 : ∀ j : Fin 50, Good234809 (2200 + j.val + 3) (witness44[j.val]!) := by
  decide

private def witness45 : Array ℕ := #[4, 9, 34, 25, 10, 39, 12, 21, 34, 35, 38, 45, 26, 39, 42, 2, 4, 2, 4, 9, 10, 2, 4, 9, 12, 21, 10, 35, 12, 2, 4, 9, 34, 25, 10, 2, 4, 9, 34, 25, 10, 2, 4, 9, 42, 2, 4, 9, 12, 21]

set_option maxRecDepth 100000 in
set_option maxHeartbeats 2000000 in
private theorem verified45 : ∀ j : Fin 50, Good234809 (2250 + j.val + 3) (witness45[j.val]!) := by
  decide

private def witness46 : Array ℕ := #[10, 35, 12, 21, 26, 35, 54, 2, 4, 2, 4, 9, 10, 25, 10, 21, 12, 21, 72, 35, 26, 39, 26, 39, 34, 75, 34, 45, 38, 45, 54, 2, 4, 9, 60, 25, 10, 2, 4, 2, 4, 9, 10, 25, 10, 2, 4, 9, 34, 2]

set_option maxRecDepth 100000 in
set_option maxHeartbeats 2000000 in
private theorem verified46 : ∀ j : Fin 50, Good234809 (2300 + j.val + 3) (witness46[j.val]!) := by
  decide

private def witness47 : Array ℕ := #[4, 9, 12, 21, 10, 2, 4, 9, 26, 25, 10, 95, 12, 21, 38, 35, 34, 95, 26, 2, 4, 9, 34, 25, 10, 2, 4, 9, 42, 2, 4, 2, 4, 9, 10, 25, 10, 2, 4, 9, 54, 2, 4, 9, 12, 21, 10, 2, 4, 9]

set_option maxRecDepth 100000 in
set_option maxHeartbeats 2000000 in
private theorem verified47 : ∀ j : Fin 50, Good234809 (2350 + j.val + 3) (witness47[j.val]!) := by
  decide

private def witness48 : Array ℕ := #[26, 25, 10, 75, 12, 21, 38, 35, 34, 2, 4, 9, 60, 25, 10, 2, 4, 9, 60, 25, 10, 2, 4, 9, 60, 25, 10, 185, 12, 21, 60, 35, 34, 305, 26, 2, 4, 9, 34, 2, 4, 9, 12, 21, 10, 2, 4, 9, 26, 25]

set_option maxRecDepth 100000 in
set_option maxHeartbeats 2000000 in
private theorem verified48 : ∀ j : Fin 50, Good234809 (2400 + j.val + 3) (witness48[j.val]!) := by
  decide

private def witness49 : Array ℕ := #[10, 305, 12, 21, 38, 35, 34, 2, 4, 9, 146, 25, 10, 161, 12, 2, 4, 9, 42, 25, 10, 2, 4, 9, 34, 2, 4, 9, 12, 21, 10, 35, 12, 21, 26, 35, 42, 95, 26, 39, 38, 45, 34, 95, 38, 45, 192, 93, 78, 75]

set_option maxRecDepth 100000 in
set_option maxHeartbeats 2000000 in
private theorem verified49 : ∀ j : Fin 50, Good234809 (2450 + j.val + 3) (witness49[j.val]!) := by
  decide

private def witness50 : Array ℕ := #[42, 2, 4, 9, 42, 25, 10, 93, 12, 21, 54, 35, 72, 99, 26, 39, 114, 329, 34, 2, 4, 9, 72, 25, 10, 189, 12, 21, 78, 2, 4, 9, 26, 25, 10, 75, 12, 2, 4, 9, 144, 2, 4, 9, 12, 21, 10, 2, 4, 2]

set_option maxRecDepth 100000 in
set_option maxHeartbeats 2000000 in
private theorem verified50 : ∀ j : Fin 50, Good234809 (2500 + j.val + 3) (witness50[j.val]!) := by
  decide

private def witness51 : Array ℕ := #[4, 9, 10, 25, 10, 2, 4, 9, 34, 25, 10, 39, 12, 21, 34, 35, 34, 45, 26, 39, 42, 75, 34, 93, 38, 45, 42, 2, 4, 9, 60, 25, 10, 75, 12, 21, 134, 35, 72, 2, 4, 2, 4, 9, 10, 25, 10, 21, 12, 21]

set_option maxRecDepth 100000 in
set_option maxHeartbeats 2000000 in
private theorem verified51 : ∀ j : Fin 50, Good234809 (2550 + j.val + 3) (witness51[j.val]!) := by
  decide

private def witness52 : Array ℕ := #[78, 35, 26, 39, 26, 39, 34, 2, 4, 9, 38, 25, 10, 95, 12, 2, 4, 9, 42, 2, 4, 9, 12, 21, 10, 35, 12, 21, 26, 35, 78, 2, 4, 9, 38, 25, 10, 95, 12, 21, 204, 35, 54, 161, 26, 2, 4, 9, 34, 25]

set_option maxRecDepth 100000 in
set_option maxHeartbeats 2000000 in
private theorem verified52 : ∀ j : Fin 50, Good234809 (2600 + j.val + 3) (witness52[j.val]!) := by
  decide

private def witness53 : Array ℕ := #[10, 45, 12, 21, 54, 2, 4, 2, 4, 9, 10, 2, 4, 9, 12, 21, 10, 35, 12, 2, 4, 9, 34, 25, 10, 2, 4, 9, 34, 25, 10, 2, 4, 9, 42, 2, 4, 2, 4, 9, 10, 2, 4, 9, 12, 21, 10, 2, 4, 9]

set_option maxRecDepth 100000 in
set_option maxHeartbeats 2000000 in
private theorem verified53 : ∀ j : Fin 50, Good234809 (2650 + j.val + 3) (witness53[j.val]!) := by
  decide

private def witness54 : Array ℕ := #[26, 25, 10, 75, 12, 2, 4, 9, 34, 2, 4, 2, 4, 9, 10, 25, 10, 2, 4, 9, 42, 25, 10, 39, 12, 21, 34, 2, 4, 2, 4, 9, 10, 25, 10, 21, 12, 21, 42, 2, 4, 9, 26, 25, 10, 75, 12, 2, 4, 9]

set_option maxRecDepth 100000 in
set_option maxHeartbeats 2000000 in
private theorem verified54 : ∀ j : Fin 50, Good234809 (2700 + j.val + 3) (witness54[j.val]!) := by
  decide

private def witness55 : Array ℕ := #[78, 2, 4, 9, 12, 21, 10, 35, 12, 21, 26, 35, 54, 75, 26, 2, 4, 9, 34, 25, 10, 45, 12, 21, 54, 2, 4, 9, 26, 25, 10, 75, 12, 21, 38, 35, 54, 2, 4, 2, 4, 9, 10, 25, 10, 2, 4, 9, 72, 2]

set_option maxRecDepth 100000 in
set_option maxHeartbeats 2000000 in
private theorem verified55 : ∀ j : Fin 50, Good234809 (2750 + j.val + 3) (witness55[j.val]!) := by
  decide

private def witness56 : Array ℕ := #[4, 2, 4, 9, 10, 25, 10, 21, 12, 21, 54, 35, 26, 39, 26, 39, 34, 2, 4, 9, 38, 25, 10, 75, 12, 21, 194, 35, 42, 75, 26, 2, 4, 9, 34, 2, 4, 9, 12, 21, 10, 2, 4, 9, 26, 25, 10, 329, 12, 2]

set_option maxRecDepth 100000 in
set_option maxHeartbeats 2000000 in
private theorem verified56 : ∀ j : Fin 50, Good234809 (2800 + j.val + 3) (witness56[j.val]!) := by
  decide

private def witness57 : Array ℕ := #[4, 9, 34, 25, 10, 2, 4, 9, 34, 2, 4, 9, 12, 21, 10, 35, 12, 21, 26, 35, 42, 95, 26, 39, 38, 45, 34, 2, 4, 9, 240, 25, 10, 75, 12, 2, 4, 9, 42, 25, 10, 39, 12, 21, 34, 2, 4, 9, 26, 25]

set_option maxRecDepth 100000 in
set_option maxHeartbeats 2000000 in
private theorem verified57 : ∀ j : Fin 50, Good234809 (2850 + j.val + 3) (witness57[j.val]!) := by
  decide

private def witness58 : Array ℕ := #[10, 2, 4, 9, 38, 25, 10, 2, 4, 9, 98, 25, 10, 161, 12, 2, 4, 9, 34, 25, 10, 39, 12, 21, 34, 2, 4, 9, 26, 25, 10, 395, 12, 21, 38, 35, 42, 2, 4, 9, 98, 25, 10, 161, 12, 21, 194, 35, 72, 75]

set_option maxRecDepth 100000 in
set_option maxHeartbeats 2000000 in
private theorem verified58 : ∀ j : Fin 50, Good234809 (2900 + j.val + 3) (witness58[j.val]!) := by
  decide

private def witness59 : Array ℕ := #[26, 2, 4, 9, 34, 2, 4, 9, 12, 21, 10, 2, 4, 9, 26, 25, 10, 2, 4, 2, 4, 9, 10, 25, 10, 21, 12, 21, 34, 35, 26, 39, 26, 39, 34, 75, 34, 45, 38, 45, 42, 95, 98, 93, 60, 75, 42, 2, 4, 2]

set_option maxRecDepth 100000 in
set_option maxHeartbeats 2000000 in
private theorem verified59 : ∀ j : Fin 50, Good234809 (2950 + j.val + 3) (witness59[j.val]!) := by
  decide

private def witness60 : Array ℕ := #[4, 9, 10, 25, 10, 21, 12, 21, 72, 2, 4, 9, 26, 25, 10, 305, 12, 2, 4, 9, 78, 2, 4, 9, 12, 21, 10, 35, 12, 21, 26, 35, 54, 75, 26, 2, 4, 9, 34, 2, 4, 9, 12, 21, 10, 35, 12, 2, 4, 9]

set_option maxRecDepth 100000 in
set_option maxHeartbeats 2000000 in
private theorem verified60 : ∀ j : Fin 50, Good234809 (3000 + j.val + 3) (witness60[j.val]!) := by
  decide

private def witness61 : Array ℕ := #[42, 25, 10, 39, 12, 21, 34, 35, 38, 2, 4, 9, 78, 25, 10, 2, 4, 9, 42, 25, 10, 93, 12, 21, 54, 35, 34, 2, 4, 9, 168, 2, 4, 9, 12, 21, 10, 2, 4, 9, 26, 25, 10, 75, 12, 21, 38, 35, 34, 75]

set_option maxRecDepth 100000 in
set_option maxHeartbeats 2000000 in
private theorem verified61 : ∀ j : Fin 50, Good234809 (3050 + j.val + 3) (witness61[j.val]!) := by
  decide

private def witness62 : Array ℕ := #[26, 39, 60, 95, 34, 161, 38, 2, 4, 9, 42, 25, 10, 93, 12, 21, 42, 2, 4, 2, 4, 9, 10, 25, 10, 21, 12, 21, 72, 35, 26, 39, 26, 39, 34, 2, 4, 9, 38, 25, 10, 75, 12, 21, 134, 35, 42, 161, 26, 39]

set_option maxRecDepth 100000 in
set_option maxHeartbeats 2000000 in
private theorem verified62 : ∀ j : Fin 50, Good234809 (3100 + j.val + 3) (witness62[j.val]!) := by
  decide

private def witness63 : Array ℕ := #[60, 75, 34, 75, 38, 45, 194, 95, 114, 185, 60, 2, 4, 9, 42, 2, 4, 2, 4, 9, 10, 25, 10, 21, 12, 21, 126, 35, 26, 2, 4, 9, 34, 25, 10, 2, 4, 9, 78, 2, 4, 9, 12, 21, 10, 35, 12, 21, 26, 35]

set_option maxRecDepth 100000 in
set_option maxHeartbeats 2000000 in
private theorem verified63 : ∀ j : Fin 50, Good234809 (3150 + j.val + 3) (witness63[j.val]!) := by
  decide

private def witness64 : Array ℕ := #[54, 2, 4, 9, 38, 25, 10, 2, 4, 9, 60, 25, 10, 75, 12, 2, 4, 9, 34, 2, 4, 9, 12, 21, 10, 35, 12, 2, 4, 9, 42, 25, 10, 39, 12, 21, 34, 35, 38, 45, 26, 39, 54, 161, 34, 99, 38, 45, 42, 2]

set_option maxRecDepth 100000 in
set_option maxHeartbeats 2000000 in
private theorem verified64 : ∀ j : Fin 50, Good234809 (3200 + j.val + 3) (witness64[j.val]!) := by
  decide

private def witness65 : Array ℕ := #[4, 2, 4, 9, 10, 2, 4, 2, 4, 9, 10, 25, 10, 21, 12, 21, 34, 35, 26, 2, 4, 9, 34, 25, 10, 45, 12, 21, 42, 35, 42, 93, 26, 39, 42, 75, 34, 93, 38, 45, 54, 75, 54, 99, 60, 99, 72, 2, 4, 2]

set_option maxRecDepth 100000 in
set_option maxHeartbeats 2000000 in
private theorem verified65 : ∀ j : Fin 50, Good234809 (3250 + j.val + 3) (witness65[j.val]!) := by
  decide

private def witness66 : Array ℕ := #[4, 9, 10, 25, 10, 2, 4, 9, 78, 25, 10, 2, 4, 9, 34, 25, 10, 2, 4, 9, 168, 2, 4, 9, 12, 21, 10, 2, 4, 2, 4, 9, 10, 25, 10, 21, 12, 21, 34, 35, 26, 2, 4, 9, 34, 2, 4, 9, 12, 21]

set_option maxRecDepth 100000 in
set_option maxHeartbeats 2000000 in
private theorem verified66 : ∀ j : Fin 50, Good234809 (3300 + j.val + 3) (witness66[j.val]!) := by
  decide

private def witness67 : Array ℕ := #[10, 35, 12, 21, 26, 35, 42, 2, 4, 2, 4, 9, 10, 25, 10, 21, 12, 21, 72, 2, 4, 2, 4, 9, 10, 25, 10, 21, 12, 21, 54, 35, 26, 39, 26, 39, 34, 2, 4, 2, 4, 9, 10, 25, 10, 21, 12, 21, 42, 35]

set_option maxRecDepth 100000 in
set_option maxHeartbeats 2000000 in
private theorem verified67 : ∀ j : Fin 50, Good234809 (3350 + j.val + 3) (witness67[j.val]!) := by
  decide

private def witness68 : Array ℕ := #[26, 39, 26, 39, 34, 2, 4, 9, 38, 25, 10, 2, 4, 9, 60, 25, 10, 161, 12, 21, 386, 35, 34, 75, 26, 39, 98, 95, 34, 185, 38, 2, 4, 9, 42, 25, 10, 93, 12, 21, 42, 35, 78, 93, 26, 39, 54, 2, 4, 9]

set_option maxRecDepth 100000 in
set_option maxHeartbeats 2000000 in
private theorem verified68 : ∀ j : Fin 50, Good234809 (3400 + j.val + 3) (witness68[j.val]!) := by
  decide

private def witness69 : Array ℕ := #[38, 25, 10, 95, 12, 2, 4, 9, 72, 2, 4, 2, 4, 9, 10, 2, 4, 2, 4, 9, 10, 25, 10, 21, 12, 21, 34, 35, 26, 39, 26, 39, 34, 95, 34, 45, 38, 45, 42, 2, 4, 9, 240, 25, 10, 75, 12, 2, 4, 9]

set_option maxRecDepth 100000 in
set_option maxHeartbeats 2000000 in
private theorem verified69 : ∀ j : Fin 50, Good234809 (3450 + j.val + 3) (witness69[j.val]!) := by
  decide

private def witness70 : Array ℕ := #[54, 25, 10, 39, 12, 21, 34, 35, 38, 2, 4, 9, 72, 25, 10, 2, 4, 9, 42, 25, 10, 93, 12, 21, 54, 2, 4, 2, 4, 9, 10, 2, 4, 9, 12, 21, 10, 2, 4, 2, 4, 9, 10, 25, 10, 2, 4, 9, 34, 25]

set_option maxRecDepth 100000 in
set_option maxHeartbeats 2000000 in
private theorem verified70 : ∀ j : Fin 50, Good234809 (3500 + j.val + 3) (witness70[j.val]!) := by
  decide

private def witness71 : Array ℕ := #[10, 39, 12, 21, 34, 2, 4, 2, 4, 9, 10, 25, 10, 21, 12, 21, 42, 35, 26, 2, 4, 9, 34, 25, 10, 45, 12, 21, 72, 2, 4, 2, 4, 9, 10, 25, 10, 21, 12, 21, 54, 2, 4, 9, 26, 25, 10, 161, 12, 21]

set_option maxRecDepth 100000 in
set_option maxHeartbeats 2000000 in
private theorem verified71 : ∀ j : Fin 50, Good234809 (3550 + j.val + 3) (witness71[j.val]!) := by
  decide

private def witness72 : Array ℕ := #[38, 35, 72, 75, 26, 2, 4, 9, 34, 25, 10, 2, 4, 9, 54, 2, 4, 9, 12, 21, 10, 2, 4, 9, 26, 25, 10, 95, 12, 2, 4, 9, 34, 25, 10, 2, 4, 9, 34, 25, 10, 2, 4, 9, 42, 25, 10, 93, 12, 21]

set_option maxRecDepth 100000 in
set_option maxHeartbeats 2000000 in
private theorem verified72 : ∀ j : Fin 50, Good234809 (3600 + j.val + 3) (witness72[j.val]!) := by
  decide

private def witness73 : Array ℕ := #[42, 35, 34, 93, 26, 39, 54, 2, 4, 9, 38, 25, 10, 75, 12, 21, 98, 35, 72, 2, 4, 2, 4, 9, 10, 2, 4, 9, 12, 21, 10, 35, 12, 21, 26, 35, 34, 329, 26, 2, 4, 9, 34, 25, 10, 2, 4, 9, 42, 2]

set_option maxRecDepth 100000 in
set_option maxHeartbeats 2000000 in
private theorem verified73 : ∀ j : Fin 50, Good234809 (3650 + j.val + 3) (witness73[j.val]!) := by
  decide

private def witness74 : Array ℕ := #[4, 9, 12, 21, 10, 35, 12, 2, 4, 9, 54, 25, 10, 39, 12, 21, 34, 2, 4, 9, 26, 25, 10, 75, 12, 2, 4, 9, 42, 25, 10, 2, 4, 9, 34, 25, 10, 2, 4, 9, 168, 25, 10, 201, 12, 21, 42, 35, 34, 93]

set_option maxRecDepth 100000 in
set_option maxHeartbeats 2000000 in
private theorem verified74 : ∀ j : Fin 50, Good234809 (3700 + j.val + 3) (witness74[j.val]!) := by
  decide

private def witness75 : Array ℕ := #[26, 39, 54, 95, 34, 99, 38, 45, 126, 2, 4, 9, 98, 25, 10, 2, 4, 2, 4, 9, 10, 25, 10, 21, 12, 21, 34, 2, 4, 9, 26, 25, 10, 329, 12, 21, 38, 35, 42, 95, 26, 2, 4, 9, 34, 2, 4, 9, 12, 21]

set_option maxRecDepth 100000 in
set_option maxHeartbeats 2000000 in
private theorem verified75 : ∀ j : Fin 50, Good234809 (3750 + j.val + 3) (witness75[j.val]!) := by
  decide

private def witness76 : Array ℕ := #[10, 2, 4, 9, 26, 25, 10, 185, 12, 21, 38, 35, 34, 95, 26, 39, 192, 95, 34, 2, 4, 2, 4, 9, 10, 25, 10, 21, 12, 21, 42, 2, 4, 9, 26, 25, 10, 545, 12, 21, 38, 35, 72, 95, 26, 2, 4, 9, 34, 2]

set_option maxRecDepth 100000 in
set_option maxHeartbeats 2000000 in
private theorem verified76 : ∀ j : Fin 50, Good234809 (3800 + j.val + 3) (witness76[j.val]!) := by
  decide

private def witness77 : Array ℕ := #[4, 2, 4, 9, 10, 25, 10, 21, 12, 21, 42, 2, 4, 9, 26, 25, 10, 95, 12, 21, 38, 35, 78, 95, 26, 2, 4, 9, 34, 2, 4, 9, 12, 21, 10, 35, 12, 2, 4, 9, 42, 25, 10, 39, 12, 21, 34, 35, 38, 45]

set_option maxRecDepth 100000 in
set_option maxHeartbeats 2000000 in
private theorem verified77 : ∀ j : Fin 50, Good234809 (3850 + j.val + 3) (witness77[j.val]!) := by
  decide

private def witness78 : Array ℕ := #[26, 39, 78, 161, 34, 2, 4, 9, 42, 2, 4, 9, 12, 21, 10, 2, 4, 2, 4, 9, 10, 2, 4, 9, 12, 21, 10, 2, 4, 2, 4, 9, 10, 25, 10, 21, 12, 21, 34, 35, 26, 2, 4, 9, 34, 2, 4, 9, 12, 21]

set_option maxRecDepth 100000 in
set_option maxHeartbeats 2000000 in
private theorem verified78 : ∀ j : Fin 50, Good234809 (3900 + j.val + 3) (witness78[j.val]!) := by
  decide

private def witness79 : Array ℕ := #[10, 35, 12, 21, 26, 35, 42, 161, 26, 39, 38, 45, 34, 75, 38, 2, 4, 9, 72, 25, 10, 135, 12, 21, 42, 35, 54, 93, 26, 39, 54, 185, 34, 99, 38, 45, 114, 2, 4, 9, 146, 25, 10, 161, 12, 21, 98, 35, 78, 2]

set_option maxRecDepth 100000 in
set_option maxHeartbeats 2000000 in
private theorem verified79 : ∀ j : Fin 50, Good234809 (3950 + j.val + 3) (witness79[j.val]!) := by
  decide

set_option maxHeartbeats 1000000 in
theorem OMA.solution : OMA.R_OeisA234809_conjecture_R1.H1 := by
  intro n hlo hhi
  let q := (n - 3) / 50
  let j : Fin 50 := ⟨(n - 3) % 50, Nat.mod_lt _ (by decide)⟩
  have hq : q < 80 := by dsimp [q]; omega
  have hsplit : n = 50 * q + j.val + 3 := by dsimp [q, j]; omega
  have hgood : ∃ m, Good234809 n m := by
    rw [hsplit]
    interval_cases q
    · exact ⟨_, verified0 j⟩
    · exact ⟨_, verified1 j⟩
    · exact ⟨_, verified2 j⟩
    · exact ⟨_, verified3 j⟩
    · exact ⟨_, verified4 j⟩
    · exact ⟨_, verified5 j⟩
    · exact ⟨_, verified6 j⟩
    · exact ⟨_, verified7 j⟩
    · exact ⟨_, verified8 j⟩
    · exact ⟨_, verified9 j⟩
    · exact ⟨_, verified10 j⟩
    · exact ⟨_, verified11 j⟩
    · exact ⟨_, verified12 j⟩
    · exact ⟨_, verified13 j⟩
    · exact ⟨_, verified14 j⟩
    · exact ⟨_, verified15 j⟩
    · exact ⟨_, verified16 j⟩
    · exact ⟨_, verified17 j⟩
    · exact ⟨_, verified18 j⟩
    · exact ⟨_, verified19 j⟩
    · exact ⟨_, verified20 j⟩
    · exact ⟨_, verified21 j⟩
    · exact ⟨_, verified22 j⟩
    · exact ⟨_, verified23 j⟩
    · exact ⟨_, verified24 j⟩
    · exact ⟨_, verified25 j⟩
    · exact ⟨_, verified26 j⟩
    · exact ⟨_, verified27 j⟩
    · exact ⟨_, verified28 j⟩
    · exact ⟨_, verified29 j⟩
    · exact ⟨_, verified30 j⟩
    · exact ⟨_, verified31 j⟩
    · exact ⟨_, verified32 j⟩
    · exact ⟨_, verified33 j⟩
    · exact ⟨_, verified34 j⟩
    · exact ⟨_, verified35 j⟩
    · exact ⟨_, verified36 j⟩
    · exact ⟨_, verified37 j⟩
    · exact ⟨_, verified38 j⟩
    · exact ⟨_, verified39 j⟩
    · exact ⟨_, verified40 j⟩
    · exact ⟨_, verified41 j⟩
    · exact ⟨_, verified42 j⟩
    · exact ⟨_, verified43 j⟩
    · exact ⟨_, verified44 j⟩
    · exact ⟨_, verified45 j⟩
    · exact ⟨_, verified46 j⟩
    · exact ⟨_, verified47 j⟩
    · exact ⟨_, verified48 j⟩
    · exact ⟨_, verified49 j⟩
    · exact ⟨_, verified50 j⟩
    · exact ⟨_, verified51 j⟩
    · exact ⟨_, verified52 j⟩
    · exact ⟨_, verified53 j⟩
    · exact ⟨_, verified54 j⟩
    · exact ⟨_, verified55 j⟩
    · exact ⟨_, verified56 j⟩
    · exact ⟨_, verified57 j⟩
    · exact ⟨_, verified58 j⟩
    · exact ⟨_, verified59 j⟩
    · exact ⟨_, verified60 j⟩
    · exact ⟨_, verified61 j⟩
    · exact ⟨_, verified62 j⟩
    · exact ⟨_, verified63 j⟩
    · exact ⟨_, verified64 j⟩
    · exact ⟨_, verified65 j⟩
    · exact ⟨_, verified66 j⟩
    · exact ⟨_, verified67 j⟩
    · exact ⟨_, verified68 j⟩
    · exact ⟨_, verified69 j⟩
    · exact ⟨_, verified70 j⟩
    · exact ⟨_, verified71 j⟩
    · exact ⟨_, verified72 j⟩
    · exact ⟨_, verified73 j⟩
    · exact ⟨_, verified74 j⟩
    · exact ⟨_, verified75 j⟩
    · exact ⟨_, verified76 j⟩
    · exact ⟨_, verified77 j⟩
    · exact ⟨_, verified78 j⟩
    · exact ⟨_, verified79 j⟩
  obtain ⟨m, hm⟩ := hgood
  let k := n - m
  let p := k + (n - k).totient
  change 1 ≤ k ∧ k < n ∧ Trial234809 p ∧ Trial234809 (2 * (n - p) + 1) at hm
  obtain ⟨hk, hkn, hpT, hpT'⟩ := hm
  have hp := primeOfTrial234809 hpT
  have hp' := primeOfTrial234809 hpT'
  unfold OeisA234809.a
  have hmem : k ∈ Finset.Ico 1 n := Finset.mem_Ico.mpr ⟨hk, hkn⟩
  have hsum := Finset.single_le_sum (f := fun k : ℕ =>
    let p := k + (n - k).totient
    if p.Prime ∧ Nat.Prime (2 * (n - p) + 1) then 1 else 0)
    (fun _ _ => Nat.zero_le _) hmem
  have hterm : 1 ≤ ∑ k ∈ Finset.Ico 1 n,
      (let p := k + (n - k).totient
       if p.Prime ∧ Nat.Prime (2 * (n - p) + 1) then 1 else 0) := by
    have hprime : Nat.Prime (k + (n - k).totient) ∧
        Nat.Prime (2 * (n - (k + (n - k).totient)) + 1) := ⟨hp, hp'⟩
    have thisTerm :
        (if Nat.Prime (k + (n - k).totient) ∧
          Nat.Prime (2 * (n - (k + (n - k).totient)) + 1) then (1 : ℕ) else 0) = 1 :=
      if_pos hprime
    simpa only [thisTerm] using hsum
  exact Nat.succ_le_iff.mp hterm
