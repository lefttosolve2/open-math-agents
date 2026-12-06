import OMAReductions.R_oeis_a339883_R2_H2_R1
import Mathlib

/-!
For each eligible odd value, either a prime of residue 1 modulo 3 divides
one of the two numbers or their totients differ. A nonzero certificate
encodes the prime and which number it divides.
-/

namespace A339883Totient

private def trialPrime (n : ℕ) : Bool :=
  decide (2 ≤ n ∧ ∀ d : Fin (n.sqrt + 1), d.val < 2 ∨ n % d.val ≠ 0)

private theorem trialPrime_sound {n : ℕ} (h : trialPrime n = true) : n.Prime := by
  have checked : 2 ≤ n ∧ ∀ d : Fin (n.sqrt + 1), d.val < 2 ∨ n % d.val ≠ 0 :=
    of_decide_eq_true h
  refine Nat.prime_def_le_sqrt.mpr ⟨checked.1, ?_⟩
  intro d hlo hhi hdvd
  rcases checked.2 ⟨d, Nat.lt_succ_of_le hhi⟩ with small | remainder
  · exact (Nat.not_lt_of_ge hlo) small
  · exact remainder (Nat.mod_eq_zero_of_dvd hdvd)

private def certificate (m w : ℕ) : Bool :=
  if w = 0 then decide (m.totient ≠ (m + 6).totient)
  else trialPrime (w / 2) &&
    decide (w / 2 % 3 ≠ 2 ∧ w / 2 ∣ (if w % 2 = 0 then m else m + 6))

private theorem certificate_sound {m w : ℕ} (check : certificate m w = true)
    (left : ∀ p : ℕ, p.Prime → p ∣ m → p % 3 = 2)
    (right : ∀ p : ℕ, p.Prime → p ∣ m + 6 → p % 3 = 2) :
    m.totient ≠ (m + 6).totient := by
  by_cases zero : w = 0
  · simpa only [certificate, if_pos zero, decide_eq_true_eq] using check
  · simp only [certificate, if_neg zero, Bool.and_eq_true, decide_eq_true_eq] at check
    have hp := trialPrime_sound check.1
    by_cases side : w % 2 = 0
    · exact (check.2.1 (left _ hp (by simpa only [if_pos side] using check.2.2))).elim
    · exact (check.2.1 (right _ hp (by simpa only [if_neg side] using check.2.2))).elim

private theorem in_block (r lo len t : ℕ) (rows : Array ℕ)
    (hlo : lo ≤ t) (hhi : t < lo + len)
    (checked : ∀ i : Fin len, certificate (6 * (lo + i.val) + r) (rows.getD i.val 0) = true) :
    ∃ w, certificate (6 * t + r) w = true := by
  let i : Fin len := ⟨t - lo, by omega⟩
  have h : lo + i.val = t := by dsimp [i]; omega
  exact ⟨rows.getD i.val 0, by simpa only [h] using checked i⟩

private def row1_0 : Array ℕ := #[15, 14, 26, 38, 63, 62, 74, 15, 14, 123, 122, 134, 146, 158, 15, 14, 194, 206, 218, 0]

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
private theorem check1_0 : ∀ i : Fin 20,
    certificate (6 * (0 + i.val) + 1) (row1_0.getD i.val 0) = true := by
  decide +kernel

private def row1_20 : Array ℕ := #[255, 15, 14, 278, 303, 302, 314, 27, 15, 14, 362, 387, 386, 398, 423, 15, 14, 446, 458, 483]

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
private theorem check1_20 : ∀ i : Fin 20,
    certificate (6 * (20 + i.val) + 1) (row1_20.getD i.val 0) = true := by
  decide +kernel

private def row1_40 : Array ℕ := #[27, 26, 15, 14, 543, 542, 554, 566, 0, 15, 14, 614, 626, 27, 26, 662, 15, 14, 698, 39]

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
private theorem check1_40 : ∀ i : Fin 20,
    certificate (6 * (40 + i.val) + 1) (row1_40.getD i.val 0) = true := by
  decide +kernel

private def row1_60 : Array ℕ := #[38, 734, 746, 15, 14, 795, 27, 26, 818, 843, 15, 14, 866, 878, 0, 915, 914, 15, 14, 27]

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
private theorem check1_60 : ∀ i : Fin 20,
    certificate (6 * (60 + i.val) + 1) (row1_60.getD i.val 0) = true := by
  decide +kernel

private def row1_80 : Array ℕ := #[26, 974, 999, 998, 15, 14, 1047, 1046, 0, 1083, 1082, 15, 14, 26, 1143, 1142, 1154, 39, 15, 14]

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
private theorem check1_80 : ∀ i : Fin 20,
    certificate (6 * (80 + i.val) + 1) (row1_80.getD i.val 0) = true := by
  decide +kernel

private def row1_100 : Array ℕ := #[1202, 1214, 1226, 1238, 1263, 15, 14, 1286, 0, 1323, 1322, 1347, 15, 14, 1383, 1382, 39, 38, 27, 15]

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
private theorem check1_100 : ∀ i : Fin 20,
    certificate (6 * (100 + i.val) + 1) (row1_100.getD i.val 0) = true := by
  decide +kernel

private def row1_120 : Array ℕ := #[14, 1454, 1466, 1478, 1503, 1502, 15, 14, 63, 62, 1575, 27, 26, 15, 14, 39, 38, 1646, 1658, 0]

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
private theorem check1_120 : ∀ i : Fin 20,
    certificate (6 * (120 + i.val) + 1) (row1_120.getD i.val 0) = true := by
  decide +kernel

private def row1_140 : Array ℕ := #[15, 14, 1706, 1718, 27, 26, 1754, 15, 14, 0, 1815, 1814, 1839, 75, 15, 14, 1874, 27, 26, 63]

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
private theorem check1_140 : ∀ i : Fin 20,
    certificate (6 * (140 + i.val) + 1) (row1_140.getD i.val 0) = true := by
  decide +kernel

private def row1_160 : Array ℕ := #[62, 15, 14, 0, 1983, 1982, 1994]

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
private theorem check1_160 : ∀ i : Fin 7,
    certificate (6 * (160 + i.val) + 1) (row1_160.getD i.val 0) = true := by
  decide +kernel

private theorem cover1 (t : ℕ) (ht : t ≤ 166) :
    ∃ w, certificate (6 * t + 1) w = true := by
  rcases lt_or_ge t 20 with h | h
  · exact in_block 1 0 20 t row1_0 (by omega) h check1_0
  rcases lt_or_ge t 40 with h | h
  · exact in_block 1 20 20 t row1_20 (by omega) h check1_20
  rcases lt_or_ge t 60 with h | h
  · exact in_block 1 40 20 t row1_40 (by omega) h check1_40
  rcases lt_or_ge t 80 with h | h
  · exact in_block 1 60 20 t row1_60 (by omega) h check1_60
  rcases lt_or_ge t 100 with h | h
  · exact in_block 1 80 20 t row1_80 (by omega) h check1_80
  rcases lt_or_ge t 120 with h | h
  · exact in_block 1 100 20 t row1_100 (by omega) h check1_100
  rcases lt_or_ge t 140 with h | h
  · exact in_block 1 120 20 t row1_120 (by omega) h check1_120
  rcases lt_or_ge t 160 with h | h
  · exact in_block 1 140 20 t row1_140 (by omega) h check1_140
  exact in_block 1 160 7 t row1_160 (by omega) (by omega) check1_160

private def row5_0 : Array ℕ := #[0, 0, 0, 0, 15, 14, 0, 0, 0, 27, 26, 15, 14, 0, 39, 38, 0, 0, 15, 14]

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
private theorem check5_0 : ∀ i : Fin 20,
    certificate (6 * (0 + i.val) + 5) (row5_0.getD i.val 0) = true := by
  decide +kernel

private def row5_20 : Array ℕ := #[0, 0, 27, 26, 63, 15, 14, 0, 0, 75, 74, 0, 15, 14, 38, 27, 26, 0, 0, 15]

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
private theorem check5_20 : ∀ i : Fin 20,
    certificate (6 * (20 + i.val) + 5) (row5_20.getD i.val 0) = true := by
  decide +kernel

private def row5_40 : Array ℕ := #[14, 0, 0, 0, 0, 0, 15, 14, 27, 26, 122, 0, 39, 15, 14, 63, 62, 0, 0, 147]

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
private theorem check5_40 : ∀ i : Fin 20,
    certificate (6 * (40 + i.val) + 5) (row5_40.getD i.val 0) = true := by
  decide +kernel

private def row5_60 : Array ℕ := #[15, 14, 26, 0, 159, 158, 75, 15, 14, 0, 0, 39, 38, 0, 15, 14, 0, 87, 86, 195]

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
private theorem check5_60 : ∀ i : Fin 20,
    certificate (6 * (60 + i.val) + 5) (row5_60.getD i.val 0) = true := by
  decide +kernel

private def row5_80 : Array ℕ := #[194, 15, 14, 0, 207, 206, 63, 27, 15, 14, 39, 38, 0, 0, 0, 15, 14, 0, 0, 0]

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
private theorem check5_80 : ∀ i : Fin 20,
    certificate (6 * (80 + i.val) + 5) (row5_80.getD i.val 0) = true := by
  decide +kernel

private def row5_100 : Array ℕ := #[27, 26, 15, 14, 74, 254, 0, 0, 0, 15, 14, 122, 0, 27, 26, 278, 15, 14, 62, 0]

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
private theorem check5_100 : ∀ i : Fin 20,
    certificate (6 * (100 + i.val) + 5) (row5_100.getD i.val 0) = true := by
  decide +kernel

private def row5_120 : Array ℕ := #[87, 86, 134, 15, 14, 302, 27, 26, 39, 38, 15, 14, 147, 146, 327, 326, 0, 15, 14, 27]

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
private theorem check5_120 : ∀ i : Fin 20,
    certificate (6 * (120 + i.val) + 5) (row5_120.getD i.val 0) = true := by
  decide +kernel

private def row5_140 : Array ℕ := #[26, 74, 0, 159, 15, 14, 0, 39, 38, 62, 362, 15, 14, 26, 0, 0, 0, 0, 15, 14]

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
private theorem check5_140 : ∀ i : Fin 20,
    certificate (6 * (140 + i.val) + 5) (row5_140.getD i.val 0) = true := by
  decide +kernel

private def row5_160 : Array ℕ := #[386, 0, 0, 87, 86, 15]

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
private theorem check5_160 : ∀ i : Fin 6,
    certificate (6 * (160 + i.val) + 5) (row5_160.getD i.val 0) = true := by
  decide +kernel

private theorem cover5 (t : ℕ) (ht : t ≤ 165) :
    ∃ w, certificate (6 * t + 5) w = true := by
  rcases lt_or_ge t 20 with h | h
  · exact in_block 5 0 20 t row5_0 (by omega) h check5_0
  rcases lt_or_ge t 40 with h | h
  · exact in_block 5 20 20 t row5_20 (by omega) h check5_20
  rcases lt_or_ge t 60 with h | h
  · exact in_block 5 40 20 t row5_40 (by omega) h check5_40
  rcases lt_or_ge t 80 with h | h
  · exact in_block 5 60 20 t row5_60 (by omega) h check5_60
  rcases lt_or_ge t 100 with h | h
  · exact in_block 5 80 20 t row5_80 (by omega) h check5_80
  rcases lt_or_ge t 120 with h | h
  · exact in_block 5 100 20 t row5_100 (by omega) h check5_100
  rcases lt_or_ge t 140 with h | h
  · exact in_block 5 120 20 t row5_120 (by omega) h check5_120
  rcases lt_or_ge t 160 with h | h
  · exact in_block 5 140 20 t row5_140 (by omega) h check5_140
  exact in_block 5 160 6 t row5_160 (by omega) (by omega) check5_160

theorem obstruction (m : ℕ) (hodd : Odd m) (hm : m ≤ 1000) (hthree : ¬3 ∣ m)
    (left : ∀ p : ℕ, p.Prime → p ∣ m → p % 3 = 2)
    (right : ∀ p : ℕ, p.Prime → p ∣ m + 6 → p % 3 = 2) :
    m.totient ≠ (m + 6).totient := by
  obtain ⟨k, hk⟩ := hodd
  have residue : m % 6 = 1 ∨ m % 6 = 5 := by omega
  have checked : ∃ w, certificate m w = true := by
    rcases residue with h | h
    · have heq : 6 * (m / 6) + 1 = m := by omega
      simpa only [heq] using cover1 (m / 6) (by omega)
    · have heq : 6 * (m / 6) + 5 = m := by omega
      simpa only [heq] using cover5 (m / 6) (by omega)
  obtain ⟨w, hw⟩ := checked
  exact certificate_sound hw left right

end A339883Totient

theorem OMA.solution : OMA.R_oeis_a339883_R2_H2_R1.H1 :=
  A339883Totient.obstruction
