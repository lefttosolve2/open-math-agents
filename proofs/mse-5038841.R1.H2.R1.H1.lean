import OMAReductions.R_mse_5038841_R1_H2_R1
import Mathlib

namespace Mse5038841H1

open OMA.S_mse_5038841 Relation

private lemma half_move (x : ℕ) (h : x % 2 = 0) : Move x (x / 2) :=
  Or.inl ⟨Nat.even_iff.mpr h, rfl⟩

private lemma triple_move (x : ℕ) (h : x % 2 = 1) : Move x (3 * x + 1) :=
  Or.inr (Or.inr ⟨Nat.odd_iff.mpr h, rfl⟩)

private lemma fifth_move (x : ℕ) (ho : x % 2 = 1) (hd : x % 5 = 0) : Move x (x / 5) :=
  Or.inr (Or.inl ⟨Nat.odd_iff.mpr ho, Nat.dvd_of_mod_eq_zero hd, rfl⟩)

private def affineStep (a b : ℕ) : Option (ℕ × ℕ) :=
  if a % 2 = 0 ∧ b % 2 = 0 then some (a / 2, b / 2)
  else if a % 2 = 0 ∧ b % 2 = 1 ∧ a % 5 = 0 ∧ b % 5 = 0 then some (a / 5, b / 5)
  else if a % 2 = 0 ∧ b % 2 = 1 then some (3 * a, 3 * b + 1)
  else none

private lemma affineStep_sound {a b a' b' k : ℕ}
    (h : affineStep a b = some (a', b')) :
    Move (a * k + b) (a' * k + b') := by
  unfold affineStep at h
  split_ifs at h with h1 h2 h3
  · cases h
    have ha : a = 2 * (a / 2) := by omega
    have hb : b = 2 * (b / 2) := by omega
    have heq : a * k + b = 2 * (a / 2 * k + b / 2) := by
      conv_lhs => rw [ha, hb]
      ring
    have hev : (a * k + b) % 2 = 0 := by rw [heq]; omega
    have hdiv : (a * k + b) / 2 = a / 2 * k + b / 2 := by rw [heq]; omega
    simpa [hdiv] using half_move (a * k + b) hev
  · cases h
    have ha2 : a = 2 * (a / 2) := by omega
    have hb2 : b = 2 * (b / 2) + 1 := by omega
    have heq2 : a * k + b = 2 * (a / 2 * k + b / 2) + 1 := by
      conv_lhs => rw [ha2, hb2]
      ring
    have hodd : (a * k + b) % 2 = 1 := by rw [heq2]; omega
    have ha5 : a = 5 * (a / 5) := by omega
    have hb5 : b = 5 * (b / 5) := by omega
    have heq5 : a * k + b = 5 * (a / 5 * k + b / 5) := by
      conv_lhs => rw [ha5, hb5]
      ring
    have h5 : (a * k + b) % 5 = 0 := by rw [heq5]; omega
    have hdiv : (a * k + b) / 5 = a / 5 * k + b / 5 := by rw [heq5]; omega
    simpa [hdiv] using fifth_move (a * k + b) hodd h5
  · cases h
    have ha2 : a = 2 * (a / 2) := by omega
    have hb2 : b = 2 * (b / 2) + 1 := by omega
    have heq2 : a * k + b = 2 * (a / 2 * k + b / 2) + 1 := by
      conv_lhs => rw [ha2, hb2]
      ring
    have hodd : (a * k + b) % 2 = 1 := by rw [heq2]; omega
    have heq : 3 * (a * k + b) + 1 = (3 * a) * k + (3 * b + 1) := by ring
    simpa [heq] using triple_move (a * k + b) hodd

def descends (r a b : ℕ) : ℕ → Bool
  | 0 => false
  | fuel + 1 =>
    match affineStep a b with
    | none => false
    | some (a', b') =>
      if decide (a' ≤ 640 ∧ a' + b' < 640 + r ∧ 0 < a' + b') then true
      else descends r a' b' fuel

lemma descends_sound (r : ℕ) :
    ∀ (fuel a b k : ℕ), 1 ≤ k → descends r a b fuel = true →
      ∃ m : ℕ, 0 < m ∧ m < 640 * k + r ∧ ReflTransGen Move (a * k + b) m
  | 0, _, _, _, _, h => by simp [descends] at h
  | fuel + 1, a, b, k, hk, h => by
    simp only [descends] at h
    cases hs : affineStep a b with
    | none => simp [hs] at h
    | some p =>
      rcases p with ⟨a', b'⟩
      simp only [hs] at h
      have hmove : Move (a * k + b) (a' * k + b') := affineStep_sound hs
      by_cases hdone : a' ≤ 640 ∧ a' + b' < 640 + r ∧ 0 < a' + b'
      · refine ⟨a' * k + b', ?_, ?_, .single hmove⟩
        · nlinarith
        · nlinarith
      · rw [if_neg (by rw [decide_eq_true_eq]; exact hdone)] at h
        obtain ⟨m, hm0, hmlt, hpath⟩ := descends_sound r fuel a' b' k hk h
        exact ⟨m, hm0, hmlt, .head hmove hpath⟩

def residues : List ℕ :=
  [7, 11, 19, 51, 59, 67, 87, 91, 99, 107, 111, 119, 131, 139, 147, 151, 167, 171, 179, 187, 211, 227, 247, 251, 259, 267, 271, 279, 291, 299, 307, 311, 327, 331, 339, 371, 387, 391, 399, 407, 411, 419, 427, 439, 451, 459, 467, 471, 487, 491, 499, 519, 527, 531, 547, 567, 571, 579, 587, 599, 611, 619, 627, 631]

lemma all_descend : residues.all (fun r => descends r 640 r 15) = true := by
  decide

end Mse5038841H1

theorem OMA.solution : OMA.R_mse_5038841_R1_H2_R1.H1 := by
  intro n hn hr
  have hk : 1 ≤ n / 640 := by omega
  have hdec : Mse5038841H1.descends (n % 640) 640 (n % 640) 15 = true :=
    List.all_eq_true.mp Mse5038841H1.all_descend (n % 640) hr
  have hsplit : 640 * (n / 640) + n % 640 = n := Nat.div_add_mod n 640
  obtain ⟨m, hm0, hmlt, hpath⟩ :=
    Mse5038841H1.descends_sound (n % 640) 15 640 (n % 640) (n / 640) hk hdec
  rw [hsplit] at hmlt hpath
  exact ⟨m, hm0, hmlt, hpath⟩
