import OMAReductions.R_oeis_a260928_R1
import Mathlib

namespace A260928H1

open OMA.R_oeis_a260928_R1

def noDiv6 (m d : ℕ) : ℕ → Bool
  | 0 => false
  | f + 1 =>
    if m < d * d then true
    else if m % d == 0 || m % (d + 2) == 0 then false
    else noDiv6 m (d + 6) f

lemma noDiv6_complete (m : ℕ) (hm : m.Prime) :
    ∀ f d, 5 ≤ d → m < (d + 6 * f) ^ 2 → noDiv6 m d (f + 1) = true := by
  intro f
  induction f with
  | zero =>
    intro d _ hlt
    simp only [Nat.mul_zero, Nat.add_zero, Nat.pow_two] at hlt
    simp [noDiv6, hlt]
  | succ f ih =>
    intro d hd hlt
    unfold noDiv6
    split_ifs with hsq hdiv
    · rfl
    · exfalso
      have hdsq : d * d ≤ m := Nat.le_of_not_lt hsq
      simp only [Bool.or_eq_true, beq_iff_eq] at hdiv
      rcases hdiv with hd0 | hd20
      · have hdvd : d ∣ m := Nat.dvd_of_mod_eq_zero hd0
        rcases hm.eq_one_or_self_of_dvd d hdvd with rfl | rfl
        · omega
        · nlinarith
      · have hdvd : d + 2 ∣ m := Nat.dvd_of_mod_eq_zero hd20
        rcases hm.eq_one_or_self_of_dvd (d + 2) hdvd with h1 | hm2
        · omega
        · nlinarith
    · exact ih (d + 6) (by omega) (by convert hlt using 2; ring)

def isPrimeBool (m : ℕ) : Bool :=
  if m < 2 then false
  else if m == 2 || m == 3 then true
  else if m % 2 == 0 || m % 3 == 0 then false
  else noDiv6 m 5 6

lemma isPrimeBool_complete (m : ℕ) (hm : m ≤ 1000) (hp : m.Prime) : isPrimeBool m = true := by
  unfold isPrimeBool
  have hm2 : ¬ (m < 2) := by have := hp.two_le; omega
  rw [if_neg hm2]
  rcases eq_or_ne m 2 with rfl | hne2; · rfl
  rcases eq_or_ne m 3 with rfl | hne3; · rfl
  rw [if_neg (by simp [hne2, hne3])]
  have h2 : m % 2 ≠ 0 := fun h0 => by
    rcases hp.eq_one_or_self_of_dvd 2 (Nat.dvd_of_mod_eq_zero h0) with h1 | h2m <;> omega
  have h3 : m % 3 ≠ 0 := fun h0 => by
    rcases hp.eq_one_or_self_of_dvd 3 (Nat.dvd_of_mod_eq_zero h0) with h1 | h3m <;> omega
  rw [if_neg (by simp [h2, h3])]
  refine noDiv6_complete m hp 5 5 (le_refl 5) ?_
  have : (5 + 6 * 5) ^ 2 = 1225 := by norm_num
  omega

def checkOne (p : ℕ) (t : ℕ × ℕ × ℕ) : Bool :=
  if !isPrimeBool p then true
  else
    decide (0 < t.1) && decide (2 * t.1 < p) && decide (t.2.1 < p) &&
      ((t.1 * t.2.1) % p == 1) && (t.1 + t.2.1 == t.2.2 * t.2.2)

lemma checkOne_sound (p : ℕ) (hp1000 : p ≤ 1000) (t : ℕ × ℕ × ℕ)
    (h : checkOne p t = true) (hp : p.Prime) :
    ∃ k : ℕ, 0 < k ∧ 2 * k < p ∧ IsSquare (k + ((k : ZMod p)⁻¹).val) := by
  have hpb : isPrimeBool p = true := isPrimeBool_complete p hp1000 hp
  unfold checkOne at h
  rw [if_neg (by simp [hpb])] at h
  rcases t with ⟨k, kp, r⟩
  simp only [Bool.and_eq_true, decide_eq_true_eq, beq_iff_eq] at h
  rcases h with ⟨⟨⟨⟨hk0, h2kp⟩, hkpp⟩, hmod⟩, hsq⟩
  refine ⟨k, hk0, h2kp, ?_⟩
  rw [inv_val hkpp hmod]
  exact ⟨r, hsq⟩

def checkRange : ℕ → List (ℕ × ℕ × ℕ) → Bool
  | _, [] => true
  | start, t :: ts => checkOne start t && checkRange (start + 1) ts

lemma checkRange_spec (start : ℕ) (l : List (ℕ × ℕ × ℕ)) (h : checkRange start l = true) :
    ∀ p, start ≤ p → p < start + l.length → p ≤ 1000 → p.Prime →
    ∃ k : ℕ, 0 < k ∧ 2 * k < p ∧ IsSquare (k + ((k : ZMod p)⁻¹).val) := by
  induction l generalizing start with
  | nil => intro p hp1 hp2; simp at hp2; omega
  | cons t ts ih =>
    intro p hp1 hp2 hp1000 hp
    simp only [checkRange, Bool.and_eq_true] at h
    rcases eq_or_lt_of_le hp1 with rfl | hgt
    · exact checkOne_sound _ hp1000 t h.1 hp
    · simp only [List.length_cons] at hp2
      exact ih (start + 1) h.2 p (by omega) (by omega) hp1000 hp

def w0 : List (ℕ × ℕ × ℕ) := [(0,0,0), (0,0,0), (4,21,5), (0,0,0), (0,0,0), (0,0,0), (0,0,0), (0,0,0), (12,52,8), (0,0,0), (0,0,0), (0,0,0), (0,0,0), (0,0,0), (0,0,0), (0,0,0), (11,53,8), (0,0,0), (0,0,0), (0,0,0), (7,29,6), (0,0,0), (18,63,9), (0,0,0), (0,0,0), (0,0,0), (19,62,9), (0,0,0), (8,41,7), (0,0,0), (0,0,0), (0,0,0), (6,19,5), (0,0,0), (0,0,0), (0,0,0), (0,0,0), (0,0,0), (0,0,0), (0,0,0), (0,0,0), (0,0,0), (0,0,0), (0,0,0), (0,0,0), (0,0,0), (4,32,6), (0,0,0), (0,0,0), (0,0,0)]
private lemma ok0 : checkRange 81 w0 = true := by decide +kernel
private lemma len0 : w0.length = 50 := rfl
def w1 : List (ℕ × ℕ × ℕ) := [(45,99,12), (0,0,0), (0,0,0), (0,0,0), (0,0,0), (0,0,0), (3,46,7), (0,0,0), (11,38,7), (0,0,0), (0,0,0), (0,0,0), (0,0,0), (0,0,0), (0,0,0), (0,0,0), (0,0,0), (0,0,0), (8,56,8), (0,0,0), (58,138,14), (0,0,0), (0,0,0), (0,0,0), (0,0,0), (0,0,0), (2,79,9), (0,0,0), (0,0,0), (0,0,0), (0,0,0), (0,0,0), (11,89,10), (0,0,0), (0,0,0), (0,0,0), (43,101,12), (0,0,0), (0,0,0), (0,0,0), (0,0,0), (0,0,0), (37,159,14), (0,0,0), (0,0,0), (0,0,0), (0,0,0), (0,0,0), (4,45,7), (0,0,0)]
private lemma ok1 : checkRange 131 w1 = true := by decide +kernel
private lemma len1 : w1.length = 50 := rfl
def w2 : List (ℕ × ℕ × ℕ) := [(17,32,7), (0,0,0), (0,0,0), (0,0,0), (0,0,0), (0,0,0), (0,0,0), (0,0,0), (0,0,0), (0,0,0), (28,116,12), (0,0,0), (5,116,11), (0,0,0), (0,0,0), (0,0,0), (27,73,10), (0,0,0), (7,57,8), (0,0,0), (0,0,0), (0,0,0), (0,0,0), (0,0,0), (0,0,0), (0,0,0), (0,0,0), (0,0,0), (0,0,0), (0,0,0), (3,141,12), (0,0,0), (0,0,0), (0,0,0), (0,0,0), (0,0,0), (0,0,0), (0,0,0), (0,0,0), (0,0,0), (0,0,0), (0,0,0), (8,28,6), (0,0,0), (0,0,0), (0,0,0), (10,159,13), (0,0,0), (69,156,15), (0,0,0)]
private lemma ok2 : checkRange 181 w2 = true := by decide +kernel
private lemma len2 : w2.length = 50 := rfl
def w3 : List (ℕ × ℕ × ℕ) := [(0,0,0), (0,0,0), (3,78,9), (0,0,0), (0,0,0), (0,0,0), (0,0,0), (0,0,0), (4,60,8), (0,0,0), (14,155,13), (0,0,0), (0,0,0), (0,0,0), (0,0,0), (0,0,0), (0,0,0), (0,0,0), (0,0,0), (0,0,0), (38,218,16), (0,0,0), (0,0,0), (0,0,0), (0,0,0), (0,0,0), (6,43,7), (0,0,0), (0,0,0), (0,0,0), (0,0,0), (0,0,0), (30,114,12), (0,0,0), (0,0,0), (0,0,0), (0,0,0), (0,0,0), (12,157,13), (0,0,0), (48,96,12), (0,0,0), (0,0,0), (0,0,0), (0,0,0), (0,0,0), (49,147,14), (0,0,0), (0,0,0), (0,0,0)]
private lemma ok3 : checkRange 231 w3 = true := by decide +kernel
private lemma len3 : w3.length = 50 := rfl
def w4 : List (ℕ × ℕ × ℕ) := [(27,229,16), (0,0,0), (2,142,12), (0,0,0), (0,0,0), (0,0,0), (0,0,0), (0,0,0), (0,0,0), (0,0,0), (0,0,0), (0,0,0), (7,42,7), (0,0,0), (0,0,0), (0,0,0), (0,0,0), (0,0,0), (0,0,0), (0,0,0), (0,0,0), (0,0,0), (0,0,0), (0,0,0), (0,0,0), (0,0,0), (4,77,9), (0,0,0), (0,0,0), (0,0,0), (22,99,11), (0,0,0), (24,300,18), (0,0,0), (0,0,0), (0,0,0), (31,225,16), (0,0,0), (0,0,0), (0,0,0), (0,0,0), (0,0,0), (0,0,0), (0,0,0), (0,0,0), (0,0,0), (0,0,0), (0,0,0), (0,0,0), (0,0,0)]
private lemma ok4 : checkRange 281 w4 = true := by decide +kernel
private lemma len4 : w4.length = 50 := rfl
def w5 : List (ℕ × ℕ × ℕ) := [(13,51,8), (0,0,0), (0,0,0), (0,0,0), (0,0,0), (0,0,0), (60,264,18), (0,0,0), (0,0,0), (0,0,0), (0,0,0), (0,0,0), (0,0,0), (0,0,0), (0,0,0), (0,0,0), (5,139,12), (0,0,0), (16,240,16), (0,0,0), (0,0,0), (0,0,0), (3,118,11), (0,0,0), (0,0,0), (0,0,0), (0,0,0), (0,0,0), (9,40,7), (0,0,0), (0,0,0), (0,0,0), (0,0,0), (0,0,0), (0,0,0), (0,0,0), (15,49,8), (0,0,0), (0,0,0), (0,0,0), (0,0,0), (0,0,0), (23,146,13), (0,0,0), (0,0,0), (0,0,0), (0,0,0), (0,0,0), (3,253,16), (0,0,0)]
private lemma ok5 : checkRange 331 w5 = true := by decide +kernel
private lemma len5 : w5.length = 50 := rfl
def w6 : List (ℕ × ℕ × ℕ) := [(0,0,0), (0,0,0), (4,96,10), (0,0,0), (0,0,0), (0,0,0), (0,0,0), (0,0,0), (10,39,7), (0,0,0), (0,0,0), (0,0,0), (0,0,0), (0,0,0), (0,0,0), (0,0,0), (16,273,17), (0,0,0), (0,0,0), (0,0,0), (14,86,10), (0,0,0), (0,0,0), (0,0,0), (0,0,0), (0,0,0), (0,0,0), (0,0,0), (9,91,10), (0,0,0), (0,0,0), (0,0,0), (0,0,0), (0,0,0), (0,0,0), (0,0,0), (0,0,0), (0,0,0), (91,198,17), (0,0,0), (53,143,14), (0,0,0), (0,0,0), (0,0,0), (0,0,0), (0,0,0), (0,0,0), (0,0,0), (0,0,0), (0,0,0)]
private lemma ok6 : checkRange 381 w6 = true := by decide +kernel
private lemma len6 : w6.length = 50 := rfl
def w7 : List (ℕ × ℕ × ℕ) := [(87,109,14), (0,0,0), (39,322,19), (0,0,0), (0,0,0), (0,0,0), (0,0,0), (0,0,0), (62,262,18), (0,0,0), (0,0,0), (0,0,0), (12,37,7), (0,0,0), (0,0,0), (0,0,0), (0,0,0), (0,0,0), (6,75,9), (0,0,0), (0,0,0), (0,0,0), (0,0,0), (0,0,0), (0,0,0), (0,0,0), (30,259,17), (0,0,0), (0,0,0), (0,0,0), (49,207,16), (0,0,0), (26,374,20), (0,0,0), (0,0,0), (0,0,0), (4,117,11), (0,0,0), (0,0,0), (0,0,0), (0,0,0), (0,0,0), (0,0,0), (0,0,0), (0,0,0), (0,0,0), (0,0,0), (0,0,0), (7,137,12), (0,0,0)]
private lemma ok7 : checkRange 431 w7 = true := by decide +kernel
private lemma len7 : w7.length = 50 := rfl
def w8 : List (ℕ × ℕ × ℕ) := [(0,0,0), (0,0,0), (0,0,0), (0,0,0), (0,0,0), (0,0,0), (25,39,8), (0,0,0), (0,0,0), (0,0,0), (26,170,14), (0,0,0), (0,0,0), (0,0,0), (0,0,0), (0,0,0), (0,0,0), (0,0,0), (14,107,11), (0,0,0), (0,0,0), (0,0,0), (13,387,20), (0,0,0), (0,0,0), (0,0,0), (0,0,0), (0,0,0), (15,34,7), (0,0,0), (0,0,0), (0,0,0), (0,0,0), (0,0,0), (0,0,0), (0,0,0), (0,0,0), (0,0,0), (0,0,0), (0,0,0), (35,134,13), (0,0,0), (16,425,21), (0,0,0), (0,0,0), (0,0,0), (0,0,0), (0,0,0), (0,0,0), (0,0,0)]
private lemma ok8 : checkRange 481 w8 = true := by decide +kernel
private lemma len8 : w8.length = 50 := rfl
def w9 : List (ℕ × ℕ × ℕ) := [(0,0,0), (0,0,0), (0,0,0), (0,0,0), (0,0,0), (0,0,0), (0,0,0), (0,0,0), (0,0,0), (0,0,0), (18,511,23), (0,0,0), (0,0,0), (0,0,0), (0,0,0), (0,0,0), (42,534,24), (0,0,0), (0,0,0), (0,0,0), (0,0,0), (0,0,0), (0,0,0), (0,0,0), (0,0,0), (0,0,0), (10,390,20), (0,0,0), (0,0,0), (0,0,0), (0,0,0), (0,0,0), (6,94,10), (0,0,0), (0,0,0), (0,0,0), (0,0,0), (0,0,0), (19,30,7), (0,0,0), (70,155,15), (0,0,0), (0,0,0), (0,0,0), (0,0,0), (0,0,0), (135,265,20), (0,0,0), (0,0,0), (0,0,0)]
private lemma ok9 : checkRange 531 w9 = true := by decide +kernel
private lemma len9 : w9.length = 50 := rfl
def w10 : List (ℕ × ℕ × ℕ) := [(0,0,0), (0,0,0), (0,0,0), (0,0,0), (0,0,0), (0,0,0), (15,274,17), (0,0,0), (0,0,0), (0,0,0), (0,0,0), (0,0,0), (5,356,19), (0,0,0), (0,0,0), (0,0,0), (0,0,0), (0,0,0), (24,25,7), (0,0,0), (15,561,24), (0,0,0), (0,0,0), (0,0,0), (0,0,0), (0,0,0), (9,135,12), (0,0,0), (0,0,0), (0,0,0), (0,0,0), (0,0,0), (53,347,20), (0,0,0), (0,0,0), (0,0,0), (61,263,18), (0,0,0), (63,226,17), (0,0,0), (0,0,0), (0,0,0), (0,0,0), (0,0,0), (0,0,0), (0,0,0), (0,0,0), (0,0,0), (0,0,0), (0,0,0)]
private lemma ok10 : checkRange 581 w10 = true := by decide +kernel
private lemma len10 : w10.length = 50 := rfl
def w11 : List (ℕ × ℕ × ℕ) := [(19,465,22), (0,0,0), (0,0,0), (0,0,0), (0,0,0), (0,0,0), (0,0,0), (0,0,0), (0,0,0), (0,0,0), (26,74,10), (0,0,0), (2,322,18), (0,0,0), (0,0,0), (0,0,0), (9,72,9), (0,0,0), (0,0,0), (0,0,0), (0,0,0), (0,0,0), (110,374,22), (0,0,0), (0,0,0), (0,0,0), (0,0,0), (0,0,0), (4,165,13), (0,0,0), (7,189,14), (0,0,0), (0,0,0), (0,0,0), (0,0,0), (0,0,0), (0,0,0), (0,0,0), (0,0,0), (0,0,0), (0,0,0), (0,0,0), (20,101,11), (0,0,0), (0,0,0), (0,0,0), (10,474,22), (0,0,0), (0,0,0), (0,0,0)]
private lemma ok11 : checkRange 631 w11 = true := by decide +kernel
private lemma len11 : w11.length = 50 := rfl
def w12 : List (ℕ × ℕ × ℕ) := [(0,0,0), (0,0,0), (53,116,13), (0,0,0), (0,0,0), (0,0,0), (0,0,0), (0,0,0), (0,0,0), (0,0,0), (38,491,23), (0,0,0), (0,0,0), (0,0,0), (0,0,0), (0,0,0), (0,0,0), (0,0,0), (0,0,0), (0,0,0), (48,628,26), (0,0,0), (0,0,0), (0,0,0), (0,0,0), (0,0,0), (0,0,0), (0,0,0), (10,71,9), (0,0,0), (0,0,0), (0,0,0), (0,0,0), (0,0,0), (0,0,0), (0,0,0), (0,0,0), (0,0,0), (81,648,27), (0,0,0), (0,0,0), (0,0,0), (0,0,0), (0,0,0), (0,0,0), (0,0,0), (31,258,17), (0,0,0), (0,0,0), (0,0,0)]
private lemma ok12 : checkRange 681 w12 = true := by decide +kernel
private lemma len12 : w12.length = 50 := rfl
def w13 : List (ℕ × ℕ × ℕ) := [(0,0,0), (0,0,0), (29,455,22), (0,0,0), (0,0,0), (0,0,0), (0,0,0), (0,0,0), (26,199,15), (0,0,0), (0,0,0), (0,0,0), (44,152,14), (0,0,0), (0,0,0), (0,0,0), (0,0,0), (0,0,0), (0,0,0), (0,0,0), (23,98,11), (0,0,0), (0,0,0), (0,0,0), (0,0,0), (0,0,0), (55,234,17), (0,0,0), (0,0,0), (0,0,0), (114,247,19), (0,0,0), (0,0,0), (0,0,0), (0,0,0), (0,0,0), (0,0,0), (0,0,0), (11,70,9), (0,0,0), (0,0,0), (0,0,0), (70,254,18), (0,0,0), (0,0,0), (0,0,0), (0,0,0), (0,0,0), (0,0,0), (0,0,0)]
private lemma ok13 : checkRange 731 w13 = true := by decide +kernel
private lemma len13 : w13.length = 50 := rfl
def w14 : List (ℕ × ℕ × ℕ) := [(0,0,0), (0,0,0), (0,0,0), (0,0,0), (0,0,0), (0,0,0), (56,520,24), (0,0,0), (0,0,0), (0,0,0), (0,0,0), (0,0,0), (0,0,0), (0,0,0), (0,0,0), (0,0,0), (5,319,18), (0,0,0), (0,0,0), (0,0,0), (0,0,0), (0,0,0), (0,0,0), (0,0,0), (0,0,0), (0,0,0), (0,0,0), (0,0,0), (12,472,22), (0,0,0), (18,766,28), (0,0,0), (0,0,0), (0,0,0), (0,0,0), (0,0,0), (0,0,0), (0,0,0), (0,0,0), (0,0,0), (44,56,10), (0,0,0), (26,95,11), (0,0,0), (0,0,0), (0,0,0), (6,138,12), (0,0,0), (21,79,10), (0,0,0)]
private lemma ok14 : checkRange 781 w14 = true := by decide +kernel
private lemma len14 : w14.length = 50 := rfl
def w15 : List (ℕ × ℕ × ℕ) := [(0,0,0), (0,0,0), (0,0,0), (0,0,0), (0,0,0), (0,0,0), (0,0,0), (0,0,0), (22,267,17), (0,0,0), (0,0,0), (0,0,0), (0,0,0), (0,0,0), (0,0,0), (0,0,0), (0,0,0), (0,0,0), (0,0,0), (0,0,0), (0,0,0), (0,0,0), (109,180,17), (0,0,0), (0,0,0), (0,0,0), (3,286,17), (0,0,0), (3,573,24), (0,0,0), (0,0,0), (0,0,0), (43,281,18), (0,0,0), (0,0,0), (0,0,0), (0,0,0), (0,0,0), (0,0,0), (0,0,0), (0,0,0), (0,0,0), (0,0,0), (0,0,0), (0,0,0), (0,0,0), (2,439,21), (0,0,0), (0,0,0), (0,0,0)]
private lemma ok15 : checkRange 831 w15 = true := by decide +kernel
private lemma len15 : w15.length = 50 := rfl
def w16 : List (ℕ × ℕ × ℕ) := [(104,737,29), (0,0,0), (4,221,15), (0,0,0), (0,0,0), (0,0,0), (50,479,23), (0,0,0), (0,0,0), (0,0,0), (0,0,0), (0,0,0), (0,0,0), (0,0,0), (0,0,0), (0,0,0), (0,0,0), (0,0,0), (0,0,0), (0,0,0), (0,0,0), (0,0,0), (0,0,0), (0,0,0), (0,0,0), (0,0,0), (93,868,31), (0,0,0), (0,0,0), (0,0,0), (18,658,26), (0,0,0), (0,0,0), (0,0,0), (0,0,0), (0,0,0), (0,0,0), (0,0,0), (29,412,21), (0,0,0), (0,0,0), (0,0,0), (0,0,0), (0,0,0), (0,0,0), (0,0,0), (0,0,0), (0,0,0), (23,202,15), (0,0,0)]
private lemma ok16 : checkRange 881 w16 = true := by decide +kernel
private lemma len16 : w16.length = 50 := rfl
def w17 : List (ℕ × ℕ × ℕ) := [(0,0,0), (0,0,0), (0,0,0), (0,0,0), (0,0,0), (0,0,0), (14,67,9), (0,0,0), (0,0,0), (0,0,0), (8,353,19), (0,0,0), (0,0,0), (0,0,0), (0,0,0), (0,0,0), (62,779,29), (0,0,0), (0,0,0), (0,0,0), (0,0,0), (0,0,0), (15,826,29), (0,0,0), (0,0,0), (0,0,0), (0,0,0), (0,0,0), (0,0,0), (0,0,0), (0,0,0), (0,0,0), (0,0,0), (0,0,0), (0,0,0), (0,0,0), (15,129,12), (0,0,0), (0,0,0), (0,0,0), (61,780,29), (0,0,0), (0,0,0), (0,0,0), (0,0,0), (0,0,0), (6,163,13), (0,0,0), (0,0,0), (0,0,0)]
private lemma ok17 : checkRange 931 w17 = true := by decide +kernel
private lemma len17 : w17.length = 50 := rfl
def w18 : List (ℕ × ℕ × ℕ) := [(0,0,0), (0,0,0), (187,389,24), (0,0,0), (0,0,0), (0,0,0), (0,0,0), (0,0,0), (0,0,0), (0,0,0), (81,208,17), (0,0,0), (0,0,0), (0,0,0), (0,0,0), (0,0,0), (41,535,24), (0,0,0), (0,0,0), (0,0,0)]
private lemma ok18 : checkRange 981 w18 = true := by decide +kernel
private lemma len18 : w18.length = 20 := rfl

end A260928H1

open A260928H1 in
theorem OMA.solution : OMA.R_oeis_a260928_R1.H1 := by
  intro p hp hp80 hp1000
  by_cases h_0 : p < 131
  · exact checkRange_spec 81 w0 ok0 p (by omega) (by rw [len0]; omega) hp1000 hp
  by_cases h_1 : p < 181
  · exact checkRange_spec 131 w1 ok1 p (by omega) (by rw [len1]; omega) hp1000 hp
  by_cases h_2 : p < 231
  · exact checkRange_spec 181 w2 ok2 p (by omega) (by rw [len2]; omega) hp1000 hp
  by_cases h_3 : p < 281
  · exact checkRange_spec 231 w3 ok3 p (by omega) (by rw [len3]; omega) hp1000 hp
  by_cases h_4 : p < 331
  · exact checkRange_spec 281 w4 ok4 p (by omega) (by rw [len4]; omega) hp1000 hp
  by_cases h_5 : p < 381
  · exact checkRange_spec 331 w5 ok5 p (by omega) (by rw [len5]; omega) hp1000 hp
  by_cases h_6 : p < 431
  · exact checkRange_spec 381 w6 ok6 p (by omega) (by rw [len6]; omega) hp1000 hp
  by_cases h_7 : p < 481
  · exact checkRange_spec 431 w7 ok7 p (by omega) (by rw [len7]; omega) hp1000 hp
  by_cases h_8 : p < 531
  · exact checkRange_spec 481 w8 ok8 p (by omega) (by rw [len8]; omega) hp1000 hp
  by_cases h_9 : p < 581
  · exact checkRange_spec 531 w9 ok9 p (by omega) (by rw [len9]; omega) hp1000 hp
  by_cases h_10 : p < 631
  · exact checkRange_spec 581 w10 ok10 p (by omega) (by rw [len10]; omega) hp1000 hp
  by_cases h_11 : p < 681
  · exact checkRange_spec 631 w11 ok11 p (by omega) (by rw [len11]; omega) hp1000 hp
  by_cases h_12 : p < 731
  · exact checkRange_spec 681 w12 ok12 p (by omega) (by rw [len12]; omega) hp1000 hp
  by_cases h_13 : p < 781
  · exact checkRange_spec 731 w13 ok13 p (by omega) (by rw [len13]; omega) hp1000 hp
  by_cases h_14 : p < 831
  · exact checkRange_spec 781 w14 ok14 p (by omega) (by rw [len14]; omega) hp1000 hp
  by_cases h_15 : p < 881
  · exact checkRange_spec 831 w15 ok15 p (by omega) (by rw [len15]; omega) hp1000 hp
  by_cases h_16 : p < 931
  · exact checkRange_spec 881 w16 ok16 p (by omega) (by rw [len16]; omega) hp1000 hp
  by_cases h_17 : p < 981
  · exact checkRange_spec 931 w17 ok17 p (by omega) (by rw [len17]; omega) hp1000 hp
  exact checkRange_spec 981 w18 ok18 p (by omega) (by rw [len18]; omega) hp1000 hp
