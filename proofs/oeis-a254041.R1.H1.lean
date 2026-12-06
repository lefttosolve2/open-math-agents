import OMAReductions.R_oeis_a254041_R1
import Mathlib

namespace A254041H1

open OMA.S_oeis_a254041

def noDiv6 (m d : ℕ) : ℕ → Bool
  | 0 => false
  | f + 1 =>
    if m < d * d then true
    else if m % d == 0 || m % (d + 2) == 0 then false
    else noDiv6 m (d + 6) f

lemma noDiv6_sound (m : ℕ) (hm : 5 ≤ m) :
    ∀ f d, 5 ≤ d → d % 6 = 5 → (∀ q, 2 ≤ q → q < d → q.Prime → ¬ q ∣ m) →
    noDiv6 m d f = true → m.Prime := by
  intro f
  induction f with
  | zero => intro _ _ _ _ h; simp [noDiv6] at h
  | succ f ih =>
    intro d hd hmod hno h
    unfold noDiv6 at h
    by_cases hlt : m < d * d
    · by_contra hnp
      have hqp : m.minFac.Prime := Nat.minFac_prime (by omega)
      have hqd : m.minFac ∣ m := Nat.minFac_dvd m
      have hqsq : m.minFac * m.minFac ≤ m := by
        simpa [Nat.pow_two] using Nat.minFac_sq_le_self (by omega) hnp
      have hq_lt : m.minFac < d := by nlinarith
      exact hno m.minFac hqp.two_le hq_lt hqp hqd
    · rw [if_neg hlt] at h
      by_cases hdiv : (m % d == 0 || m % (d + 2) == 0) = true
      · simp [hdiv] at h
      · rw [if_neg hdiv] at h
        simp only [Bool.or_eq_true, beq_iff_eq, not_or] at hdiv
        refine ih (d + 6) (by omega) (by omega) (fun q hq2 hqd6 hqp hqdvd => ?_) h
        by_cases hq_lt_d : q < d
        · exact hno q hq2 hq_lt_d hqp hqdvd
        · have hge : d ≤ q := by omega
          have h2 : ¬ 2 ∣ q := fun h2d => by
            rcases hqp.eq_one_or_self_of_dvd 2 h2d with h1 | h2q <;> omega
          have h3 : ¬ 3 ∣ q := fun h3d => by
            rcases hqp.eq_one_or_self_of_dvd 3 h3d with h1 | h3q <;> omega
          have hq2' : q % 2 ≠ 0 := fun h0 => h2 (Nat.dvd_of_mod_eq_zero h0)
          have hq3' : q % 3 ≠ 0 := fun h0 => h3 (Nat.dvd_of_mod_eq_zero h0)
          rcases eq_or_lt_of_le hge with rfl | hq_gt_d
          · exact hdiv.1 (Nat.mod_eq_zero_of_dvd hqdvd)
          · have hq_ge2 : d + 2 ≤ q := by omega
            rcases eq_or_lt_of_le hq_ge2 with rfl | hq_gt2
            · exact hdiv.2 (Nat.mod_eq_zero_of_dvd hqdvd)
            · omega

def isPrimeSmall (m : ℕ) : Bool :=
  if m < 2 then false
  else if m == 2 || m == 3 then true
  else if m % 2 == 0 || m % 3 == 0 then false
  else noDiv6 m 5 10

lemma isPrimeSmall_sound (m : ℕ) (h : isPrimeSmall m = true) : m.Prime := by
  unfold isPrimeSmall at h
  rcases eq_or_ne m 2 with rfl | hne2; · decide
  rcases eq_or_ne m 3 with rfl | hne3; · decide
  by_cases hm2 : m < 2
  · rw [if_pos hm2] at h; contradiction
  by_cases hm6 : m % 2 = 0 ∨ m % 3 = 0
  · rw [if_neg hm2, if_neg (by simp [hne2, hne3]), if_pos (by simp [hm6])] at h; contradiction
  rw [if_neg hm2, if_neg (by simp [hne2, hne3]), if_neg (by simp [hm6])] at h
  refine noDiv6_sound m (by omega) 10 5 (by decide) (by decide) (fun q hq2 hq5 hq hqdvd => ?_) h
  have hq4 : q ≠ 4 := fun h4 => absurd (h4 ▸ hq) (by decide)
  have hq23 : q = 2 ∨ q = 3 := by omega
  rcases hq23 with rfl | rfl
  · exact hm6 (Or.inl (Nat.mod_eq_zero_of_dvd hqdvd))
  · exact hm6 (Or.inr (Nat.mod_eq_zero_of_dvd hqdvd))

def isSexyBool (p : ℕ) : Bool :=
  isPrimeSmall p && (isPrimeSmall (p - 6) || isPrimeSmall (p + 6))

lemma isSexyBool_sound (p : ℕ) (h : isSexyBool p = true) : IsA136207 p := by
  simp only [isSexyBool, Bool.and_eq_true, Bool.or_eq_true] at h
  refine ⟨isPrimeSmall_sound p h.1, ?_⟩
  rcases h.2 with hsub | hadd
  · exact Or.inl (isPrimeSmall_sound _ hsub)
  · exact Or.inr (isPrimeSmall_sound _ hadd)

def checkOne (n : ℕ) (t : ℕ × ℕ) : Bool :=
  isSexyBool t.1 && isSexyBool t.2 && (t.1 + t.2 == 2 * n)

lemma checkOne_sound (n : ℕ) (t : ℕ × ℕ) (h : checkOne n t = true) :
    ∃ p q : ℕ, IsA136207 p ∧ IsA136207 q ∧ p + q = 2 * n := by
  rcases t with ⟨p, q⟩
  simp only [checkOne, Bool.and_eq_true, beq_iff_eq] at h
  exact ⟨p, q, isSexyBool_sound p h.1.1, isSexyBool_sound q h.1.2, h.2⟩

def checkRange : ℕ → List (ℕ × ℕ) → Bool
  | _, [] => true
  | start, t :: ts => checkOne start t && checkRange (start + 1) ts

lemma checkRange_spec (start : ℕ) (l : List (ℕ × ℕ)) (h : checkRange start l = true) :
    ∀ n, start ≤ n → n < start + l.length →
    ∃ p q : ℕ, IsA136207 p ∧ IsA136207 q ∧ p + q = 2 * n := by
  induction l generalizing start with
  | nil => intro n hn1 hn2; simp at hn2; omega
  | cons t ts ih =>
    intro n hn1 hn2
    simp only [checkRange, Bool.and_eq_true] at h
    rcases eq_or_lt_of_le hn1 with rfl | hgt
    · exact checkOne_sound _ t h.1
    · simp only [List.length_cons] at hn2
      exact ih (start + 1) h.2 n (by omega) (by omega)

def w0 : List (ℕ × ℕ) := [(5,5), (5,7), (7,7), (5,11), (5,13), (7,13), (5,17), (5,19), (7,19), (5,23), (7,23), (13,19), (5,29), (5,31), (7,31), (11,29), (5,37), (7,37), (5,41), (5,43), (7,43), (5,47), (7,47), (13,43), (5,53), (7,53), (19,43), (5,59), (5,61), (7,61), (11,59), (5,67), (7,67), (17,59), (5,73), (7,73), (23,59), (5,79), (7,79), (5,83), (7,83), (13,79), (5,89), (7,89), (19,79), (11,89), (5,97), (7,97), (5,101), (5,103)]
private lemma ok0 : checkRange 5 w0 = true := by decide +kernel
private lemma len0 : w0.length = 50 := rfl
def w1 : List (ℕ × ℕ) := [(7,103), (5,107), (5,109), (7,109), (5,113), (7,113), (13,109), (11,113), (13,113), (19,109), (17,113), (19,113), (31,103), (5,131), (7,131), (31,109), (5,137), (7,137), (37,109), (11,137), (13,137), (43,109), (17,137), (5,151), (7,151), (23,137), (5,157), (7,157), (29,137), (5,163), (7,163), (5,167), (7,167), (13,163), (5,173), (7,173), (19,163), (5,179), (7,179), (31,157), (11,179), (13,179), (31,163), (5,191), (5,193), (7,193), (5,197), (5,199), (7,199), (11,197)]
private lemma ok1 : checkRange 55 w1 = true := by decide +kernel
private lemma len1 : w1.length = 50 := rfl
def w2 : List (ℕ × ℕ) := [(11,199), (13,199), (17,197), (17,199), (19,199), (23,197), (23,199), (31,193), (29,197), (5,223), (7,223), (5,227), (5,229), (7,229), (5,233), (7,233), (13,229), (5,239), (7,239), (19,229), (11,239), (13,239), (31,223), (5,251), (7,251), (31,229), (5,257), (7,257), (37,229), (5,263), (7,263), (43,229), (5,269), (5,271), (7,271), (11,269), (5,277), (7,277), (17,269), (5,283), (7,283), (23,269), (11,283), (13,283), (29,269), (17,283), (19,283), (41,263), (23,283), (31,277)]
private lemma ok2 : checkRange 105 w2 = true := by decide +kernel
private lemma len2 : w2.length = 50 := rfl
def w3 : List (ℕ × ℕ) := [(41,269), (5,307), (7,307), (5,311), (5,313), (7,313), (5,317), (7,317), (13,313), (11,317), (13,317), (19,313), (17,317), (5,331), (7,331), (23,317), (5,337), (7,337), (29,317), (11,337), (13,337), (5,347), (7,347), (19,337), (5,353), (7,353), (31,331), (5,359), (7,359), (31,337), (11,359), (5,367), (7,367), (17,359), (5,373), (7,373), (23,359), (5,379), (7,379), (5,383), (7,383), (13,379), (5,389), (7,389), (19,379), (11,389), (13,389), (31,373), (17,389), (19,389)]
private lemma ok3 : checkRange 155 w3 = true := by decide +kernel
private lemma len3 : w3.length = 50 := rfl
def w4 : List (ℕ × ℕ) := [(31,379), (23,389), (31,383), (37,379), (29,389), (31,389), (43,379), (41,383), (37,389), (61,367), (41,389), (43,389), (61,373), (47,389), (5,433), (7,433), (53,389), (5,439), (7,439), (5,443), (7,443), (13,439), (5,449), (7,449), (19,439), (11,449), (5,457), (7,457), (5,461), (5,463), (7,463), (5,467), (7,467), (13,463), (11,467), (13,467), (19,463), (17,467), (19,467), (31,457), (23,467), (29,463), (31,463), (29,467), (31,467), (37,463), (41,461), (37,467), (43,463), (5,503)]
private lemma ok4 : checkRange 205 w4 = true := by decide +kernel
private lemma len4 : w4.length = 50 := rfl
def w5 : List (ℕ × ℕ) := [(7,503), (73,439), (5,509), (7,509), (61,457), (11,509), (13,509), (61,463), (17,509), (19,509), (67,463), (23,509), (31,503), (73,463), (29,509), (31,509), (79,463), (41,503), (5,541), (7,541), (41,509), (5,547), (7,547), (47,509), (11,547), (13,547), (5,557), (7,557), (19,547), (5,563), (7,563), (31,541), (5,569), (5,571), (7,571), (11,569), (5,577), (7,577), (17,569), (11,577), (13,577), (5,587), (7,587), (19,577), (5,593), (7,593)]
private lemma ok5 : checkRange 255 w5 = true := by decide +kernel
private lemma len5 : w5.length = 46 := rfl

end A254041H1

open A254041H1 in
theorem OMA.solution : OMA.R_oeis_a254041_R1.H1 := by
  intro n hn300 hn4
  by_cases h_0 : n < 55
  · exact checkRange_spec 5 w0 ok0 n (by omega) (by rw [len0]; omega)
  by_cases h_1 : n < 105
  · exact checkRange_spec 55 w1 ok1 n (by omega) (by rw [len1]; omega)
  by_cases h_2 : n < 155
  · exact checkRange_spec 105 w2 ok2 n (by omega) (by rw [len2]; omega)
  by_cases h_3 : n < 205
  · exact checkRange_spec 155 w3 ok3 n (by omega) (by rw [len3]; omega)
  by_cases h_4 : n < 255
  · exact checkRange_spec 205 w4 ok4 n (by omega) (by rw [len4]; omega)
  exact checkRange_spec 255 w5 ok5 n (by omega) (by rw [len5]; omega)
