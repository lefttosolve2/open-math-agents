import OMAReductions.R_oeis_a304943_R1_H2_R1
import Mathlib

namespace A304943H1

open OMA.S_oeis_a304943

def trib3 : ℕ → ℕ × ℕ × ℕ
  | 0 => (0, 0, 1)
  | n + 1 =>
    let t := trib3 n
    (t.2.1, t.2.2, t.1 + t.2.1 + t.2.2)

lemma trib3_spec (k : ℕ) : trib3 k = (trib k, trib (k + 1), trib (k + 2)) := by
  induction k with
  | zero => rfl
  | succ k ih =>
    simp only [trib3, ih]
    rfl

def noSqDiv (m : ℕ) : Bool :=
  (List.range 22).all fun d => if d < 2 then true else m % (d * d) != 0

lemma noSqDiv_sound (m : ℕ) (hm0 : 0 < m) (hm450 : m ≤ 450) (h : noSqDiv m = true) :
    Squarefree m := by
  intro x hx
  rcases eq_or_ne x 0 with rfl | hx0
  · simp at hx; omega
  rcases eq_or_ne x 1 with rfl | hx1
  · simp
  have hx2 : 2 ≤ x := by omega
  have hxsq : x * x ≤ m := Nat.le_of_dvd hm0 hx
  have hxlt : x < 22 := by nlinarith
  unfold noSqDiv at h
  simp only [List.all_eq_true, List.mem_range] at h
  have hdx := h x hxlt
  rw [if_neg (by omega)] at hdx
  simp only [bne_iff_ne, ne_eq] at hdx
  exact absurd (Nat.mod_eq_zero_of_dvd hx) hdx

def checkOne (n k : ℕ) : Bool :=
  let t := (trib3 k).1
  decide (0 < t) && decide (t < n) && ((n - t) % 2 == 1) && noSqDiv (n - t)

lemma checkOne_sound (n k : ℕ) (hn : n ≤ 450) (h : checkOne n k = true) :
    0 < trib k ∧ trib k < n ∧ Odd (n - trib k) ∧ Squarefree (n - trib k) := by
  dsimp [checkOne] at h
  rw [trib3_spec k] at h
  simp only [Bool.and_eq_true, decide_eq_true_eq, beq_iff_eq] at h
  rcases h with ⟨⟨⟨ht0, htn⟩, hmod⟩, hsf⟩
  refine ⟨ht0, htn, ?_, noSqDiv_sound (n - trib k) (by omega) (by omega) hsf⟩
  exact Nat.odd_iff.mpr hmod

def checkRange : ℕ → List ℕ → Bool
  | _, [] => true
  | lo, k :: ks => checkOne lo k && checkRange (lo + 1) ks

lemma checkRange_spec : ∀ ks lo, checkRange lo ks = true → lo + ks.length ≤ 451 →
    ∀ n, lo ≤ n → n < lo + ks.length →
    ∃ k : ℕ, 0 < trib k ∧ trib k < n ∧ Odd (n - trib k) ∧ Squarefree (n - trib k) := by
  intro ks
  induction ks with
  | nil => intro lo _ _ n hn1 hn2; simp at hn2; omega
  | cons k rest ih =>
    intro lo h hhi n hn1 hn2
    simp only [checkRange, Bool.and_eq_true] at h
    simp only [List.length_cons] at hhi hn2
    rcases eq_or_lt_of_le hn1 with rfl | hgt
    · exact ⟨k, checkOne_sound lo k (by omega) h.1⟩
    · exact ih (lo + 1) h.2 (by omega) n (by omega) (by omega)

private def k0 : List ℕ := [4, 2, 4, 2, 4, 2, 4, 2, 4, 2, 4, 2, 4, 2, 4, 6, 5, 2, 4, 2, 4, 2, 4, 2, 4, 6, 5, 2, 4, 2, 4, 2, 4, 6, 5, 2, 4, 2, 4, 2, 4, 2, 4, 6, 5, 2, 4, 2, 4, 2]
private lemma ok0 : checkRange 301 k0 = true := by decide +kernel
private lemma len0 : k0.length = 50 := rfl
private def k1 : List ℕ := [4, 6, 5, 2, 4, 2, 4, 2, 4, 2, 4, 6, 5, 6, 8, 2, 4, 2, 4, 7, 5, 2, 4, 2, 4, 10, 5, 2, 4, 2, 4, 2, 4, 2, 4, 2, 4, 6, 5, 2, 4, 2, 4, 2, 4, 2, 4, 2, 4, 2]
private lemma ok1 : checkRange 351 k1 = true := by decide +kernel
private lemma len1 : k1.length = 50 := rfl
private def k2 : List ℕ := [4, 2, 4, 2, 4, 6, 5, 2, 4, 2, 4, 2, 4, 2, 4, 2, 4, 2, 4, 2, 4, 2, 4, 6, 5, 6, 8, 2, 4, 2, 4, 2, 4, 2, 4, 2, 4, 2, 4, 2, 4, 6, 5, 2, 4, 2, 4, 2, 4, 2]
private lemma ok2 : checkRange 401 k2 = true := by decide +kernel
private lemma len2 : k2.length = 50 := rfl

end A304943H1

open A304943H1 in
theorem OMA.solution : OMA.R_oeis_a304943_R1_H2_R1.H1 := by
  intro n hn300 hn450 _
  by_cases h0 : n < 351
  · exact checkRange_spec k0 301 ok0 (by rw [len0]; decide) n (by omega) (by rw [len0]; omega)
  by_cases h1 : n < 401
  · exact checkRange_spec k1 351 ok1 (by rw [len1]; decide) n (by omega) (by rw [len1]; omega)
  exact checkRange_spec k2 401 ok2 (by rw [len2]) n (by omega) (by rw [len2]; omega)
