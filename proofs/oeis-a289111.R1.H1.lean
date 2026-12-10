import OMAReductions.R_oeis_a289111_R1
import Mathlib

namespace D1A289111

open OMA.S_oeis_a289111

def tP : List ℕ := [3, 7, 3, 5, 3, 13, 3, 5, 3, 257, 3, 5, 3, 7, 3, 5, 3, 13, 3, 5, 3, 17, 3, 5, 3, 7, 3, 5, 3, 13, 3, 5, 3, 97, 3, 5, 3, 7, 3, 5, 3, 13, 3, 5, 3, 17, 3, 5]

def tM : List ℕ := [5, 3, 13, 3, 5, 3, 17, 3, 5, 3, 241, 3, 5, 3, 13, 3, 5, 3, 673, 3, 5, 3, 17, 3, 5, 3, 13, 3, 5, 3, 17, 3, 5, 3, 241, 3, 5, 3, 13, 3, 5, 3, 257, 3, 5, 3, 17, 3]

theorem tabP : ∀ r, r < 48 → 1 < tP.getD r 0 ∧ tP.getD r 0 < 1000 ∧
    ((444813635232 : ℤ) - 2 ^ r + 1) % ((tP.getD r 0 : ℕ) : ℤ) = 0 ∧
    ((2 : ℤ) ^ 48 - 1) % ((tP.getD r 0 : ℕ) : ℤ) = 0 := by
  decide +kernel

theorem tabM : ∀ r, r < 48 → 1 < tM.getD r 0 ∧ tM.getD r 0 < 1000 ∧
    ((444813635232 : ℤ) - 2 ^ r + -1) % ((tM.getD r 0 : ℕ) : ℤ) = 0 ∧
    ((2 : ℤ) ^ 48 - 1) % ((tM.getD r 0 : ℕ) : ℤ) = 0 := by
  decide +kernel

theorem comp_of (z : ℤ) (d : ℕ) (hd1 : 1 < d) (hdz : (d : ℤ) ∣ z) (hlt : (d : ℤ) < |z|) :
    Composite z.natAbs := by
  have hdvd : d ∣ z.natAbs := Int.ofNat_dvd_left.mp hdz
  have hlt' : d < z.natAbs := by
    rw [Int.abs_eq_natAbs] at hlt
    exact_mod_cast hlt
  refine ⟨by omega, fun hp => ?_⟩
  rcases hp.eq_one_or_self_of_dvd d hdvd with h | h <;> omega

theorem period (s : ℤ) (k d : ℕ) (h1 : (d : ℤ) ∣ (444813635232 : ℤ) - 2 ^ (k % 48) + s)
    (h2 : (d : ℤ) ∣ (2 : ℤ) ^ 48 - 1) : (d : ℤ) ∣ (444813635232 : ℤ) - 2 ^ k + s := by
  have hk : (2 : ℤ) ^ k = 2 ^ (k % 48) * ((2 : ℤ) ^ 48) ^ (k / 48) := by
    rw [← pow_mul, ← pow_add, Nat.mod_add_div]
  have h3 : (2 : ℤ) ^ 48 - 1 ∣ ((2 : ℤ) ^ 48) ^ (k / 48) - 1 :=
    sub_one_dvd_pow_sub_one ((2 : ℤ) ^ 48) (k / 48)
  have h4 : (d : ℤ) ∣ 2 ^ (k % 48) * (((2 : ℤ) ^ 48) ^ (k / 48) - 1) :=
    Dvd.dvd.mul_left (h2.trans h3) _
  have e : (444813635232 : ℤ) - 2 ^ k + s =
      ((444813635232 : ℤ) - 2 ^ (k % 48) + s) - 2 ^ (k % 48) * (((2 : ℤ) ^ 48) ^ (k / 48) - 1) := by
    rw [hk]
    ring
  rw [e]
  exact dvd_sub h1 h4

theorem big (s : ℤ) (hs : s = 1 ∨ s = -1) (k : ℕ) :
    (1000 : ℤ) < |(444813635232 : ℤ) - 2 ^ k + s| := by
  rcases le_or_gt k 38 with h | h
  · have h0 : (2 : ℤ) ^ k ≤ 2 ^ 38 := pow_le_pow_right₀ (by norm_num) h
    have h38 : (2 : ℤ) ^ 38 = 274877906944 := by norm_num
    calc (1000 : ℤ) < (444813635232 : ℤ) - 2 ^ k + s := by
          rcases hs with rfl | rfl <;> linarith
      _ ≤ |(444813635232 : ℤ) - 2 ^ k + s| := le_abs_self _
  · have h0 : (2 : ℤ) ^ 39 ≤ 2 ^ k := pow_le_pow_right₀ (by norm_num) (by omega)
    have h39 : (2 : ℤ) ^ 39 = 549755813888 := by norm_num
    calc (1000 : ℤ) < -((444813635232 : ℤ) - 2 ^ k + s) := by
          rcases hs with rfl | rfl <;> linarith
      _ ≤ |(444813635232 : ℤ) - 2 ^ k + s| := neg_le_abs _

theorem comp_gen (s : ℤ) (hs : s = 1 ∨ s = -1) (t : List ℕ)
    (ht : ∀ r, r < 48 → 1 < t.getD r 0 ∧ t.getD r 0 < 1000 ∧
      ((444813635232 : ℤ) - 2 ^ r + s) % ((t.getD r 0 : ℕ) : ℤ) = 0 ∧
      ((2 : ℤ) ^ 48 - 1) % ((t.getD r 0 : ℕ) : ℤ) = 0)
    (k : ℕ) : Composite (Int.natAbs ((444813635232 : ℤ) - 2 ^ k + s)) := by
  obtain ⟨h1, h2, h3, h4⟩ := ht (k % 48) (Nat.mod_lt _ (by norm_num))
  have hdz := period s k (t.getD (k % 48) 0) (Int.dvd_of_emod_eq_zero h3)
    (Int.dvd_of_emod_eq_zero h4)
  have hb := big s hs k
  have h2' : ((t.getD (k % 48) 0 : ℕ) : ℤ) < 1000 := by exact_mod_cast h2
  exact comp_of _ _ h1 hdz (by linarith)

end D1A289111

theorem OMA.solution : OMA.R_oeis_a289111_R1.H1 := by
  show OMA.S_oeis_a289111.goodEven 444813635232
  have e : ((444813635232 : ℕ) : ℤ) = 444813635232 := by norm_num
  refine ⟨⟨222406817616, by norm_num⟩, fun k _ => ⟨?_, ?_⟩⟩
  · rw [e]
    exact D1A289111.comp_gen 1 (Or.inl rfl) D1A289111.tP D1A289111.tabP k
  · rw [e]
    have h := D1A289111.comp_gen (-1) (Or.inr rfl) D1A289111.tM D1A289111.tabM k
    rwa [← sub_eq_add_neg] at h
