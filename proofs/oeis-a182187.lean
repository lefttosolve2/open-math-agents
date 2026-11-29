import OMAStatements.S_oeis_a182187
import Mathlib

/-!
Proof of the case k = 2 of Shevelev's conjecture (A209554), as proved in A182187:
an odd n > 3 has property S_2 iff n = 8t + 1.

Split numbers into their top part and their last three bits: `D (8p+r) (8q+s) = D p q + D r s`
for `r, s < 8`.
* If n = 8t + c with c in {3, 5, 7}, take m = 8t + c' with c' = 0, 3, 4. Then D m n = 2, and
  every h strictly between has h = 8t + e with D c' e ≠ 2 (finite check).
* If n = 8t + 1 and m = 8p + r < n has D m n = 2, then p < t (p = t forces r = 0 and
  D = 1), so D p t ≥ 1 and D r 1 ≤ 1. Pick r' > r with D r r' = 2 (r ≤ 5 here); then
  h = 8p + r' lies in (m, n).
-/

namespace OMA.A182187Proof

open OMA.S_oeis_a182187

/-- Number of one bits, as in the definition of `D`. -/
def pc (x : ℕ) : ℕ := (Nat.digits 2 x).sum

theorem D_eq (m n : ℕ) : D m n = pc (m ^^^ n) := rfl

theorem pc_step (n : ℕ) : pc n = n % 2 + pc (n / 2) := by
  rcases Nat.eq_zero_or_pos n with h | h
  · subst h; simp [pc]
  · unfold pc
    rw [Nat.digits_def' (by norm_num) h, List.sum_cons]

theorem pc8 (x y : ℕ) (hy : y < 8) : pc (8 * x + y) = pc x + pc y := by
  have h1 := pc_step (8 * x + y)
  have h2 := pc_step ((8 * x + y) / 2)
  have h3 := pc_step ((8 * x + y) / 2 / 2)
  rw [show (8 * x + y) / 2 / 2 / 2 = x by omega] at h3
  have g1 := pc_step y
  have g2 := pc_step (y / 2)
  have g3 := pc_step (y / 2 / 2)
  rw [show y / 2 / 2 / 2 = 0 by omega] at g3
  have h0 : pc 0 = 0 := by simp [pc]
  omega

theorem xor8 (p q r s : ℕ) (hr : r < 8) (hs : s < 8) :
    (8 * p + r) ^^^ (8 * q + s) = 8 * (p ^^^ q) + (r ^^^ s) := by
  have hd := Nat.div_add_mod ((8 * p + r) ^^^ (8 * q + s)) (2 ^ 3)
  rw [Nat.xor_div_two_pow, Nat.xor_mod_two_pow] at hd
  rw [show (8 * p + r) / 2 ^ 3 = p by omega, show (8 * q + s) / 2 ^ 3 = q by omega,
    show (8 * p + r) % 2 ^ 3 = r by omega, show (8 * q + s) % 2 ^ 3 = s by omega] at hd
  rw [← hd]
  norm_num

theorem xor_lt8 (r s : ℕ) (hr : r < 8) (hs : s < 8) : r ^^^ s < 8 := by
  interval_cases r <;> interval_cases s <;> decide

theorem D8 (p q r s : ℕ) (hr : r < 8) (hs : s < 8) :
    D (8 * p + r) (8 * q + s) = D p q + D r s := by
  rw [D_eq, D_eq, D_eq, xor8 p q r s hr hs, pc8 _ _ (xor_lt8 r s hr hs)]

theorem D_self (p : ℕ) : D p p = 0 := by
  rw [D_eq, Nat.xor_self]; simp [pc]

theorem pc_eq_zero : ∀ x : ℕ, pc x = 0 → x = 0 := by
  intro x
  induction x using Nat.strong_induction_on with
  | _ x ih =>
    intro hx
    rw [pc_step] at hx
    rcases Nat.eq_zero_or_pos x with h | h
    · exact h
    · have := ih (x / 2) (by omega) (by omega)
      omega

theorem D_pos (p q : ℕ) (h : p ≠ q) : 1 ≤ D p q := by
  by_contra hc
  have h0 : pc (p ^^^ q) = 0 := by rw [← D_eq]; omega
  have hx := pc_eq_zero _ h0
  apply h
  calc p = p ^^^ 0 := (Nat.xor_zero p).symm
    _ = p ^^^ (p ^^^ q) := by rw [hx]
    _ = q := by rw [← Nat.xor_assoc, Nat.xor_self, Nat.zero_xor]

end OMA.A182187Proof

open OMA.S_oeis_a182187 OMA.A182187Proof in
theorem OMA.solution : type_of% @OMA.S_oeis_a182187.main := by
  intro n hodd h3
  constructor
  · intro hS
    by_contra hne
    obtain ⟨k, hk⟩ := hodd
    have hc : n % 8 = 3 ∨ n % 8 = 5 ∨ n % 8 = 7 := by
      rcases (show n % 8 = 1 ∨ n % 8 = 3 ∨ n % 8 = 5 ∨ n % 8 = 7 by omega) with h | h | h | h
      · exact absurd ⟨n / 8, by norm_num; omega⟩ hne
      all_goals omega
    set t := n / 8
    have hn : n = 8 * t + n % 8 := by omega
    -- the witness m = 8t + c'
    obtain ⟨c, c', hc8, hcc, hnc, hD, hnone⟩ : ∃ c c' : ℕ, c < 8 ∧ c' < c ∧ n % 8 = c ∧
        D c' c = 2 ∧ ∀ e, c' < e → e < c → D c' e ≠ 2 := by
      rcases hc with h | h | h
      · exact ⟨3, 0, by norm_num, by norm_num, h, by decide, by intro e h1 h2; interval_cases e <;> decide⟩
      · exact ⟨5, 3, by norm_num, by norm_num, h, by decide, by intro e h1 h2; interval_cases e <;> decide⟩
      · exact ⟨7, 4, by norm_num, by norm_num, h, by decide, by intro e h1 h2; interval_cases e <;> decide⟩
    have hDmn : D (8 * t + c') n = 2 := by
      rw [hn, hnc, D8 _ _ _ _ (by omega) hc8, D_self, hD]
    obtain ⟨h, hmh, hhn, hDh⟩ := hS (8 * t + c') (by omega) (by omega) (by omega)
    rw [hDmn] at hDh
    have he : h = 8 * t + h % 8 := by omega
    rw [he, D8 _ _ _ _ (by omega) (Nat.mod_lt _ (by norm_num)), D_self, zero_add] at hDh
    exact hnone (h % 8) (by omega) (by omega) hDh
  · rintro ⟨t, rfl⟩ m hm h2 h2'
    have hm8 : m = 8 * (m / 8) + m % 8 := by omega
    have hr : m % 8 < 8 := Nat.mod_lt _ (by norm_num)
    have hDm : D m (2 ^ (2 * 2 - 1) * t + 1) = D (m / 8) t + D (m % 8) 1 := by
      rw [show 2 ^ (2 * 2 - 1) * t + 1 = 8 * t + 1 by norm_num, hm8,
        D8 _ _ _ _ hr (by norm_num)]
      congr 2 <;> omega
    have hpt : m / 8 < t := by
      rcases (show m / 8 < t ∨ m / 8 = t by omega) with h | h
      · exact h
      · exfalso
        have hr0 : m % 8 = 0 := by omega
        rw [hDm, h, hr0, D_self] at h2
        revert h2; decide
    have hpos := D_pos (m / 8) t (by omega)
    have hsmall : D (m % 8) 1 ≤ 1 := by omega
    obtain ⟨r', hr'8, hrr, hD2⟩ : ∃ r' : ℕ, r' < 8 ∧ m % 8 < r' ∧ D (m % 8) r' = 2 := by
      revert hsmall
      generalize m % 8 = r at hr ⊢
      intro hsmall
      interval_cases r
      · exact ⟨3, by norm_num, by norm_num, by decide⟩
      · exact ⟨2, by norm_num, by norm_num, by decide⟩
      · exact ⟨4, by norm_num, by norm_num, by decide⟩
      · exact ⟨5, by norm_num, by norm_num, by decide⟩
      · exact ⟨7, by norm_num, by norm_num, by decide⟩
      · exact ⟨6, by norm_num, by norm_num, by decide⟩
      · exact absurd hsmall (by decide)
      · exact absurd hsmall (by decide)
    refine ⟨8 * (m / 8) + r', by omega, by norm_num; omega, ?_⟩
    have hmn : D m (2 ^ (2 * 2 - 1) * t + 1) = 2 := by omega
    rw [hmn]
    have hx : D (8 * (m / 8) + m % 8) (8 * (m / 8) + r') = 2 := by
      rw [D8 _ _ _ _ hr hr'8, D_self, hD2]
    rwa [← hm8] at hx
