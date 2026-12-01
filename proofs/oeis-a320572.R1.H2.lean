import OMAReductions.R_oeis_a320572_R1

namespace A8A320572

theorem digits_div (m j : ℕ) :
    Nat.digits 10 (m / 10 ^ j) = (Nat.digits 10 m).drop j := by
  induction j generalizing m with
  | zero => simp
  | succ j ih =>
    rw [pow_succ', ← Nat.div_div_eq_div_mul, ih]
    by_cases h : m = 0
    · simp [h]
    · rw [Nat.digits_eq_cons_digits_div (by decide : 1 < (10 : ℕ)) h]
      rfl

theorem digit_at {m i d : ℕ} (hd : 0 < d) (h : (m / 10 ^ i) % 10 = d) :
    d ∈ Nat.digits 10 m := by
  apply List.mem_of_mem_drop (i := i)
  rw [← digits_div]
  have hn : m / 10 ^ i ≠ 0 := by intro he; simp [he] at h; omega
  rw [Nat.digits_eq_cons_digits_div (by decide) hn, h]
  simp

def lastDigit (x j : ℕ) : ℕ := (x % (10 ^ (j + 1))) / 10 ^ j

theorem digit_of_suffix {v x j d : ℕ} (hd : 0 < d) (he : v ≡ x [MOD 10 ^ (j + 1)])
    (h : lastDigit x j = d) : d ∈ Nat.digits 10 v := by
  apply digit_at hd (i := j)
  change x % 10 ^ (j + 1) / 10 ^ j = d at h
  rw [← he, pow_succ, Nat.mod_mul_right_div_self] at h
  exact h

def hit5 (j r : ℕ) : Bool := (List.range 14).any (fun i => lastDigit (r ^ (i + 1)) j == 5)

def tree (hit : ℕ → ℕ → Bool) : ℕ → ℕ → ℕ → Bool
  | 0, j, r => hit j r
  | fuel + 1, j, r => hit j r || (List.range 10).all (fun t =>
      tree hit fuel (j + 1) (r + 10 ^ (j + 1) * t))

theorem tree_sound {n : ℕ} {hit : ℕ → ℕ → Bool} {P : Prop}
    (local_ok : ∀ j r, n % 10 ^ (j + 1) = r → hit j r = true → P) :
    ∀ fuel j r, n % 10 ^ (j + 1) = r → tree hit fuel j r = true → P := by
  intro fuel; induction fuel with
  | zero => exact fun j r hr h => local_ok j r hr h
  | succ fuel ih =>
    intro j r hr h
    have hh := Bool.or_eq_true_iff.mp h
    rcases hh with leaf | branches
    · exact local_ok j r hr leaf
    · let t := (n / 10 ^ (j + 1)) % 10
      apply ih (j + 1) (r + 10 ^ (j + 1) * t)
      · rw [pow_succ 10 (j + 1), Nat.mod_mul, hr]
      · exact List.all_eq_true.1 branches t (List.mem_range.2 (Nat.mod_lt _ (by norm_num)))

theorem local5 {n j r : ℕ} (hr : n % 10 ^ (j + 1) = r) (h : hit5 j r = true) :
    ∃ k : ℕ, 1 ≤ k ∧ k ≤ 14 ∧ 5 ∈ Nat.digits 10 (n ^ k) := by
  have hn : n ≡ r [MOD 10 ^ (j + 1)] := hr ▸ (Nat.mod_modEq ..).symm
  obtain ⟨i, hi, e⟩ := List.any_eq_true.mp h
  have hb := List.mem_range.mp hi
  exact ⟨i + 1, by omega, by omega, digit_of_suffix (by norm_num) (hn.pow (i + 1)) (beq_iff_eq.1 e)⟩

set_option maxRecDepth 10000 in
theorem cert_light : ∀ q : Fin 40, (q.val % 5 ≠ 1 ∨ q.val = 21) →
    tree hit5 7 6 (140624 + 250000 * q.val) = true := by decide +kernel

set_option maxRecDepth 10000 in
theorem cert1 : tree hit5 7 6 (140624 + 250000 * 1) = true := by decide +kernel

set_option maxRecDepth 10000 in
theorem cert6 : tree hit5 7 6 (140624 + 250000 * 6) = true := by decide +kernel

set_option maxRecDepth 10000 in
theorem cert11 : tree hit5 7 6 (140624 + 250000 * 11) = true := by decide +kernel

set_option maxRecDepth 10000 in
theorem cert16 : tree hit5 7 6 (140624 + 250000 * 16) = true := by decide +kernel

set_option maxRecDepth 10000 in
theorem cert26 : tree hit5 7 6 (140624 + 250000 * 26) = true := by decide +kernel

set_option maxRecDepth 10000 in
theorem cert31 : tree hit5 7 6 (140624 + 250000 * 31) = true := by decide +kernel

set_option maxRecDepth 10000 in
theorem cert36 : tree hit5 7 6 (140624 + 250000 * 36) = true := by decide +kernel

theorem key (q : ℕ) (hq : q < 40) : tree hit5 7 6 (140624 + 250000 * q) = true := by
  by_cases hl : q % 5 ≠ 1 ∨ q = 21
  · exact cert_light ⟨q, hq⟩ hl
  · obtain rfl | rfl | rfl | rfl | rfl | rfl | rfl :
        q = 1 ∨ q = 6 ∨ q = 11 ∨ q = 16 ∨ q = 26 ∨ q = 31 ∨ q = 36 := by omega
    · exact cert1
    · exact cert6
    · exact cert11
    · exact cert16
    · exact cert26
    · exact cert31
    · exact cert36

theorem main_H2 (n : ℕ) (hn : n % 250000 = 140624) :
    ∃ k : ℕ, 1 ≤ k ∧ k ≤ 14 ∧ 5 ∈ Nat.digits 10 (n ^ k) := by
  have h7 : n % 10 ^ 7 % 250000 = 140624 := by
    rw [Nat.mod_mod_of_dvd n (by norm_num : 250000 ∣ 10 ^ 7)]; exact hn
  have hlt : n % 10 ^ 7 < 10 ^ 7 := Nat.mod_lt _ (by norm_num)
  have hq : n % 10 ^ 7 = 140624 + 250000 * ((n % 10 ^ 7) / 250000) := by omega
  have hq40 : (n % 10 ^ 7) / 250000 < 40 := by omega
  have hk := key _ hq40
  rw [← hq] at hk
  exact tree_sound (fun j r hr h => local5 hr h) 7 6 (n % 10 ^ 7) rfl hk

end A8A320572

theorem OMA.solution : OMA.R_oeis_a320572_R1.H2 := A8A320572.main_H2
